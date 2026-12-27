//! JJ PROBER (same job as the original JavaScript prober, built into the one program): sends unannounced probe work to nodes and writes
//! the results to the chain as signed transactions: one per result, or one per round from `proberRecordHeight` on (`probes`). A node's score comes from here; a node whose score is above the threshold gets that work's share, and a node with a message score joins block finality.
//!   mesaj : leaves a real envelope, asks for it back
//!   site  : picks a page on the network and asks "what is this page's hash" with a random salt (impossible to answer without the page).
//!           Publishes its own probe page and refreshes it now and then, so the work can be measured even when the network has no pages.
//!   isim  : asks for a name registered on the chain; a node that names the correct owner gets the name share (not measured if the network has no names)
//!   mail  : leaves an encrypted mail at one node; a few rounds later asks ALL nodes for it (measures both storage and propagation)
//! Usage: jjnet prober --nodes http://127.0.0.1:7801,http://127.0.0.1:7802 --key <file> [--interval 900] [--mail-wait 4] [--exit-with-parent]
//!        --interval: seconds between two rounds. On a network without finality v2 set 300 (docs/PROBERS.md, "Interval")
//!        jjnet prober --key <file> --address      only prints the prober's address (to be put in rules.json)
//! The key file has the same format as the JavaScript prober's ({ gizli: PKCS8 hex }); its content is never printed anywhere.
use crate::client::request;
use crate::wallet::{prepare_stamp, account_from_seed, derive_mailbox, open_mail, write_mail, site_manifest, Account};
use crate::services::{base64_encode, mail_stamp_text, message_stamp_text, file_hash, random32, site_proof, Identity, MAIL_BITS, MESSAGE_BITS};
use crate::probes::{self, Answer, Outbox, View};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::Path;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use x25519_dalek::StaticSecret;

/// seconds between two rounds without --interval (docs/PROBERS.md, "Interval": what it means for scores, membership and the size of the chain)
pub const DEFAULT_INTERVAL: f64 = 900.0;

fn now_() -> i64 { SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_millis() as i64).unwrap_or(0) }
fn clock() -> String { let s = now_() / 1000 % 86400; format!("{:02}:{:02}:{:02}", s / 3600, s / 60 % 60, s % 60) }
fn get_json(url: &str, ms: u64) -> Option<Value> {
    let (code_, g) = request("GET", url, None, ms)?;
    if (200..300).contains(&code_) { serde_json::from_slice(&g).ok() } else { None }
}
fn get_binary(url: &str, ms: u64) -> Option<Vec<u8>> {
    let (code_, g) = request("GET", url, None, ms)?;
    if (200..300).contains(&code_) { Some(g) } else { None }
}
fn send_(url: &str, body: &Value, ms: u64) -> (u16, Value) {
    match request("POST", url, Some(&body.to_string()), ms) { Some((k, g)) => (k, serde_json::from_slice(&g).unwrap_or(Value::Null)), None => (0, Value::Null) }
}
fn random_hex(byte: usize) -> String { hex::encode(&random32()[..byte.min(32)]) }
fn random_order(count_: usize) -> usize { (u64::from_le_bytes(random32()[..8].try_into().unwrap()) % count_.max(1) as u64) as usize }
/// text for a URL: every byte other than letters, digits and - . _ ~ becomes %XX
fn escape(s: &str) -> String {
    s.bytes().map(|c| if c.is_ascii_alphanumeric() || b"-._~".contains(&c) { (c as char).to_string() } else { format!("%{:02X}", c) }).collect()
}
fn probe_page() -> Vec<u8> {
    format!("<!doctype html><meta charset=\"utf-8\"><title>JJ probe page</title>\n<body style=\"margin:0;background:#1A0D2E;color:#e9e4f5;font:16px/1.6 system-ui,sans-serif;display:grid;place-items:center;min-height:100vh\">\n<div style=\"max-width:34em;padding:2em;border-left:2px solid #D97706\"><h1 style=\"font-weight:300;margin:0 0 .4em\">JJ probe page</h1>\n<p>This page does not live on a server; it lives on the nodes of the JJ network. The prober refreshes it now and then and asks every node\n\"do you really hold this page\"; a node that holds it gets the site share.</p>\n<p style=\"color:#8d86a0\">refreshed: {} · {}</p></div></body>", now_(), random_hex(6)).into_bytes()
}

/// seconds between two looks at the node while a round is not in the chain yet (only with `proberRecordHeight` in the rules)
const LOOK: f64 = 5.0;

/// How old the newest block of a node is, in minutes, if that is too old for a node that is up to date: more than `OLD` block times by its own clock, or no block at
/// all (0). It is the node's own word (`/status`), so it can only take itself out. That another node is higher takes nobody out: anybody can say a height.
/// None: up to date, or the network's blocks carry no time
fn out_of_date(status: &Value) -> Option<i64> {
    if crate::chain::height_of(status) == Some(0) { return Some(0); }
    let age = status["agSaati"].as_i64()?.saturating_sub(status["sonZaman"].as_i64()?);
    (age as f64 > OLD * status["kural"]["blockTime"].as_f64().filter(|x| *x > 0.0).unwrap_or(crate::chain::BLOCK_TIME)).then_some(age / 60_000)
}
/// The time between two blocks varies by chance; so many block times without one happen hardly ever while the network mines
const OLD: f64 = 30.0;

struct Outcome { url: String, address: String, work: &'static str, success: bool }
struct Pending { kind: i64, tag: String, text: String }
struct Prober {
    k: Account, nodes: Vec<String>, mail_wait: i64,
    known: HashMap<String, String>,                    // url -> node identity address (so the score can drop even when it is unreachable)
    pages: HashMap<String, Vec<u8>>, page_order: VecDeque<String>,   // file hash -> content (verified), at most 12
    mail_secret: StaticSecret, mail_public: String, mail_queue: VecDeque<Pending>,
    seq: Option<i64>, kind: i64, last_page: i64,
    /// rounds on their way into the chain, the network's name, and whether the next block takes records (only with `proberRecordHeight`)
    outbox: Outbox, network: Option<String>, compact: bool,
    /// nodes that are not up to date by their own word, when last looked at; and the round in which it was last said that there is no other
    late: HashSet<String>, said_late: Option<i64>,
}
impl Prober {
    fn new(k: Account, nodes: Vec<String>, mail_wait: i64) -> Prober {
        let (mail_secret, mail_public) = derive_mailbox(&random32(), 0);            // new on every start, only for probe mails
        Prober { k, nodes, mail_wait, known: HashMap::new(), pages: HashMap::new(), page_order: VecDeque::new(), mail_secret, mail_public, mail_queue: VecDeque::new(), seq: None, kind: 0, last_page: -1_000_000_000, outbox: Outbox::default(), network: None, compact: false, late: HashSet::new(), said_late: None }
    }
    fn one_kind(&mut self) {
        let mut states: HashMap<String, Value> = HashMap::new();
        for url in &self.nodes {
            if let Some(d) = get_json(&format!("{}/status", url), 2500) { if let Some(a) = d["adres"].as_str() { self.known.insert(url.clone(), a.to_string()); } states.insert(url.clone(), d); }
        }
        self.late = states.iter().filter(|(_, d)| out_of_date(d).is_some()).map(|(u, _)| u.clone()).collect();
        // what the others are measured by (the pages, the owner of a name) comes from the first node that is up to date
        let mut open_ = self.nodes.iter().filter(|u| states.contains_key(*u));
        let open_ = match open_.clone().find(|u| !self.late.contains(*u)).or_else(|| open_.next()) { Some(u) => u.clone(), None => return };
        let mut result: Vec<Outcome> = Vec::new();
        // on a network with the fee rule, envelopes and mail need a work stamp
        let stamped = |url: &str| states.get(url).map(|d| d["kural"]["feeHeight"].as_f64().unwrap_or(0.0) != 0.0).unwrap_or(false);
        let known = self.known.clone();
        let add = |result: &mut Vec<Outcome>, url: &str, work: &'static str, success: bool| { if let Some(address) = known.get(url) { result.push(Outcome { url: url.to_string(), address: address.clone(), work, success }); } };

        // ---- message
        for url in &self.nodes {
            let mut success = false;
            if states.contains_key(url) {
                let (tag, r) = (random_hex(12), [random32(), random32()].concat());
                let content = base64_encode(&r[..48]);
                let mut g = json!({ "etiket": tag, "zarf": { "icerik": content } });
                if stamped(url) { g["damga"] = json!(prepare_stamp(&message_stamp_text(&tag, &g["zarf"]), MESSAGE_BITS)); }
                if send_(&format!("{}/envelope", url), &g, 2500).1["tamam"] == true {
                    std::thread::sleep(Duration::from_millis(200));
                    success = get_json(&format!("{}/envelope/{}", url, tag), 2500).and_then(|l| l.as_array().map(|l| l.iter().any(|z| z["icerik"] == content.as_str()))).unwrap_or(false);
                }
            }
            add(&mut result, url, "mesaj", success);
        }
        // ---- site: refresh the probe page now and then; pick a page from the network; ask every node for its salted hash
        if self.kind - self.last_page >= 30 {
            let inner = probe_page();
            let manifest = site_manifest(&self.k, &[("index.html".to_string(), inner.clone())], now_());
            if send_(&format!("{}/site", open_), &json!({ "beyan": manifest, "icerik": base64_encode(&inner) }), 5000).1["tamam"] == true { self.last_page = self.kind; }
        }
        let list = get_json(&format!("{}/sites", open_), 3000).and_then(|l| l.as_array().cloned()).unwrap_or_default();
        if !list.is_empty() {
            let s = &list[random_order(list.len())];
            let hashes = s["ozetler"].as_array().cloned().unwrap_or_default();
            if let Some(hash_) = (!hashes.is_empty()).then(|| hashes[random_order(hashes.len())].as_str().unwrap_or("").to_string()).filter(|o| !o.is_empty()) {      // a random file of the site
                if !self.pages.contains_key(&hash_) {
                    for url in &self.nodes {
                        let inner = if states.contains_key(url) { get_binary(&format!("{}/file/{}", url, hash_), 8000) } else { None };
                        if let Some(inner) = inner.filter(|inner| file_hash(inner) == hash_) {
                            self.pages.insert(hash_.clone(), inner); self.page_order.push_back(hash_.clone());
                            if self.page_order.len() > 12 { if let Some(old) = self.page_order.pop_front() { self.pages.remove(&old); } }
                            break;
                        }
                    }
                }
                if let Some(inner) = self.pages.get(&hash_) {
                    for url in &self.nodes {
                        let salt = random_hex(16);
                        let c = if states.contains_key(url) { get_json(&format!("{}/site-proof/{}?salt={}", url, hash_, salt), 6000) } else { None };
                        let expected = site_proof(inner, &salt);
                        add(&mut result, url, "site", expected.is_some() && c.as_ref().and_then(|c| c["kanit"].as_str()) == expected.as_deref());
                    }
                }
            }
        }
        // ---- mail: leave one at a node this round; ask all nodes for the one left mail_wait rounds ago
        let openings: Vec<&String> = self.nodes.iter().filter(|u| states.contains_key(*u)).collect();
        let target = openings.get((self.kind as usize) % states.len().max(1)).map(|u| (*u).clone());
        let (text, tag) = (random_hex(12), random_hex(12));
        if let Some(target) = target {
            if let Some(envelope) = write_mail(&self.k, &self.mail_public, "deneme", &text, now_()) {
                let mut g = json!({ "etiket": tag, "zarf": envelope });
                if stamped(&target) { g["damga"] = json!(prepare_stamp(&mail_stamp_text(&tag, &envelope), MAIL_BITS)); }
                if send_(&format!("{}/mail", target), &g, 4000).1["tamam"] == true { self.mail_queue.push_back(Pending { kind: self.kind, tag, text }); }
            }
        }
        while self.mail_queue.front().map(|m| self.kind - m.kind >= self.mail_wait).unwrap_or(false) {
            let m = self.mail_queue.pop_front().unwrap();
            for url in &self.nodes {
                let l = if states.contains_key(url) { get_json(&format!("{}/mail/{}", url, m.tag), 4000) } else { None };
                let var = l.and_then(|l| l.as_array().map(|l| l.iter().any(|x| open_mail(&x["zarf"], &self.mail_secret).map(|a| a.text == m.text).unwrap_or(false)))).unwrap_or(false);
                add(&mut result, url, "mail", var);
            }
            if self.compact { break; }                   // a record has one mail result per node; the next mail is asked for in the next round
        }
        // ---- name: ask every node about a name registered on the chain; a node that names the correct owner gets the name share
        let names_ = get_json(&format!("{}/name-list", open_), 3000).and_then(|l| l.as_array().cloned()).unwrap_or_default();
        if !names_.is_empty() {
            let name = escape(names_[random_order(names_.len())].as_str().unwrap_or(""));
            let correct = get_json(&format!("{}/name/{}", open_, name), 3000).and_then(|d| d["sahip"].as_str().map(|s| s.to_string()));
            if let Some(correct) = correct {
                for url in &self.nodes {
                    let c = if states.contains_key(url) { get_json(&format!("{}/name/{}", url, name), 3000) } else { None };
                    add(&mut result, url, "isim", c.as_ref().and_then(|c| c["sahip"].as_str()) == Some(correct.as_str()));
                }
            }
        }
        // ---- write the results to the chain
        let rules = get_json(&format!("{}/rules", open_), 3000);
        if let Some(k) = rules.as_ref().filter(|k| k["proberRecordHeight"].as_i64().unwrap_or(0) != 0) {
            self.network = k["network"].as_str().filter(|a| !a.is_empty()).map(String::from);
            self.report(&result);
            if !self.outbox.push(result.into_iter().map(|o| probes::Outcome { address: o.address, work: o.work, success: o.success }).collect()) { println!("{} prober WARNING: {} rounds wait for the chain; the oldest is given up", clock(), probes::WAITING); }
            return self.hand_over();
        }
        if self.seq.is_none() || self.kind % 10 == 0 { if let Some(s) = get_json(&format!("{}/seq/{}", open_, self.k.address), 3000).and_then(|s| s["sira"].as_i64()) { self.seq = Some(s); } }
        let mut seq = match self.seq { Some(s) => s, None => return };
        // the network name is read from the node's rules (on a named network a tx carries the network name); if the rules cannot be fetched, this round is not written
        let network: Option<String> = match rules { Some(k) => k.get("network").and_then(|v| v.as_str()).filter(|a| !a.is_empty()).map(String::from), None => return };
        for s in &result {
            let tx = self.k.signed(crate::wallet::add_network(vec![("tur", json!("deneme")), ("gon", json!(self.k.address)), ("dugum", json!(s.address)), ("is", json!(s.work)), ("basari", json!(s.success)), ("sira", json!(seq))], network.as_deref()));
            let (code_, data) = send_(&format!("{}/tx", open_), &json!({ "tx": tx }), 3000);
            if code_ == 200 && data.get("sonuc") == Some(&Value::Null) { seq += 1; self.seq = Some(seq); } else { self.seq = None; break; }
        }
        self.report(&result);
    }
    /// the round in the prober's own log
    fn report(&self, result: &[Outcome]) {
        let remaining: Vec<String> = result.iter().filter(|s| !s.success).map(|s| format!("{} {}", &s.url[s.url.len().saturating_sub(4)..], s.work)).collect();
        if !remaining.is_empty() { println!("{} prober FAILED: {}", clock(), remaining.join(", ")); }
        else if self.kind % 20 == 0 { println!("{} prober {} probes ok ({} nodes)", clock(), result.len(), self.nodes.len()); }
    }
    /// The node that gets what waits, and what it says: the first one of `--nodes` that answers and is up to date. One that is still syncing names old numbers, takes a
    /// record with one, and the results are lost when it comes to the blocks that have that number already.
    fn whom_to_ask(&mut self) -> Option<(String, View)> {
        let view = |u: &str| get_json(&format!("{}/probe-list/{}", u, self.k.address), 3000).and_then(|v| View::from_json(&v));
        let status = |u: &str| get_json(&format!("{}/status", u), 2500).as_ref().and_then(out_of_date);
        for u in &self.nodes {
            if self.late.contains(u) { continue; }
            let Some(v) = view(u) else { continue };
            // it was started anew, or lost its blocks, since the round began?
            if self.outbox.is_below(&v) && status(u).is_some() { self.late.insert(u.clone()); continue; }
            return Some((u.clone(), v));
        }
        let mut age = None;
        for u in self.nodes.iter().filter(|u| self.late.contains(*u)) {
            let Some(v) = view(u) else { continue };
            match status(u) { Some(minutes) => age = age.or(Some(minutes)), None => { let u = u.clone(); self.late.remove(&u); return Some((u, v)); } }
        }
        if let Some(minutes) = age.filter(|_| self.said_late != Some(self.kind)) {
            self.said_late = Some(self.kind);
            println!("{} prober WARNING: no node is up to date ({}): the rounds wait", clock(), if minutes == 0 { "the first one that answers has no new block yet".into() } else { format!("the newest block of the first one that answers is {} minutes old", minutes) });
        }
        None
    }
    /// Sends what waits in the outbox, as far as that node can take it now. A node can lie: it can say that a round is in the chain, or take it and keep it, and then
    /// that round is lost. It cannot make results for other nodes: a record names its list by a digest, and the chain refuses one with a wrong list.
    fn hand_over(&mut self) {
        let Some((url, view)) = self.whom_to_ask() else { return };
        let k = &self.k;
        self.compact = view.compact;
        let notes = self.outbox.step(k, &view, self.network.as_deref(), |tx| {
            let (code_, data) = send_(&format!("{}/tx", url), &json!({ "tx": tx }), 3000);
            match (code_, data.get("sonuc")) { (200, Some(Value::Null)) => Answer::Taken, (200, Some(Value::String(why))) => Answer::Refused(why.clone()), _ => Answer::Unknown }
        });
        for n in notes { println!("{} prober WARNING: {}", clock(), n); }
    }
    /// waits for the next round, and meanwhile follows what is not in the chain yet
    fn wait(&mut self, interval: Duration) {
        let (end, look) = (Instant::now() + interval, Duration::from_secs_f64((interval.as_secs_f64() / 3.0).clamp(0.5, LOOK)));
        loop {
            let left = end.saturating_duration_since(Instant::now());
            if left.is_zero() { return; }
            std::thread::sleep(if self.outbox.is_empty() { left } else { left.min(look) });
            if !self.outbox.is_empty() && Instant::now() < end { self.hand_over(); }
        }
    }
}

pub fn run(o: HashMap<String, String>) {
    let path_ = match o.get("key") { Some(y) => y.clone(), None => { eprintln!("usage: jjnet prober --nodes <url,url> --key <file> [--interval 900] | --key <file> --address"); std::process::exit(1); } };
    let identity = match Identity::from_file(Path::new(&path_)) { Ok(k) => k, Err(e) => { eprintln!("ERROR: {}", e); std::process::exit(1); } };
    let k = account_from_seed(identity.seed());
    if o.contains_key("address") { println!("{}", k.address); return; }
    // --exit-with-parent: the prober exits when the launching program closes (stdin pipe closes); tests start it this way
    if o.contains_key("exit-with-parent") { std::thread::spawn(|| { let mut t = [0u8; 64]; while matches!(std::io::Read::read(&mut std::io::stdin(), &mut t), Ok(n) if n > 0) {} std::process::exit(0); }); }
    let nodes: Vec<String> = o.get("nodes").map(|d| d.split(',').filter(|x| !x.is_empty()).map(|x| x.to_string()).collect()).unwrap_or_default();
    let number = |name: &str, v: f64| o.get(name).and_then(|x| x.parse::<f64>().ok()).filter(|x| *x > 0.0).unwrap_or(v);
    let interval = Duration::from_millis((number("interval", DEFAULT_INTERVAL) * 1000.0) as u64);
    println!("{} prober started, address {} nodes {}", clock(), &k.address[24..36], nodes.len());
    let mut d = Prober::new(k, nodes, number("mail-wait", 4.0) as i64);
    loop { d.one_kind(); d.kind += 1; d.wait(interval); }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::sync::{Arc, Mutex};

    /// A node as far as the prober asks it here: what it says of itself, and the txs that it was given
    #[derive(Default)]
    struct Said { off: bool, height: i64, age: Option<i64>, mined: i64, txs: usize, asked: usize }
    struct Stub { url: String, said: Arc<Mutex<Said>> }
    impl Stub {
        fn new(height: i64, age: i64) -> Stub {
            let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
            let (url, said) = (format!("http://{}", l.local_addr().unwrap()), Arc::new(Mutex::new(Said { height, age: Some(age), ..Said::default() })));
            let s = said.clone();
            std::thread::spawn(move || for mut c in l.incoming().flatten() {
                let (mut r, mut line, mut length) = (BufReader::new(c.try_clone().unwrap()), String::new(), 0);
                r.read_line(&mut line).unwrap();
                loop { let mut h = String::new(); if r.read_line(&mut h).unwrap_or(0) < 3 { break; } if let Some(n) = h.to_lowercase().strip_prefix("content-length:") { length = n.trim().parse().unwrap(); } }
                let _ = r.take(length).read_to_end(&mut Vec::new());
                let mut s = s.lock().unwrap();
                if s.off { continue; }
                let path_ = line.split(' ').nth(1).unwrap_or("");
                let answer = if path_ == "/status" { s.asked += 1; json!({ "adres": "a", "yukseklik": s.height - 1, "agSaati": 1_000_000_000_000i64, "sonZaman": s.age.map(|a| 1_000_000_000_000 - a * 60_000), "kural": { "blockTime": 60_000 } }) }
                    else if path_ == "/tx" { s.txs += 1; json!({ "sonuc": null }) }
                    else if path_.starts_with("/probe-list/") { json!({ "height": s.height, "compact": true, "mined": s.mined, "waiting": 0, "nodesMax": 5000, "nodes": [] }) }
                    else { Value::Null }.to_string();
                let _ = write!(c, "HTTP/1.1 200 OK\r\ncontent-length: {}\r\nconnection: close\r\n\r\n{}", answer.len(), answer);
            });
            Stub { url, said }
        }
        fn is(&self, height: i64, age: i64) { let mut s = self.said.lock().unwrap(); (s.off, s.height, s.age) = (false, height, Some(age)); }
        fn off(&self) { self.said.lock().unwrap().off = true; }
        fn got(&self) -> usize { std::mem::take(&mut self.said.lock().unwrap().txs) }
    }
    fn prober(l: &[&Stub]) -> Prober { Prober::new(account_from_seed([1; 32]), l.iter().map(|s| s.url.clone()).collect(), 4) }
    /// one round that waits, and one look
    fn look(d: &mut Prober) { d.outbox = { let mut o = std::mem::take(&mut d.outbox); if o.is_empty() { o.push(vec![probes::Outcome { address: format!("302a300506032b6570032100{:064x}", 7), work: "site", success: true }]); } o }; d.hand_over(); }

    #[test]
    fn a_node_is_out_of_date_by_its_own_word() {
        let s = |height: i64, tip: Value, block: Value| out_of_date(&json!({ "yukseklik": height, "agSaati": 10_000_000, "sonZaman": tip, "kural": { "blockTime": block } }));
        assert_eq!((s(5, json!(10_000_000 - 300_000), json!(10_000)), s(5, json!(10_000_000 - 300_001), json!(10_000))), (None, Some(5)));
        assert_eq!((s(5, json!(8_300_000), json!(null)), s(5, json!(8_100_000), json!(null))), (None, Some(31)), "a block a minute without the rule");
        assert_eq!((s(5, json!(null), json!(10_000)), s(0, json!(null), json!(10_000)), s(5, json!(11_000_000), json!(10_000))), (None, Some(0), None));
        assert_eq!(out_of_date(&Value::Null), None);
    }
    #[test]
    fn a_round_goes_to_the_first_node_that_is_up_to_date() {
        // the first one is up to date: it stays the one, however high another one says it is
        let (a, b) = (Stub::new(100, 1), Stub::new(9_000_000, 0));
        let mut d = prober(&[&a, &b]);
        look(&mut d);
        assert_eq!((a.got(), b.got(), a.said.lock().unwrap().asked), (1, 0, 0));
        // it comes back without its blocks while a round waits: the other one gets the round, at once
        b.is(101, 0);
        a.is(3, 50_000);
        look(&mut d);
        assert_eq!((a.got(), b.got()), (0, 1));
        // and it is not asked again and again while there is another one
        let before = a.said.lock().unwrap().asked;
        look(&mut d);
        assert_eq!((a.got(), b.got(), a.said.lock().unwrap().asked), (0, 1, before));
        // nobody is up to date: the round waits. When the first one is, it gets the round
        b.off();
        look(&mut d);
        assert_eq!((a.got(), d.outbox.is_empty(), d.said_late), (0, false, Some(0)));
        a.is(102, 0);
        look(&mut d);
        assert_eq!((a.got(), b.got()), (1, 0));
    }
    #[test]
    fn a_run_does_not_begin_with_a_node_that_is_syncing() {
        let (a, b) = (Stub::new(50, 9_000), Stub::new(100, 0));
        let mut d = prober(&[&a, &b]);
        d.one_kind();
        assert!(d.late.contains(&a.url) && d.late.len() == 1);
        look(&mut d);
        assert_eq!((a.got(), b.got()), (0, 1));
        // the only node, and it has no block yet
        let a = Stub::new(1, 0);
        let mut d = prober(&[&a]);
        d.one_kind();
        look(&mut d);
        assert_eq!((a.got(), d.outbox.is_empty()), (0, false));
        a.is(2, 0);
        look(&mut d);
        assert_eq!(a.got(), 1);
    }
}
