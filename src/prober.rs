//! JJ PROBER (same job as the original JavaScript prober, built into the one program): sends unannounced probe work to nodes and writes
//! the results to the chain as signed transactions: one per result, or one per round from `proberRecordHeight` on (`probes`). A node's score comes from here; a node whose score is above the threshold gets that work's share, and a node with a message score joins block finality.
//!   mesaj : leaves a real envelope, asks for it back
//!   site  : picks a page on the network and asks "what is this page's hash" with a random salt (impossible to answer without the page).
//!           Publishes its own probe page and refreshes it now and then, so the work can be measured even when the network has no pages.
//!   isim  : asks for a name registered on the chain; a node that names the correct owner gets the name share (not measured if the network has no names)
//!   mail  : leaves an encrypted mail at one node; a few rounds later asks ALL nodes for it (measures both storage and propagation)
//! Usage: jjnet prober --nodes http://127.0.0.1:7801,http://127.0.0.1:7802 --key <file> [--own 1] [--interval 900] [--mail-wait 4] [--exit-with-parent]
//!        --own: so many entries at the beginning of --nodes are the prober's own nodes (docs/PROBERS.md, "Its own nodes"). Their word is taken for what the others are
//!        measured by and for what is in the chain, and they get the rounds. All others are only measured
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

/// Why a node is not up to date
#[derive(Clone, Copy, Debug, PartialEq)]
enum Late { NoAnswer, NoBlock, NoTime, Old(i64) }
impl std::fmt::Display for Late {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Late::NoAnswer => write!(f, "it does not answer"), Late::NoBlock => write!(f, "it has no block yet"), Late::NoTime => write!(f, "it does not say how old its newest block is"),
            Late::Old(m) => write!(f, "its newest block is {} minutes old", m),
        }
    }
}
/// Is a node up to date by its own word (`/status`)? Its newest block is not older than `OLD` block times by its own clock. No answer is no yes, and neither is one
/// that leaves out the time of the block, on a network whose blocks carry one
fn up_to_date(status: Option<&Value>) -> Result<(), Late> {
    let Some((d, height)) = status.and_then(|d| Some((d, crate::chain::height_of(d)?))) else { return Err(Late::NoAnswer) };
    if height == 0 { return Err(Late::NoBlock); }
    let timed = d["kural"]["timedHeight"].as_i64().unwrap_or(0);
    let (Some(now), Some(tip)) = (d["agSaati"].as_i64(), d["sonZaman"].as_i64()) else { return if timed == 0 || height < timed { Ok(()) } else { Err(Late::NoTime) } };
    let age = now.saturating_sub(tip);
    if age as f64 > OLD * d["kural"]["blockTime"].as_f64().filter(|x| *x > 0.0).unwrap_or(crate::chain::BLOCK_TIME) { Err(Late::Old(age / 60_000)) } else { Ok(()) }
}
/// The time between two blocks varies by chance; so many block times without one happen hardly ever while the network mines
const OLD: f64 = 30.0;

/// from this height on a block takes records; 0: never
fn record_height(rules: &Value) -> i64 { rules["proberRecordHeight"].as_i64().unwrap_or(0) }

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
    /// so many entries of `nodes`, from the first on, are its own. No other one is ever asked for what counts, however late or silent these are
    own: usize,
    /// own nodes that said in this round that they are up to date; the one that has the job; what the rules of an own node said last
    fit: HashSet<String>, uses: Option<String>, rules: Option<Value>,
    /// the round in which it was last said that no own node is up to date, and the number that was the next one in the chain when this round began
    said_late: Option<i64>, passed: i64,
    /// what the operator should know, not printed yet
    lines: Vec<String>,
    #[cfg(test)]
    heard: Vec<String>,
}
impl Prober {
    fn new(k: Account, nodes: Vec<String>, own: usize, mail_wait: i64) -> Prober {
        let (mail_secret, mail_public) = derive_mailbox(&random32(), 0);            // new on every start, only for probe mails
        Prober { k, nodes, mail_wait, known: HashMap::new(), pages: HashMap::new(), page_order: VecDeque::new(), mail_secret, mail_public, mail_queue: VecDeque::new(), seq: None, kind: 0, last_page: -1_000_000_000, outbox: Outbox::default(), network: None, compact: false,
            own: own.max(1), fit: HashSet::new(), uses: None, rules: None, said_late: None, passed: 0, lines: Vec::new(), #[cfg(test)] heard: Vec::new() }
    }
    fn own(&self) -> &[String] { &self.nodes[..self.own.min(self.nodes.len())] }
    fn say(&mut self) {
        #[cfg(test)]
        self.heard.extend(self.lines.iter().cloned());
        for l in self.lines.drain(..) { println!("{} prober {}", clock(), l); }
    }
    /// This own node has the job from now on. `why`: what is wrong with those before it
    fn use_node(&mut self, u: &str, why: &[(String, Late)]) {
        if self.uses.as_deref() == Some(u) { return; }
        let first = self.uses.replace(u.into()).is_none() && why.is_empty();
        if !first { self.lines.push(format!("the rounds go to {} now{}", u, why.iter().map(|(u, l)| format!("; {}: {}", u, l)).collect::<String>())); }
    }
    /// No own node is up to date: one line in each round
    fn nobody(&mut self, why: &[(String, Late)]) {
        if self.said_late.replace(self.kind) == Some(self.kind) { return; }
        self.uses = Some(String::new());
        self.lines.push(format!("WARNING: no node of its own is up to date{}: the rounds wait, and no page and no name is asked for", why.iter().map(|(u, l)| format!("; {}: {}", u, l)).collect::<String>()));
    }
    /// What all own nodes that are up to date say alike. None: one of them says something else, or nothing
    fn agreed<T: PartialEq>(of: &[String], ask: impl Fn(&str) -> Option<T>) -> Option<T> {
        let mut l = of.iter().map(|u| ask(u));
        let first = l.next()??;
        l.all(|x| x.as_ref() == Some(&first)).then_some(first)
    }
    fn one_kind(&mut self) {
        let mut states: HashMap<String, Value> = HashMap::new();
        for url in &self.nodes {
            if let Some(d) = get_json(&format!("{}/status", url), 2500) { if let Some(a) = d["adres"].as_str() { self.known.insert(url.clone(), a.to_string()); } states.insert(url.clone(), d); }
        }
        if states.is_empty() { self.lines.push("WARNING: no node of --nodes answers: this round is not made".into()); return self.say(); }
        // What the others are measured by (the pages, the owner of a name) comes from own nodes that are up to date, and from nobody else
        let looks: Vec<(String, Result<(), Late>)> = self.own().iter().map(|u| (u.clone(), up_to_date(states.get(u)))).collect();
        let ready: Vec<String> = looks.iter().filter(|x| x.1.is_ok()).map(|x| x.0.clone()).collect();
        let late: Vec<(String, Late)> = looks.iter().take_while(|x| x.1.is_err()).filter_map(|x| Some((x.0.clone(), x.1.err()?))).collect();
        self.fit = ready.iter().cloned().collect();
        self.passed = self.outbox.passed();
        // the rules do not depend on how far a node is
        if let Some(k) = self.own().iter().find_map(|u| states.get(u)).map(|d| d["kural"].clone()).filter(|k| k.is_object()) { self.rules = Some(k); }
        match ready.first() { Some(u) => { let u = u.clone(); self.use_node(&u, &late) } None => self.nobody(&late) }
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
            if let Some(u) = ready.first() { if send_(&format!("{}/site", u), &json!({ "beyan": manifest, "icerik": base64_encode(&inner) }), 5000).1["tamam"] == true { self.last_page = self.kind; } }
        }
        let lists: Vec<Vec<Value>> = ready.iter().map(|u| get_json(&format!("{}/sites", u), 3000).and_then(|l| l.as_array().cloned()).unwrap_or_default()).collect();
        let list = lists.first().cloned().unwrap_or_default();
        if !list.is_empty() {
            let s = &list[random_order(list.len())];
            let hashes = s["ozetler"].as_array().cloned().unwrap_or_default();
            if let Some(hash_) = (!hashes.is_empty()).then(|| hashes[random_order(hashes.len())].as_str().unwrap_or("").to_string()).filter(|o| !o.is_empty()) {      // a random file of the site
              if lists.iter().any(|l| !l.iter().any(|s| s["ozetler"].as_array().map_or(false, |o| o.iter().any(|x| *x == hash_.as_str())))) {
                self.lines.push("WARNING: its own nodes do not name the same pages: no page is asked for in this round".into());
              } else {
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
        let names_ = ready.first().and_then(|u| get_json(&format!("{}/name-list", u), 3000)).and_then(|l| l.as_array().cloned()).unwrap_or_default();
        if !names_.is_empty() {
            let name = escape(names_[random_order(names_.len())].as_str().unwrap_or(""));
            let correct = Self::agreed(&ready, |u| get_json(&format!("{}/name/{}", u, name), 3000).and_then(|d| d["sahip"].as_str().map(|s| s.to_string())));
            if correct.is_none() { self.lines.push(format!("WARNING: its own nodes do not name the same owner for {}.jj, or none: no name is asked for in this round", name)); }
            if let Some(correct) = correct {
                for url in &self.nodes {
                    let c = if states.contains_key(url) { get_json(&format!("{}/name/{}", url, name), 3000) } else { None };
                    add(&mut result, url, "isim", c.as_ref().and_then(|c| c["sahip"].as_str()) == Some(correct.as_str()));
                }
            }
        }
        // ---- write the results to the chain
        let Some(rules) = self.rules.clone() else { self.lines.push("WARNING: none of its own nodes has answered since the start: this round is not written".into()); return self.say(); };
        // the network name (on a named network a tx carries it)
        self.network = rules["network"].as_str().filter(|a| !a.is_empty()).map(String::from);
        if record_height(&rules) != 0 {
            self.report(&result);
            if !self.outbox.push(result.into_iter().map(|o| probes::Outcome { address: o.address, work: o.work, success: o.success }).collect()) { self.lines.push(format!("WARNING: {} rounds wait for the chain; the oldest is given up", probes::WAITING)); }
            return self.hand_over();
        }
        // without records nothing waits: what cannot be given now is not written
        let Some(open_) = ready.first() else { self.lines.push("WARNING: this round is not written".into()); return self.say(); };
        if self.seq.is_none() || self.kind % 10 == 0 { if let Some(s) = get_json(&format!("{}/seq/{}", open_, self.k.address), 3000).and_then(|s| s["sira"].as_i64()) { self.seq = Some(s); } }
        let Some(mut seq) = self.seq else { return self.say() };
        for s in &result {
            let tx = self.k.signed(crate::wallet::add_network(vec![("tur", json!("deneme")), ("gon", json!(self.k.address)), ("dugum", json!(s.address)), ("is", json!(s.work)), ("basari", json!(s.success)), ("sira", json!(seq))], self.network.as_deref()));
            let (code_, data) = send_(&format!("{}/tx", open_), &json!({ "tx": tx }), 3000);
            if code_ == 200 && data.get("sonuc") == Some(&Value::Null) { seq += 1; self.seq = Some(seq); } else { self.seq = None; break; }
        }
        self.report(&result);
        self.say();
    }
    /// the round in the prober's own log
    fn report(&self, result: &[Outcome]) {
        let remaining: Vec<String> = result.iter().filter(|s| !s.success).map(|s| format!("{} {}", &s.url[s.url.len().saturating_sub(4)..], s.work)).collect();
        if !remaining.is_empty() { println!("{} prober FAILED: {}", clock(), remaining.join(", ")); }
        else if self.kind % 20 == 0 { println!("{} prober {} probes ok ({} nodes); {} results are in the chain, {} rounds wait", clock(), result.len(), self.nodes.len(), self.outbox.passed(), self.outbox.rounds()); }
    }
    /// The node that gets what waits, and what it says: the first own one that is up to date. One that is still syncing names old numbers, takes a record with one,
    /// and the results are lost when it comes to the blocks that have that number already
    fn whom_to_ask(&mut self) -> Option<(String, View)> {
        let from = self.rules.as_ref().map(record_height).unwrap_or(0);
        let view = |u: &str| get_json(&format!("{}/probe-list/{}", u, self.k.address), 3000).and_then(|v| View::from_json(&v));
        let mut why = Vec::new();
        for u in self.own().to_vec() {
            let Some(v) = view(&u) else { self.fit.remove(&u); why.push((u, Late::NoAnswer)); continue };
            // its word from the beginning of the round holds, unless it was started anew or has lost its blocks since; and before the first look nothing is known that shows that
            if !self.fit.contains(&u) || self.outbox.is_new() || self.outbox.is_below(&v) {
                if let Err(l) = up_to_date(get_json(&format!("{}/status", u), 2500).as_ref()) { self.fit.remove(&u); why.push((u, l)); continue; }
                self.fit.insert(u.clone());
            }
            // which form the next block takes follows from the rules, and one that says something else would stop this run or begin it anew
            if v.compact != (v.height >= from) {
                if self.said_late.replace(self.kind) != Some(self.kind) { self.lines.push(format!("WARNING: {} says that block {} takes {}, and its rules say something else: it is not believed", u, v.height, if v.compact { "records" } else { "single results" })); }
                continue;
            }
            self.use_node(&u, &why);
            return Some((u, v));
        }
        if why.len() == self.own().len() { self.nobody(&why); }
        None
    }
    /// Sends what waits in the outbox, as far as that node can take it now. It is one of the prober's own (`--own`), and it is believed: it can say that a round is in the
    /// chain, or take it and keep it, and then that round is lost. What no node can do is have one round signed under a second number (`Outbox`)
    fn hand_over(&mut self) {
        let Some((url, view)) = self.whom_to_ask() else { return self.say() };
        let k = &self.k;
        self.compact = view.compact;
        let notes = self.outbox.step(k, &view, self.network.as_deref(), |tx| {
            let (code_, data) = send_(&format!("{}/tx", url), &json!({ "tx": tx }), 3000);
            match (code_, data.get("sonuc")) { (200, Some(Value::Null)) => Answer::Taken, (200, Some(Value::String(why))) => Answer::Refused(why.clone()), _ => Answer::Unknown }
        });
        for n in notes { self.lines.push(format!("WARNING: {}", n)); }
        self.compare(&url);
        self.say();
    }
    /// Once in a round: does another own node know what the first one has said is in the chain? What was there when this round began had a whole round to get to it
    fn compare(&mut self, used: &str) {
        let passed = std::mem::take(&mut self.passed);
        if passed == 0 { return; }
        let others: Vec<String> = self.own().iter().filter(|u| *u != used && self.fit.contains(*u)).cloned().collect();
        for u in others {
            let Some(v) = get_json(&format!("{}/probe-list/{}", u, self.k.address), 3000).and_then(|v| View::from_json(&v)) else { continue };
            if v.mined < passed { self.lines.push(format!("WARNING: {} said that the results up to number {} are in the chain, and {} has them only up to {}", used, passed - 1, u, v.mined - 1)); }
        }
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
    let path_ = match o.get("key") { Some(y) => y.clone(), None => { eprintln!("usage: jjnet prober --nodes <url,url> --key <file> [--own 1] [--interval 900] | --key <file> --address"); std::process::exit(1); } };
    let identity = match Identity::from_file(Path::new(&path_)) { Ok(k) => k, Err(e) => { eprintln!("ERROR: {}", e); std::process::exit(1); } };
    let k = account_from_seed(identity.seed());
    if o.contains_key("address") { println!("{}", k.address); return; }
    // --exit-with-parent: the prober exits when the launching program closes (stdin pipe closes); tests start it this way
    if o.contains_key("exit-with-parent") { std::thread::spawn(|| { let mut t = [0u8; 64]; while matches!(std::io::Read::read(&mut std::io::stdin(), &mut t), Ok(n) if n > 0) {} std::process::exit(0); }); }
    let nodes: Vec<String> = o.get("nodes").map(|d| d.split(',').filter(|x| !x.is_empty()).map(|x| x.to_string()).collect()).unwrap_or_default();
    let number = |name: &str, v: f64| o.get(name).and_then(|x| x.parse::<f64>().ok()).filter(|x| *x > 0.0).unwrap_or(v);
    let interval = Duration::from_millis((number("interval", DEFAULT_INTERVAL) * 1000.0) as u64);
    let own = match o.get("own") { None => 1, Some(x) => match x.parse::<usize>() { Ok(n) if n > 0 && n <= nodes.len() => n, _ => { eprintln!("ERROR: --own says how many entries at the beginning of --nodes are your own nodes: 1 to {}", nodes.len()); std::process::exit(1); } } };
    println!("{} prober started, address {} nodes {}, its own: {}", clock(), &k.address[24..36], nodes.len(), nodes.iter().take(own).cloned().collect::<Vec<_>>().join(", "));
    let mut d = Prober::new(k, nodes, own, number("mail-wait", 4.0) as i64);
    loop { d.one_kind(); d.kind += 1; d.wait(interval); }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::sync::{Arc, Mutex};

    const NOW: i64 = 1_000_000_000_000;
    /// A node as far as the prober asks it here: what it says, and the txs that it was given. `mute`: no answer to /status; `page`: the one page that it has and names
    #[derive(Clone)]
    struct Said { off: bool, mute: bool, height: i64, age: Option<i64>, mined: i64, compact: bool, from: i64, owner: &'static str, page: &'static str, txs: Vec<Value>, statuses: usize }
    struct Stub { url: String, address: String, said: Arc<Mutex<Said>> }
    impl Stub {
        fn new(height: i64, age: i64) -> Stub {
            static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);
            let address = format!("302a300506032b6570032100{:064x}", N.fetch_add(1, std::sync::atomic::Ordering::SeqCst));
            let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
            let said = Arc::new(Mutex::new(Said { off: false, mute: false, height, age: Some(age), mined: 0, compact: true, from: 1, owner: "right", page: "a page", txs: vec![], statuses: 0 }));
            let (s, a, url) = (said.clone(), address.clone(), format!("http://{}", l.local_addr().unwrap()));
            std::thread::spawn(move || for mut c in l.incoming().flatten() {
                let (mut r, mut line, mut length) = (BufReader::new(c.try_clone().unwrap()), String::new(), 0);
                r.read_line(&mut line).unwrap();
                loop { let mut h = String::new(); if r.read_line(&mut h).unwrap_or(0) < 3 { break; } if let Some(n) = h.to_lowercase().strip_prefix("content-length:") { length = n.trim().parse().unwrap(); } }
                let mut body = Vec::new();
                let _ = r.take(length).read_to_end(&mut body);
                let mut s = s.lock().unwrap();
                let path_ = line.split(' ').nth(1).unwrap_or("");
                if s.off || s.mute && path_ == "/status" { continue; }
                let page = s.page.as_bytes();
                let answer = if path_ == "/status" { s.statuses += 1; json!({ "adres": a, "yukseklik": s.height - 1, "agSaati": NOW, "sonZaman": s.age.map(|a| NOW - a * 60_000), "kural": { "blockTime": 60_000, "timedHeight": 1, "network": "box", "proberRecordHeight": s.from } }) }
                    else if path_ == "/tx" { s.txs.push(serde_json::from_slice::<Value>(&body).unwrap()["tx"].take()); json!({ "sonuc": null }) }
                    else if path_.starts_with("/probe-list/") { json!({ "height": s.height, "compact": s.compact, "mined": s.mined, "waiting": 0, "nodesMax": 5000, "nodes": [] }) }
                    else if path_.starts_with("/seq/") { json!({ "sira": s.mined }) }
                    else if path_ == "/name-list" { json!(["n"]) }
                    else if path_ == "/name/n" { json!({ "sahip": s.owner }) }
                    else if path_ == "/sites" { json!([{ "ozetler": [file_hash(page)] }]) }
                    else if let Some(q) = path_.strip_prefix(&format!("/site-proof/{}?salt=", file_hash(page))) { json!({ "kanit": site_proof(page, q) }) }
                    else { Value::Null };
                let answer = if path_ == format!("/file/{}", file_hash(page)) { page.to_vec() } else { answer.to_string().into_bytes() };
                let _ = write!(c, "HTTP/1.1 200 OK\r\ncontent-length: {}\r\nconnection: close\r\n\r\n", answer.len());
                let _ = c.write_all(&answer);
            });
            Stub { url, address, said }
        }
        fn is(&self, f: impl FnOnce(&mut Said)) { f(&mut self.said.lock().unwrap()); }
        /// the txs since the last time
        fn got(&self) -> Vec<Value> { std::mem::take(&mut self.said.lock().unwrap().txs) }
    }
    fn prober(l: &[&Stub], own: usize) -> Prober { Prober::new(account_from_seed([1; 32]), l.iter().map(|s| s.url.clone()).collect(), own, 4) }
    fn heard(d: &mut Prober) -> Vec<String> { std::mem::take(&mut d.heard) }
    fn next_round(d: &mut Prober) -> Vec<String> { d.kind += 1; d.one_kind(); heard(d) }
    /// what a record says of a node about one kind: None not measured
    fn says(tx: &Value, of: &Stub, work: &str) -> Option<bool> {
        let new = tx["yeni"].as_str().unwrap();
        let at = new.find(&of.address).expect("this node is in it");
        let byte = u8::from_str_radix(&new[at + 88..at + 90], 16).unwrap();
        match byte >> (6 - 2 * probes::WORKS.iter().position(|w| *w == work).unwrap()) & 3 { 0 => None, x => Some(x == 2) }
    }

    #[test]
    fn a_node_is_up_to_date_by_its_own_word() {
        let s = |height: i64, tip: Value, block: Value| up_to_date(Some(&json!({ "yukseklik": height, "agSaati": 10_000_000, "sonZaman": tip, "kural": { "blockTime": block, "timedHeight": 5 } })));
        assert_eq!((s(5, json!(10_000_000 - 300_000), json!(10_000)), s(5, json!(10_000_000 - 300_001), json!(10_000))), (Ok(()), Err(Late::Old(5))));
        assert_eq!((s(5, json!(8_300_000), json!(null)), s(5, json!(8_100_000), json!(null))), (Ok(()), Err(Late::Old(31))), "a block a minute without the rule");
        assert_eq!((s(5, json!(null), json!(10_000)), s(4, json!(null), json!(10_000)), s(0, json!(null), json!(10_000)), s(5, json!(11_000_000), json!(10_000))), (Err(Late::NoTime), Ok(()), Err(Late::NoBlock), Ok(())));
        assert_eq!((up_to_date(None), up_to_date(Some(&Value::Null))), (Err(Late::NoAnswer), Err(Late::NoAnswer)));
    }
    /// The network stands still, and the own node says so. Another one says that it goes on: it judges nobody and gets nothing
    #[test]
    fn nobody_takes_the_place_of_an_own_node() {
        let (own, liar) = (Stub::new(100, 31), Stub::new(100, 0));
        liar.is(|s| (s.owner, s.page) = ("wrong", "another page"));
        let mut d = prober(&[&own, &liar], 1);
        for _ in 0..2 {
            let l = next_round(&mut d);
            assert!(l.len() == 1 && l[0].contains("no node of its own is up to date") && l[0].contains(&own.url) && l[0].contains("31 minutes old") && !l[0].contains(&liar.url), "{l:?}");
            // one line in a round, also if it looks again and again
            for _ in 0..3 { d.hand_over(); }
            assert_eq!(heard(&mut d), [""; 0]);
        }
        assert!(own.got().is_empty() && liar.got().is_empty() && d.outbox.rounds() == 2);
        // also when the own one does not answer at all, or leaves out the time
        own.is(|s| s.off = true);
        assert!(next_round(&mut d)[0].contains("does not answer"));
        own.is(|s| (s.off, s.age) = (false, None));
        assert!(next_round(&mut d)[0].contains("does not say how old"));
        assert!(own.got().is_empty() && liar.got().is_empty() && d.outbox.rounds() == 4);
        // blocks again: it gets the first round, and in that nobody was asked for a page or a name
        own.is(|s| (s.height, s.age) = (101, Some(0)));
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].contains(&format!("go to {} now", own.url)), "{l:?}");
        let l = own.got();
        assert!(l.len() == 1 && liar.got().is_empty());
        for n in [&own, &liar] { assert_eq!((says(&l[0], n, "site"), says(&l[0], n, "isim"), says(&l[0], n, "mesaj")), (None, None, Some(false))); }
        // the network stands still again, at a height that is known: a new round does not go out either
        own.is(|s| s.age = Some(31));
        assert!(next_round(&mut d).len() == 1 && own.got().is_empty() && liar.got().is_empty());
    }
    #[test]
    fn own_nodes_that_do_not_agree_judge_nobody() {
        let (a, b, other) = (Stub::new(100, 0), Stub::new(100, 0), Stub::new(100, 0));
        other.is(|s| (s.owner, s.page) = ("wrong", "another page"));
        let round = |own: usize| { let mut d = prober(&[&a, &b, &other], own); let l = next_round(&mut d); let mut t = a.got(); assert!(t.len() == 1 && b.got().is_empty() && other.got().is_empty()); (t.remove(0), l) };
        let (t, l) = round(2);
        assert_eq!((l.len(), [&a, &b, &other].map(|n| (says(&t, n, "site"), says(&t, n, "isim")))), (0, [(Some(true), Some(true)), (Some(true), Some(true)), (Some(false), Some(false))]));
        b.is(|s| s.owner = "wrong");
        let (t, l) = round(2);
        assert!(l.len() == 1 && l[0].contains("same owner for n.jj"), "{l:?}");
        assert_eq!([&a, &b, &other].map(|n| (says(&t, n, "site"), says(&t, n, "isim"))), [(Some(true), None), (Some(true), None), (Some(false), None)]);
        b.is(|s| (s.owner, s.page) = ("right", "another page"));
        let (t, l) = round(2);
        assert!(l.len() == 1 && l[0].contains("the same pages"), "{l:?}");
        assert_eq!([&a, &b, &other].map(|n| (says(&t, n, "site"), says(&t, n, "isim"))), [(None, Some(true)), (None, Some(true)), (None, Some(false))]);
        // one that is not up to date has no say, and without --own 2 the second one is like any other
        b.is(|s| s.age = Some(60));
        assert_eq!(round(2).1, [""; 0]);
        assert_eq!(says(&round(1).0, &b, "site"), Some(false));
    }
    #[test]
    fn the_first_own_node_that_is_up_to_date_gets_the_rounds() {
        let (a, b) = (Stub::new(3, 50_000), Stub::new(100, 0));
        let mut d = prober(&[&a, &b], 2);
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].contains(&format!("go to {} now; {}: its newest block is 50000 minutes old", b.url, a.url)), "{l:?}");
        assert_eq!((a.got().len(), b.got().len()), (0, 1));
        assert_eq!(next_round(&mut d), [""; 0]);
        b.got();
        a.is(|s| (s.height, s.age) = (101, Some(0)));
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].ends_with(&format!("go to {} now", a.url)), "{l:?}");
        assert_eq!((a.got().len(), b.got().len()), (1, 0));
        // it loses its blocks while a round waits
        a.is(|s| (s.height, s.age) = (3, Some(50_000)));
        b.is(|s| s.height = 101);
        d.hand_over();
        assert_eq!((a.got().len(), b.got().len(), heard(&mut d).len()), (0, 1, 1));
        // the first one says what is in the chain, and the second one does not know it a round later
        a.is(|s| (s.height, s.age, s.mined) = (102, Some(0), 3));
        b.is(|s| (s.height, s.mined) = (102, 0));
        assert_eq!(next_round(&mut d).len(), 1);
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].contains(&format!("{} said that the results up to number 2 are in the chain, and {} has", a.url, b.url)), "{l:?}");
        b.is(|s| s.mined = 3);
        assert_eq!(next_round(&mut d), [""; 0]);
    }
    /// Node and prober start together. The node does not answer yet when the round begins, and is far behind when it does
    #[test]
    fn a_node_that_has_said_nothing_yet_is_asked_first() {
        let (a, b) = (Stub::new(50, 9_000), Stub::new(100, 0));
        a.is(|s| s.mute = true);
        let mut d = prober(&[&a, &b], 1);
        // no rules yet: which form a result has is not known
        let l = next_round(&mut d);
        assert!(l.len() == 2 && l[1].contains("this round is not written"), "{l:?}");
        a.is(|s| (s.mute, s.age) = (false, Some(0)));
        next_round(&mut d);
        assert_eq!(a.got().len(), 1);
        // a new run: up to date when the round began, and gone back before the first look
        let mut d = prober(&[&a, &b], 1);
        (d.rules, d.fit) = (Some(json!({ "proberRecordHeight": 1 })), HashSet::from([a.url.clone()]));
        d.outbox.push(vec![probes::Outcome { address: a.address.clone(), work: "site", success: true }]);
        a.is(|s| s.age = Some(9_000));
        d.hand_over();
        assert_eq!((a.got().len(), b.got().len(), d.outbox.rounds()), (0, 0, 1));
    }
    #[test]
    fn a_form_that_the_rules_do_not_have_is_not_believed() {
        let a = Stub::new(100, 0);
        a.is(|s| (s.from, s.compact) = (200, true));
        let mut d = prober(&[&a], 1);
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].contains("block 100 takes records, and its rules say something else"), "{l:?}");
        d.hand_over();
        assert!(a.got().is_empty() && heard(&mut d).is_empty());
        a.is(|s| s.compact = false);
        next_round(&mut d);
        assert!(!a.got().is_empty(), "it goes on at once");
        a.is(|s| s.height = 200);
        assert!(next_round(&mut d)[0].contains("block 200 takes single results"));
        assert!(a.got().is_empty());
    }
    /// Without records in the rules nothing waits, and nothing is given to a node that is behind either
    #[test]
    fn without_records_a_round_is_not_written_at_a_late_node() {
        let (a, b) = (Stub::new(100, 31), Stub::new(100, 0));
        for x in [&a, &b] { x.is(|s| s.from = 0); }
        let mut d = prober(&[&a, &b], 1);
        let l = next_round(&mut d);
        assert!(l.len() == 2 && l[1].contains("this round is not written") && a.got().is_empty() && b.got().is_empty(), "{l:?}");
        a.is(|s| s.age = Some(0));
        next_round(&mut d);
        assert!(a.got().len() >= 6 && b.got().is_empty());
        for x in [&a, &b] { x.is(|s| s.off = true); }
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].contains("no node of --nodes answers"), "{l:?}");
    }
}
