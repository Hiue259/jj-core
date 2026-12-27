//! JJ PROBER (same job as the original JavaScript prober, built into the one program): sends unannounced probe work to nodes and writes
//! the results to the chain as signed transactions: one per result, or one per round from `proberRecordHeight` on (`probes`). A node's score comes from here; a node whose score is above the threshold gets that work's share, and a node with a message score joins block finality.
//!   mesaj : leaves a real envelope, asks for it back
//!   site  : picks a page on the network and asks "what is this page's hash" with a random salt (impossible to answer without the page).
//!           Publishes its own probe page and refreshes it now and then, so the work can be measured even when the network has no pages.
//!   isim  : asks for a name registered on the chain; a node that names the correct owner gets the name share (not measured if the network has no names)
//!   mail  : leaves an encrypted mail at one of its own nodes; a few rounds later asks ALL nodes for it (measures both storage and propagation)
//! Usage: jjnet prober --nodes http://127.0.0.1:7801,http://127.0.0.1:7802 --key <file> [--own 1] [--interval 900] [--mail-wait 4] [--exit-with-parent]
//!        --own: so many entries at the beginning of --nodes are the prober's own nodes (docs/PROBERS.md, "Its own nodes"). Their word is taken for what the others are
//!        measured by and for what is in the chain, and they get the rounds. All others are only measured
//!        --interval: seconds between two rounds. On a network without finality v2 set 300 (docs/PROBERS.md, "Interval")
//!        jjnet prober --key <file> --address      only prints the prober's address (to be put in rules.json)
//! The key file has the same format as the JavaScript prober's ({ gizli: PKCS8 hex }); its content is never printed anywhere.
use crate::client::{get_within, hand_over_within, request_within};
use crate::wallet::{prepare_stamp, account_from_seed, derive_mailbox, open_mail, write_mail, site_manifest, Account};
use crate::services::{base64_encode, mail_stamp_text, message_stamp_text, file_hash, random32, site_proof, Identity, MAIL_BITS, MESSAGE_BITS};
use crate::probes::{self, Answer, Outbox, View};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use x25519_dalek::StaticSecret;

/// seconds between two rounds without --interval (docs/PROBERS.md, "Interval": what it means for scores, membership and the size of the chain)
pub const DEFAULT_INTERVAL: f64 = 900.0;

fn now_() -> i64 { SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_millis() as i64).unwrap_or(0) }
fn clock() -> String { let s = now_() / 1000 % 86400; format!("{:02}:{:02}:{:02}", s / 3600, s / 60 % 60, s % 60) }
/// The trials have small servers on a busy computer
const TIMES: u64 = if cfg!(test) { 4 } else { 1 };
/// What an answer may have at most, in bytes. Every answer has a size and a time for all of it: one that is only measured must not hold up or fill the prober
const SMALL: usize = 1 << 20;
/// `/status` lists every balance, and the lists of an own node grow with the network
const LARGE: usize = 32 << 20;
/// the largest file of a site is 8 MB
const FILE: usize = 9 << 20;
fn ms(n: u64) -> Duration { Duration::from_millis(n * TIMES) }
fn get_json(url: &str, duration_ms: u64) -> Option<Value> { get_within(url, ms(duration_ms), ms(duration_ms), SMALL).ok() }
/// an answer that may be long: it has to begin in time, and then has ten seconds
fn get_long(url: &str, duration_ms: u64) -> Option<Value> { get_within(url, ms(10_000), ms(duration_ms), LARGE).ok() }
fn get_binary(url: &str, duration_ms: u64) -> Option<Vec<u8>> { request_within(url, ms(duration_ms), ms(duration_ms), FILE).ok().filter(|x| x.0 == 200).map(|x| x.1) }
/// (status code, answer); status code 0 if the node cannot be reached
fn send_(url: &str, g: &Value, duration_ms: u64) -> (u16, Value) { hand_over_within(url, g, ms(duration_ms), SMALL).unwrap_or((0, Value::Null)) }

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
enum Late { NoAnswer, NoBlock, NoTime, Untimed, Below, Old(i64) }
impl std::fmt::Display for Late {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Late::NoAnswer => write!(f, "it does not answer"), Late::NoBlock => write!(f, "it has no block yet"), Late::NoTime => write!(f, "it does not say how old its newest block is"),
            Late::Untimed => write!(f, "it is below the height from which blocks have a time"), Late::Below => write!(f, "its height or the next number at it is below what was seen before"),
            Late::Old(m) => write!(f, "its newest block is {} minutes old", m),
        }
    }
}
/// Is a node up to date by its own word (`/status`)? Its newest block is not older than `OLD` block times by its own clock. No answer is no yes, and neither is one
/// that leaves out the time of the block, on a network whose blocks carry one
fn up_to_date(status: Option<&Value>) -> Result<(), Late> {
    let Some((d, height)) = status.and_then(|d| Some((d, crate::chain::height_of(d)?))) else { return Err(Late::NoAnswer) };
    if height == 0 { return Err(Late::NoBlock); }
    if !d["kural"].is_object() { return Err(Late::NoTime); }
    let timed = d["kural"]["timedHeight"].as_i64().unwrap_or(0);
    let (Some(now), Some(tip)) = (d["agSaati"].as_i64(), d["sonZaman"].as_i64()) else { return if timed == 0 { Ok(()) } else if height < timed { Err(Late::Untimed) } else { Err(Late::NoTime) } };
    let age = now.saturating_sub(tip);
    if age as f64 > OLD * d["kural"]["blockTime"].as_f64().filter(|x| *x > 0.0).unwrap_or(crate::chain::BLOCK_TIME) { Err(Late::Old(age / 60_000)) } else { Ok(()) }
}
/// so many rounds that wait are worth a line of their own
const MANY: usize = 5;
/// The time between two blocks varies by chance; so many block times without one happen hardly ever while the network mines
const OLD: f64 = 30.0;

/// from this height on a block takes records; 0: never
fn record_height(rules: &Value) -> i64 { rules["proberRecordHeight"].as_i64().unwrap_or(0) }
fn network_of(rules: &Value) -> Option<String> { rules["network"].as_str().filter(|a| !a.is_empty()).map(String::from) }
/// `--own`: so many entries at the beginning of `--nodes`
fn own_count(option: Option<&String>, nodes: usize) -> Result<usize, String> {
    match option { None => Ok(1), Some(x) => x.parse().ok().filter(|n| (1..=nodes).contains(n)).ok_or(format!("--own says how many entries at the beginning of --nodes are your own nodes: 1 to {}", nodes)) }
}
/// The highest next number that was believed, beside the key: a new run would take any lower one otherwise
fn number_file(key: &Path) -> PathBuf { let mut f = key.as_os_str().to_owned(); f.push(".next"); f.into() }

struct Outcome { url: String, address: String, work: &'static str, success: bool }
struct Pending { kind: i64, tag: String, text: String }
struct Prober {
    k: Account, nodes: Vec<String>, mail_wait: i64,
    known: HashMap<String, String>,                    // url -> node identity address (so the score can drop even when it is unreachable)
    pages: HashMap<String, Vec<u8>>, page_order: VecDeque<String>,   // file hash -> content (verified), at most 12
    mail_secret: StaticSecret, mail_public: String, mail_queue: VecDeque<Pending>,
    seq: Option<i64>, kind: i64, last_page: i64,
    /// rounds on their way into the chain, the network's name, and whether the next block takes records (only with `proberRecordHeight`)
    outbox: Outbox, network: Option<String>,
    /// so many entries of `nodes`, from the first on, are its own. No other one is ever asked for what counts, however late or silent these are
    own: usize,
    /// own nodes that said in this round that they are up to date; the one that has the job; what the rules of an own node said last
    fit: HashSet<String>, uses: Option<String>, rules: Option<Value>,
    /// what each own node said last of its rules
    rules_of: HashMap<String, Value>,
    /// the round in which it was last said that no own node is up to date
    said_late: Option<i64>,
    /// the round in which the own nodes were last compared, and the next number that each of them said then
    compared: Option<i64>, numbers: Vec<(String, i64)>,
    /// where the highest next number is kept, and what stands there
    number_file: Option<PathBuf>, kept: Option<(String, i64)>, read: bool,
    /// what the operator should know, not printed yet
    lines: Vec<String>,
    #[cfg(test)]
    heard: Vec<String>,
}
impl Prober {
    fn new(k: Account, nodes: Vec<String>, own: usize, mail_wait: i64) -> Prober {
        let (mail_secret, mail_public) = derive_mailbox(&random32(), 0);            // new on every start, only for probe mails
        Prober { k, nodes, mail_wait, known: HashMap::new(), pages: HashMap::new(), page_order: VecDeque::new(), mail_secret, mail_public, mail_queue: VecDeque::new(), seq: None, kind: 0, last_page: -1_000_000_000, outbox: Outbox::default(), network: None,
            own: own.max(1), fit: HashSet::new(), uses: None, rules: None, rules_of: HashMap::new(), said_late: None, compared: None, numbers: Vec::new(), number_file: None, kept: None, read: false, lines: Vec::new(), #[cfg(test)] heard: Vec::new() }
    }
    /// Reads the number that an earlier run has left there, and keeps it there from now on
    fn keeps(&mut self, file: PathBuf) {
        match std::fs::read_to_string(&file) {
            Ok(s) => match serde_json::from_str::<Value>(&s).ok().and_then(|v| Some((v["network"].as_str()?.to_string(), v["next"].as_i64().filter(|n| (0..1 << 53).contains(n))?))) { Some(k) => self.kept = Some(k), None => self.lines.push(format!("WARNING: {} holds no number; it is written anew", file.display())) },
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => self.lines.push(format!("WARNING: cannot read {}: {}", file.display(), e)),
        }
        self.number_file = Some(file);
    }
    /// As soon as the network is known. A number of another network says nothing about this one
    fn use_number(&mut self) {
        if std::mem::replace(&mut self.read, true) { return; }
        match &self.kept { Some((n, next)) if *n == self.network.clone().unwrap_or_default() => self.outbox.go_on_from(*next), _ => self.kept = None }
    }
    fn keep_number(&mut self) {
        let now = Some((self.network.clone().unwrap_or_default(), self.outbox.passed()));
        let Some(f) = self.number_file.as_ref().filter(|_| now != self.kept) else { return };
        let text = now.as_ref().map(|(network, next)| json!({ "network": network, "next": next }).to_string()).unwrap_or_default();
        if let Err(e) = crate::chain_file::replace(f, text.as_bytes()) { self.lines.push(format!("WARNING: cannot write {}: {}", f.display(), e)); }
        self.kept = now;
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
        self.lines.push(format!("WARNING: no node of its own is up to date{}: the rounds wait, and no page, no name and no mail is asked for{}", why.iter().map(|(u, l)| format!("; {}: {}", u, l)).collect::<String>(),
            if self.own().len() < self.nodes.len() { ". The other entries of --nodes are only measured; if more of them are yours, --own says how many" } else { "" }));
    }
    /// What all own nodes that are up to date say alike. None: one of them says something else, or nothing
    fn agreed<T: PartialEq>(of: &[String], ask: impl Fn(&str) -> Option<T>) -> Option<T> {
        let mut l = of.iter().map(|u| ask(u));
        let first = l.next()??;
        l.all(|x| x.as_ref() == Some(&first)).then_some(first)
    }
    fn one_kind(&mut self) {
        let mut states: HashMap<String, Value> = HashMap::new();
        for url in &self.nodes { if let Some(d) = get_long(&format!("{}/status", url), 2500) { states.insert(url.clone(), d); } }
        if states.is_empty() { self.lines.push("WARNING: no node of --nodes answers: this round is not made".into()); return self.say(); }
        // What the others are measured by (the pages, the owner of a name) comes from own nodes that are up to date, and from nobody else
        let looks: Vec<(String, Result<(), Late>)> = self.own().iter().map(|u| (u.clone(), up_to_date(states.get(u)))).collect();
        let ready: Vec<String> = looks.iter().filter(|x| x.1.is_ok()).map(|x| x.0.clone()).collect();
        let late: Vec<(String, Late)> = looks.iter().take_while(|x| x.1.is_err()).filter_map(|x| Some((x.0.clone(), x.1.err()?))).collect();
        self.fit = ready.iter().cloned().collect();
        for u in self.own().to_vec() { if let Some(d) = states.get(&u).filter(|d| d["kural"].is_object()) { self.rules_of.insert(u, d["kural"].clone()); } }
        // One that is not up to date may have an old rules file. Its rules count only as long as nobody else has said any: whether a round can wait
        if let Some(k) = ready.first().or(self.own().iter().find(|u| self.rules_of.contains_key(*u)).filter(|_| self.rules.is_none())).and_then(|u| self.rules_of.get(u)) { self.rules = Some(k.clone()); }
        if let Some(k) = &self.rules {
            for u in self.own().to_vec() { if self.rules_of.get(&u).map_or(false, |x| (record_height(x), network_of(x)) != (record_height(k), network_of(k))) { self.lines.push(format!("WARNING: the rules of {} are others than those that are used (proberRecordHeight or network)", u)); } }
        }
        match ready.first() { Some(u) => { let u = u.clone(); self.use_node(&u, &late) } None => self.nobody(&late) }
        // One entry has one identity for as long as this runs: the first one that it gives. Whoever gives another one, or none that an identity can be, has failed in this round
        for url in &self.nodes {
            let Some(d) = states.get(url) else { continue };
            let said = d["adres"].as_str().filter(|a| crate::services::is_address(a));
            let known = match said { Some(a) => Some(&*self.known.entry(url.clone()).or_insert_with(|| a.to_string())), None => self.known.get(url) };
            if said.is_some() && said == known.map(|k| k.as_str()) { continue; }
            self.lines.push(format!("WARNING: {} gives {}: {}", url, if said.is_some() { "another identity than before" } else { "no identity (adres)" }, if known.is_some() { "everything of it counts as failed" } else { "it is not measured" }));
            states.remove(url);
        }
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
        let lists: Vec<Vec<Value>> = ready.iter().map(|u| get_long(&format!("{}/sites", u), 3000).and_then(|l| l.as_array().cloned()).unwrap_or_default()).collect();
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
        // ---- mail: leave one at an own node, which passes it on; ask all nodes for the one left mail_wait rounds ago. Whether they should have it, an own node says too
        if let Some(target) = ready.first() {
            let (text, tag) = (random_hex(12), random_hex(12));
            if let Some(envelope) = write_mail(&self.k, &self.mail_public, "deneme", &text, now_()) {
                let mut g = json!({ "etiket": tag, "zarf": envelope });
                if stamped(target) { g["damga"] = json!(prepare_stamp(&mail_stamp_text(&tag, &envelope), MAIL_BITS)); }
                if send_(&format!("{}/mail", target), &g, 4000).1["tamam"] == true { self.mail_queue.push_back(Pending { kind: self.kind, tag, text }); }
            }
        }
        // one in a round: a record has one mail result for each node
        if self.mail_queue.front().map_or(false, |m| self.kind - m.kind >= self.mail_wait) {
            let m = self.mail_queue.pop_front().unwrap();
            let has: Vec<bool> = self.nodes.iter().map(|url| {
                let l = if states.contains_key(url) { get_json(&format!("{}/mail/{}", url, m.tag), 4000) } else { None };
                l.and_then(|l| l.as_array().map(|l| l.iter().any(|x| open_mail(&x["zarf"], &self.mail_secret).map(|a| a.text == m.text).unwrap_or(false)))).unwrap_or(false)
            }).collect();
            if self.nodes.iter().zip(&has).any(|(u, h)| *h && ready.contains(u)) { for (url, h) in self.nodes.iter().zip(&has) { add(&mut result, url, "mail", *h); } }
            else if !ready.is_empty() { self.lines.push("WARNING: none of its own nodes has the mail that was left there: no mail is asked for in this round".into()); }
        }
        // ---- name: ask every node about a name registered on the chain; a node that names the correct owner gets the name share
        let names_ = ready.first().and_then(|u| get_long(&format!("{}/name-list", u), 3000)).and_then(|l| l.as_array().cloned()).unwrap_or_default();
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
        self.network = network_of(&rules);
        self.use_number();
        self.report(&result);
        // one result for each node and kind, in both forms: the good one counts
        let round = probes::merge(result.into_iter().map(|o| probes::Outcome { address: o.address, work: o.work, success: o.success }).collect());
        if record_height(&rules) != 0 {
            if !self.outbox.push(round) { self.lines.push(format!("WARNING: {} rounds wait for the chain; the oldest is given up", probes::WAITING)); }
            self.hand_over();
            // also when something failed: with one own node this is all that shows whether the rounds come into the chain
            if self.kind % 20 == 0 || self.outbox.rounds() == MANY { self.lines.push(format!("the next number in the chain is {}, and {} rounds wait", self.outbox.passed(), self.outbox.rounds())); }
            return self.say();
        }
        // without records nothing waits: what cannot be given now is not written
        let Some(open_) = ready.first() else { self.lines.push("WARNING: this round is not written".into()); return self.say(); };
        if self.seq.is_none() || self.kind % 10 == 0 { if let Some(s) = get_json(&format!("{}/seq/{}", open_, self.k.address), 3000).and_then(|s| s["sira"].as_i64()) { self.seq = Some(s); } }
        let Some(mut seq) = self.seq else { return self.say() };
        for s in &round {
            let tx = self.k.signed(crate::wallet::add_network(vec![("tur", json!("deneme")), ("gon", json!(self.k.address)), ("dugum", json!(s.address)), ("is", json!(s.work)), ("basari", json!(s.success)), ("sira", json!(seq))], self.network.as_deref()));
            let (code_, data) = send_(&format!("{}/tx", open_), &json!({ "tx": tx }), 3000);
            if code_ == 200 && data.get("sonuc") == Some(&Value::Null) { seq += 1; self.seq = Some(seq); continue; }
            self.lines.push(format!("WARNING: {}: a result was {}; the rest of this round is not written", open_, data["sonuc"].as_str().map_or("not answered".into(), |w| format!("refused: {}", w))));
            self.seq = None;
            break;
        }
        self.say();
    }
    /// the round in the prober's own log
    fn report(&self, result: &[Outcome]) {
        let remaining: Vec<String> = result.iter().filter(|s| !s.success).map(|s| format!("{} {}", s.url.trim_start_matches("http://"), s.work)).collect();
        if !remaining.is_empty() { println!("{} prober FAILED: {}", clock(), remaining.join(", ")); }
        else if self.kind % 20 == 0 { println!("{} prober {} probes ok ({} nodes)", clock(), result.len(), self.nodes.len()); }
    }
    /// The node that gets what waits, and what it says: the first own one that is up to date. One that is still syncing names old numbers, takes a record with one,
    /// and the results are lost when it comes to the blocks that have that number already. One whose height or number is below what was seen before comes last: only if no other
    /// own node is up to date does the wait begin after which it is believed
    fn whom_to_ask(&mut self) -> Option<(String, View)> {
        let view = |u: &str| get_json(&format!("{}/probe-list/{}", u, self.k.address), 3000).and_then(|v| View::from_json(&v));
        let (mut why, mut below) = (Vec::new(), None);
        for u in self.own().to_vec() {
            let Some(v) = view(&u) else { self.fit.remove(&u); why.push((u, Late::NoAnswer)); continue };
            // its word from the beginning of the round holds, unless it was started anew or has lost its blocks since; and before the first look nothing is known that shows that
            if !self.fit.contains(&u) || self.outbox.is_new() || self.outbox.is_below(&v) {
                let state = get_long(&format!("{}/status", u), 2500);
                if let Some(k) = state.as_ref().map(|d| &d["kural"]).filter(|k| k.is_object()) { self.rules_of.insert(u.clone(), k.clone()); }
                if let Err(l) = up_to_date(state.as_ref()) { self.fit.remove(&u); why.push((u, l)); continue; }
                self.fit.insert(u.clone());
            }
            // which form the next block takes follows from the rules, and one that says something else would stop this run or begin it anew
            let from = self.rules_of.get(&u).map_or(0, record_height);
            if v.compact != (from != 0 && v.height >= from) {
                if self.said_late.replace(self.kind) != Some(self.kind) { self.lines.push(format!("WARNING: {} says that block {} takes {}, and its rules say something else: it is not believed", u, v.height, if v.compact { "records" } else { "single results" })); }
                continue;
            }
            if self.outbox.is_below(&v) { why.push((u.clone(), Late::Below)); below = below.or(Some((u, v))); continue; }
            self.use_node(&u, &why);
            return Some((u, v));
        }
        if let Some((u, v)) = below { why.retain(|x| x.0 != u); self.use_node(&u, &why); return Some((u, v)); }
        if why.len() == self.own().len() { self.nobody(&why); }
        None
    }
    /// Sends what waits in the outbox, as far as that node can take it now. It is one of the prober's own (`--own`), and it is believed: it can say that a round is in the
    /// chain, or take it and keep it, and then that round is lost. What no node can do is have one round signed under a second number (`Outbox`)
    fn hand_over(&mut self) {
        let Some((url, view)) = self.whom_to_ask() else { return self.say() };
        let k = &self.k;
        if let Some(r) = self.rules_of.get(&url) { self.network = network_of(r); }
        let notes = self.outbox.step(k, &view, self.network.as_deref(), |tx| {
            let (code_, data) = send_(&format!("{}/tx", url), &json!({ "tx": tx }), 3000);
            match (code_, data.get("sonuc")) { (200, Some(Value::Null)) => Answer::Taken, (200, Some(Value::String(why))) => Answer::Refused(why.clone()), _ => Answer::Unknown }
        });
        for n in notes { self.lines.push(format!("WARNING: {}: {}", url, n)); }
        self.keep_number();
        self.compare(&url, view.mined);
        self.say();
    }
    /// Once in a round: do the own nodes have the same results in the chain? What one of them had a round ago had time enough to come to all
    fn compare(&mut self, used: &str, mined: i64) {
        if self.compared.replace(self.kind) == Some(self.kind) { return; }
        let mut now = Vec::new();
        for u in self.own() {
            let said = if u == used { Some(mined) } else if self.fit.contains(u) { get_json(&format!("{}/probe-list/{}", u, self.k.address), 3000).and_then(|v| View::from_json(&v)).map(|v| v.mined) } else { None };
            if let Some(n) = said { now.push((u.clone(), n)); }
        }
        let before = std::mem::replace(&mut self.numbers, now);
        let Some((who, most)) = before.iter().max_by_key(|x| x.1) else { return };
        for (u, n) in self.numbers.iter().filter(|x| x.1 < *most) { self.lines.push(format!("WARNING: {} said a round ago that the next number in the chain is {}, and {} says {} now", who, most, u, n)); }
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
    let own = own_count(o.get("own"), nodes.len()).unwrap_or_else(|e| { eprintln!("ERROR: {}", e); std::process::exit(1) });
    println!("{} prober started, address {} nodes {}, its own: {} (--own {}); the other {} are only measured", clock(), &k.address[24..36], nodes.len(), nodes[..own].join(", "), own, nodes.len() - own);
    let mut d = Prober::new(k, nodes, own, number("mail-wait", 4.0) as i64);
    d.keeps(number_file(Path::new(&path_)));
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
    struct Said { off: bool, mute: bool, height: i64, age: Option<i64>, mined: i64, compact: bool, from: i64, owner: &'static str, page: &'static str, txs: Vec<Value>, statuses: usize,
        /// what it says of itself instead of its identity (`changes`: another one each time); `fails`: it does nothing right; what the chain says instead of `height`, `compact` and `mined`; why it refuses a tx
        names: Option<String>, changes: bool, fails: bool, view: Option<Value>, refuses: Option<&'static str>,
        /// a byte now and then on `/status`, or bytes without end on everything else
        drips: bool, floods: bool,
        /// the mail and the envelopes that it has. Nodes that pass mail on to each other have one map
        mail: Arc<Mutex<HashMap<String, Value>>> }
    static NUMBER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);
    fn identity() -> String { format!("302a300506032b6570032100{:064x}", NUMBER.fetch_add(1, std::sync::atomic::Ordering::SeqCst)) }
    struct Stub { url: String, address: String, said: Arc<Mutex<Said>> }
    impl Stub {
        fn new(height: i64, age: i64) -> Stub {
            let address = identity();
            let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
            let said = Arc::new(Mutex::new(Said { off: false, mute: false, height, age: Some(age), mined: 0, compact: true, from: 1, owner: "right", page: "a page", txs: vec![], statuses: 0, names: None, changes: false, fails: false, view: None, refuses: None, drips: false, floods: false, mail: Default::default() }));
            let (s, a, url) = (said.clone(), address.clone(), format!("http://{}", l.local_addr().unwrap()));
            std::thread::spawn(move || for mut c in l.incoming().flatten() {
                let Ok(half) = c.try_clone() else { continue };
                let (mut r, mut line, mut length) = (BufReader::new(half), String::new(), 0);
                if r.read_line(&mut line).is_err() { continue; }
                loop { let mut h = String::new(); if r.read_line(&mut h).unwrap_or(0) < 3 { break; } if let Some(n) = h.to_lowercase().strip_prefix("content-length:") { length = n.trim().parse().unwrap_or(0); } }
                let mut body = Vec::new();
                let _ = r.take(length).read_to_end(&mut body);
                let mut s = s.lock().unwrap();
                let path_ = line.split(' ').nth(1).unwrap_or("");
                if s.off || s.mute && path_ == "/status" { continue; }
                if s.drips && path_ == "/status" || s.floods && path_ != "/status" {
                    let (piece, pause) = if s.drips { (vec![b' '], 100) } else { (vec![b' '; 1 << 16], 0) };
                    drop(s);
                    let _ = c.write_all(b"HTTP/1.1 200 OK\r\n\r\n");
                    while c.write_all(&piece).is_ok() { std::thread::sleep(Duration::from_millis(pause)); }
                    continue;
                }
                let g = serde_json::from_slice::<Value>(&body).unwrap_or(Value::Null);
                let page = s.page.as_bytes();
                let answer = if path_ == "/status" { s.statuses += 1; json!({ "adres": if s.changes { identity() } else { s.names.clone().unwrap_or(a.clone()) }, "yukseklik": s.height - 1, "agSaati": NOW, "sonZaman": s.age.map(|a| NOW - a * 60_000), "kural": { "blockTime": 60_000, "timedHeight": 1, "network": "box", "proberRecordHeight": s.from } }) }
                    else if path_ == "/tx" { if s.refuses.is_none() { s.txs.push(g["tx"].clone()); } json!({ "sonuc": s.refuses }) }
                    else if path_.starts_with("/probe-list/") && s.view.is_some() { s.view.clone().unwrap() }
                    else if path_.starts_with("/probe-list/") { json!({ "height": s.height, "compact": s.compact, "mined": s.mined, "waiting": 0, "nodesMax": 5000, "nodes": [] }) }
                    else if path_.starts_with("/seq/") { json!({ "sira": s.mined }) }
                    else if s.fails { Value::Null }
                    else if path_ == "/mail" || path_ == "/envelope" { s.mail.lock().unwrap().insert(g["etiket"].as_str().unwrap().into(), g["zarf"].clone()); json!({ "tamam": true }) }
                    else if let Some(tag) = path_.strip_prefix("/envelope/") { json!([s.mail.lock().unwrap().get(tag)]) }
                    else if let Some(tag) = path_.strip_prefix("/mail/") { json!([{ "zarf": s.mail.lock().unwrap().get(tag) }]) }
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
        /// what comes to one of them comes to the other
        fn friend(self, of: &Stub) -> Stub { let m = of.said.lock().unwrap().mail.clone(); self.is(|s| s.mail = m); self }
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
        assert_eq!((s(5, json!(null), json!(10_000)), s(4, json!(null), json!(10_000)), s(0, json!(null), json!(10_000)), s(5, json!(11_000_000), json!(10_000))), (Err(Late::NoTime), Err(Late::Untimed), Err(Late::NoBlock), Ok(())));
        assert_eq!(up_to_date(Some(&json!({ "yukseklik": 5 }))), Err(Late::NoTime), "one that says no rules has not said that its blocks have no time");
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
        assert!(l.len() == 2 && l[0].contains(&format!("go to {} now", own.url)) && l[1].ends_with("and 5 rounds wait"), "{l:?}");
        let l = own.got();
        assert!(l.len() == 1 && liar.got().is_empty());
        for n in [&own, &liar] { assert_eq!((says(&l[0], n, "site"), says(&l[0], n, "isim"), says(&l[0], n, "mesaj")), (None, None, Some(true))); }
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
        let l = heard(&mut d);
        assert!(l.len() == 1 && l[0].contains("its newest block is 50000 minutes old"), "it is asked once more, and not only found to be below: {l:?}");
        assert_eq!((a.got().len(), b.got().len()), (0, 1));
        // the first one says what is in the chain, and the second one does not know it a round later
        a.is(|s| (s.height, s.age, s.mined) = (102, Some(0), 3));
        b.is(|s| (s.height, s.mined) = (102, 0));
        assert_eq!(next_round(&mut d).len(), 1);
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].contains(&format!("{} said a round ago that the next number in the chain is 3, and {} says 0 now", a.url, b.url)), "{l:?}");
        b.is(|s| s.mined = 3);
        assert_eq!(next_round(&mut d), ["the next number in the chain is 3, and 5 rounds wait"]);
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
        d.rules_of.insert(a.url.clone(), json!({ "proberRecordHeight": 1 }));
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
    fn chain_for(k: &Account) -> crate::chain::Chain {
        let c = crate::chain::Config::from_rules(&json!({ "network": "box", "networkSigHeight": 1, "timedHeight": 1, "blockTime": 1, "initialWork": 16, "strictBlockHeight": 1, "feeHeight": 1, "scoreHeight": 1, "proberSetHeight": 1, "proberRecordHeight": 1, "probers": [k.address] }), 1);
        c.check_params().unwrap();
        crate::chain::Chain::new_(c)
    }
    /// what the prober's records in the chain say of one address, for each kind in the order of the rounds
    fn written(txs: &[Value], address: &str) -> [Vec<bool>; 4] {
        let (mut out, mut list): ([Vec<bool>; 4], Vec<String>) = Default::default();
        for t in txs {
            let (numbers, new) = (hex::decode(t["sonuc"].as_str().unwrap()).unwrap(), t["yeni"].as_str().unwrap());
            let mut l: Vec<(String, u8)> = list.iter().cloned().zip(numbers).collect();
            for x in new.as_bytes().chunks(90) { let x = std::str::from_utf8(x).unwrap(); list.push(x[..88].into()); l.push((x[..88].into(), u8::from_str_radix(&x[88..], 16).unwrap())); }
            for (_, b) in l.iter().filter(|x| x.0 == address) { for w in 0..4 { if let Some(r) = probes::result(*b, w) { out[w].push(r); } } }
        }
        out
    }
    /// Whatever an entry does that is not the prober's own: the rounds end, the chain takes their records, and what they say of the others is right
    #[test]
    fn another_entry_decides_about_itself_only() {
        let joined = format!("{}02{}", identity(), identity());
        let good = |rounds: usize| [vec![true; rounds], vec![true; rounds], vec![true; rounds - 1], vec![true; rounds]];
        for (what, set) in [
            ("an identity that is none", &(|s: &mut Said, _: &str| s.names = Some("x".into())) as &dyn Fn(&mut Said, &str)),
            ("two in one", &|s, _| s.names = Some(joined.clone())),
            ("capital letters", &|s, _| s.names = Some(s.names.clone().unwrap_or(identity()).to_uppercase())),
            ("another one each time", &|s, _| s.changes = true),
            ("the one of somebody else, and nothing done", &|s, of| (s.names, s.fails) = (Some(of.into()), true)),
            ("mail that it keeps", &|s, _| s.mail = Default::default()),
            ("a byte now and then", &|s, _| s.drips = true),
            ("bytes without end", &|s, _| s.floods = true),
        ] {
            // the own node, an honest one, and the one that this is about; in the middle, so that somebody is asked after it
            let own = Stub::new(1, 0);
            let (honest, odd) = (Stub::new(1, 0).friend(&own), Stub::new(1, 0).friend(&own));
            odd.is(|s| set(s, &honest.address));
            let mut d = prober(&[&own, &odd, &honest], 1);
            d.mail_wait = 1;
            let (mut z, mut txs, begin) = (chain_for(&d.k), Vec::new(), Instant::now());
            for round in 1..=3 {
                own.is(|s| (s.view, s.height) = (Some(z.probe_view(&d.k.address).json()), z.height_at(&z.tip) + 1));
                // the genesis block is no block yet
                if round == 1 { own.is(|s| s.height = 2); }
                let l = next_round(&mut d);
                let mut got = own.got();
                assert!(got.len() == 1 && odd.got().is_empty() && honest.got().is_empty(), "{what}, round {round}: {got:?}");
                assert_eq!(z.admit_tx(&got[0], 5000, 25), None, "{what}, round {round}");
                let (mut b, w) = z.candidate(&d.k.address, 100, 0);
                crate::chain::find_work(&mut b, w, 1, 0, u64::MAX).unwrap();
                z.add_block(&b, i64::MAX).unwrap();
                txs.append(&mut got);
                // who has no identity, or another one, is named
                let named = ["an identity that is none", "two in one", "capital letters"].contains(&what) || what == "another one each time" && round > 1;
                assert_eq!(l.iter().filter(|l| l.contains(&odd.url)).count(), usize::from(named), "{what}, round {round}: {l:?}");
            }
            for n in [&own, &honest] { assert_eq!(written(&txs, &n.address), good(3), "{what}"); }
            // three entries, so no more than three nodes in the prober's list, and what the odd one gets
            let list = z.probe_view(&d.k.address).nodes;
            let odd_one: Vec<_> = list.iter().filter(|n| **n != own.address && **n != honest.address).map(|n| written(&txs, n)).collect();
            let want = match what {
                "another one each time" => vec![[vec![true, false, false], vec![true, false, false], vec![false; 2], vec![true, false, false]]],
                "mail that it keeps" => vec![[vec![true; 3], vec![true; 3], vec![false; 2], vec![true; 3]]],
                "bytes without end" => vec![[vec![false; 3], vec![false; 3], vec![false; 2], vec![false; 3]]],
                _ => vec![],
            };
            assert_eq!(odd_one, want, "{what}");
            assert!(begin.elapsed() < Duration::from_secs(120), "{what}: {:?}", begin.elapsed());
        }
    }
    #[test]
    fn one_result_for_a_node_and_kind_also_without_records() {
        let own = Stub::new(100, 0);
        let (honest, odd) = (Stub::new(100, 0).friend(&own), Stub::new(100, 0));
        own.is(|s| s.from = 0);
        for (first, second) in [(&honest, &odd), (&odd, &honest)] {
            odd.is(|s| (s.names, s.fails) = (Some(honest.address.clone()), true));
            let mut d = prober(&[&own, first, second], 1);
            next_round(&mut d);
            let l = own.got();
            assert_eq!(l.iter().filter(|t| t["dugum"] == honest.address.as_str()).map(|t| (t["is"].as_str().unwrap(), t["basari"] == true)).collect::<Vec<_>>(), [("mesaj", true), ("site", true), ("isim", true)]);
        }
        // a refusal is said
        own.is(|s| s.refuses = Some("kind"));
        let l = next_round(&mut prober(&[&own, &honest], 1));
        assert!(l.len() == 1 && l[0].contains(&own.url) && l[0].contains("refused: kind"), "{l:?}");
        // and in the outbox, once in a round, below the height for records
        own.is(|s| (s.from, s.compact) = (200, false));
        let mut d = prober(&[&own, &honest], 1);
        assert!(next_round(&mut d).iter().filter(|l| l.contains("a result was refused: kind")).count() == 1);
        d.hand_over();
        assert_eq!(heard(&mut d), [""; 0]);
    }
    /// The mail is left at an own node. If no own node has it when it is asked for, it says nothing about the others
    #[test]
    fn a_mail_that_no_own_node_has_fails_nobody() {
        let own = Stub::new(100, 0);
        let (honest, far) = (Stub::new(100, 0).friend(&own), Stub::new(100, 0));
        let mut d = prober(&[&honest, &own, &far], 2);
        (d.mail_wait, d.kind) = (1, 1);
        next_round(&mut d);
        assert!(far.said.lock().unwrap().mail.lock().unwrap().len() == 1, "its own envelope only");
        honest.got();
        // this one lost it, and the other own one has it: that is a failure
        honest.is(|s| s.mail = Default::default());
        for n in [&honest, &own] { n.is(|s| s.mined = 1); }
        assert_eq!(next_round(&mut d), [""; 0]);
        let t = honest.got();
        assert_eq!([&honest, &own, &far].map(|n| says(&t[0], n, "mail")), [Some(false), Some(true), Some(false)]);
        // now both lost it, and one that is only measured has it: that is no proof
        let kept = far.said.lock().unwrap().mail.clone();
        far.is(|s| s.mail = honest.said.lock().unwrap().mail.clone());          // where it was left
        for n in [&honest, &own] { n.is(|s| s.mail = Default::default()); }
        for n in [&honest, &own] { n.is(|s| s.mined = 2); }
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].contains("none of its own nodes has the mail"), "{l:?}");
        assert_eq!([&honest, &own, &far].map(|n| says(&honest.said.lock().unwrap().txs[0], n, "mail")), [None; 3]);
        // with no own node up to date none is left anywhere
        for n in [&honest, &own] { n.is(|s| s.age = Some(60)); }
        far.is(|s| s.mail = kept);
        let before = d.mail_queue.len();
        next_round(&mut d);
        assert!(d.mail_queue.len() < before.max(1) && far.said.lock().unwrap().mail.lock().unwrap().len() == 3, "envelopes only");
    }
    /// The rules are those of the node that is used, not of one that stands still because its rules file is old
    #[test]
    fn the_rules_come_from_the_node_that_is_used() {
        let (a, b) = (Stub::new(50, 60), Stub::new(100, 0));
        a.is(|s| (s.from, s.compact) = (0, false));
        let mut d = prober(&[&a, &b], 2);
        let l = next_round(&mut d);
        assert!(l.len() == 2 && l[0].contains(&format!("the rules of {} are others", a.url)) && l[1].contains(&format!("go to {} now", b.url)), "{l:?}");
        assert!(a.got().is_empty() && b.got()[0]["tur"] == "denemeler");
        // the first one again, with its old rules: its word about the form is measured by them, and the other one is not asked by them
        a.is(|s| (s.off, s.age) = (true, Some(0)));
        next_round(&mut d);
        assert_eq!(b.got()[0]["tur"], "denemeler");
        // it is there when a round begins and has the job, and is gone when what waits is handed over: the other one's form follows from its own rules
        a.is(|s| s.off = false);
        assert!(next_round(&mut d).iter().any(|l| l.contains(&format!("go to {} now", a.url))));
        a.is(|s| s.off = true);
        d.hand_over();
        let l = heard(&mut d);
        assert!(l.len() == 1 && l[0].contains(&format!("go to {} now", b.url)), "{l:?}");
    }
    #[test]
    fn own_nodes_that_have_not_the_same_in_the_chain_are_named() {
        let (a, b, c) = (Stub::new(100, 0), Stub::new(100, 0), Stub::new(100, 0));
        a.is(|s| s.mined = 40);
        for n in [&b, &c] { n.is(|s| s.mined = 100); }
        let mut d = prober(&[&a, &b, &c], 3);
        assert_eq!(next_round(&mut d), [""; 0], "it can be a block that is under way");
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].contains(&format!("the next number in the chain is 100, and {} says 40 now", a.url)), "{l:?}");
        d.hand_over();
        assert_eq!(heard(&mut d), [""; 0], "once in a round");
        // the one that said it is named, also when another one has the job now
        a.is(|s| s.mined = 200);
        next_round(&mut d);
        a.is(|s| s.age = Some(60));
        let l = next_round(&mut d);
        assert!(l.iter().filter(|l| l.contains(&format!("{} said a round ago that the next number in the chain is 200", a.url))).count() == 2, "{l:?}");
    }
    /// One that has lost blocks and is still young enough: the next own node has the right number, and gets the round
    #[test]
    fn an_own_node_that_is_below_comes_last() {
        let (a, b) = (Stub::new(100, 0), Stub::new(100, 0));
        for n in [&a, &b] { n.is(|s| s.mined = 7); }
        let mut d = prober(&[&a, &b], 2);
        next_round(&mut d);
        assert_eq!(a.got()[0]["sira"], 7);
        a.is(|s| (s.height, s.mined) = (95, 5));
        b.is(|s| s.mined = 8);
        let l = next_round(&mut d);
        assert!(l[0].contains(&format!("go to {} now; {}: its height or the next number at it is below", b.url, a.url)), "{l:?}");
        assert_eq!((a.got().len(), b.got()[0]["sira"].as_i64()), (0, Some(8)));
        // alone it is asked, and waits until it is believed
        b.is(|s| s.off = true);
        next_round(&mut d);
        assert_eq!(a.got().len(), 0);
        for _ in 0..60 { d.hand_over(); }
        assert_eq!(a.got()[0]["sira"], 5);
    }
    #[test]
    fn the_next_number_outlasts_a_restart() {
        let dir = std::env::temp_dir().join(format!("jj-prober-number-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = number_file(&dir.join("key.json"));
        assert_eq!(file, dir.join("key.json.next"));
        let a = Stub::new(100, 0);
        a.is(|s| s.mined = 40);
        let run = || { let mut d = prober(&[&a], 1); d.keeps(file.clone()); d };
        let mut d = run();
        assert_eq!((next_round(&mut d), a.got().len()), (vec![], 1));
        let kept = |n: i64| std::fs::read_to_string(&file).unwrap() == json!({ "network": "box", "next": n }).to_string();
        assert!(kept(40));
        // the same node on a shorter branch: a new run does not take its number at once
        a.is(|s| s.mined = 30);
        let mut d = run();
        next_round(&mut d);
        for _ in 0..59 { d.hand_over(); }
        assert!(a.got().is_empty() && kept(40));
        d.hand_over();
        assert!(a.got()[0]["sira"] == 30 && kept(30));
        // a number of another network does not count, and there is no wait
        std::fs::write(&file, json!({ "network": "other", "next": 40 }).to_string()).unwrap();
        assert_eq!((next_round(&mut run()), a.got().len(), kept(30)), (vec![], 1, true));
        // what stands there is no number, or it cannot be written: that is said, and the rounds go on
        for none in ["-1", "", "{\"network\":\"box\",\"next\":-1}", "{\"network\":\"box\",\"next\":9007199254740992}", "{\"next\":40}"] {
            std::fs::write(&file, none).unwrap();
            let l = next_round(&mut run());
            assert!(l.len() == 1 && l[0].contains("holds no number") && a.got().len() == 1 && kept(30), "{none}: {l:?}");
        }
        let mut d = prober(&[&a], 1);
        d.keeps(dir.join("nowhere").join("x"));
        let l = next_round(&mut d);
        assert!(l.len() == 1 && l[0].contains("cannot write") && a.got().len() == 1, "{l:?}");
        std::fs::remove_dir_all(&dir).unwrap();
    }
    #[test]
    fn the_numbers_are_said_also_when_something_failed() {
        let (a, off) = (Stub::new(100, 0), Stub::new(100, 0));
        let mut d = prober(&[&a, &off], 1);
        next_round(&mut d);
        off.is(|s| s.fails = true);
        a.is(|s| s.mined = 3);
        d.kind = 19;
        assert_eq!(next_round(&mut d), ["the next number in the chain is 3, and 1 rounds wait"]);
        // and once when they begin to pile up
        a.is(|s| s.refuses = Some("queue-full"));
        let l: Vec<_> = (0..6).flat_map(|_| next_round(&mut d)).collect();
        assert_eq!(l, ["the next number in the chain is 3, and 5 rounds wait"]);
    }
    #[test]
    fn how_many_are_its_own() {
        let n = |x: &str| own_count(Some(&x.to_string()), 3).ok();
        assert_eq!((own_count(None, 3), n("1"), n("3")), (Ok(1), Some(1), Some(3)));
        for x in ["0", "4", "", "-1", "2.0", "true", "two"] { assert_eq!(n(x), None, "{x}"); }
    }
}
