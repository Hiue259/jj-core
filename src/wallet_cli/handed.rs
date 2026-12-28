//! Payments that were handed to a node and are not in a block for good. A node holds what waits in its memory only: if it stops before another node or a block has
//! it, a payment that the wallet called sent is gone. So the signed bytes are kept in `handed-over.json` next to the key that signed them, and commands that talk to a
//! node hand them over again. The bytes are the same, with the same number of the account, so however often they go out they are paid once.
//! Rules, each in one place:
//! 1. `Handed::send` and `Handed::raise` write the bytes before a node gets them, under the lock that also covers the question for the number. What the user is told has
//!    not gone (a refusal, no connection) is taken out again; what may have gone stays.
//! 2. `Handed::go_on` hands over by itself what is not older than `BY_ITSELF`, and says so each time. Older ones are shown, and go out only when the user says so.
//! 3. An entry ends in one of two ways: it is in a block at the depth below which a running node follows no other branch, or a block has another transaction of the account with
//!    its number. The second is said by every command for a day, and the entry stays as closed for `SHOWN_CLOSED`, so that it does not hang on one line that somebody reads. A closed one is never handed over again.
//! What is said on stderr begins with the same words each time, for a program that reads it: `handed over again:`, `NOT PAID YET`, `DID NOT GO:` (PROTOCOL.md, "A payment that a node loses").
//! The file holds no key: signed payments, so whom this account paid, how much and when. A node is believed here as everywhere in the wallet: one that shows blocks which do not
//! exist can make an entry end too early. It cannot make one that pays somebody else, or pays twice.
use super::{date_text, is_name, jj, names::{self, array}, now_, plain_reasons, Outcome};
use crate::chain::{full, height_of, sha, signed_by_sender, tx_fee, Config};
use crate::client::{get_json, hand_over_within, Lost};
use crate::services::{is_address, write_address};
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::HashSet;
use std::fs::{File, TryLockError};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// So long after the user's word a payment is handed over without asking again
const BY_ITSELF: i64 = 24 * 3_600_000;
/// So long a payment that cannot go any more stays in the file, for `history` and `send-again`
const SHOWN_CLOSED: i64 = 7 * 24 * 3_600_000;
const MOST_BYTES: u64 = 4 << 20;
/// The most blocks that are looked through: a node is not believed without an end
const MOST_BLOCKS: i64 = 20_000;
/// The clocks of the miners and of this computer are not the same. (A chain without timed blocks has no times: there `MOST_BLOCKS` is the end)
const CLOCKS: i64 = 24 * 3_600_000;

/// One payment. `txs`: the same payment with one fee or, after `raise`, several, the lowest first; at most one of them can enter the chain, because they have one number.
/// `signed`: when it was made; `asked`: when the user last said that it is to go; `block`: the height at which this program saw it.
/// `closed`: when this program saw that it cannot go any more; `block` is then the one with the other transaction
#[derive(Clone, PartialEq, Debug)]
pub(super) struct Entry { network: String, signed: i64, asked: i64, block: Option<i64>, closed: Option<i64>, txs: Vec<Value> }
/// What this run saw of an entry
#[derive(Clone, PartialEq, Debug)]
pub(super) enum State { Waits, Block(i64), Away, Unknown, Closed(i64) }
/// Everything but the fee and the signature: `raise` changes only these two (chain.rs, `replace_tx`)
fn terms(t: &Value) -> Vec<(&String, &Value)> { t.as_object().into_iter().flatten().filter(|(k, _)| *k != "ucret" && *k != "imza").collect() }
fn same(a: &Value, b: &Value) -> bool { let (x, y) = (terms(a), terms(b)); x.len() == y.len() && x.iter().all(|p| y.contains(p)) }
fn number(t: &Value) -> i64 { full(t.get("sira")).unwrap_or(-1) }
/// A kind that is kept. The others come later, or have a file of their own (`names.rs`, the swaps)
fn is_kept(t: &Value) -> bool { t["tur"] == "para" || t["tur"] == "devir" }

impl Entry {
    fn read(v: &Value) -> Option<Entry> {
        let o = v.as_object()?;
        if o.keys().any(|k| !["network", "signed", "asked", "block", "closed", "txs"].contains(&k.as_str())) { return None; }
        let time = |k: &str| full(o.get(k)).filter(|t| (0..i64::MAX / 4).contains(t));
        let block = match o.get("block") { None => None, Some(b) => Some(full(Some(b)).filter(|h| *h >= 0)?) };
        let closed = match o.get("closed") { None => None, Some(_) => Some(time("closed").filter(|_| block.is_some())?) };
        let e = Entry { network: o.get("network")?.as_str().filter(|n| n.is_empty() || crate::join::name_ok(n))?.into(), signed: time("signed")?, asked: time("asked")?, block, closed, txs: o.get("txs")?.as_array()?.clone() };
        let first = e.txs.first()?;
        let right = |t: &Value| is_kept(t) && same(first, t) && number(t) >= 0 && t["al"].as_str().map_or(false, is_address) && signed_by_sender(t)
            && t.get("ag").map_or(true, |a| a == e.network.as_str()) && if t["tur"] == "para" { full(t.get("miktar")).map_or(t["miktar"].is_u64(), |n| n > 0) } else { t["isim"].as_str().map_or(false, is_name) };
        e.txs.iter().all(right).then_some(e)
    }
    fn json(&self) -> Value {
        let mut v = json!({ "network": self.network, "signed": self.signed, "asked": self.asked, "txs": self.txs });
        if let Some(h) = self.block { v["block"] = json!(h); }
        if let Some(t) = self.closed { v["closed"] = json!(t); }
        v
    }
    fn tx(&self) -> &Value { &self.txs[0] }
    fn from(&self) -> &str { self.tx()["gon"].as_str().unwrap_or("") }
    /// What the user calls it by: it does not change with the fee
    pub fn id(&self) -> String { sha(&format!("{}|{}", self.network, json!(terms(self.tx()))))[..8].into() }
    fn add(&mut self, t: Value) { if !self.txs.contains(&t) { self.txs.push(t); self.txs.sort_by_key(tx_fee); } }
    /// "the payment of 5,00 JJ to jj1..., signed 28.12.2026 09:01"
    pub fn what(&self) -> String {
        let (t, to) = (self.tx(), self.tx()["al"].as_str().and_then(write_address).unwrap_or_default());
        let what = if t["tur"] == "para" { format!("payment of {} to {}", full(t.get("miktar")).map_or("more than a chain takes".into(), |n| format!("{} JJ", jj(n))), to) } else { format!("transfer of {}.jj to {}", t["isim"].as_str().unwrap_or(""), to) };
        format!("the {}, signed {}", what, date_text(self.signed))
    }
    /// For `history`: when it was signed, the account, the amount (none for a name) and the other side
    pub fn row(&self) -> (i64, &str, Option<i64>, String) {
        let t = self.tx();
        if t["tur"] == "para" { (self.signed, self.from(), full(t.get("miktar")), t["al"].as_str().and_then(write_address).unwrap_or_default()) } else { (self.signed, self.from(), None, format!("{}.jj", t["isim"].as_str().unwrap_or(""))) }
    }
    /// A clock that was set back makes the user's word lie in the future: that is not taken for a fresh one
    fn by_itself(&self, now: i64) -> bool { (0..BY_ITSELF).contains(&(now - self.asked)) }
}
fn parse(text: &[u8]) -> Option<Vec<Entry>> {
    let v = crate::strict::json(text)?;
    let o = v.as_object().filter(|o| o.len() == 1)?;
    o.get("payments")?.as_array()?.iter().map(Entry::read).collect()
}
/// A reason of the node in words
fn why(reason: &str) -> String {
    match reason {
        "balance" | "replace-balance" => "the balance does not cover it now".into(),
        "seq" => "an earlier transaction of this account is missing there".into(),
        "fee" => "its fee is below what the node takes now".into(),
        r => format!("reason: {}", r),
    }
}

/// `said`: a command that stays on (`swaps --watch 1`) looks again and again, and says what has not changed once
pub(super) struct Handed { path: PathBuf, said: RefCell<HashSet<String>> }
/// The lock, and what the file held when it was taken
struct Open<'a> { at: &'a Path, _lock: File, l: Vec<Entry> }
impl Open<'_> {
    /// Nothing is written that cannot be read back
    fn write(&self) -> Outcome<()> {
        let bytes = json!({ "payments": self.l.iter().map(Entry::json).collect::<Vec<_>>() }).to_string();
        if bytes.len() as u64 > MOST_BYTES || parse(bytes.as_bytes()).as_ref() != Some(&self.l) { return Err(format!("{} could not be read again if this were written; it stays as it is", self.at.display())); }
        crate::chain_file::replace_private(self.at, bytes.as_bytes()).map_err(|e| format!("cannot write {}: {}", self.at.display(), e))
    }
}
impl Handed {
    /// `key`: the keystore, or a node's identity file
    pub fn beside(key: &Path) -> Handed { Handed { path: key.parent().map(|p| p.join("handed-over.json")).unwrap_or_else(|| "handed-over.json".into()), said: Default::default() } }
    /// Says what stays as it is, once in a run
    pub fn once(&self, text: String) { if !self.said.borrow().contains(&text) { eprintln!("{text}"); self.said.borrow_mut().insert(text); } }
    fn load(&self) -> Outcome<Vec<Entry>> {
        let p = &self.path;
        let broken = || format!("UNREADABLE FILE: {} cannot be read. It holds payments that were signed and may not have gone yet. Do not delete it: move it to another folder and look at the history. A payment that is not there may still go: anybody who has it can hand it over.", p.display());
        match std::fs::metadata(p) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
            Ok(m) if m.is_file() && m.len() <= MOST_BYTES => {}
            _ => return Err(broken()),
        }
        parse(&std::fs::read(p).map_err(|_| broken())?).ok_or_else(broken)
    }
    /// While this is held no other run of this wallet takes a number for a payment or changes the file. None: another run had it all the time
    fn open(&self, time: Duration) -> Outcome<Option<Open<'_>>> {
        let (lock, end) = (names::lock_file(&self.path.with_extension("lock"))?, Instant::now() + time);
        loop {
            match lock.try_lock() {
                Ok(()) => break,
                Err(TryLockError::WouldBlock) if Instant::now() < end => std::thread::sleep(Duration::from_millis(50)),
                Err(TryLockError::WouldBlock) => return Ok(None),
                Err(TryLockError::Error(e)) => return Err(format!("cannot lock {}: {}. If this folder cannot lock files (some network folders cannot), copy the keystore and handed-over.json together to a folder of this computer and use them there.", self.path.display(), e)),
            }
        }
        if crate::chain_file::unfinished(&self.path) { crate::chain_file::remove_unfinished(&self.path); }         // left by a run that was cut off while it wrote
        Ok(Some(Open { at: &self.path, _lock: lock, l: self.load()? }))
    }
    /// For a command that sends: it waits for another run, which can wait a minute for its node
    fn mine(&self) -> Outcome<Open<'_>> { self.open(Duration::from_secs(150)).map_err(|e| if e.contains("Nothing was sent") { e } else { format!("{e} Nothing was sent.") })?.ok_or_else(|| "BUSY: another run of this wallet is sending at this moment. Nothing was sent.".into()) }

    /// Hands over what is kept for these accounts and not seen by the node, ends what has ended, and says both on stderr. -> what is left, with what was seen of it.
    /// `patient`: a command that sends waits for another run; one that only shows does not. `chosen`: the user says that this one is to go now, however old it is
    pub fn go_on(&self, node_: &str, rules: &Value, network: &str, accounts: &[&str], patient: bool, chosen: Option<&str>) -> Outcome<Vec<(Entry, State)>> {
        if !self.path.exists() { return Ok(Vec::new()); }
        let own = |e: &Entry| e.network == network && accounts.contains(&e.from());
        let mut o = if patient { self.mine()? } else { match self.open(Duration::from_secs(2))? { Some(o) => o,
            // another run does the work; the file is replaced in one step, so it can be read all the same
            None => return Ok(self.load()?.into_iter().filter(own).map(|e| { let s = e.closed.and(e.block).map_or(State::Unknown, State::Closed); (e, s) }).collect()) } };
        let before = o.l.clone();
        let (mut l, others): (Vec<Entry>, Vec<Entry>) = std::mem::take(&mut o.l).into_iter().partition(own);
        if !others.is_empty() { self.once(format!("note: {} also holds {} payment(s) of another network or another wallet. They are left alone.", self.path.display(), others.len())); }
        l.sort_by_key(|e| number(e.tx()));         // the node takes the numbers of an account one after the other
        let (closed, mut l): (Vec<Entry>, Vec<Entry>) = l.into_iter().partition(|e| e.closed.is_some());
        let mut out: Vec<(Entry, State)> = Vec::new();
        let tip = || get_json(&format!("{}/tip", node_)).as_ref().and_then(height_of);
        for a in accounts {
            let (these, rest): (Vec<Entry>, Vec<Entry>) = l.into_iter().partition(|e| e.from() == *a);
            l = rest;
            if these.is_empty() { continue; }
            let next = get_json(&format!("{}/seq/{}", node_, a)).and_then(|v| full(v.get("sira")));
            for mut e in these {
                let state = match next {
                    None => State::Unknown,
                    // a node that is still loading the chain, or lost its last blocks: it says nothing about a block that is above its tip
                    Some(n) if number(e.tx()) >= n && e.block.map_or(false, |h| tip().map_or(true, |t| t < h)) => State::Block(e.block.unwrap_or(0)),
                    // the node has this number neither in a block nor waiting
                    Some(n) if number(e.tx()) >= n => {
                        e.block = None;
                        let chosen = chosen == Some(e.id().as_str());
                        if chosen { e.asked = now_(); }
                        if chosen || e.by_itself(now_()) { self.hand(node_, &e) } else {
                            self.once(format!("NOT PAID YET, AS FAR AS THIS NODE KNOWS: {}. This node does not have it. It is more than a day old, so it is not handed over by itself any more. To hand it over: send-again {}. It cannot be called back: anybody who has it can still hand it over, until another transaction of this account has its number.", e.what(), e.id()));
                            State::Away
                        }
                    }
                    Some(_) => match e.block { Some(h) => State::Block(h), None => State::Unknown },
                };
                out.push((e, state));
            }
        }
        if let Some(c) = Chain::now(node_, rules, &out) { look(node_, &c, &mut out); }
        out.extend(closed.into_iter().filter(|e| now_() - e.closed.unwrap_or(0) < SHOWN_CLOSED).map(|e| { let h = e.block.unwrap_or(0); (e, State::Closed(h)) }));
        for (e, s) in &out {
            if let State::Closed(h) = s { if now_() - e.closed.unwrap_or(0) < BY_ITSELF { self.once(format!("DID NOT GO: {}. Block {} has another transaction of this account with its number, so it cannot go any more. If it is still to be paid, send it anew.", e.what(), h)); } }
        }
        o.l = out.iter().map(|x| x.0.clone()).chain(others).collect();
        if o.l != before { o.write()?; }
        Ok(out)
    }
    /// The payments to the same recipient with the same amount that are in no block yet
    pub fn equal<'a>(kept: &'a [(Entry, State)], from: &str, to: &str, amount: i64) -> Vec<&'a (Entry, State)> {
        kept.iter().filter(|(e, s)| !matches!(s, State::Block(_) | State::Closed(_)) && pays(e, from, to, amount)).collect()
    }
    /// Takes the next number, signs, keeps the bytes and hands them over. `known`: the equal payments that the user was told of. A refusal comes back as the node's answer
    pub fn send(&self, node_: &str, network: &str, from: &str, known: &[String], sign: impl Fn(i64) -> Value) -> Outcome<Value> {
        if let Some(p) = self.path.parent() { std::fs::create_dir_all(p).map_err(|e| format!("cannot write {}: {}. Nothing was sent.", self.path.display(), e))?; }
        let mut o = self.mine()?;
        let next = get_json(&format!("{}/seq/{}", node_, from)).and_then(|v| full(v.get("sira"))).ok_or_else(|| format!("cannot reach node: {}", node_))?;
        let t = sign(next);
        if t["tur"] == "para" {
            if let Some(e) = o.l.iter().find(|e| e.network == network && e.block.is_none() && pays(e, from, t["al"].as_str().unwrap_or(""), full(t.get("miktar")).unwrap_or(0)) && !known.contains(&e.id())) {
                return Err(format!("another run of this wallet has just sent the same: {}. Nothing was sent now.", e.what()));
            }
        }
        self.give(node_, network, &mut o, t, None)
    }
    /// The same payment with a higher fee. The one before stays beside it: which of the two enters a block is not known
    pub fn raise(&self, node_: &str, network: &str, old: &Value, new: Value) -> Outcome<Value> {
        if !is_kept(old) { return super::give(node_, "/tx", &json!({ "tx": new })); }
        if let Some(p) = self.path.parent() { std::fs::create_dir_all(p).map_err(|e| format!("cannot write {}: {}. Nothing was sent.", self.path.display(), e))?; }
        let mut o = self.mine()?;
        self.give(node_, network, &mut o, new, Some(old))
    }
    fn give(&self, node_: &str, network: &str, o: &mut Open, t: Value, old: Option<&Value>) -> Outcome<Value> {
        let (before, now) = (o.l.clone(), now_());
        let i = o.l.iter().position(|e| e.network == network && e.closed.is_none() && same(e.tx(), &t)).unwrap_or_else(|| { o.l.push(Entry { network: network.into(), signed: now, asked: now, block: None, closed: None, txs: Vec::new() }); o.l.len() - 1 });
        let e = &mut o.l[i];
        (e.asked, e.block) = (now, None);
        if let Some(old) = old { e.add(old.clone()); }
        e.add(t.clone());
        o.write().map_err(|e| format!("{}. Nothing was sent.", e))?;
        let r = super::give(node_, "/tx", &json!({ "tx": t }));
        // the user hears that it has not gone, so it must not go later. An answer that is lost leaves it in the file
        let gone = match &r { Ok(v) => v["sonuc"].is_null(), Err(e) => e == super::NOT_KNOWN };
        if !gone {
            o.l = before;
            if let Err(e) = o.write() { eprintln!("WARNING: this has not gone now, but it could not be taken out of the file of payments, so it may be handed over later: {}", e); }
        } else if r.is_err() { eprintln!("note: it is kept, and the next command hands it over again if the node does not have it. It is paid once."); }
        r
    }
}
fn pays(e: &Entry, from: &str, to: &str, amount: i64) -> bool { let t = e.tx(); t["tur"] == "para" && t["gon"] == from && t["al"] == to && full(t.get("miktar")) == Some(amount) }

impl Handed {
    /// Hands over the one with the highest fee that the node takes
    fn hand(&self, node_: &str, e: &Entry) -> State {
        let mut reason = String::new();
        for t in e.txs.iter().rev() {
            match hand_over_within(&format!("{}/tx", node_), &json!({ "tx": t }), Duration::from_secs(20), 100_000) {
                Ok((200, v)) if v.get("sonuc") == Some(&Value::Null) => { eprintln!("handed over again: {}. The node did not have it. It is the same payment, not a new one.", e.what()); return State::Waits; }
                Ok((_, v)) => { let v = plain_reasons(v); reason = v["sonuc"].as_str().or(v["hata"].as_str()).unwrap_or("unreadable-reason").into(); }
                Err(Lost::NotSent) => return State::Unknown,
                Err(Lost::Unknown) => { eprintln!("handed over again: {}. The node gave no answer. It is the same payment, not a new one.", e.what()); return State::Unknown; }
            }
        }
        // it can have entered the queue on another way since the number was asked for
        if reason == "seq" && get_json(&format!("{}/seq/{}", node_, e.from())).and_then(|v| full(v.get("sira"))).map_or(false, |n| n > number(e.tx())) { return State::Unknown; }
        self.once(format!("NOT PAID YET, AS FAR AS THIS NODE KNOWS: {}. The node does not have it and does not take it now ({}). It is kept and tried again. Once another transaction of this account has its number, it cannot go any more.", e.what(), why(&reason)));
        State::Away
    }
}
/// The node's chain when a look begins. None: there is nothing to look for, or the node does not answer
struct Chain { top: String, tip: i64, last: i64, depth: i64, waiting: Vec<Value> }
impl Chain {
    fn now(node_: &str, rules: &Value, l: &[(Entry, State)]) -> Option<Chain> {
        if !l.iter().any(|x| matches!(x.1, State::Unknown | State::Block(_))) { return None; }
        let waiting = array(node_, "/pending").ok()?;          // before the tip: what a block takes from the queue after this is in the blocks that are looked through
        let top = get_json(&format!("{}/tip", node_))?;
        let last = get_json(&format!("{}/confirmed", node_)).as_ref().and_then(height_of).unwrap_or(0);
        Some(Chain { tip: height_of(&top)?, top: top["tepe"].as_str()?.into(), last, depth: Config::from_rules(rules, 0).state_depth.unwrap_or(300).max(1), waiting })
    }
    /// The chain's own end of going back: below a final block, or so deep that a running node follows no other branch (chain.rs, `prune_tree`)
    fn stays(&self, h: i64) -> bool { h <= self.last || self.tip - h >= self.depth }
}
/// Where the entries are whose number is used. One that was seen in a block is looked for again only when that block stays: until then its number tells whether it is still there
fn look(node_: &str, c: &Chain, l: &mut Vec<(Entry, State)>) {
    for (e, s) in l.iter_mut().filter(|x| x.1 == State::Unknown) { if c.waiting.iter().any(|t| same(t, e.tx()) && signed_by_sender(t)) { *s = State::Waits; } }
    let wanted = |x: &(Entry, State)| match x.1 { State::Unknown => true, State::Block(h) => c.stays(h), _ => false };
    let mut open: Vec<usize> = (0..l.len()).filter(|i| wanted(&l[*i])).collect();
    let Some(from) = open.iter().map(|i| l[*i].0.signed).min() else { return };
    let (mut at, mut next, mut ended) = (c.top.clone(), c.tip, Vec::new());
    'blocks: while !open.is_empty() && c.tip - next < MOST_BLOCKS && at.len() == 64 && at.bytes().all(|b| b.is_ascii_hexdigit()) {
        let Ok(run) = array(node_, &format!("/blocks/{}", at)) else { break };
        let Some(last) = run.last() else { break };
        at = last["onceki"].as_str().unwrap_or("").into();
        for b in &run {
            if height_of(b) != Some(next) || full(b.get("zaman")).map_or(false, |t| t < from - CLOCKS) { break 'blocks; }
            for t in b["txler"].as_array().into_iter().flatten() {
                open.retain(|i| {
                    let (e, s) = &mut l[*i];
                    if t["gon"] != e.from() || full(t.get("sira")) != Some(number(e.tx())) || !signed_by_sender(t) { return true; }
                    if same(t, e.tx()) {
                        (e.block, *s) = (Some(next), State::Block(next));
                        if c.stays(next) { ended.push(*i); }
                    } else {
                        (e.block, e.closed, *s) = (Some(next), Some(now_()), State::Closed(next));
                    }
                    false
                });
            }
            next -= 1;
        }
    }
    for i in open { l[i].0.block = None; l[i].1 = State::Unknown; }          // its number is used, and this node does not show by what
    let mut i = 0;
    l.retain(|_| { i += 1; !ended.contains(&(i - 1)) });
}
