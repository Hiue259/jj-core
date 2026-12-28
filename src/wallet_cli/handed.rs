//! Payments that were handed to a node and are not in a block for good. A node holds what waits in its memory only: if it stops before another node or a block has
//! it, a payment that the wallet called sent is gone. So the signed bytes are kept in `handed-over.json` next to the key that signed them, and commands that talk to a
//! node hand them over again. The bytes are the same, with the same number of the account, so however often they go out they can be paid only once.
//! Rules, each in one place:
//! 1. `Handed::send` and `Handed::raise` write the bytes before a node gets them, under the lock that also covers the question for the number. What the user is told has
//!    not gone (a refusal, no connection) is taken out again; what may have gone stays.
//! 2. `Handed::go_on` hands over by itself what is not older than `BY_ITSELF`, and says so each time. Older ones are shown, and go out only when the user says so.
//! 3. `may_take`: a new payment gets the next number only if no open entry of the account can stand in its way without the user knowing it. Two payments are both paid only if the user
//!    was told that they can be.
//! 4. An entry ends with a block that stays: at the depth below which a running node follows no other branch (`Chain::stays`). Either that block has the payment, or another transaction
//!    of the account with its number. As long as the second one can still be left, the payment may go (`State::May`), and nobody is told to send it anew. What did not go is said by every command that
//!    looks for a day, and the entry stays as closed for `SHOWN_CLOSED`, so that it does not hang on one line that somebody reads. A closed one is never handed over again.
//! What is said on stderr begins with the same words each time, for a program that reads it: `handed over again:`, `NOT PAID YET`, `MAY NOT GO:`, `DID NOT GO:`, `NOT KNOWN WHAT BECAME OF:` (PROTOCOL.md, "A payment that a node loses").
//! The file holds no key: signed payments, so whom this account paid, how much and when. A node is believed here as everywhere in the wallet: one that lies about
//! a block and its depth can make an entry end too early. If it so brings the wallet to say that a payment did not go, and the user sends it anew, both can be paid (THREAT_MODEL.md).
use super::{date_text, is_name, jj, names::array, now_, Outcome, NOT_KNOWN, REFUSALS};
use crate::chain::{full, height_of, sha, signed_by_sender, tx_fee, Config};
use crate::client::{get_json, hand_over, hand_over_within, Lost};
use crate::services::{is_address, write_address};
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::HashSet;
use std::fs::{File, OpenOptions, TryLockError};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// So long after the user's word a payment is handed over without asking again
const BY_ITSELF: i64 = 24 * 3_600_000;
/// So long a payment that cannot go any more stays in the file, for `history` and `send-again`
const SHOWN_CLOSED: i64 = 7 * 24 * 3_600_000;
const MOST_BYTES: u64 = 4 << 20;
/// The most blocks that are looked through: a node is not believed without an end
const MOST_BLOCKS: i64 = 20_000;
/// A time that lies further ahead than this was written by a clock that has been set back since
const AHEAD: i64 = 10 * 60_000;

/// One payment. `txs`: the same payment with one fee or, after `raise`, several, the lowest first; at most one of them can enter the chain, because they have one number.
/// `signed`: when it was made; `asked`: when the user last said that it is to go; `block`, `hash`: the block in which this program saw it, or, with `other`, another transaction of
/// the account with its number. `closed`: when this program saw that it is over: with a block the other transaction stays, without one nobody knows by what its number was used
#[derive(Clone, PartialEq, Debug)]
pub(super) struct Entry { network: String, signed: i64, asked: i64, block: Option<(i64, String)>, other: bool, closed: Option<i64>, txs: Vec<Value> }
/// What this run saw of an entry
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum State {
    Waits,
    /// in this block, or this node is not there yet
    Block(i64),
    /// this node does not have it, and the user has a line on stderr about it
    Away,
    Unknown,
    /// this block has another transaction with its number, and can still be left
    May(i64),
    /// the same, and it stays
    Closed(i64),
    /// its number was used, and nobody knows by what
    Lost,
}
/// `next`: the next number of the account at the end of this look, by the node
#[derive(Clone, Debug)]
pub(super) struct Seen { pub e: Entry, pub s: State, pub next: Option<i64> }
/// Everything but the fee and the signature: `raise` changes only these two (chain.rs, `replace_tx`)
fn terms(t: &Value) -> Vec<(&String, &Value)> { t.as_object().into_iter().flatten().filter(|(k, _)| *k != "ucret" && *k != "imza").collect() }
fn same(a: &Value, b: &Value) -> bool { let (x, y) = (terms(a), terms(b)); x.len() == y.len() && x.iter().all(|p| y.contains(p)) }
fn is_hash(x: &str) -> bool { x.len() == 64 && x.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) }
fn number(t: &Value) -> i64 { full(t.get("sira")).unwrap_or(-1) }
/// A kind that is kept. The others come later, or have a file of their own (`names.rs`, the swaps)
fn is_kept(t: &Value) -> bool { t["tur"] == "para" || t["tur"] == "devir" }

impl Entry {
    fn read(v: &Value) -> Option<Entry> {
        let o = v.as_object()?;
        if o.keys().any(|k| !["network", "signed", "asked", "block", "hash", "other", "closed", "txs"].contains(&k.as_str())) { return None; }
        let time = |k: &str| full(o.get(k)).filter(|t| (0..i64::MAX / 4).contains(t));
        let block = match (o.get("block"), o.get("hash")) { (None, None) => None, (h, x) => Some((full(h).filter(|h| *h >= 0)?, x?.as_str().filter(|x| is_hash(x))?.to_string())) };
        let other = match o.get("other") { None => false, Some(x) => x.as_bool().filter(|x| *x && block.is_some())? };
        let closed = match o.get("closed") { None => None, Some(_) => Some(time("closed").filter(|_| other || block.is_none())?) };
        let e = Entry { network: o.get("network")?.as_str().filter(|n| n.is_empty() || crate::join::name_ok(n))?.into(), signed: time("signed")?, asked: time("asked")?, block, other, closed, txs: o.get("txs")?.as_array()?.clone() };
        let first = e.txs.first()?;
        let right = |t: &Value| is_kept(t) && same(first, t) && number(t) >= 0 && t["al"].as_str().map_or(false, is_address) && signed_by_sender(t)
            && t.get("ag").map_or(true, |a| a == e.network.as_str()) && if t["tur"] == "para" { full(t.get("miktar")).map_or(t["miktar"].is_u64(), |n| n > 0) } else { t["isim"].as_str().map_or(false, is_name) };
        e.txs.iter().all(right).then_some(e)
    }
    fn json(&self) -> Value {
        let mut v = json!({ "network": self.network, "signed": self.signed, "asked": self.asked, "txs": self.txs });
        if let Some((h, hash)) = &self.block { (v["block"], v["hash"]) = (json!(h), json!(hash)); }
        if self.other { v["other"] = json!(true); }
        if let Some(t) = self.closed { v["closed"] = json!(t); }
        v
    }
    fn tx(&self) -> &Value { &self.txs[0] }
    pub fn number(&self) -> i64 { number(self.tx()) }
    fn height(&self) -> i64 { self.block.as_ref().map_or(0, |b| b.0) }
    /// what the file alone says of it
    fn noted(&self) -> State {
        match (&self.block, self.other, self.closed) { (Some((h, _)), _, Some(_)) => State::Closed(*h), (None, _, Some(_)) => State::Lost, (Some((h, _)), true, _) => State::May(*h), (Some((h, _)), false, _) => State::Block(*h), _ => State::Unknown }
    }
    /// its block was left, or was never known
    fn no_block(&mut self) { (self.block, self.other) = (None, false); }
    pub fn from(&self) -> &str { self.tx()["gon"].as_str().unwrap_or("") }
    /// What the user calls it by: it does not change with the fee
    pub fn id(&self) -> String { sha(&format!("{}|{}", self.network, json!(terms(self.tx()))))[..8].into() }
    fn add(&mut self, t: Value) { if !self.txs.contains(&t) { self.txs.push(t); self.txs.sort_by_key(tx_fee); } }
    /// "the payment of 5,00 JJ to jj1..., signed 28.12.2026 09:01"
    pub fn what(&self) -> String {
        let (t, to) = (self.tx(), self.tx()["al"].as_str().and_then(write_address).unwrap_or_default());
        let what = if t["tur"] == "para" { format!("payment of {} to {}", full(t.get("miktar")).map_or("more than a chain takes".into(), |n| format!("{} JJ", jj(n))), to) } else { format!("transfer of {}.jj to {}", t["isim"].as_str().unwrap_or(""), to) };
        format!("the {}, signed {}", what, date_text(self.signed))
    }
    /// For `history`: when it was signed, its kind there, the amount (0 for a name), the highest fee and the other side
    pub fn row(&self) -> (i64, &'static str, i64, i64, String) {
        let (t, fee) = (self.tx(), self.txs.last().map_or(0, tx_fee));
        if t["tur"] == "para" { (self.signed, "sent", full(t.get("miktar")).unwrap_or(0), fee, t["al"].as_str().and_then(write_address).unwrap_or_default()) } else { (self.signed, "name-given", 0, fee, format!("{}.jj", t["isim"].as_str().unwrap_or(""))) }
    }
    fn by_itself(&self, now: i64) -> bool { (-AHEAD..BY_ITSELF).contains(&(now - self.asked)) }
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

/// What a node made of a transaction. An error page, a time-out of something in between, or a word that no chain says is no refusal: then it can have been taken
enum Word { Taken, Refused(String), NotSent, NotKnown }
fn word(r: Result<(u16, Value), Lost>) -> Word {
    match r {
        Ok((200, v)) => match v.get("sonuc") { Some(Value::Null) => Word::Taken, Some(Value::String(r)) if REFUSALS.contains(&r.as_str()) || r == "free-limit" || r == "recipient" => Word::Refused(r.clone()), _ => Word::NotKnown },
        // said before the transaction is looked at
        Ok((_, v)) => match v["hata"].as_str() { Some(r @ ("opening" | "closed" | "too-large")) => Word::Refused(r.into()), _ => Word::NotKnown },
        Err(Lost::NotSent) => Word::NotSent,
        Err(Lost::Unknown) => Word::NotKnown,
    }
}

/// `said`: a command that stays on (`swaps --watch 1`) looks again and again, and says what has not changed once. `top`: the tip up to which the noted blocks were looked for last.
/// `most`: `MOST_BLOCKS`
pub(super) struct Handed { path: PathBuf, said: RefCell<HashSet<String>>, top: RefCell<String>, most: i64, /** so long a command that sends waits for another run, which can wait a minute for its node */ patience: Duration }
/// The lock, and what the file held when it was taken
struct Open<'a> { at: &'a Path, _lock: File, l: Vec<Entry> }
impl Open<'_> {
    /// Nothing is written that cannot be read back
    fn write(&self) -> Outcome<()> {
        let bytes = json!({ "payments": self.l.iter().map(Entry::json).collect::<Vec<_>>() }).to_string();
        if bytes.len() as u64 > MOST_BYTES || parse(bytes.as_bytes()).as_ref() != Some(&self.l) { return Err(format!("{} could not be read again if this were written; it stays as it is", self.at.display())); }
        // the new version is in force although its place in the folder may not outlast a power cut: what is in it can go, so nobody hears that nothing was sent
        if let Err(e) = crate::chain_file::replace_private_in_force(self.at, bytes.as_bytes()).map_err(|e| format!("cannot write {}: {}", self.at.display(), e))? { eprintln!("WARNING: {} was written, but it may be lost if the computer loses its power now: {}", self.at.display(), e); }
        Ok(())
    }
}
impl Handed {
    /// `key`: the keystore, or a node's identity file
    pub fn beside(key: &Path) -> Handed { Handed { path: key.parent().map(|p| p.join("handed-over.json")).unwrap_or_else(|| "handed-over.json".into()), said: Default::default(), top: Default::default(), most: MOST_BLOCKS, patience: Duration::from_secs(150) } }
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
        let (lock, end) = (OpenOptions::new().read(true).write(true).create(true).truncate(false).open(self.path.with_extension("lock")).map_err(|e| format!("cannot write {}: {}.", self.path.with_extension("lock").display(), e))?, Instant::now() + time);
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
    /// For a command that sends
    fn mine(&self) -> Outcome<Open<'_>> { self.open(self.patience).map_err(|e| format!("{e} Nothing was sent."))?.ok_or_else(|| "BUSY: another run of this wallet is sending at this moment. Nothing was sent.".into()) }

    /// Hands over what is kept for these accounts and not seen by the node, ends what has ended, and says both on stderr. -> what is left, with what was seen of it.
    /// `patient`: a command that sends waits for another run; one that only shows does not. `chosen`: the user says that this one is to go now, however old it is
    pub fn go_on(&self, node_: &str, rules: &Value, network: &str, accounts: &[&str], patient: bool, chosen: Option<&str>) -> Outcome<Vec<Seen>> {
        if !self.path.exists() { return Ok(Vec::new()); }
        let own = |e: &Entry| e.network == network && accounts.contains(&e.from());
        let mut o = if patient { self.mine()? } else { match self.open(Duration::from_secs(2))? { Some(o) => o,
            None => {
                self.once("note: another run of this wallet is using the file of kept payments; they were not looked at now.".into());
                // the file is replaced in one step, so it can be read all the same
                return Ok(self.load()?.into_iter().filter(own).map(|e| Seen { s: e.noted(), next: None, e }).collect());
            } } };
        let (before, now) = (o.l.clone(), now_());
        let (mut l, others): (Vec<Entry>, Vec<Entry>) = std::mem::take(&mut o.l).into_iter().partition(own);
        if !others.is_empty() { self.once(format!("note: {} also holds {} payment(s) of another network or another wallet. They are left alone.", self.path.display(), others.len())); }
        l.sort_by_key(Entry::number);         // the node takes the numbers of an account one after the other
        for e in &mut l {
            // written by a clock that was set back since: old for good, or it would be fresh again when that time comes
            if e.asked > now + AHEAD { e.asked = 0; }
            if e.closed.is_some_and(|t| t > now + AHEAD) { e.closed = Some(now); }
        }
        l.retain(|e| e.closed.map_or(true, |t| now - t < SHOWN_CLOSED));
        let mut out: Vec<Seen> = Vec::new();
        let tip = || get_json(&format!("{}/tip", node_)).as_ref().and_then(height_of);
        for a in accounts {
            let (these, rest): (Vec<Entry>, Vec<Entry>) = l.into_iter().partition(|e| e.from() == *a);
            l = rest;
            if these.is_empty() { continue; }
            let (mut next, first) = (self.next(node_, a), out.len());
            for mut e in these {
                let mut s = e.noted();
                if e.closed.is_none() && next.is_some_and(|n| e.number() >= n) {
                    // a node that is still loading the chain, or lost its last blocks: it says nothing about a block that is above its tip. If it is not, that block was left
                    if e.block.is_none() || tip().is_some_and(|t| t >= e.height()) {
                        e.no_block();
                        let chosen = chosen == Some(e.id().as_str());
                        if chosen { e.asked = now; }
                        s = if chosen || e.by_itself(now) { self.hand(node_, &e, &mut next) } else {
                            self.once(format!("NOT PAID YET, AS FAR AS THIS NODE KNOWS: {}. This node does not have it. It is more than a day old, so it is not handed over by itself any more. To hand it over: send-again {}. It cannot be called back: anybody who has it can still hand it over, until another transaction of this account has its number.", e.what(), e.id()));
                            State::Away
                        };
                    }
                }
                out.push(Seen { e, s, next: None });
            }
            for x in &mut out[first..] {
                x.next = next;
                // one with the same number was taken after it, or the node's number is not known any more: then nothing can be said about what a new payment does to this one
                if x.s == State::Away && next.map_or(true, |n| n > x.e.number()) { x.s = State::Unknown; }
            }
        }
        self.look(node_, rules, &mut out);
        for Seen { e, s, .. } in &out {
            let fresh = e.closed.map_or(true, |t| now - t < BY_ITSELF);
            match s {
                State::May(h) => self.once(format!("MAY NOT GO: {}. Block {} has another transaction of this account with its number. That block can still be left; if it stays, this payment cannot go any more. Do not send it anew before that: both could be paid.", e.what(), h)),
                State::Closed(h) if fresh => self.once(format!("DID NOT GO: {}. Block {} has another transaction of this account with its number, so it cannot go any more. If it is still to be paid, send it anew.", e.what(), h)),
                State::Lost if fresh => self.once(format!("NOT KNOWN WHAT BECAME OF: {}. Its number was used, and the last {} blocks show neither it nor another transaction with its number. It is not kept any more: look at the history.", e.what(), self.most)),
                _ => {}
            }
        }
        o.l = out.iter().map(|x| x.e.clone()).chain(others).collect();
        if o.l != before { o.write()?; }
        Ok(out)
    }
    fn next(&self, node_: &str, account: &str) -> Option<i64> { get_json(&format!("{}/seq/{}", node_, account)).and_then(|v| full(v.get("sira"))) }
    /// The payments to the same recipient with the same amount that are not in a block, or may not stay out of one
    pub fn equal<'a>(kept: &'a [Seen], from: &str, to: &str, amount: i64) -> Vec<&'a Seen> {
        kept.iter().filter(|x| !matches!(x.s, State::Block(_) | State::Closed(_) | State::Lost) && pays(&x.e, from, to, amount)).collect()
    }
    /// Before anything is signed: a node without a block in which this program saw one of the account's numbers would give that number out again
    pub fn not_behind(kept: &[Seen], from: &str) -> Outcome<()> {
        match kept.iter().find(|x| x.e.from() == from && matches!(x.s, State::Block(_) | State::May(_)) && x.next.is_some_and(|n| x.e.number() >= n)) { Some(x) => Err(behind(&x.e)), None => Ok(()) }
    }
    /// The rule of the numbers, under the lock: `next` goes to a new payment only if every open entry of the account that does not stand before it is one that the node does not have,
    /// and the user was told so in this run (`kept`, its line on stderr) while the same number was the next one. The same for the equal ones that the user was asked about (`known`):
    /// what was said there about the numbers must still be so
    fn may_take(&self, node_: &str, network: &str, from: &str, l: &[Entry], next: i64, kept: &[Seen], known: &[String]) -> Outcome<()> {
        for e in l.iter().filter(|e| e.network == network && e.from() == from && e.closed.is_none()) {
            let told = kept.iter().find(|x| x.e.id() == e.id() && x.s == State::Away);
            if e.number() < next && !(told.is_some() && known.contains(&e.id())) { continue; }
            if e.block.is_some() && get_json(&format!("{}/tip", node_)).as_ref().and_then(height_of).map_or(true, |t| t < e.height()) { return Err(behind(e)); }
            if e.block.is_some() || told.map_or(true, |x| x.next != Some(next)) { return Err(CHANGED.into()); }
        }
        Ok(())
    }
    /// Takes the next number, signs, keeps the bytes and hands them over. `kept`: what this run saw; `known`: the equal payments that the user was asked about. A refusal comes back as
    /// the node's answer
    pub fn send(&self, node_: &str, network: &str, from: &str, kept: &[Seen], known: &[String], sign: impl Fn(i64) -> Value) -> Outcome<Value> {
        if let Some(p) = self.path.parent() { std::fs::create_dir_all(p).map_err(|e| format!("cannot write {}: {}. Nothing was sent.", self.path.display(), e))?; }
        let mut o = self.mine()?;
        let next = self.next(node_, from).ok_or_else(|| format!("cannot reach node: {}", node_))?;
        self.may_take(node_, network, from, &o.l, next, kept, known)?;
        let t = sign(next);
        if t["tur"] == "para" {
            if let Some(e) = o.l.iter().find(|e| e.network == network && e.closed.is_none() && (e.block.is_none() || e.other) && pays(e, from, t["al"].as_str().unwrap_or(""), full(t.get("miktar")).unwrap_or(0)) && !known.contains(&e.id())) {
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
        // it waited when the user was asked. If the node has lost it since, its number is free, and what else could take it is not known
        let from = old["gon"].as_str().unwrap_or("");
        if self.next(node_, from).ok_or_else(|| format!("cannot reach node: {}", node_))? <= number(old) { return Err(CHANGED.into()); }
        self.give(node_, network, &mut o, new, Some(old))
    }
    fn give(&self, node_: &str, network: &str, o: &mut Open, t: Value, old: Option<&Value>) -> Outcome<Value> {
        let (before, now) = (o.l.clone(), now_());
        let i = o.l.iter().position(|e| e.network == network && e.closed.is_none() && same(e.tx(), &t)).unwrap_or_else(|| { o.l.push(Entry { network: network.into(), signed: now, asked: now, block: None, other: false, closed: None, txs: Vec::new() }); o.l.len() - 1 });
        let e = &mut o.l[i];
        e.asked = now;
        e.no_block();
        if let Some(old) = old { e.add(old.clone()); }
        e.add(t.clone());
        o.write().map_err(|e| format!("{}. Nothing was sent.", e))?;
        // the user hears that it has not gone, so it must not go later. Whatever is not surely a word of the node leaves it in the file
        let refused = match word(hand_over(&format!("{}/tx", node_), &json!({ "tx": t }))) {
            Word::Taken => return Ok(json!({ "sonuc": null })),
            Word::NotKnown => { eprintln!("note: it is kept, and the next command hands it over again if the node does not have it. It can be paid only once."); return Err(NOT_KNOWN.into()); }
            Word::Refused(r) => Ok(json!({ "sonuc": r })),
            Word::NotSent => Err(format!("cannot reach node: {}", node_)),
        };
        o.l = before;
        if let Err(e) = o.write() { eprintln!("WARNING: this has not gone now, but it could not be taken out of the file of payments, so it may be handed over later: {}", e); }
        refused
    }
}
const CHANGED: &str = "the node's answer changed while this command ran: look again. Nothing was sent.";
fn behind(e: &Entry) -> String { format!("this node is behind: it does not have block {} yet, in which a {} of this wallet was seen. Nothing was sent.", e.height(), if e.other { "transaction" } else { "payment" }) }
fn pays(e: &Entry, from: &str, to: &str, amount: i64) -> bool { let t = e.tx(); t["tur"] == "para" && t["gon"] == from && t["al"] == to && full(t.get("miktar")) == Some(amount) }

impl Handed {
    /// Hands over the one with the highest fee that the node takes. `next`: the account's next number, which is another one after that
    fn hand(&self, node_: &str, e: &Entry, next: &mut Option<i64>) -> State {
        let mut reason = String::new();
        for t in e.txs.iter().rev() {
            match word(hand_over_within(&format!("{}/tx", node_), &json!({ "tx": t }), Duration::from_secs(20), 100_000)) {
                Word::Taken => { eprintln!("handed over again: {}. The node did not have it. It is the same payment, not a new one.", e.what()); *next = Some(e.number() + 1); return State::Waits; }
                Word::Refused(r) => reason = r,
                Word::NotSent => { *next = None; return State::Unknown; }
                Word::NotKnown => { eprintln!("handed over again: {}. The node gave no answer that says what became of it. It is the same payment, not a new one.", e.what()); *next = None; return State::Unknown; }
            }
        }
        // it can have entered the queue on another way since the number was asked for
        if reason == "seq" { *next = self.next(node_, e.from()); if next.map_or(true, |n| n > e.number()) { return State::Unknown; } }
        self.once(format!("NOT PAID YET, AS FAR AS THIS NODE KNOWS: {}. The node does not have it and does not take it now ({}). It is kept and tried again. Once another transaction of this account has its number, it cannot go any more.", e.what(), why(&reason)));
        State::Away
    }
    /// Where the entries are whose number is used: in the queue, or in which block. A noted block is looked for again each time the chain has grown, since it can be left, and until it stays:
    /// from the tip down to it, so a few blocks. What is not found is looked for in `most` blocks, once
    fn look(&self, node_: &str, rules: &Value, l: &mut Vec<Seen>) {
        let used = |x: &Seen| x.e.closed.is_none() && x.next.is_some_and(|n| x.e.number() < n);
        if !l.iter().any(used) { return; }
        let Some(c) = Chain::now(node_, rules) else { return };
        let grown = self.top.replace(c.top.clone()) != c.top;
        let (mut open, mut ended) = (Vec::new(), Vec::new());
        for (i, x) in l.iter_mut().enumerate().filter(|x| used(x.1)) {
            if let Some(t) = c.waiting.iter().find(|t| t["gon"] == x.e.from() && full(t.get("sira")) == Some(x.e.number()) && signed_by_sender(t)) {
                x.e.no_block();
                x.s = if same(t, x.e.tx()) { State::Waits } else { State::Unknown };
            } else if x.e.block.is_none() || grown && c.tip >= x.e.height() { open.push(i); }
        }
        let lowest = if open.iter().any(|i| l[*i].e.block.is_none()) { 0 } else { open.iter().map(|i| l[*i].e.height()).min().unwrap_or(0) };
        let (mut at, mut next) = (c.top.clone(), c.tip);
        'blocks: while !open.is_empty() && c.tip - next < self.most && is_hash(&at) {
            let Ok(run) = array(node_, &format!("/blocks/{}?most={}", at, if next < lowest { 500 } else { (next - lowest + 1).min(500) })) else { break };
            let Some(last) = run.last() else { break };
            let below = last["onceki"].as_str().unwrap_or("").to_string();
            for b in &run {
                if height_of(b) != Some(next) { break 'blocks; }
                for t in b["txler"].as_array().into_iter().flatten() {
                    open.retain(|i| {
                        let x = &mut l[*i];
                        if t["gon"] != x.e.from() || full(t.get("sira")) != Some(x.e.number()) || !signed_by_sender(t) { return true; }
                        (x.e.block, x.e.other) = (Some((next, at.clone())), !same(t, x.e.tx()));
                        if x.e.other && c.stays(next) { x.e.closed = Some(now_()); }
                        x.s = x.e.noted();
                        if !x.e.other && c.stays(next) { ended.push(*i); }
                        false
                    });
                }
                at = b["onceki"].as_str().unwrap_or("").into();
                next -= 1;
            }
            at = below;
        }
        // every block was looked through that is, or as many as anybody would. The queue tells no more than 500, and the number is asked for once more
        let through = c.tip - next >= self.most || next < 1;
        for i in open {
            let x = &mut l[i];
            if !through || c.waiting.len() >= 500 || self.next(node_, x.e.from()).map_or(true, |n| n <= x.e.number()) { continue; }
            // one that was seen, deeper than anybody looks: it stays there
            if x.e.block.is_some() && c.stays(x.e.height()) && c.tip - x.e.height() >= self.most { if x.e.other { x.e.closed = Some(now_()); x.s = x.e.noted(); } else { ended.push(i); } continue; }
            x.e.no_block();
            x.e.closed = Some(now_());
            x.s = State::Lost;
        }
        let mut i = 0;
        l.retain(|_| { i += 1; !ended.contains(&(i - 1)) });
    }
}
/// The node's chain when a look begins. None: the node does not answer
struct Chain { top: String, tip: i64, last: i64, depth: i64, waiting: Vec<Value> }
impl Chain {
    fn now(node_: &str, rules: &Value) -> Option<Chain> {
        let waiting = array(node_, "/pending").ok()?;          // before the tip: what a block takes from the queue after this is in the blocks that are looked through
        let top = get_json(&format!("{}/tip", node_))?;
        let last = get_json(&format!("{}/confirmed", node_)).as_ref().and_then(height_of).unwrap_or(0);
        Some(Chain { tip: height_of(&top)?, top: top["tepe"].as_str()?.into(), last, depth: Config::from_rules(rules, 0).state_depth.unwrap_or(300).max(1), waiting })
    }
    /// The chain's own end of going back: below a final block, or so deep that a running node follows no other branch (chain.rs, `prune_tree`)
    fn stays(&self, h: i64) -> bool { h <= self.last || self.tip - h >= self.depth }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};
    use std::sync::{Arc, Mutex};
    fn handed(name: &str) -> (PathBuf, Handed) {
        let dir = std::env::temp_dir().join(format!("jj-handed-unit-{}-{}", name, std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let h = Handed { most: 20, patience: Duration::from_millis(200), ..Handed::beside(&dir.join("k.json")) };
        (dir, h)
    }
    fn kept(h: &Handed, block: Option<(i64, String)>, other: bool) -> String {
        let me = crate::wallet::account_from_seed([3; 32]);
        let t = crate::wallet::transfer_tx_(&me, &crate::wallet::account_from_seed([4; 32]).address, 5, 1, 0, Some("n-1"));
        let mut o = h.mine().unwrap();
        o.l = vec![Entry { network: "n-1".into(), signed: 1, asked: 1, block, other, closed: None, txs: vec![t] }];
        o.write().unwrap();
        me.address.clone()
    }
    /// A chain of `tip` blocks in which nothing is but `with`, in the block of that height. -> its address, and what was asked
    fn node(tip: i64, with: Option<(i64, Value)>) -> (String, Arc<Mutex<Vec<String>>>) {
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let (url, asks) = (format!("http://{}", l.local_addr().unwrap()), Arc::new(Mutex::new(Vec::new())));
        let seen = asks.clone();
        std::thread::spawn(move || for mut s in l.incoming().flatten() {
            let mut b = [0u8; 4096];
            let n = s.read(&mut b).unwrap_or(0);
            let path = String::from_utf8_lossy(&b[..n]).split(' ').nth(1).unwrap_or("").to_string();
            let hash = |h: i64| format!("{:064x}", h);
            let v = match path.as_str() {
                "/tip" => json!({ "yukseklik": tip, "tepe": hash(tip) }), "/pending" => json!([]), "/confirmed" => json!({ "yukseklik": 0 }),
                p if p.starts_with("/seq/") => json!({ "sira": 1 }),
                p => { let h = p.strip_prefix("/blocks/").and_then(|x| i64::from_str_radix(&x[..64], 16).ok()).unwrap_or(0); json!((0..5).map(|i| json!({ "yukseklik": h - i, "onceki": hash(h - i - 1), "txler": with.iter().filter(|w| w.0 == h - i).map(|w| &w.1).collect::<Vec<_>>() })).collect::<Vec<_>>()) }
            }.to_string();
            seen.lock().unwrap().push(path);
            let _ = s.write_all(format!("HTTP/1.0 200 OK\r\nContent-Length: {}\r\n\r\n{}", v.len(), v).as_bytes());
        });
        (url, asks)
    }
    /// A node is not asked for blocks without an end, and what is looked for in vain is looked for once
    #[test]
    fn the_look_has_an_end() {
        let (dir, h) = handed("end");
        let (url, asks) = node(1000, None);
        let rules = json!({ "stateDepth": 5 });
        // never seen; seen too deep to be looked for; the other one seen there
        for (block, other, left) in [(None, false, Some(State::Lost)), (Some(900), false, None), (Some(900), true, Some(State::Closed(900))), (Some(990), false, Some(State::Lost))] {
            let me = kept(&h, block.map(|b| (b, "a".repeat(64))), other);
            h.top.borrow_mut().clear();
            asks.lock().unwrap().clear();
            let l = h.go_on(&url, &rules, "n-1", &[&me], true, None).unwrap();
            assert_eq!((l.first().map(|x| x.s), l.len()), (left, usize::from(left.is_some())));
            let blocks = || asks.lock().unwrap().iter().filter(|p| p.starts_with("/blocks/")).count();
            assert_eq!(blocks(), 4, "20 blocks, 5 at a time: {block:?}");
            h.go_on(&url, &rules, "n-1", &[&me], true, None).unwrap();
            assert_eq!(blocks(), 4, "not again: {block:?}");
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
    /// `swaps --watch 1` looks every second
    #[test]
    fn a_noted_block_is_looked_for_when_the_chain_has_grown() {
        let (dir, h) = handed("grown");
        let me = kept(&h, Some((998, "a".repeat(64))), false);
        let t = h.load().unwrap()[0].tx().clone();
        let (url, asks) = node(1000, Some((998, t)));
        for _ in 0..3 { assert_eq!(h.go_on(&url, &json!({ "stateDepth": 5 }), "n-1", &[&me], true, None).unwrap()[0].s, State::Block(998)); }
        assert_eq!(asks.lock().unwrap().iter().filter(|p| p.starts_with("/blocks/")).count(), 1);
        std::fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn a_command_that_sends_does_not_wait_for_ever() {
        let (dir, h) = handed("busy");
        let me = kept(&h, None, false);
        let held = h.mine().unwrap();
        for r in [h.go_on("http://127.0.0.1:1", &json!({}), "n-1", &[&me], true, None).map(|_| ()), h.send("http://127.0.0.1:1", "n-1", &me, &[], &[], |_| panic!("nothing is signed")).map(|_| ())] {
            assert_eq!(r, Err("BUSY: another run of this wallet is sending at this moment. Nothing was sent.".into()));
        }
        drop(held);
        std::fs::remove_dir_all(dir).unwrap();
    }
}
