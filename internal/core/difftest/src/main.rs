//! Reads one case per line on stdin and prints lease-client's `step` result
//! in the Go core's flat encoding (see core's difftest_test.go):
//!
//! case:   lease hold poll me | state(17) | event(9) | now nonce
//! result: state(17) | command(11)
//!
//! Every field is a decimal u64; booleans are 0 or 1.

use lock_core::{step, Command, Config, Event, Observation, Record, Sent, State};
use std::io::{self, BufRead, Write};

fn b(x: u64) -> bool {
    x != 0
}
fn u(x: bool) -> u64 {
    x as u64
}

fn rec(f: &[u64]) -> Record {
    Record { owner: f[0], fence: f[1], version: f[2], released: b(f[3]), writer: f[4] }
}

fn sent(f: &[u64]) -> Sent {
    Sent { nonce: f[0], at: f[1] }
}

fn opt_sent(has: u64, f: &[u64]) -> Option<Sent> {
    if b(has) { Some(sent(f)) } else { None }
}

fn obs(f: &[u64]) -> Observation {
    Observation { version: if b(f[0]) { Some(f[1]) } else { None }, released: b(f[2]), at: f[3] }
}

// Flat state: Kind Deadline NoWait HasPrev Prev(HasVersion Version Released At)
// HasPending Pending(Nonce At) Fence Version LeaseStart Cur(Nonce At) Release
fn state(f: &[u64]) -> State {
    let deadline = f[1];
    let prev = if b(f[3]) { Some(obs(&f[4..8])) } else { None };
    let pending = opt_sent(f[8], &f[9..11]);
    let (fence, version, lease_start) = (f[11], f[12], f[13]);
    let cur = sent(&f[14..16]);
    let release = b(f[16]);
    match f[0] {
        0 => State::Idle,
        1 => State::Reading { deadline, prev, pending },
        2 => State::Waiting { deadline, obs: prev.unwrap(), pending },
        3 => State::Writing { deadline, fence, cur, pending },
        4 => State::Resolving { deadline, fence, cur, pending },
        5 => State::Holding { fence, version, lease_start, pending },
        6 => State::Renewing { fence, version, lease_start, cur, pending, release },
        7 => State::RenewResolving { fence, version, lease_start, cur, pending, release },
        8 => State::Releasing,
        k => panic!("bad state kind {k}"),
    }
}

fn put_obs(o: &mut [u64; 17], p: Option<Observation>) {
    if let Some(p) = p {
        o[3] = 1;
        o[4] = u(p.version.is_some());
        o[5] = p.version.unwrap_or(0);
        o[6] = u(p.released);
        o[7] = p.at;
    }
}

fn put_pending(o: &mut [u64; 17], p: Option<Sent>) {
    if let Some(p) = p {
        o[8] = 1;
        o[9] = p.nonce;
        o[10] = p.at;
    }
}

fn flat_state(s: State) -> [u64; 17] {
    let mut o = [0u64; 17];
    match s {
        State::Idle => {}
        State::Reading { deadline, prev, pending } => {
            o[0] = 1;
            o[1] = deadline;
            put_obs(&mut o, prev);
            put_pending(&mut o, pending);
        }
        State::Waiting { deadline, obs, pending } => {
            o[0] = 2;
            o[1] = deadline;
            put_obs(&mut o, Some(obs));
            put_pending(&mut o, pending);
        }
        State::Writing { deadline, fence, cur, pending } | State::Resolving { deadline, fence, cur, pending } => {
            o[0] = if matches!(s, State::Writing { .. }) { 3 } else { 4 };
            o[1] = deadline;
            put_pending(&mut o, pending);
            o[11] = fence;
            o[14] = cur.nonce;
            o[15] = cur.at;
        }
        State::Holding { fence, version, lease_start, pending } => {
            o[0] = 5;
            put_pending(&mut o, pending);
            o[11] = fence;
            o[12] = version;
            o[13] = lease_start;
        }
        State::Renewing { fence, version, lease_start, cur, pending, release }
        | State::RenewResolving { fence, version, lease_start, cur, pending, release } => {
            o[0] = if matches!(s, State::Renewing { .. }) { 6 } else { 7 };
            put_pending(&mut o, pending);
            o[11] = fence;
            o[12] = version;
            o[13] = lease_start;
            o[14] = cur.nonce;
            o[15] = cur.at;
            o[16] = u(release);
        }
        State::Releasing => o[0] = 8,
    }
    o
}

// Flat event: Kind Deadline NoWait Present Rec(Owner Fence Version Released Writer)
fn event(f: &[u64]) -> Event {
    let r = if b(f[3]) { Some(rec(&f[4..9])) } else { None };
    match f[0] {
        0 => Event::Acquire { deadline: f[1] },
        1 => Event::ReadDone(r),
        2 => Event::ReadFailed,
        3 => Event::CasOk,
        4 => Event::CasConflict(r),
        5 => Event::CasUnknown,
        6 => Event::Wake,
        7 => Event::Renew,
        8 => Event::Release,
        k => panic!("bad event kind {k}"),
    }
}

// Flat command: Kind HasExpect Expect New(Owner Fence Version Released Writer) Until Fence Applied
fn flat_cmd(c: Command, applied: bool) -> [u64; 11] {
    let mut o = [0u64; 11];
    match c {
        Command::Nothing => {}
        Command::Read => o[0] = 1,
        Command::Cas { expect, new } => {
            o[0] = 2;
            o[1] = u(expect.is_some());
            o[2] = expect.unwrap_or(0);
            o[3] = new.owner;
            o[4] = new.fence;
            o[5] = new.version;
            o[6] = u(new.released);
            o[7] = new.writer;
        }
        Command::SleepUntil(t) => {
            o[0] = 3;
            o[8] = t;
        }
        Command::Acquired { fence } => {
            o[0] = 4;
            o[9] = fence;
        }
        Command::NotAcquired => o[0] = 5,
        Command::Lost => o[0] = 6,
        Command::Released => {
            o[0] = 7;
            o[10] = u(applied);
        }
        Command::NotReleased => o[0] = 8,
        Command::Expired => o[0] = 9,
    }
    o
}

fn main() {
    let stdin = io::stdin();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let f: Vec<u64> = line.split_whitespace().map(|x| x.parse().unwrap()).collect();
        assert_eq!(f.len(), 4 + 17 + 9 + 2, "bad case: {line}");
        let cfg = Config { lease: f[0], hold: f[1], poll: f[2] };
        let me = f[3];
        let s = state(&f[4..21]);
        let ev = event(&f[21..30]);
        let (now, nonce) = (f[30], f[31]);
        let (s2, c) = step(cfg, me, s, ev, now, nonce);
        // The Go core reports whether a release was applied (Command.Applied);
        // the Rust core does not, so derive it the same way: a CasOk while
        // releasing.
        let applied = matches!(s, State::Releasing) && matches!(ev, Event::CasOk);
        let fs = flat_state(s2);
        let fc = flat_cmd(c, applied);
        let words: Vec<String> = fs.iter().chain(fc.iter()).map(|x| x.to_string()).collect();
        writeln!(out, "{}", words.join(" ")).unwrap();
    }
}
