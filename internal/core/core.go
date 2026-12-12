/*
Copyright 2026 U. Cirello (cirello.io and github.com/cirello-io)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
*/

// Package core is the sans-IO decision core of the lock client: every
// decision of one lock session, from acquisition through heartbeats to
// release (docs/spec.md, section 3).
//
// The core does no I/O and reads no clock. The caller passes the current
// monotonic time in milliseconds and a fresh random nonce with every event,
// executes the returned command, and feeds the result back as the next
// event.
//
// The package is written for Goose, which translates it unchanged into the
// Lean the proofs in verification/goose are about: structs passed by value,
// uint64 and bool fields, integer constants for variants, if and switch,
// and direct calls. Optional values are a presence flag next to the value.
// Every time comparison is written in subtraction form (now-t >= d after
// checking now >= t), so no addition can wrap.
package core

// Variants of State.Kind.
const (
	// Idle: no session.
	Idle uint64 = 0
	// Reading: a read is outstanding. Prev (if HasPrev) is the last
	// observation, so the wait timer survives a re-read showing the same
	// version.
	Reading uint64 = 1
	// Waiting: the record is held by someone else; waiting for it to go
	// stale. Prev is the observation being timed.
	Waiting uint64 = 2
	// Writing: an acquiring conditional write (Cur) is outstanding. Pending
	// is an earlier write of this attempt whose outcome was Unknown.
	Writing uint64 = 3
	// Resolving: after Unknown, a read is outstanding to learn the outcome.
	Resolving uint64 = 4
	// Holding: the lock is held at Version, with lease start LeaseStart.
	// Pending is an earlier heartbeat whose outcome was Unknown.
	Holding uint64 = 5
	// Renewing: a heartbeat (Cur) is outstanding. Release records that the
	// caller asked to release meanwhile.
	Renewing uint64 = 6
	// RenewResolving: a heartbeat's outcome was Unknown; a read is
	// outstanding.
	RenewResolving uint64 = 7
	// Releasing: a release write is outstanding. The lock is no longer
	// treated as held.
	Releasing uint64 = 8
)

// Variants of Event.Kind.
const (
	// EvAcquire: the caller asks to acquire, giving up at Deadline, and
	// without waiting for a held lock if NoWait.
	EvAcquire uint64 = 0
	// EvReadDone: a read returned Rec (absent unless Present).
	EvReadDone uint64 = 1
	// EvReadFailed: a read failed transiently or timed out.
	EvReadFailed uint64 = 2
	// EvCasOk: the conditional write was applied.
	EvCasOk uint64 = 3
	// EvCasConflict: the condition failed; Rec is the record as it was
	// (absent unless Present).
	EvCasConflict uint64 = 4
	// EvCasUnknown: the write may or may not have been applied.
	EvCasUnknown uint64 = 5
	// EvWake: a timer the core asked for fired.
	EvWake uint64 = 6
	// EvRenew: the holder's heartbeat is due.
	EvRenew uint64 = 7
	// EvRelease: the caller releases the lock.
	EvRelease uint64 = 8
)

// Variants of Command.Kind.
const (
	CmdNothing uint64 = 0
	// CmdRead: read the record.
	CmdRead uint64 = 1
	// CmdCas: write New if the record's version is Expect (absent unless
	// HasExpect).
	CmdCas uint64 = 2
	// CmdSleepUntil: send EvWake at local time Until.
	CmdSleepUntil uint64 = 3
	// CmdAcquired: the lock is held with fencing token Fence.
	CmdAcquired uint64 = 4
	// CmdNotAcquired: the acquisition gave up.
	CmdNotAcquired uint64 = 5
	// CmdLost: a heartbeat found another owner.
	CmdLost uint64 = 6
	// CmdReleased: the release was sent; Applied if it is known to have
	// been applied.
	CmdReleased uint64 = 7
	// CmdNotReleased: a release waited for an unresolved heartbeat and the
	// lease ran out first. Nothing was written; the lock expires.
	CmdNotReleased uint64 = 8
	// CmdExpired: a heartbeat was unresolved when the lease ran out.
	CmdExpired uint64 = 9
)

// MaxU64 is the largest uint64.
const MaxU64 uint64 = 18446744073709551615

// hasNext reports whether v < MaxU64, so that v+1 does not wrap. (Written
// without the constant: the proofs then need no 64-bit literal.)
func hasNext(v uint64) bool {
	return v+1 != 0
}

// Config is the timing configuration shared by every client of a lock, in
// milliseconds.
type Config struct {
	// Lease is written into the record; a waiter waits this long.
	Lease uint64
	// Hold is how long after its lease start a holder treats the lease as
	// valid (HoldWindow).
	Hold uint64
	// Poll is how often a waiter re-reads the record.
	Poll uint64
}

// Record is the protocol part of the lock item.
type Record struct {
	Owner    uint64
	Fence    uint64
	Version  uint64
	Released bool
	Writer   uint64
}

// Sent is a conditional write this client has sent and not yet resolved.
type Sent struct {
	Nonce uint64
	// At is the local time the request was sent (spec P7).
	At uint64
}

// Observation is what a waiter last saw of the record.
type Observation struct {
	// HasVersion is false when the record was absent.
	HasVersion bool
	Version    uint64
	Released   bool
	// At is the local time the read response arrived (spec P7).
	At uint64
}

// State is one session's state. Kind selects the variant; fields a variant
// does not use are zero.
type State struct {
	Kind       uint64
	Deadline   uint64
	NoWait     bool
	HasPrev    bool
	Prev       Observation
	HasPending bool
	Pending    Sent
	Fence      uint64
	Version    uint64
	LeaseStart uint64
	Cur        Sent
	Release    bool
}

// Event is an input to Step.
type Event struct {
	Kind     uint64
	Deadline uint64
	NoWait   bool
	Present  bool
	Rec      Record
}

// Command is an output of Step.
type Command struct {
	Kind      uint64
	HasExpect bool
	Expect    uint64
	New       Record
	Until     uint64
	Fence     uint64
	Applied   bool
}

// Result is the next state and the command to execute.
type Result struct {
	S State
	C Command
}

func mkIdle() State {
	return State{}
}

func mkReading(deadline uint64, noWait bool, hasPrev bool, prev Observation, hasPending bool, pending Sent) State {
	return State{Kind: Reading, Deadline: deadline, NoWait: noWait, HasPrev: hasPrev, Prev: prev,
		HasPending: hasPending, Pending: pending}
}

func mkWaiting(deadline uint64, noWait bool, obs Observation, hasPending bool, pending Sent) State {
	return State{Kind: Waiting, Deadline: deadline, NoWait: noWait, HasPrev: true, Prev: obs,
		HasPending: hasPending, Pending: pending}
}

func mkWriting(kind uint64, deadline uint64, noWait bool, fence uint64, cur Sent, hasPending bool, pending Sent) State {
	return State{Kind: kind, Deadline: deadline, NoWait: noWait, Fence: fence, Cur: cur,
		HasPending: hasPending, Pending: pending}
}

func mkHolding(fence uint64, version uint64, leaseStart uint64, hasPending bool, pending Sent) State {
	return State{Kind: Holding, Fence: fence, Version: version, LeaseStart: leaseStart,
		HasPending: hasPending, Pending: pending}
}

func mkRenewing(kind uint64, fence uint64, version uint64, leaseStart uint64, cur Sent,
	hasPending bool, pending Sent, release bool) State {
	return State{Kind: kind, Fence: fence, Version: version, LeaseStart: leaseStart, Cur: cur,
		HasPending: hasPending, Pending: pending, Release: release}
}

func mkReleasing() State {
	return State{Kind: Releasing}
}

func cmd(kind uint64) Command {
	return Command{Kind: kind}
}

func cmdCas(hasExpect bool, expect uint64, rec Record) Command {
	return Command{Kind: CmdCas, HasExpect: hasExpect, Expect: expect, New: rec}
}

func res(s State, c Command) Result {
	return Result{S: s, C: c}
}

// writtenBy is true when r names this client, unreleased, and was written
// by s.
func writtenBy(me uint64, r Record, s Sent) bool {
	return r.Owner == me && !r.Released && r.Writer == s.Nonce
}

// ownWrite reports whether one of this attempt's writes (cur, or the pending
// one) produced r, and if so that write's send time (spec 3.4).
func ownWrite(me uint64, r Record, cur Sent, hasPending bool, pending Sent) (bool, uint64) {
	if writtenBy(me, r, cur) {
		return true, cur.At
	}
	if hasPending && writtenBy(me, r, pending) {
		return true, pending.At
	}
	return false, 0
}

// observe turns a read result into an observation, keeping the old timer
// only if the version is unchanged (spec 3.1 step 3).
func observe(present bool, r Record, hasPrev bool, prev Observation, now uint64) Observation {
	hasVersion := false
	version := uint64(0)
	released := true
	if present {
		hasVersion = true
		version = r.Version
		released = r.Released
	}
	at := now
	if hasPrev && prev.HasVersion == hasVersion && prev.Version == version {
		at = prev.At
	}
	return Observation{HasVersion: hasVersion, Version: version, Released: released, At: at}
}

// mayWrite is true once a waiter may write: the lock is free, or the version
// it saw has been unchanged for at least the lease.
func mayWrite(cfg Config, obs Observation, now uint64) bool {
	return obs.Released || (now >= obs.At && now-obs.At >= cfg.Lease)
}

// wakeAt is when a waiter that may not write yet wakes: after one poll to
// re-read the record, when the lease it waits out ends, or at the deadline,
// whichever comes first (spec P9).
func wakeAt(cfg Config, obs Observation, deadline uint64, now uint64) uint64 {
	leaseEnd := deadline
	if obs.At <= deadline && deadline-obs.At >= cfg.Lease {
		leaseEnd = obs.At + cfg.Lease
	}
	if now <= leaseEnd && leaseEnd-now > cfg.Poll {
		return now + cfg.Poll
	}
	return leaseEnd
}

// decide is a waiter's choice at time now: write if allowed, otherwise sleep
// or give up.
func decide(cfg Config, me uint64, deadline uint64, noWait bool, obs Observation,
	hasPending bool, pending Sent, now uint64, nonce uint64) Result {
	if now > deadline {
		return res(mkIdle(), cmd(CmdNotAcquired))
	}
	if mayWrite(cfg, obs, now) {
		v := uint64(1)
		if obs.HasVersion {
			if !hasNext(obs.Version) {
				return res(mkIdle(), cmd(CmdNotAcquired))
			}
			v = obs.Version + 1
		}
		rec := Record{Owner: me, Fence: v, Version: v, Released: false, Writer: nonce}
		cur := Sent{Nonce: nonce, At: now}
		return res(mkWriting(Writing, deadline, noWait, v, cur, hasPending, pending),
			cmdCas(obs.HasVersion, obs.Version, rec))
	}
	if noWait {
		return res(mkIdle(), cmd(CmdNotAcquired))
	}
	c := cmd(CmdSleepUntil)
	c.Until = wakeAt(cfg, obs, deadline, now)
	return res(mkWaiting(deadline, noWait, obs, hasPending, pending), c)
}

func acquired(fence uint64) Command {
	c := cmd(CmdAcquired)
	c.Fence = fence
	return c
}

// hold enters Holding at r's version with lease start at.
func hold(r Record, at uint64) Result {
	return res(mkHolding(r.Fence, r.Version, at, false, Sent{}), acquired(r.Fence))
}

// read issues a read if the deadline allows, otherwise gives up.
func read(deadline uint64, noWait bool, hasPrev bool, prev Observation, hasPending bool,
	pending Sent, now uint64) Result {
	if now > deadline {
		return res(mkIdle(), cmd(CmdNotAcquired))
	}
	return res(mkReading(deadline, noWait, hasPrev, prev, hasPending, pending), cmd(CmdRead))
}

func sessionWrite(me uint64, fence uint64, version uint64, released bool, nonce uint64) Record {
	return Record{Owner: me, Fence: fence, Version: version, Released: released, Writer: nonce}
}

// releaseHeld releases from Holding: stop treating the lock as held, then
// write the release (spec 3.3).
func releaseHeld(me uint64, fence uint64, version uint64, leaseStart uint64,
	hasPending bool, pending Sent, nonce uint64) Result {
	if hasNext(version) {
		return res(mkReleasing(), cmdCas(true, version, sessionWrite(me, fence, version+1, true, nonce)))
	}
	return res(mkHolding(fence, version, leaseStart, hasPending, pending), cmd(CmdNothing))
}

// held: a heartbeat resolved and the lock is still held. A release asked for
// meanwhile is sent now.
func held(me uint64, fence uint64, version uint64, leaseStart uint64, hasPending bool,
	pending Sent, release bool, nonce uint64) Result {
	if release {
		return releaseHeld(me, fence, version, leaseStart, hasPending, pending, nonce)
	}
	return res(mkHolding(fence, version, leaseStart, hasPending, pending), cmd(CmdNothing))
}

// abandon: the lease ran out while a heartbeat was unresolved. End the
// session without writing.
func abandon(release bool) Result {
	if release {
		return res(mkIdle(), cmd(CmdNotReleased))
	}
	return res(mkIdle(), cmd(CmdExpired))
}

// bump is v+1; Renewing is entered only below MaxU64, so the saturating
// case never happens, but writing it out keeps every step total.
func bump(v uint64) uint64 {
	if hasNext(v) {
		return v + 1
	}
	return v
}

func lost() Result {
	return res(mkIdle(), cmd(CmdLost))
}

// IsValid is true while the holder may act on its lease (spec 3.2).
func IsValid(cfg Config, s State, now uint64) bool {
	if s.Kind == Holding || s.Kind == Renewing || s.Kind == RenewResolving {
		return now >= s.LeaseStart && now-s.LeaseStart <= cfg.Hold
	}
	return false
}

// IsHolder is true in the states where this client holds a session.
func IsHolder(s State) bool {
	return s.Kind == Holding || s.Kind == Renewing || s.Kind == RenewResolving
}

func stepHolding(me uint64, s State, ev Event, now uint64, nonce uint64) Result {
	if ev.Kind == EvRenew {
		if hasNext(s.Version) {
			cur := Sent{Nonce: nonce, At: now}
			return res(mkRenewing(Renewing, s.Fence, s.Version, s.LeaseStart, cur, s.HasPending, s.Pending, false),
				cmdCas(true, s.Version, sessionWrite(me, s.Fence, s.Version+1, false, nonce)))
		}
		return res(s, cmd(CmdNothing))
	}
	if ev.Kind == EvRelease {
		return releaseHeld(me, s.Fence, s.Version, s.LeaseStart, s.HasPending, s.Pending, nonce)
	}
	return res(s, cmd(CmdNothing))
}

func stepRenewing(cfg Config, me uint64, s State, ev Event, now uint64, nonce uint64) Result {
	if ev.Kind == EvCasOk {
		return held(me, s.Fence, bump(s.Version), s.Cur.At, s.HasPending, s.Pending, s.Release, nonce)
	}
	if ev.Kind == EvCasConflict {
		r := ev.Rec
		if !ev.Present || r.Fence != s.Fence {
			return lost()
		}
		ok, at := ownWrite(me, r, s.Cur, s.HasPending, s.Pending)
		if ok {
			// Our own heartbeat (or the pending one) landed.
			return held(me, s.Fence, r.Version, at, false, Sent{}, s.Release, nonce)
		}
		if r.Owner == me && !r.Released {
			// A write of this session we no longer track landed. It was
			// sent after the write that produced s.Version, so the old
			// lease start is still conservative.
			return held(me, s.Fence, r.Version, s.LeaseStart, s.HasPending, s.Pending, s.Release, nonce)
		}
		return lost()
	}
	if ev.Kind == EvCasUnknown {
		if !IsValid(cfg, s, now) {
			return abandon(s.Release)
		}
		return res(mkRenewing(RenewResolving, s.Fence, s.Version, s.LeaseStart, s.Cur, s.HasPending, s.Pending, s.Release),
			cmd(CmdRead))
	}
	if ev.Kind == EvRelease {
		return res(mkRenewing(Renewing, s.Fence, s.Version, s.LeaseStart, s.Cur, s.HasPending, s.Pending, true),
			cmd(CmdNothing))
	}
	return res(s, cmd(CmdNothing))
}

func stepRenewResolving(cfg Config, me uint64, s State, ev Event, now uint64, nonce uint64) Result {
	if ev.Kind == EvReadDone {
		r := ev.Rec
		if !ev.Present || r.Owner != me || r.Fence != s.Fence || r.Released {
			return lost()
		}
		if r.Version == s.Version {
			// Not landed yet; it may land later.
			return held(me, s.Fence, s.Version, s.LeaseStart, true, s.Cur, s.Release, nonce)
		}
		ok, at := ownWrite(me, r, s.Cur, s.HasPending, s.Pending)
		if ok {
			return held(me, s.Fence, r.Version, at, false, Sent{}, s.Release, nonce)
		}
		// An untracked write of this session landed; the old lease start
		// is conservative.
		return held(me, s.Fence, r.Version, s.LeaseStart, s.HasPending, s.Pending, s.Release, nonce)
	}
	if ev.Kind == EvReadFailed {
		if !IsValid(cfg, s, now) {
			return abandon(s.Release)
		}
		return res(s, cmd(CmdRead))
	}
	if ev.Kind == EvRelease {
		return res(mkRenewing(RenewResolving, s.Fence, s.Version, s.LeaseStart, s.Cur, s.HasPending, s.Pending, true),
			cmd(CmdNothing))
	}
	return res(s, cmd(CmdNothing))
}

func stepReleasing(s State, ev Event) Result {
	if ev.Kind == EvCasOk {
		c := cmd(CmdReleased)
		c.Applied = true
		return res(mkIdle(), c)
	}
	if ev.Kind == EvCasConflict || ev.Kind == EvCasUnknown {
		return res(mkIdle(), cmd(CmdReleased))
	}
	return res(s, cmd(CmdNothing))
}

func stepReading(cfg Config, me uint64, s State, ev Event, now uint64, nonce uint64) Result {
	if ev.Kind == EvReadDone {
		if ev.Present && s.HasPending && writtenBy(me, ev.Rec, s.Pending) {
			// A poll shows this attempt's pending write, landed late.
			return hold(ev.Rec, s.Pending.At)
		}
		obs := observe(ev.Present, ev.Rec, s.HasPrev, s.Prev, now)
		return decide(cfg, me, s.Deadline, s.NoWait, obs, s.HasPending, s.Pending, now, nonce)
	}
	if ev.Kind == EvReadFailed {
		return read(s.Deadline, s.NoWait, s.HasPrev, s.Prev, s.HasPending, s.Pending, now)
	}
	return res(s, cmd(CmdNothing))
}

func stepWaiting(cfg Config, me uint64, s State, ev Event, now uint64, nonce uint64) Result {
	if ev.Kind == EvWake {
		if mayWrite(cfg, s.Prev, now) || now > s.Deadline {
			return decide(cfg, me, s.Deadline, s.NoWait, s.Prev, s.HasPending, s.Pending, now, nonce)
		}
		// Poll: a changed version restarts the timer.
		return read(s.Deadline, s.NoWait, true, s.Prev, s.HasPending, s.Pending, now)
	}
	return res(s, cmd(CmdNothing))
}

func stepWriting(cfg Config, me uint64, s State, ev Event, now uint64, nonce uint64) Result {
	if ev.Kind == EvCasOk {
		return res(mkHolding(s.Fence, s.Fence, s.Cur.At, false, Sent{}), acquired(s.Fence))
	}
	if ev.Kind == EvCasConflict {
		if ev.Present {
			ok, at := ownWrite(me, ev.Rec, s.Cur, s.HasPending, s.Pending)
			if ok {
				return hold(ev.Rec, at)
			}
		}
		obs := observe(ev.Present, ev.Rec, false, Observation{}, now)
		return decide(cfg, me, s.Deadline, s.NoWait, obs, s.HasPending, s.Pending, now, nonce)
	}
	if ev.Kind == EvCasUnknown {
		if now > s.Deadline {
			return res(mkIdle(), cmd(CmdNotAcquired))
		}
		return res(mkWriting(Resolving, s.Deadline, s.NoWait, s.Fence, s.Cur, s.HasPending, s.Pending), cmd(CmdRead))
	}
	return res(s, cmd(CmdNothing))
}

func stepResolving(cfg Config, me uint64, s State, ev Event, now uint64, nonce uint64) Result {
	if ev.Kind == EvReadDone {
		if ev.Present {
			ok, at := ownWrite(me, ev.Rec, s.Cur, s.HasPending, s.Pending)
			if ok {
				return hold(ev.Rec, at)
			}
		}
		// Not (yet) ours. Cur may still land; keep it as the pending
		// write so a later conflict or poll recognises it.
		obs := observe(ev.Present, ev.Rec, false, Observation{}, now)
		return decide(cfg, me, s.Deadline, s.NoWait, obs, true, s.Cur, now, nonce)
	}
	if ev.Kind == EvReadFailed {
		if now > s.Deadline {
			return res(mkIdle(), cmd(CmdNotAcquired))
		}
		return res(s, cmd(CmdRead))
	}
	return res(s, cmd(CmdNothing))
}

// Step is one transition. now is the current local time in milliseconds
// and nonce a fresh random value, used only if this step sends a write.
func Step(cfg Config, me uint64, s State, ev Event, now uint64, nonce uint64) Result {
	switch s.Kind {
	case Idle:
		if ev.Kind == EvAcquire {
			return read(ev.Deadline, ev.NoWait, false, Observation{}, false, Sent{}, now)
		}
		return res(s, cmd(CmdNothing))
	case Reading:
		return stepReading(cfg, me, s, ev, now, nonce)
	case Waiting:
		return stepWaiting(cfg, me, s, ev, now, nonce)
	case Writing:
		return stepWriting(cfg, me, s, ev, now, nonce)
	case Resolving:
		return stepResolving(cfg, me, s, ev, now, nonce)
	case Holding:
		return stepHolding(me, s, ev, now, nonce)
	case Renewing:
		return stepRenewing(cfg, me, s, ev, now, nonce)
	case RenewResolving:
		return stepRenewResolving(cfg, me, s, ev, now, nonce)
	case Releasing:
		return stepReleasing(s, ev)
	}
	return res(s, cmd(CmdNothing))
}

// MaxLeaseMs bounds the lease, and so the pause bound, so that HoldWindow's
// products fit in a uint64: one hour.
const MaxLeaseMs uint64 = 3600000

// million is 10^6, the ppm scale.
const million uint64 = 1000000

// HoldWindow is the holder's validity window in milliseconds: the largest h
// with
//
//	(h + 1) / (1 - ρ) + δ  <=  (L - 1) / (1 + ρ)
//
// for lease L and pause bound δ in whole milliseconds and ρ = ppm / 10^6
// (spec 3.2). ok is false when no h fits or an argument is out of range
// (lease 0 or above MaxLeaseMs, pause above lease, ppm at least 10^6).
func HoldWindow(lease uint64, pause uint64, ppm uint64) (uint64, bool) {
	if ppm >= million || lease == 0 || lease > MaxLeaseMs || pause > lease {
		return 0, false
	}
	// Both sides multiplied by (1 - ρ)(1 + ρ) 10^12:
	// (h + 1)(M + r)M + δ(M - r)(M + r) <= (L - 1)(M - r)M.
	// Each product is at most 3.6e6 * 10^12 = 3.6e18 < 2^64.
	budget := (lease - 1) * (million - ppm) * million
	pauseCost := pause * ((million - ppm) * (million + ppm))
	if budget < pauseCost {
		return 0, false
	}
	n := (budget - pauseCost) / ((million + ppm) * million)
	if n == 0 {
		return 0, false
	}
	return n - 1, true
}

// HeartbeatFits reports whether heartbeats keep a lease valid without a gap
// (spec section 4): (max(heartbeat, rpc) + rpc) / (1 - ρ) < hold, all in
// milliseconds, each of heartbeat and rpc at most MaxLeaseMs.
func HeartbeatFits(heartbeat uint64, rpc uint64, ppm uint64, hold uint64) bool {
	if ppm >= million || heartbeat > MaxLeaseMs || rpc > MaxLeaseMs || hold > MaxLeaseMs {
		return false
	}
	spacing := heartbeat
	if rpc > heartbeat {
		spacing = rpc
	}
	timers := spacing + rpc
	raw := (timers*million + (million - ppm) - 1) / (million - ppm)
	return raw < hold
}

// ConditionHolds reports whether a conditional write expecting version
// expect (absent unless hasExpect) would apply to the current record
// (absent unless present). A store adapter may report Conflict only when
// this is false (spec 1.3).
func ConditionHolds(hasExpect bool, expect uint64, present bool, current Record) bool {
	if !hasExpect {
		return !present
	}
	return present && current.Version == expect
}

// The store adapter (store.go) reports each request's outcome as one of these
// codes plus, where the store sent a record, that record already decoded.
// ReadEvent and CasEvent turn an outcome into the event the core receives.
// They are fork-only (not in lease-client's core): they carry the obligation
// that the event says what the store said (docs/refinement.md).
const (
	// ReadAbsent: the consistent read found no item.
	ReadAbsent uint64 = 0
	// ReadFound: the consistent read returned an item, decoded into rec.
	ReadFound uint64 = 1
	// ReadError: the read failed or timed out.
	ReadError uint64 = 2

	// PutApplied: PutItem returned success.
	PutApplied uint64 = 0
	// PutCheckFailedNoItem: ConditionalCheckFailed without an ALL_OLD item.
	PutCheckFailedNoItem uint64 = 1
	// PutCheckFailedItem: ConditionalCheckFailed with an ALL_OLD item,
	// decoded into rec.
	PutCheckFailedItem uint64 = 2
	// PutOtherError: any other error; the write may have been applied.
	PutOtherError uint64 = 3
)

// maxWord bounds every numeric attribute of a lock item (2^63-1, so that
// DynamoDB numbers and Go words agree).
const maxWord uint64 = 9223372036854775807

// RecordValid reports whether a decoded record is one the protocol could have
// written: owner, fence and version at least 1, fence at most version, and
// every number at most 2^63-1 (spec P10).
func RecordValid(r Record) bool {
	return r.Owner >= 1 && r.Fence >= 1 && r.Version >= 1 && r.Fence <= r.Version &&
		r.Owner <= maxWord && r.Fence <= maxWord && r.Version <= maxWord && r.Writer <= maxWord
}

// ReadEvent is the event for a consistent read's outcome. rec is the decoded
// item, and meaningful only for ReadFound.
func ReadEvent(outcome uint64, rec Record) Event {
	if outcome == ReadAbsent {
		return Event{Kind: EvReadDone}
	}
	if outcome == ReadFound {
		return Event{Kind: EvReadDone, Present: true, Rec: rec}
	}
	return Event{Kind: EvReadFailed}
}

// CasEvent is the event for a conditional write's outcome. hasExpect and
// expect are the write's condition; rec is the decoded ALL_OLD item, and
// meaningful only for PutCheckFailedItem. A conflict is reported only when
// the condition fails on the record the store returned; a failure whose
// record satisfies the condition is Unknown, not a conflict.
func CasEvent(outcome uint64, hasExpect bool, expect uint64, rec Record) Event {
	if outcome == PutApplied {
		return Event{Kind: EvCasOk}
	}
	if outcome == PutCheckFailedNoItem {
		if !hasExpect {
			// Absent satisfies "absent": the condition did not fail.
			return Event{Kind: EvCasUnknown}
		}
		return Event{Kind: EvCasConflict}
	}
	if outcome == PutCheckFailedItem {
		if ConditionHolds(hasExpect, expect, true, rec) {
			return Event{Kind: EvCasUnknown}
		}
		return Event{Kind: EvCasConflict, Present: true, Rec: rec}
	}
	return Event{Kind: EvCasUnknown}
}

// Fence is the fencing token of the session this client holds, if any.
func Fence(s State) (uint64, bool) {
	if IsHolder(s) {
		return s.Fence, true
	}
	return 0, false
}
