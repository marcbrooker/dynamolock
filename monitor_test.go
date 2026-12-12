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

package dynamolock

// The model monitor (docs/simulation.md, "Model monitor"): replays a
// simulation run of the real driver and core through the Veil protocol
// model's own transitions, checking that every step is one the model
// allows. It tests the hypotheses the refinement rests on (docs/refinement.md
// when it exists): the events the core sees are what the store did, the
// core's clock is the model's time, nonces are fresh.
//
//	scripts/build-veil-oracle.sh
//	DYNAMOLOCK_MONITOR=1 go test -run TestModelMonitor .
//
// The run keeps one model state, with one model client per simulated client
// slot, and drives it through the run's trace:
//
//   - a core step of slot c is matched by zero, one or two of c's model
//     actions (monitorCandidates). Before the step the core state and c's
//     model fields must be related by `rCheck`, and the event must be what
//     the model's response slots hold (`eCheck`); after it `rCheck` must
//     relate the new states and the model must have sent what the core's
//     command asks for (`cmdCheck`);
//   - the store executing a request is the model's storeApply, applyZombie,
//     sdkRetry or storeRead, and the model's lock record must equal the
//     store's before and after;
//   - a killed client is the model's crash; simulated time is its tick.
//
// rCheck, eCheck and cmdCheck here are a hand transcription of R, E and CmdR
// in verification/refinement/DynamoLockRefinement/Relation.lean.
// scripts/check-monitor-relation.sh checks them against the Lean
// definitions on samples (monitor_relation_test.go).
//
// A replay stops at the first event it cannot match. A divergence is a step
// the model does not allow under the hypotheses: a bug in the core, the
// driver or the simulated store, or a broken hypothesis. An outside-model
// stop is environment behaviour the model's environment cannot produce, such
// as a write landing after the model has forgotten it (the model keeps one
// zombie write per client).

import (
	"fmt"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"cirello.io/dynamolock/v5/internal/core"
	"cirello.io/dynamolock/v5/internal/sim"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
)

// ---------------------------------------------------------------- the trace

type monKind int

const (
	monStep   monKind = iota // a core step
	monRead                  // the store executed a GetItem
	monReply                 // a GetItem's answer reached its caller
	monWrite                 // the store executed a lock-table PutItem
	monFenced                // the store executed a fenced write
	monCrash                 // a client was killed
)

type monEvent struct {
	kind monKind
	at   time.Duration // since the run's start
	slot int
	inc  int // incarnation of the slot's client

	// monStep
	now       uint64 // the core's clock
	s, s2     core.State
	ev        core.Event
	cmd       core.Command
	nonceUsed uint64

	// store events
	req     uint64
	attempt int
	before  *core.Record // the record before (nil: absent)
	after   *core.Record // the record after
	item    core.Record  // monWrite: the record written
	applied bool
	fence   uint64 // monFenced
}

// monRecorder collects the trace of one run. Events are appended in the
// order the store executes them or the cores step; the recorder's mutex
// orders them.
type monRecorder struct {
	mu     sync.Mutex
	start  time.Time
	events []monEvent
}

// attach starts recording the store's events. start is the run's start.
func (m *monRecorder) attach(store *sim.Store, start time.Time) {
	m.start = start
	store.Trace = func(e sim.Event) {
		slot, _ := e.Tag.(int)
		me := monEvent{slot: slot, req: e.Req, attempt: e.Attempt, at: e.At.Sub(start)}
		switch e.Kind {
		case sim.EvRead:
			me.kind = monRead
			me.after = monDecode(e.After)
		case sim.EvReply:
			me.kind = monReply
		case sim.EvWrite:
			me.kind = monWrite
			me.before, me.after = monDecode(e.Before), monDecode(e.After)
			me.item = *monDecode(e.Item)
			me.applied = e.Applied
		case sim.EvFenced:
			me.kind = monFenced
			me.applied, me.fence = e.Applied, e.Fence
		}
		m.mu.Lock()
		m.events = append(m.events, me)
		m.mu.Unlock()
	}
}

// origin is a clock origin for a new client: now, rounded down to a whole
// millisecond since the start, so that a client's clock in milliseconds
// differs from the run's by a constant.
func (m *monRecorder) origin() time.Time {
	return m.start.Add(time.Since(m.start).Truncate(time.Millisecond))
}

func (m *monRecorder) stepHook(slot, inc int) func(uint64, core.State, core.Event, uint64, uint64, core.Result) {
	return func(_ uint64, s core.State, ev core.Event, now, nonce uint64, r core.Result) {
		e := monEvent{kind: monStep, at: time.Since(m.start), slot: slot, inc: inc, now: now,
			s: s, ev: ev, s2: r.S, cmd: r.C, nonceUsed: nonce}
		m.mu.Lock()
		m.events = append(m.events, e)
		m.mu.Unlock()
	}
}

// crash records that the client of slot, incarnation inc, was killed.
func (m *monRecorder) crash(slot, inc int) {
	e := monEvent{kind: monCrash, at: time.Since(m.start), slot: slot, inc: inc}
	m.mu.Lock()
	m.events = append(m.events, e)
	m.mu.Unlock()
}

// monDecode reads the protocol record out of a lock item (store.go's
// encoding). It returns nil for an absent item.
func monDecode(m map[string]types.AttributeValue) *core.Record {
	if m == nil {
		return nil
	}
	n := func(name string) uint64 {
		if v, ok := m[name].(*types.AttributeValueMemberN); ok {
			x, _ := strconv.ParseUint(v.Value, 10, 64)
			return x
		}
		return 0
	}
	rel, _ := m[attrReleased].(*types.AttributeValueMemberBOOL)
	return &core.Record{Owner: n(attrOwnerID), Fence: n(attrFence), Version: n(attrVersion),
		Released: rel != nil && rel.Value, Writer: n(attrWriter)}
}

// ---------------------------------------------------------------- the relations

// monChecker records the first failed requirement.
type monChecker struct{ err error }

func (c *monChecker) req(ok bool, format string, args ...any) {
	if !ok && c.err == nil {
		c.err = fmt.Errorf(format, args...)
	}
}

// monTx translates the run's values to the model's: nonces are renamed (the
// model numbers writes 1, 2, 3, ... in the order they are sent), and owner o
// is model client o-1.
type monTx struct {
	nonces map[uint64]uint64
}

func (t *monTx) nonce(n uint64) (uint64, error) {
	m, ok := t.nonces[n]
	if !ok {
		return 0, fmt.Errorf("nonce %d was never sent by a core step", n)
	}
	return m, nil
}

func monClient(owner uint64) (int, error) {
	if owner < 1 || owner > monClients {
		return 0, fmt.Errorf("owner %d is not a model client", owner)
	}
	return int(owner - 1), nil
}

func verN(has bool, v uint64) uint64 {
	if has {
		return v
	}
	return 0
}

func obsR(c *monChecker, has bool, o core.Observation, v *modelClient, off uint64) {
	if !has {
		c.req(!v.obsValid, "core has no observation, model has one")
		return
	}
	c.req(v.obsValid, "core has an observation, model has none")
	c.req(v.obsVer == verN(o.HasVersion, o.Version), "observed version: core %v %d, model %d", o.HasVersion, o.Version, v.obsVer)
	c.req(v.obsRel == o.Released, "observed released: core %v, model %v", o.Released, v.obsRel)
	c.req(v.obsTime == o.At+off, "observation time: core %d (model time %d), model %d", o.At, o.At+off, v.obsTime)
}

func pendR(c *monChecker, has bool, p core.Sent, v *modelClient, off uint64, tx *monTx) {
	if !has {
		c.req(!v.pendValid, "core has no pending write, model has one")
		return
	}
	c.req(v.pendValid, "core has a pending write, model has none")
	n, err := tx.nonce(p.Nonce)
	c.req(err == nil, "pending: %v", err)
	c.req(v.pendNonce == n, "pending nonce: core %d (model %d), model %d", p.Nonce, n, v.pendNonce)
	c.req(v.pendSend == p.At+off, "pending send time: core %d (model time %d), model %d", p.At, p.At+off, v.pendSend)
}

func curR(c *monChecker, cur core.Sent, v *modelClient, off uint64, tx *monTx) {
	n, err := tx.nonce(cur.Nonce)
	c.req(err == nil, "request: %v", err)
	c.req(v.rqSend == cur.At+off, "request send time: core %d (model time %d), model %d", cur.At, cur.At+off, v.rqSend)
	c.req(v.rqNonce == n, "request nonce: core %d (model %d), model %d", cur.Nonce, n, v.rqNonce)
}

func heldR(c *monChecker, s core.State, v *modelClient, off uint64) {
	c.req(v.phase == "holding", "phase: core holds, model %s", v.phase)
	c.req(v.holds, "model does not hold")
	c.req(v.myFence == s.Fence, "fence: core %d, model %d", s.Fence, v.myFence)
	c.req(v.myVer == s.Version, "version: core %d, model %d", s.Version, v.myVer)
	c.req(v.stamp == s.LeaseStart+off, "lease start: core %d (model time %d), model %d", s.LeaseStart, s.LeaseStart+off, v.stamp)
}

// rCheck is the relation between a core state and one model client: the two
// describe the same client.
func rCheck(s core.State, v *modelClient, off uint64, tx *monTx) error {
	c := &monChecker{}
	switch s.Kind {
	case core.Idle:
		c.req(v.phase == "idle", "phase: core Idle, model %s", v.phase)
		c.req(v.rq == "empty", "request slot: core Idle, model %s", v.rq)
		c.req(v.rd == "empty", "read slot: core Idle, model %s", v.rd)
		c.req(!v.obsValid, "core Idle, model has an observation")
		c.req(!v.pendValid, "core Idle, model has a pending write")
		c.req(!v.holds, "core Idle, model holds")
	case core.Reading:
		c.req(v.phase == "reading", "phase: core Reading, model %s", v.phase)
		c.req(v.rq == "empty", "request slot: core Reading, model %s", v.rq)
		c.req(v.rd != "empty", "read slot: core Reading, model empty")
		obsR(c, s.HasPrev, s.Prev, v, off)
		pendR(c, s.HasPending, s.Pending, v, off, tx)
		c.req(!v.holds, "core Reading, model holds")
	case core.Waiting:
		c.req(v.phase == "waiting", "phase: core Waiting, model %s", v.phase)
		c.req(v.rq == "empty", "request slot: core Waiting, model %s", v.rq)
		c.req(v.rd == "empty", "read slot: core Waiting, model %s", v.rd)
		obsR(c, true, s.Prev, v, off)
		pendR(c, s.HasPending, s.Pending, v, off, tx)
		c.req(!v.holds, "core Waiting, model holds")
	case core.Writing:
		c.req(v.phase == "acquiring", "phase: core Writing, model %s", v.phase)
		c.req(v.rq != "empty", "request slot: core Writing, model empty")
		c.req(v.rd == "empty", "read slot: core Writing, model %s", v.rd)
		c.req(v.rqExpect+1 == s.Fence, "expected version: core fence %d, model expects %d", s.Fence, v.rqExpect)
		c.req(v.rqFence == s.Fence, "request fence: core %d, model %d", s.Fence, v.rqFence)
		curR(c, s.Cur, v, off, tx)
		c.req(!v.obsValid, "core Writing, model has an observation")
		pendR(c, s.HasPending, s.Pending, v, off, tx)
		c.req(!v.holds, "core Writing, model holds")
	case core.Resolving:
		c.req(v.phase == "acquiring", "phase: core Resolving, model %s", v.phase)
		c.req(v.rq == "empty", "request slot: core Resolving, model %s", v.rq)
		c.req(v.rd != "empty", "read slot: core Resolving, model empty")
		c.req(v.rqFence == s.Fence, "request fence: core %d, model %d", s.Fence, v.rqFence)
		curR(c, s.Cur, v, off, tx)
		c.req(!v.obsValid, "core Resolving, model has an observation")
		pendR(c, s.HasPending, s.Pending, v, off, tx)
		c.req(!v.holds, "core Resolving, model holds")
	case core.Holding:
		heldR(c, s, v, off)
		c.req(v.rq == "empty", "request slot: core Holding, model %s", v.rq)
		c.req(v.rd == "empty", "read slot: core Holding, model %s", v.rd)
		c.req(!v.obsValid, "core Holding, model has an observation")
		pendR(c, s.HasPending, s.Pending, v, off, tx)
	case core.Renewing:
		heldR(c, s, v, off)
		c.req(v.rq != "empty", "request slot: core Renewing, model empty")
		c.req(v.rd == "empty", "read slot: core Renewing, model %s", v.rd)
		c.req(v.rqExpect == s.Version, "expected version: core %d, model %d", s.Version, v.rqExpect)
		curR(c, s.Cur, v, off, tx)
		c.req(!v.obsValid, "core Renewing, model has an observation")
		pendR(c, s.HasPending, s.Pending, v, off, tx)
	case core.RenewResolving:
		heldR(c, s, v, off)
		c.req(v.rq == "empty", "request slot: core RenewResolving, model %s", v.rq)
		c.req(v.rd != "empty", "read slot: core RenewResolving, model empty")
		curR(c, s.Cur, v, off, tx)
		c.req(!v.obsValid, "core RenewResolving, model has an observation")
		pendR(c, s.HasPending, s.Pending, v, off, tx)
	case core.Releasing:
		c.req(v.phase == "releasing", "phase: core Releasing, model %s", v.phase)
		c.req(v.rq != "empty", "request slot: core Releasing, model empty")
		c.req(v.rd == "empty", "read slot: core Releasing, model %s", v.rd)
		c.req(!v.holds, "core Releasing, model holds")
		c.req(!v.obsValid, "core Releasing, model has an observation")
		c.req(!v.pendValid, "core Releasing, model has a pending write")
	default:
		c.req(false, "unknown core state kind %d", s.Kind)
	}
	return c.err
}

// recR: a response slot holds the record r (absent unless present), as the
// client with owner id me sees it.
func recR(c *monChecker, me uint64, present bool, r core.Record, mine bool, fence, ver uint64, rel bool, writer uint64, tx *monTx) {
	if !present {
		c.req(ver == 0 && rel, "core saw no record, model saw version %d, released %v", ver, rel)
		return
	}
	n, err := tx.nonce(r.Writer)
	c.req(err == nil, "record: %v", err)
	c.req(mine == (r.Owner == me), "owner: core saw %d, model mine = %v", r.Owner, mine)
	c.req(fence == r.Fence, "fence: core saw %d, model %d", r.Fence, fence)
	c.req(ver == r.Version, "version: core saw %d, model %d", r.Version, ver)
	c.req(rel == r.Released, "released: core saw %v, model %v", r.Released, rel)
	c.req(writer == n, "writer: core saw %d (model %d), model %d", r.Writer, n, writer)
}

// eCheck: the event is what the model's response slots hold.
func eCheck(me uint64, ev core.Event, v *modelClient, tx *monTx) error {
	c := &monChecker{}
	switch ev.Kind {
	case core.EvReadDone:
		c.req(v.rd == "answered", "ReadDone, but the model's read is %s", v.rd)
		recR(c, me, ev.Present, ev.Rec, v.rdMine, v.rdFence, v.rdVer, v.rdRel, v.rdWriter, tx)
	case core.EvReadFailed:
		c.req(v.rd != "empty", "ReadFailed, but the model has no read")
	case core.EvCasOk:
		c.req(v.rq == "answered", "CasOk, but the model's write is %s", v.rq)
		c.req(v.rsOk, "CasOk, but the model's write failed its condition")
	case core.EvCasConflict:
		c.req(v.rq == "answered", "CasConflict, but the model's write is %s", v.rq)
		c.req(!v.rsOk, "CasConflict, but the model's write succeeded")
		recR(c, me, ev.Present, ev.Rec, v.rsMine, v.rsFence, v.rsVer, v.rsRel, v.rsWriter, tx)
	}
	return c.err
}

// cmdCheck: the model client sent what the command asks for, at model time
// now.
func cmdCheck(cmd core.Command, v *modelClient, now uint64, tx *monTx) error {
	c := &monChecker{}
	switch cmd.Kind {
	case core.CmdRead:
		c.req(v.rd == "inflight", "Read, but the model's read is %s", v.rd)
		c.req(v.rdSend == now, "Read at %d, model sent at %d", now, v.rdSend)
	case core.CmdCas:
		n, err := tx.nonce(cmd.New.Writer)
		c.req(err == nil, "Cas: %v", err)
		c.req(v.rq == "inflight", "Cas, but the model's write is %s", v.rq)
		c.req(v.rqExpect == verN(cmd.HasExpect, cmd.Expect), "Cas expects %v %d, model %d", cmd.HasExpect, cmd.Expect, v.rqExpect)
		c.req(v.rqFence == cmd.New.Fence, "Cas fence %d, model %d", cmd.New.Fence, v.rqFence)
		c.req(v.rqNonce == n, "Cas nonce %d (model %d), model %d", cmd.New.Writer, n, v.rqNonce)
		c.req(v.rqSend == now, "Cas at %d, model sent at %d", now, v.rqSend)
	case core.CmdAcquired:
		c.req(v.holds && v.myFence == cmd.Fence, "Acquired fence %d, model holds %v fence %d", cmd.Fence, v.holds, v.myFence)
	case core.CmdNotAcquired, core.CmdLost, core.CmdReleased, core.CmdNotReleased, core.CmdExpired:
		c.req(v.phase == "idle", "command %d, model phase %s", cmd.Kind, v.phase)
	}
	return c.err
}

// storeCheck: the model's lock record is the store's.
func storeCheck(m *model, r *core.Record, tx *monTx) error {
	c := &monChecker{}
	if r == nil {
		c.req(m.sVer == 0 && m.sRel, "store has no record, model has version %d released %v", m.sVer, m.sRel)
		return c.err
	}
	n, err := tx.nonce(r.Writer)
	c.req(err == nil, "store record: %v", err)
	owner, oerr := monClient(r.Owner)
	c.req(oerr == nil, "store record: %v", oerr)
	c.req(m.sVer == r.Version, "store version %d, model %d", r.Version, m.sVer)
	c.req(m.sFence == r.Fence, "store fence %d, model %d", r.Fence, m.sFence)
	c.req(m.sRel == r.Released, "store released %v, model %v", r.Released, m.sRel)
	c.req(m.sOwner == owner, "store owner %d, model client %d", r.Owner, m.sOwner)
	c.req(m.sWriter == n, "store writer %d (model %d), model %d", r.Writer, n, m.sWriter)
	return c.err
}

// monitorCandidates are the model action sequences that can match a core
// step from s on ev (docs/refinement.md, "How the steps correspond"). The
// step's result picks one.
func monitorCandidates(s core.State, ev core.Event) [][]string {
	switch s.Kind {
	case core.Idle:
		if ev.Kind == core.EvAcquire {
			return [][]string{{"startAcquire"}, {}}
		}
	case core.Reading:
		switch ev.Kind {
		case core.EvReadDone:
			return [][]string{{"recvAcquireRead"}, {"recvAcquireRead", "sendAcquire"}, {"recvAcquireRead", "giveUp"}}
		case core.EvReadFailed:
			return [][]string{{"retryRead"}, {"giveUp"}}
		}
	case core.Resolving:
		switch ev.Kind {
		case core.EvReadDone:
			return [][]string{{"recvAcquireResolve"}, {"recvAcquireResolve", "sendAcquire"}, {"recvAcquireResolve", "giveUp"}}
		case core.EvReadFailed:
			return [][]string{{"retryRead"}, {"giveUp"}}
		}
	case core.Waiting:
		if ev.Kind == core.EvWake {
			return [][]string{{"sendAcquire"}, {"giveUp"}, {"poll"}, {}}
		}
	case core.Writing:
		switch ev.Kind {
		case core.EvCasOk:
			return [][]string{{"recvAcquire"}}
		case core.EvCasConflict:
			return [][]string{{"recvAcquire"}, {"recvAcquire", "sendAcquire"}, {"recvAcquire", "giveUp"}}
		case core.EvCasUnknown:
			return [][]string{{"acquireTimeout"}, {"giveUp"}}
		}
	case core.Holding:
		switch ev.Kind {
		case core.EvRenew:
			return [][]string{{"sendHeartbeat"}, {}}
		case core.EvRelease:
			return [][]string{{"sendRelease"}, {}}
		}
	case core.Renewing:
		switch ev.Kind {
		case core.EvCasOk, core.EvCasConflict:
			return [][]string{{"recvHeartbeat"}, {"recvHeartbeat", "sendRelease"}}
		case core.EvCasUnknown:
			return [][]string{{"heartbeatTimeout"}, {"crash"}}
		}
	case core.RenewResolving:
		switch ev.Kind {
		case core.EvReadDone:
			return [][]string{{"recvHeartbeatResolve"}, {"recvHeartbeatResolve", "sendRelease"}}
		case core.EvReadFailed:
			return [][]string{{"retryRead"}, {"crash"}}
		}
	case core.Releasing:
		switch ev.Kind {
		case core.EvCasOk, core.EvCasConflict, core.EvCasUnknown:
			return [][]string{{"finishRelease"}}
		}
	}
	return [][]string{{}}
}

// ---------------------------------------------------------------- the replay

type monStop int

const (
	monNoStop monStop = iota
	// monDivergence: the run did something the model does not allow.
	monDivergence
	// monOutside: the run's environment did something the model's cannot.
	monOutside
)

// monReport is one replay's result.
type monReport struct {
	events, replayed int
	coreSteps        int
	ambiguous        int
	ticks            uint64
	actions          map[string]int
	// Reads the store executed whose answer never reached its caller: no
	// model action.
	undeliveredReads int
	// Writes the model no longer tracks that landed and failed their
	// condition, so changed nothing: skipped.
	untrackedRejected int
	// Steps of a client after it was killed: it can send nothing that lands.
	deadSteps int
	// Crashes inferred when a session started from a core that was not idle.
	lateCrashes int
	// Fenced writes the store applied (replayed as fencedWrite), those
	// applied after their session had ended in the model, and those it
	// rejected (nothing to replay).
	fencedReplayed, fencedAfterSession, fencedRejected int
	// Model states in which two clients' leases were valid by the model's
	// own predicate, and the model's other ghost flags (by property name).
	mutexViolations int
	flags           []string
	samples         []string // relation samples (monitor_relation_test.go)

	stop     monStop
	stopIdx  int
	stopAt   time.Duration
	stopWhat string
	stopWhy  string // a category for outside-model stops
	stopEv   string
}

type monReplay struct {
	o       *oracle
	m       model
	tx      monTx
	hold    uint64
	core    [monClients]core.State
	offsets map[[2]int]uint64
	offset  [monClients]uint64
	dead    [monClients]int // highest killed incarnation of each slot
	deliver map[[2]uint64]bool
	idx     int
	r       *monReport
	smp     *monSamples // nil unless DYNAMOLOCK_RELATION_SAMPLES is set
}

type monOutcome struct {
	stop monStop
	why  string // outside-model category
	msg  string
}

func monLabels(names []string, c int) []string {
	out := make([]string, len(names))
	for i, n := range names {
		out[i] = fmt.Sprintf("%s %d", n, c)
	}
	return out
}

func (p *monReplay) act(name string, c int) error {
	rep, err := p.o.run(monLabels([]string{name}, c))
	if err != nil {
		return err
	}
	if rep.failed {
		return fmt.Errorf("model action %s %d: %s", name, c, rep.why)
	}
	p.m = rep.m
	p.r.actions[name]++
	return nil
}

func (p *monReplay) advance(at time.Duration) *monOutcome {
	t := uint64(at.Milliseconds())
	if t < p.m.now {
		return &monOutcome{stop: monDivergence, msg: fmt.Sprintf("time went back from %d to %d", p.m.now, t)}
	}
	if t > p.m.now {
		k := t - p.m.now
		rep, err := p.o.tick(k)
		if err != nil {
			return &monOutcome{stop: monDivergence, msg: err.Error()}
		}
		if rep.failed {
			return &monOutcome{stop: monDivergence, msg: "tick: " + rep.why}
		}
		p.m = rep.m
		p.r.ticks += k
	}
	return nil
}

func div(format string, args ...any) *monOutcome {
	return &monOutcome{stop: monDivergence, msg: fmt.Sprintf(format, args...)}
}

func outside(why, format string, args ...any) *monOutcome {
	return &monOutcome{stop: monOutside, why: why, msg: fmt.Sprintf(format, args...)}
}

func (p *monReplay) step(e *monEvent) *monOutcome {
	c := e.slot
	owner := uint64(c) + 1
	if e.inc <= p.dead[c] {
		// A client that was killed keeps running until its caller notices;
		// nothing it sends lands (the simulated connection is dead).
		p.r.deadSteps++
		return nil
	}
	t := uint64(e.at.Milliseconds())
	// One clock: local time plus a fixed offset per incarnation.
	key := [2]int{c, e.inc}
	off, ok := p.offsets[key]
	if !ok {
		off = t - min(t, e.now)
		p.offsets[key] = off
	}
	if e.now+off != t {
		return outside("clock", "client %d's clock moved against real time (local %d, offset %d, real %d); the model has one clock", c, e.now, off, t)
	}
	p.offset[c] = off
	// The step continues the client's session, or starts a new one.
	if e.s != p.core[c] {
		if e.s.Kind == core.Idle && e.ev.Kind == core.EvAcquire {
			if p.m.clients[c].phase != "idle" {
				if err := p.act("crash", c); err != nil {
					return div("%v", err)
				}
			}
			p.r.lateCrashes++
			p.core[c] = core.State{}
		} else {
			return div("the core stepped from %+v, but its last state was %+v", e.s, p.core[c])
		}
	}
	v := &p.m.clients[c]
	p.smp.r(e.s, v, off, &p.tx)
	p.smp.e(owner, e.ev, v, &p.tx)
	if err := rCheck(e.s, v, off, &p.tx); err != nil {
		return div("before the step, R: %v", err)
	}
	if err := eCheck(owner, e.ev, v, &p.tx); err != nil {
		return div("E: %v", err)
	}
	// The write this step sends gets the model's next nonce.
	if e.cmd.Kind == core.CmdCas {
		w := e.cmd.New.Writer
		if _, dup := p.tx.nonces[w]; dup {
			return div("nonce %d sent twice", w)
		}
		p.tx.nonces[w] = p.m.nonceCtr
	}
	type match struct {
		cand []string
		m    model
	}
	var matched []match
	var why []string
	for _, cand := range monitorCandidates(e.s, e.ev) {
		m2 := p.m
		if len(cand) > 0 {
			rep, err := p.o.peek(monLabels(cand, c))
			if err != nil {
				return div("%v", err)
			}
			if rep.failed {
				why = append(why, fmt.Sprintf("%v: %s %s", cand, cand[rep.index], rep.why))
				continue
			}
			m2 = rep.m
		}
		v2 := &m2.clients[c]
		p.smp.r(e.s2, v2, off, &p.tx)
		p.smp.c(t, e.cmd, v2, &p.tx)
		err := rCheck(e.s2, v2, off, &p.tx)
		if err != nil {
			err = fmt.Errorf("R after: %w", err)
		} else if err = cmdCheck(e.cmd, v2, t, &p.tx); err != nil {
			err = fmt.Errorf("CmdR: %w", err)
		} else if m2.now != p.m.now {
			err = fmt.Errorf("time moved")
		}
		if err != nil {
			why = append(why, fmt.Sprintf("%v: %v", cand, err))
			continue
		}
		matched = append(matched, match{cand, m2})
	}
	if len(matched) == 0 {
		return div("no model step matches; tried %s", strings.Join(why, "; "))
	}
	if len(matched) > 1 && slices.ContainsFunc(matched, func(x match) bool { return x.m != matched[0].m }) {
		p.r.ambiguous++
	}
	cand := matched[0].cand
	if len(cand) > 0 {
		rep, err := p.o.run(monLabels(cand, c))
		if err != nil {
			return div("%v", err)
		}
		if rep.failed {
			return div("committing %v: %s", cand, rep.why)
		}
		p.m = rep.m
		for _, n := range cand {
			p.r.actions[n]++
		}
	}
	p.core[c] = e.s2
	p.r.coreSteps++
	return nil
}

func (p *monReplay) store(e *monEvent) (*monOutcome, error) {
	c := e.slot
	switch e.kind {
	case monRead:
		if err := storeCheck(&p.m, e.after, &p.tx); err != nil {
			return nil, fmt.Errorf("before the read: %w", err)
		}
		if !p.deliver[[2]uint64{e.req, uint64(e.attempt)}] || p.m.clients[c].rd != "inflight" {
			// The caller never saw this answer (or its client was killed
			// before the read landed): no model action.
			p.r.undeliveredReads++
			return nil, nil
		}
		return nil, p.act("storeRead", c)
	case monWrite:
		if err := storeCheck(&p.m, e.before, &p.tx); err != nil {
			return nil, fmt.Errorf("before the write: %w", err)
		}
		n, err := p.tx.nonce(e.item.Writer)
		if err != nil {
			return nil, err
		}
		v := &p.m.clients[c]
		switch {
		case e.attempt == 2:
			// The SDK's second execution of a request: the model's sdkRetry,
			// which turns an applied write's answer into a failure against
			// its own write. Anything else it can only repeat a failure.
			if v.rq == "answered" && v.rqNonce == n && v.rsOk {
				if err := p.act("sdkRetry", c); err != nil {
					return nil, err
				}
				if p.m.clients[c].rsOk != e.applied {
					return nil, fmt.Errorf("the store's repeated write %s but the model's %s", appliedStr(e.applied), appliedStr(p.m.clients[c].rsOk))
				}
			} else if e.applied {
				return outside("duplicate", "the repeated write %d by client %d applied; the model has no applied write to repeat (request %s nonce %d, ok %v)", n, c, v.rq, v.rqNonce, v.rsOk), nil
			} else if v.rq == "answered" && v.rqNonce == n && !v.rsOk &&
				(v.rsVer != after(e).Version || v.rsFence != after(e).Fence || v.rsRel != after(e).Released) {
				return outside("duplicate", "the repeated write %d by client %d failed against a newer record than its first answer", n, c), nil
			} else {
				p.r.untrackedRejected++
			}
		case v.rq == "inflight" && v.rqNonce == n:
			if err := p.act("storeApply", c); err != nil {
				return nil, err
			}
			if ok := p.m.clients[c].rsOk; ok != e.applied {
				return nil, fmt.Errorf("the store's write %s but the model's %s", appliedStr(e.applied), appliedStr(ok))
			}
		case v.zb && v.zbNonce == n:
			if err := p.act("applyZombie", c); err != nil {
				return nil, err
			}
		case e.applied:
			return outside("lost zombie", "write %d by client %d landed, but the model no longer has it in flight (request %s nonce %d, zombie %v nonce %d)", n, c, v.rq, v.rqNonce, v.zb, v.zbNonce), nil
		default:
			p.r.untrackedRejected++
		}
		if err := storeCheck(&p.m, e.after, &p.tx); err != nil {
			return nil, fmt.Errorf("after the write: %w", err)
		}
	case monFenced:
		// A rejected fenced write changes nothing, and is no model step:
		// fencedWrite takes the fence from the store, so it would commit a
		// write the store rejected for its fence.
		if !e.applied {
			p.r.fencedRejected++
			return nil, nil
		}
		v := &p.m.clients[c]
		if !(v.holds && v.myFence == e.fence) {
			p.r.fencedAfterSession++
		}
		if err := p.act("fencedWrite", c); err != nil {
			return nil, err
		}
		if p.m.resFence != e.fence {
			return nil, fmt.Errorf("fenced write %d applied, but the model's resource fence is %d", e.fence, p.m.resFence)
		}
		p.r.fencedReplayed++
	case monCrash:
		if e.inc > p.dead[c] {
			p.dead[c] = e.inc
		}
		if p.m.clients[c].phase != "idle" {
			if err := p.act("crash", c); err != nil {
				return nil, err
			}
		}
		p.core[c] = core.State{}
	}
	return nil, nil
}

func after(e *monEvent) core.Record {
	if e.after == nil {
		return core.Record{}
	}
	return *e.after
}

func appliedStr(b bool) string {
	if b {
		return "applied"
	}
	return "failed"
}

// check runs after every event: R still relates every client (the
// environment changed none of the fields it reads), and the model's own
// properties.
func (p *monReplay) check() *monOutcome {
	for c := range monClients {
		if err := rCheck(p.core[c], &p.m.clients[c], p.offset[c], &p.tx); err != nil {
			return div("R for client %d after the event: %v", c, err)
		}
	}
	valid := 0
	for i := range p.m.clients {
		v := &p.m.clients[i]
		if v.holds && p.m.now <= v.stamp+p.hold {
			valid++
		}
	}
	if valid > 1 {
		p.r.mutexViolations++
	}
	for _, f := range []struct {
		name string
		set  bool
	}{{"fence_monotonic (P2)", p.m.fenceDecr}, {"fenced_ordered (P3)", p.m.resBad}, {"no_spurious_loss (P5)", p.m.lostWrongly}} {
		if f.set && !slices.ContainsFunc(p.r.flags, func(s string) bool { return strings.HasPrefix(s, f.name) }) {
			p.r.flags = append(p.r.flags, fmt.Sprintf("%s at event %d", f.name, p.idx))
		}
	}
	return nil
}

// monitorRun replays events through a fresh oracle.
func monitorRun(path string, events []monEvent, hold, lease uint64) (*monReport, error) {
	o, err := startOracle(path)
	if err != nil {
		return nil, fmt.Errorf("cannot start the Veil oracle at %s (%w); build it with scripts/build-veil-oracle.sh", path, err)
	}
	defer o.close()
	m, err := o.init(hold, lease)
	if err != nil {
		return nil, err
	}
	delivered := map[[2]uint64]bool{}
	for i := range events {
		if events[i].kind == monReply {
			delivered[[2]uint64{events[i].req, uint64(events[i].attempt)}] = true
		}
	}
	rep := &monReport{events: len(events), actions: map[string]int{}}
	p := &monReplay{o: o, m: m, tx: monTx{nonces: map[uint64]uint64{}}, hold: hold,
		offsets: map[[2]int]uint64{}, deliver: delivered, r: rep}
	if os.Getenv("DYNAMOLOCK_RELATION_SAMPLES") != "" {
		p.smp = newMonSamples(2)
		defer func() { rep.samples = p.smp.lines }()
	}
	for i := range events {
		e := &events[i]
		p.idx = i
		out := p.advance(e.at)
		if out == nil {
			switch e.kind {
			case monStep:
				out = p.step(e)
			case monReply:
			default:
				var err error
				out, err = p.store(e)
				if err != nil {
					out = div("%v", err)
				}
			}
		}
		if out == nil {
			out = p.check()
		}
		if out != nil {
			rep.stop, rep.stopIdx, rep.stopAt, rep.stopWhat, rep.stopWhy = out.stop, i, e.at, out.msg, out.why
			rep.stopEv = fmt.Sprintf("kind %d slot %d inc %d req %d attempt %d applied %v", e.kind, e.slot, e.inc, e.req, e.attempt, e.applied)
			break
		}
		rep.replayed = i + 1
	}
	return rep, nil
}

// ---------------------------------------------------------------- the test

// monitorParams are the parameters of a monitored run: exact clocks (each
// client's clock is real time), a client slot keeps its owner id across
// restarts.
func monitorParams() simParams {
	p := defaultSimParams()
	p.driftPPM = 0
	p.actPause = 0
	return p
}

// monitorTotals sums the replays of a test.
type monitorTotals struct {
	mu                                      sync.Mutex
	runs, completed, outside, diverged      int
	events, replayed, coreSteps, ticks      int
	ambiguous, undelivered, untracked, dead int
	lateCrashes                             int
	fencedReplayed, fencedAfter, fencedRej  int
	mutex                                   int
	actions                                 map[string]int
	outsideWhy                              map[string]int
	flags                                   []string
	samples                                 map[uint64][]string
}

func (t *monitorTotals) add(seed uint64, r *monReport) {
	t.mu.Lock()
	defer t.mu.Unlock()
	t.runs++
	t.events += r.events
	t.replayed += r.replayed
	t.coreSteps += r.coreSteps
	t.ticks += int(r.ticks)
	t.ambiguous += r.ambiguous
	t.undelivered += r.undeliveredReads
	t.untracked += r.untrackedRejected
	t.dead += r.deadSteps
	t.lateCrashes += r.lateCrashes
	t.fencedReplayed += r.fencedReplayed
	t.fencedAfter += r.fencedAfterSession
	t.fencedRej += r.fencedRejected
	t.mutex += r.mutexViolations
	if t.actions == nil {
		t.actions, t.outsideWhy = map[string]int{}, map[string]int{}
	}
	for k, v := range r.actions {
		t.actions[k] += v
	}
	if len(r.samples) > 0 {
		if t.samples == nil {
			t.samples = map[uint64][]string{}
		}
		t.samples[seed] = r.samples
	}
	for _, f := range r.flags {
		t.flags = append(t.flags, fmt.Sprintf("seed %d: %s", seed, f))
	}
	switch r.stop {
	case monNoStop:
		t.completed++
	case monOutside:
		t.outside++
		t.outsideWhy[r.stopWhy]++
	case monDivergence:
		t.diverged++
	}
}

func (t *monitorTotals) String() string {
	var b strings.Builder
	fmt.Fprintf(&b, "model monitor: %d runs: %d replayed to the end, %d stopped outside the model, %d diverged\n",
		t.runs, t.completed, t.outside, t.diverged)
	fmt.Fprintf(&b, "  trace events %d, replayed %d; core steps checked %d (ambiguous %d); model ticks %d\n",
		t.events, t.replayed, t.coreSteps, t.ambiguous, t.ticks)
	fmt.Fprintf(&b, "  skipped: %d undelivered reads, %d untracked rejected writes, %d steps of killed clients; %d late crashes\n",
		t.undelivered, t.untracked, t.dead, t.lateCrashes)
	fmt.Fprintf(&b, "  fenced writes: %d replayed (%d after their session), %d rejected; model P1 violations: %d\n",
		t.fencedReplayed, t.fencedAfter, t.fencedRej, t.mutex)
	fmt.Fprintf(&b, "  outside the model, by reason: %v\n", t.outsideWhy)
	fmt.Fprintf(&b, "  model property flags: %v\n", t.flags)
	names := slices.Sorted(maps.Keys(t.actions))
	parts := make([]string, len(names))
	for i, n := range names {
		parts[i] = fmt.Sprintf("%s %d", n, t.actions[n])
	}
	fmt.Fprintf(&b, "  model actions: %s", strings.Join(parts, ", "))
	return b.String()
}

// TestModelMonitor replays simulation runs through the Veil model. It is
// opt-in: DYNAMOLOCK_MONITOR=1, with the oracle built by
// scripts/build-veil-oracle.sh. SIM_SEEDS and SIM_SEED choose the seeds, as
// for TestSelfCheckingWorkload.
func TestModelMonitor(t *testing.T) {
	if os.Getenv("DYNAMOLOCK_MONITOR") == "" {
		t.Skip("set DYNAMOLOCK_MONITOR=1 to replay simulation runs through the Veil model")
	}
	path := oraclePath()
	if _, err := os.Stat(path); err != nil {
		t.Skipf("no Veil oracle at %s: build it with scripts/build-veil-oracle.sh", path)
	}
	p := monitorParams()
	var totals monitorTotals
	t.Run("seeds", func(t *testing.T) {
		for _, seed := range simSeeds(t) {
			t.Run(fmt.Sprintf("seed=%d", seed), func(t *testing.T) {
				t.Parallel()
				rec := &monRecorder{}
				q := p
				q.mon = rec
				hold, lease := monitorTiming(t, q)
				for _, v := range runWorkload(t, seed, q) {
					t.Errorf("workload: %s", v)
				}
				r, err := monitorRun(path, rec.events, hold, lease)
				if err != nil {
					t.Fatal(err)
				}
				totals.add(seed, r)
				if r.stop != monNoStop {
					msg := fmt.Sprintf("seed %d: stopped at event %d of %d (%v): %s\n  event: %s",
						seed, r.stopIdx, r.events, r.stopAt, r.stopWhat, r.stopEv)
					if r.stop == monDivergence {
						t.Error("DIVERGENCE " + msg)
					} else {
						t.Log("outside the model: " + msg)
					}
				}
				for _, f := range r.flags {
					t.Errorf("seed %d: the model's own property failed: %s", seed, f)
				}
			})
		}
	})
	t.Log("\n" + totals.String())
	if out := os.Getenv("DYNAMOLOCK_RELATION_SAMPLES"); out != "" {
		var lines []string
		seen := map[string]bool{}
		for _, seed := range slices.Sorted(maps.Keys(totals.samples)) {
			for _, l := range totals.samples[seed] {
				if !seen[l] {
					seen[l] = true
					lines = append(lines, l)
				}
			}
		}
		if err := os.WriteFile(out, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Logf("relation samples: %d from %d seeds in %s", len(lines), len(totals.samples), out)
	}
	if totals.runs > 0 && totals.coreSteps == 0 {
		t.Error("the monitor checked no core step")
	}
}

// monitorTiming is a run's holdMax and waitMin: the hold window and the
// lease of the configuration the workload uses, in milliseconds.
func monitorTiming(t *testing.T, p simParams) (hold, lease uint64) {
	t.Helper()
	c, err := New(sim.NewStore(1, "locks", "key", sim.Faults{}).Connect(), "locks",
		WithLeaseDuration(p.lease), WithHeartbeatPeriod(p.heartbeat),
		WithMaxPause(p.pause), WithMaxClockRateError(p.ppm))
	if err != nil {
		t.Fatal(err)
	}
	return c.cfg.Hold, c.cfg.Lease
}
