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

// Relation samples for verification/monitor/RelationCheck.lean.
//
// The monitor's rCheck, eCheck and cmdCheck are written by hand. With
// DYNAMOLOCK_RELATION_SAMPLES=<file>, TestModelMonitor also writes samples:
// evaluations of the three relations on core values and model views from
// the monitored runs, each with the monitor's verdict, and for each one the
// same evaluation with the model view changed in one field at a time, for
// every field of the view (`View` in DynamoLockRefinement/Veil.lean). The
// Lean file evaluates DynamoLockRefinement.R, E and CmdR on every sample
// and fails on any disagreement. scripts/check-monitor-relation.sh runs both.
//
// A sample line is `<verdict> <relation> | <view>`, where the relation is
//
//	R <core state>
//	E <owner> <core event>
//	C <now> <core command>
//
// Core values are written field by field, as the flat Go structs (and the
// Lean structures Goose makes of them) are: words in decimal, bools as 0 or
// 1. Times carry the client's clock offset and nonces are the model's, as
// the monitor translates them. A value whose nonce the monitor has no
// translation for is not sampled.

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"cirello.io/dynamolock/v5/internal/core"
)

// monSamples collects the samples of one replay. At most per evaluations
// are kept per relation, core kind and verdict.
type monSamples struct {
	lines  []string
	per    int
	shapes map[string]int
}

func newMonSamples(per int) *monSamples {
	return &monSamples{per: per, shapes: map[string]int{}}
}

func b01(b bool) string {
	if b {
		return "1"
	}
	return "0"
}

func (t *monTx) sample(n uint64) (uint64, bool) {
	if n == 0 {
		return 0, true
	}
	m, ok := t.nonces[n]
	return m, ok
}

// monFields collects the words of a serialized value; ok turns false when a
// nonce has no translation.
type monFields struct {
	w  []string
	tx *monTx
	ok bool
}

func (f *monFields) u(xs ...uint64) {
	for _, x := range xs {
		f.w = append(f.w, strconv.FormatUint(x, 10))
	}
}

func (f *monFields) b(xs ...bool) {
	for _, x := range xs {
		f.w = append(f.w, b01(x))
	}
}

func (f *monFields) nonce(n uint64) {
	m, ok := f.tx.sample(n)
	f.ok = f.ok && ok
	f.u(m)
}

func (f *monFields) sent(s core.Sent, off uint64) {
	f.nonce(s.Nonce)
	f.u(s.At + off)
}

func (f *monFields) rec(r core.Record) {
	f.u(r.Owner, r.Fence, r.Version)
	f.b(r.Released)
	f.nonce(r.Writer)
}

func serState(s core.State, off uint64, tx *monTx) (string, bool) {
	f := &monFields{tx: tx, ok: true}
	f.u(s.Kind, s.Deadline)
	f.b(s.NoWait, s.HasPrev, s.Prev.HasVersion)
	f.u(s.Prev.Version)
	f.b(s.Prev.Released)
	f.u(s.Prev.At + off)
	f.b(s.HasPending)
	f.sent(s.Pending, off)
	f.u(s.Fence, s.Version, s.LeaseStart+off)
	f.sent(s.Cur, off)
	f.b(s.Release)
	return strings.Join(f.w, " "), f.ok
}

func serEvent(ev core.Event, tx *monTx) (string, bool) {
	f := &monFields{tx: tx, ok: true}
	f.u(ev.Kind, ev.Deadline)
	f.b(ev.NoWait, ev.Present)
	f.rec(ev.Rec)
	return strings.Join(f.w, " "), f.ok
}

func serCmd(c core.Command, tx *monTx) (string, bool) {
	f := &monFields{tx: tx, ok: true}
	f.u(c.Kind)
	f.b(c.HasExpect)
	f.u(c.Expect)
	f.rec(c.New)
	f.u(c.Until, c.Fence)
	f.b(c.Applied)
	return strings.Join(f.w, " "), f.ok
}

func serView(v *modelClient) string {
	f := &monFields{}
	f.w = append(f.w, v.phase)
	f.b(v.holds)
	f.u(v.stamp, v.myFence, v.myVer)
	f.b(v.obsValid)
	f.u(v.obsVer)
	f.b(v.obsRel)
	f.u(v.obsTime)
	f.b(v.pendValid)
	f.u(v.pendNonce, v.pendSend)
	f.w = append(f.w, v.rq, v.rqKind)
	f.u(v.rqExpect, v.rqFence, v.rqSend, v.rqNonce)
	f.b(v.rsOk, v.rsMine)
	f.u(v.rsFence, v.rsVer)
	f.b(v.rsRel)
	f.u(v.rsWriter)
	f.w = append(f.w, v.rd)
	f.u(v.rdSend)
	f.b(v.rdMine)
	f.u(v.rdFence, v.rdVer)
	f.b(v.rdRel)
	f.u(v.rdWriter)
	return strings.Join(f.w, " ")
}

// monPerturbations are the view with one field changed, for every field of
// the Lean View.
func monPerturbations(v *modelClient) []*modelClient {
	nextSlot := func(s string) string {
		switch s {
		case "empty":
			return "inflight"
		case "inflight":
			return "answered"
		}
		return "empty"
	}
	phases := []string{"idle", "reading", "waiting", "acquiring", "holding", "releasing"}
	fs := []func(*modelClient){
		func(v *modelClient) {
			i := slices.Index(phases, v.phase)
			v.phase = phases[(i+1)%len(phases)]
		},
		func(v *modelClient) { v.holds = !v.holds },
		func(v *modelClient) { v.stamp++ },
		func(v *modelClient) { v.myFence++ },
		func(v *modelClient) { v.myVer++ },
		func(v *modelClient) { v.obsValid = !v.obsValid },
		func(v *modelClient) { v.obsVer++ },
		func(v *modelClient) { v.obsRel = !v.obsRel },
		func(v *modelClient) { v.obsTime++ },
		func(v *modelClient) { v.pendValid = !v.pendValid },
		func(v *modelClient) { v.pendNonce++ },
		func(v *modelClient) { v.pendSend++ },
		func(v *modelClient) { v.rq = nextSlot(v.rq) },
		func(v *modelClient) {
			if v.rqKind == "acq" {
				v.rqKind = "hb"
			} else {
				v.rqKind = "acq"
			}
		},
		func(v *modelClient) { v.rqExpect++ },
		func(v *modelClient) { v.rqFence++ },
		func(v *modelClient) { v.rqSend++ },
		func(v *modelClient) { v.rqNonce++ },
		func(v *modelClient) { v.rsOk = !v.rsOk },
		func(v *modelClient) { v.rsMine = !v.rsMine },
		func(v *modelClient) { v.rsFence++ },
		func(v *modelClient) { v.rsVer++ },
		func(v *modelClient) { v.rsRel = !v.rsRel },
		func(v *modelClient) { v.rsWriter++ },
		func(v *modelClient) { v.rd = nextSlot(v.rd) },
		func(v *modelClient) { v.rdSend++ },
		func(v *modelClient) { v.rdMine = !v.rdMine },
		func(v *modelClient) { v.rdFence++ },
		func(v *modelClient) { v.rdVer++ },
		func(v *modelClient) { v.rdRel = !v.rdRel },
		func(v *modelClient) { v.rdWriter++ },
	}
	out := make([]*modelClient, len(fs))
	for i, f := range fs {
		w := *v
		f(&w)
		out[i] = &w
	}
	return out
}

// record adds the evaluation, and its one-field variants, if its shape
// (relation, core kind, verdict) is still wanted.
func (s *monSamples) record(shape, head string, ok bool, verdict func(*modelClient) bool, v *modelClient) {
	if s == nil || !ok {
		return
	}
	key := fmt.Sprintf("%s %v", shape, verdict(v))
	s.shapes[key]++
	if s.shapes[key] > s.per {
		return
	}
	for _, w := range append([]*modelClient{v}, monPerturbations(v)...) {
		s.lines = append(s.lines, fmt.Sprintf("%s %s | %s", b01(verdict(w)), head, serView(w)))
	}
}

func (s *monSamples) r(st core.State, v *modelClient, off uint64, tx *monTx) {
	if s == nil {
		return
	}
	x, ok := serState(st, off, tx)
	s.record(fmt.Sprintf("R %d", st.Kind), "R "+x, ok,
		func(w *modelClient) bool { return rCheck(st, w, off, tx) == nil }, v)
}

func (s *monSamples) e(me uint64, ev core.Event, v *modelClient, tx *monTx) {
	if s == nil {
		return
	}
	x, ok := serEvent(ev, tx)
	s.record(fmt.Sprintf("E %d", ev.Kind), fmt.Sprintf("E %d %s", me, x), ok,
		func(w *modelClient) bool { return eCheck(me, ev, w, tx) == nil }, v)
}

func (s *monSamples) c(now uint64, cmd core.Command, v *modelClient, tx *monTx) {
	if s == nil {
		return
	}
	x, ok := serCmd(cmd, tx)
	s.record(fmt.Sprintf("C %d", cmd.Kind), fmt.Sprintf("C %d %s", now, x), ok,
		func(w *modelClient) bool { return cmdCheck(cmd, w, now, tx) == nil }, v)
}
