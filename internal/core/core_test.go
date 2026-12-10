package core

import "testing"

func TestHoldWindowDefaults(t *testing.T) {
	// lease-client's README gives 17.96 s for the same defaults.
	h, ok := HoldWindow(20000, 2000, 1000)
	if !ok || h != 17960 {
		t.Fatalf("HoldWindow(20000, 2000, 1000) = %d, %v; want 17960, true", h, ok)
	}
}

// holdOK checks the defining inequality of HoldWindow in exact integers:
// (h+1)(M+r)M + δ(M-r)(M+r) <= (L-1)(M-r)M.
func holdOK(h, lease, pause, ppm uint64) bool {
	m := million
	return (h+1)*(m+ppm)*m+pause*(m-ppm)*(m+ppm) <= (lease-1)*(m-ppm)*m
}

func TestHoldWindowIsLargest(t *testing.T) {
	for _, lease := range []uint64{1, 2, 3, 10, 999, 20000, MaxLeaseMs} {
		for _, pause := range []uint64{0, 1, 7, 2000} {
			for _, ppm := range []uint64{0, 1, 1000, 500000, 999999} {
				if pause > lease {
					continue
				}
				h, ok := HoldWindow(lease, pause, ppm)
				if ok != holdOK(0, lease, pause, ppm) {
					t.Fatalf("L=%d δ=%d ppm=%d: ok=%v", lease, pause, ppm, ok)
				}
				if ok && (!holdOK(h, lease, pause, ppm) || holdOK(h+1, lease, pause, ppm)) {
					t.Fatalf("L=%d δ=%d ppm=%d: h=%d is not the largest", lease, pause, ppm, h)
				}
			}
		}
	}
	if _, ok := HoldWindow(MaxLeaseMs+1, 0, 0); ok {
		t.Fatal("lease above MaxLeaseMs accepted")
	}
}

func TestHeartbeatFitsDefaults(t *testing.T) {
	if !HeartbeatFits(5000, 2000, 1000, 17960) {
		t.Fatal("defaults rejected")
	}
	if HeartbeatFits(16000, 2000, 1000, 17960) {
		t.Fatal("18 s renewal gap accepted for a 17.96 s hold window")
	}
}

var cfg = Config{Lease: 10, Hold: 8, Poll: 3}

const me = 7

func TestNoWaitGivesUpOnHeldLock(t *testing.T) {
	r := Step(cfg, me, mkIdle(), Event{Kind: EvAcquire, Deadline: 100, NoWait: true}, 0, 1)
	if r.C.Kind != CmdRead {
		t.Fatalf("first command %d, want read", r.C.Kind)
	}
	held := Record{Owner: 9, Fence: 3, Version: 4, Writer: 5}
	r = Step(cfg, me, r.S, Event{Kind: EvReadDone, Present: true, Rec: held}, 1, 2)
	if r.C.Kind != CmdNotAcquired || r.S.Kind != Idle {
		t.Fatalf("got %+v, want NotAcquired", r)
	}
}

func TestNoWaitTakesFreeLock(t *testing.T) {
	r := Step(cfg, me, mkIdle(), Event{Kind: EvAcquire, Deadline: 100, NoWait: true}, 0, 1)
	r = Step(cfg, me, r.S, Event{Kind: EvReadDone}, 1, 2)
	if r.C.Kind != CmdCas || r.C.HasExpect || r.C.New.Fence != 1 {
		t.Fatalf("got %+v, want an acquiring write at fence 1", r)
	}
	r = Step(cfg, me, r.S, Event{Kind: EvCasOk}, 2, 3)
	if r.C.Kind != CmdAcquired || !IsValid(cfg, r.S, 1+cfg.Hold) || IsValid(cfg, r.S, 2+cfg.Hold) {
		t.Fatalf("got %+v", r)
	}
}

// The upstream U2 scenario at the core's level: a heartbeat lands but its
// answer is lost; resolving it dates the lease from the heartbeat's send,
// not from the resolution.
func TestHeartbeatResolutionKeepsSendTime(t *testing.T) {
	s := mkHolding(1, 1, 0, false, Sent{})
	r := Step(cfg, me, s, Event{Kind: EvRenew}, 3, 42)
	r = Step(cfg, me, r.S, Event{Kind: EvCasUnknown}, 5, 0)
	if r.C.Kind != CmdRead {
		t.Fatalf("got %+v, want a resolving read", r)
	}
	landed := Record{Owner: me, Fence: 1, Version: 2, Writer: 42}
	r = Step(cfg, me, r.S, Event{Kind: EvReadDone, Present: true, Rec: landed}, 7, 0)
	if r.S.Kind != Holding || r.S.Version != 2 || r.S.LeaseStart != 3 {
		t.Fatalf("got %+v, want Holding at version 2 from time 3", r.S)
	}
}
