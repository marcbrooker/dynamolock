package core

import (
	"bufio"
	"fmt"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// The core is a port of lease-client's Rust core (crates/lock-core, the
// revision pinned in difftest/Cargo.toml). This test steps both on the same
// random inputs and requires identical results, field for field. The Rust
// side reads and prints the flat encoding below.
//
// Opt-in, because it needs cargo and fetches the pinned revision:
//
//	DYNAMOLOCK_DIFFTEST=1 go test ./internal/core -run Differential
//
// DYNAMOLOCK_DIFFTEST_CASES sets the number of cases (default 200000).

func b2u(x bool) uint64 {
	if x {
		return 1
	}
	return 0
}

func encRecord(r Record) []uint64 {
	return []uint64{r.Owner, r.Fence, r.Version, b2u(r.Released), r.Writer}
}

func encState(s State) []uint64 {
	return []uint64{s.Kind, s.Deadline, b2u(s.NoWait), b2u(s.HasPrev),
		b2u(s.Prev.HasVersion), s.Prev.Version, b2u(s.Prev.Released), s.Prev.At,
		b2u(s.HasPending), s.Pending.Nonce, s.Pending.At,
		s.Fence, s.Version, s.LeaseStart, s.Cur.Nonce, s.Cur.At, b2u(s.Release)}
}

func encEvent(e Event) []uint64 {
	return append([]uint64{e.Kind, e.Deadline, b2u(e.NoWait), b2u(e.Present)}, encRecord(e.Rec)...)
}

func encCommand(c Command) []uint64 {
	o := []uint64{c.Kind, b2u(c.HasExpect), c.Expect}
	o = append(o, encRecord(c.New)...)
	return append(o, c.Until, c.Fence, b2u(c.Applied))
}

func words(xs []uint64) string {
	s := make([]string, len(xs))
	for i, x := range xs {
		s[i] = strconv.FormatUint(x, 10)
	}
	return strings.Join(s, " ")
}

// gen draws inputs from small ranges so that equalities the core tests
// (owner, fence, version, writer, times) are hit often, plus values at the
// top of the range so the overflow guards are exercised.
type gen struct{ r *rand.Rand }

func (g gen) small(n uint64) uint64 { return g.r.Uint64N(n) }

func (g gen) bit() bool { return g.r.IntN(2) == 0 }

func (g gen) version() uint64 {
	switch g.r.IntN(8) {
	case 0:
		return MaxU64
	case 1:
		return MaxU64 - 1
	default:
		return g.small(5)
	}
}

func (g gen) time() uint64 {
	if g.r.IntN(40) == 0 {
		return MaxU64 - g.small(3)
	}
	return g.small(60)
}

func (g gen) sent() Sent { return Sent{Nonce: g.small(4), At: g.time()} }

func (g gen) obs() Observation {
	o := Observation{HasVersion: g.bit(), Released: g.bit(), At: g.time()}
	if o.HasVersion {
		o.Version = g.version()
	} else {
		o.Released = true
	}
	return o
}

func (g gen) record() Record {
	return Record{Owner: 1 + g.small(2), Fence: g.version(), Version: g.version(), Released: g.bit(), Writer: g.small(4)}
}

func (g gen) pending() (bool, Sent) {
	if g.bit() {
		return true, g.sent()
	}
	return false, Sent{}
}

// state draws a canonical state of a random variant (fields the variant
// does not use are zero), as Step produces.
func (g gen) state() State {
	hp, p := g.pending()
	switch g.small(9) {
	case Idle:
		return mkIdle()
	case Reading:
		if g.bit() {
			return mkReading(g.time(), false, true, g.obs(), hp, p)
		}
		return mkReading(g.time(), false, false, Observation{}, hp, p)
	case Waiting:
		return mkWaiting(g.time(), false, g.obs(), hp, p)
	case Writing:
		return mkWriting(Writing, g.time(), false, g.version(), g.sent(), hp, p)
	case Resolving:
		return mkWriting(Resolving, g.time(), false, g.version(), g.sent(), hp, p)
	case Holding:
		return mkHolding(g.version(), g.version(), g.time(), hp, p)
	case Renewing:
		return mkRenewing(Renewing, g.version(), g.version(), g.time(), g.sent(), hp, p, g.bit())
	case RenewResolving:
		return mkRenewing(RenewResolving, g.version(), g.version(), g.time(), g.sent(), hp, p, g.bit())
	default:
		return mkReleasing()
	}
}

func (g gen) event() Event {
	e := Event{Kind: g.small(9)}
	switch e.Kind {
	case EvAcquire:
		e.Deadline = g.time()
	case EvReadDone, EvCasConflict:
		e.Present = g.bit()
		if e.Present {
			e.Rec = g.record()
		}
	}
	return e
}

func TestDifferentialAgainstRust(t *testing.T) {
	if os.Getenv("DYNAMOLOCK_DIFFTEST") != "1" {
		t.Skip("set DYNAMOLOCK_DIFFTEST=1 to run (needs cargo)")
	}
	n := 200000
	if v := os.Getenv("DYNAMOLOCK_DIFFTEST_CASES"); v != "" {
		var err error
		if n, err = strconv.Atoi(v); err != nil {
			t.Fatal(err)
		}
	}
	target := os.Getenv("DYNAMOLOCK_DIFFTEST_TARGET")
	if target == "" {
		target = t.TempDir()
	}
	build := exec.Command("cargo", "build", "--release", "--quiet", "--target-dir", target)
	build.Dir = "difftest"
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("cargo build: %v\n%s", err, out)
	}

	g := gen{rand.New(rand.NewPCG(1, 2))}
	var in strings.Builder
	type tc struct {
		cfg        Config
		me         uint64
		s          State
		ev         Event
		now, nonce uint64
	}
	cases := make([]tc, n)
	for i := range cases {
		c := tc{
			cfg: Config{Lease: 1 + g.small(20), Hold: g.small(20), Poll: 1 + g.small(10)},
			me:  1 + g.small(2), s: g.state(), ev: g.event(), now: g.time(), nonce: g.small(4),
		}
		cases[i] = c
		fmt.Fprintf(&in, "%d %d %d %d %s %s %d %d\n", c.cfg.Lease, c.cfg.Hold, c.cfg.Poll, c.me,
			words(encState(c.s)), words(encEvent(c.ev)), c.now, c.nonce)
	}
	run := exec.Command(filepath.Join(target, "release", "core-difftest"))
	run.Stdin = strings.NewReader(in.String())
	out, err := run.Output()
	if err != nil {
		t.Fatalf("oracle: %v", err)
	}
	sc := bufio.NewScanner(strings.NewReader(string(out)))
	i, failures := 0, 0
	for sc.Scan() {
		c := cases[i]
		r := Step(c.cfg, c.me, c.s, c.ev, c.now, c.nonce)
		got := words(append(encState(r.S), encCommand(r.C)...))
		if got != sc.Text() {
			failures++
			if failures <= 10 {
				t.Errorf("case %d: cfg=%+v me=%d s=%+v ev=%+v now=%d nonce=%d\n go:   %s\n rust: %s",
					i, c.cfg, c.me, c.s, c.ev, c.now, c.nonce, got, sc.Text())
			}
		}
		i++
	}
	if i != n {
		t.Fatalf("oracle answered %d of %d cases", i, n)
	}
	if failures > 0 {
		t.Fatalf("%d of %d cases differ", failures, n)
	}
}
