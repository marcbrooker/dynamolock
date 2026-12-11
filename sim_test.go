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

// The self-checking workload (docs/spec.md section 6): clients with drifting
// clocks acquire, act on, renew and release one lock over a faulty network
// to a linearizable simulated DynamoDB (internal/sim), crash and are
// replaced, and the workload fails if any run breaks P1, P2, P3 or P8. It
// runs under testing/synctest, so simulated time is free.
//
// Each run is seeded. Goroutine scheduling under synctest is not
// deterministic, so a seed reproduces a run's faults and choices but not
// always its interleaving.
//
//	go test -run TestSelfCheckingWorkload               # SIM_SEEDS runs, default 200
//	SIM_SEEDS=2000 go test -run TestSelfCheckingWorkload
//	SIM_SEED=17 go test -run TestSelfCheckingWorkload -v  # one run

import (
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
	"testing/synctest"
	"time"

	"cirello.io/dynamolock/v5/internal/core"
	"cirello.io/dynamolock/v5/internal/sim"
	"github.com/aws/aws-sdk-go-v2/aws"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb"
	"github.com/aws/aws-sdk-go-v2/service/dynamodb/types"
	"github.com/aws/smithy-go"
)

// simParams is one run's configuration.
type simParams struct {
	clients   int
	duration  time.Duration
	lease     time.Duration
	heartbeat time.Duration
	pause     time.Duration // configured δ (A3)
	ppm       uint64        // configured ρ (A1)
	faults    sim.Faults

	// Sabotage, for the workload's own sensitivity: a client's clock runs
	// at up to driftPPM from real time (above ppm breaks A1), and an action
	// lands up to actPause after its check (above pause breaks A3).
	driftPPM uint64
	actPause time.Duration

	// mon, if set, records the run's trace for the model monitor
	// (monitor_test.go). A monitored run's clients have exact clocks and keep
	// their slot's owner id (slot+1) across restarts.
	mon *monRecorder
}

func defaultSimParams() simParams {
	return simParams{
		clients:   3,
		duration:  2 * time.Minute,
		lease:     3 * time.Second,
		heartbeat: time.Second,
		pause:     100 * time.Millisecond,
		ppm:       50000, // 5 %: drift large enough to matter
		faults: sim.Faults{
			MaxLatency:   20 * time.Millisecond,
			LateProb:     0.05,
			LateBy:       2 * time.Second,
			SlowAnswer:   0.3,
			SlowAnswerBy: 250 * time.Millisecond,
			LoseRequest:  0.05,
			LoseResponse: 0.05,
			Duplicate:    0.05,
		},
		driftPPM: 50000,
		actPause: 100 * time.Millisecond,
	}
}

// action is an effect a client took because IsExpired was false.
type action struct {
	owner, fence uint64
	at           time.Time
}

type simLog struct {
	mu       sync.Mutex
	actions  []action
	acquired []action // what AcquireLock reported, at its return
	errs     []string
}

func (l *simLog) fail(format string, args ...any) {
	l.mu.Lock()
	l.errs = append(l.errs, fmt.Sprintf(format, args...))
	l.mu.Unlock()
}

// runWorkload runs one seeded run and returns its violations.
func runWorkload(t *testing.T, seed uint64, p simParams) []string {
	t.Helper()
	var violations []string
	synctest.Test(t, func(t *testing.T) {
		const key = "the-lock"
		store := sim.NewStore(seed, "locks", "key", p.faults)
		log := &simLog{}
		start := time.Now()
		if p.mon != nil {
			p.mon.attach(store, start)
		}
		end := start.Add(p.duration)
		var wg sync.WaitGroup
		for i := range p.clients {
			rng := rand.New(rand.NewPCG(seed, uint64(i)+1))
			wg.Go(func() { simClient(t, rng, store, log, key, p, end, i) })
		}
		wg.Wait()
		store.Drain()
		violations = append(violations, store.Violations...)
		violations = append(violations, log.errs...)
		violations = append(violations, checkP1(store, log)...)
		violations = append(violations, checkFences(store, log)...)
		if len(store.Acquisitions) == 0 {
			violations = append(violations, "no acquisition in the whole run")
		}
		t.Logf("seed %d: %d acquisitions, %d actions, %d fenced writes applied",
			seed, len(store.Acquisitions), len(log.actions), len(store.FencedWrites))
	})
	return violations
}

// simClient is one client slot: it runs a client until it crashes, then
// starts a new one (a new process: new owner id, no memory), until end.
func simClient(t *testing.T, rng *rand.Rand, store *sim.Store, log *simLog, key string, p simParams, end time.Time, slot int) {
	for inc := 1; time.Now().Before(end); inc++ {
		conn := store.Connect()
		// Half the clients run at the extreme of the drift bound, since
		// the margins P1 depends on are tightest there.
		d := int64(rng.Uint64N(2*p.driftPPM+1)) - int64(p.driftPPM)
		if rng.IntN(2) == 0 {
			d = int64(p.driftPPM) * (2*int64(rng.IntN(2)) - 1)
		}
		drift := 1 + float64(d)/1e6
		origin := time.Now()
		clk := func() time.Duration { return time.Duration(float64(time.Since(origin)) * drift) }
		nonceRng := rand.New(rand.NewPCG(rng.Uint64(), rng.Uint64()))
		var nmu sync.Mutex
		nonce := func() uint64 {
			nmu.Lock()
			defer nmu.Unlock()
			return nonceRng.Uint64() >> 1
		}
		// A short heartbeat also makes a waiter poll often, so that it
		// sees a renewal soon after it lands.
		heartbeat := p.heartbeat
		if rng.IntN(2) == 0 {
			heartbeat = p.heartbeat / 10
		}
		owner := 1 + rng.Uint64N(1<<62)
		opts := []ClientOption{
			WithLeaseDuration(p.lease), WithHeartbeatPeriod(heartbeat),
			WithMaxPause(p.pause), WithMaxClockRateError(p.ppm),
		}
		var monHook func(uint64, core.State, core.Event, uint64, uint64, core.Result)
		if p.mon != nil {
			conn.Tag = slot
			origin = p.mon.origin()
			clk = func() time.Duration { return time.Since(origin) }
			owner = uint64(slot) + 1
			monHook = p.mon.stepHook(slot, inc)
		}
		opts = append(opts, withStepTrace(busyLoopWatchdog(monHook)))
		c, err := New(conn, "locks", append(opts, withClock(clk, owner, nonce))...)
		if err != nil {
			t.Fatal(err)
		}
		crashAt := time.Now().Add(time.Duration(rng.Int64N(int64(40 * time.Second))))
		for time.Now().Before(end) && time.Now().Before(crashAt) {
			live := simSession(c, conn, rng, log, key, p, crashAt)
			time.Sleep(time.Duration(rng.Int64N(int64(2 * time.Second))))
			if live && p.mon != nil {
				// The model has one session per client. A session still
				// holding (never released) would run beside the next
				// one, so the client stops here, as if it crashed.
				break
			}
		}
		// Crash: the network path dies, and the process stops using it.
		conn.Kill()
		if p.mon != nil {
			p.mon.crash(slot, inc)
		}
		_ = c.Close(context.Background())
	}
}

// busyLoopSteps is how many core steps one client may take at a single
// clock reading. A healthy client takes a handful: an event and its reply,
// per session. Under synctest a busy loop never lets time advance, so
// without this check it hangs the run instead of failing it.
const busyLoopSteps = 10000

// busyLoopWatchdog returns a step hook that panics with a P8 violation when
// a client's core is stepped busyLoopSteps times at one clock reading, and
// otherwise passes each step on to next (if set). A panic is the only way
// out of the loop: the spinning goroutine is inside the driver.
func busyLoopWatchdog(next func(uint64, core.State, core.Event, uint64, uint64, core.Result)) func(uint64, core.State, core.Event, uint64, uint64, core.Result) {
	var mu sync.Mutex
	var at uint64
	n := 0
	return func(me uint64, s core.State, ev core.Event, now, nonce uint64, r core.Result) {
		mu.Lock()
		if now != at {
			at, n = now, 0
		}
		n++
		spun := n >= busyLoopSteps
		mu.Unlock()
		if spun {
			panic(fmt.Sprintf("P8: busy loop: client %d stepped its core %d times at time %d ms without time advancing", me, busyLoopSteps, now))
		}
		if next != nil {
			next(me, s, ev, now, nonce, r)
		}
	}
}

// simSession acquires the lock once and, if it gets it, acts on it until it
// releases it, loses it, or crashes. It reports whether the session is still
// running: held, and neither released nor ended.
func simSession(c *Client, conn *sim.Conn, rng *rand.Rand, log *simLog, key string, p simParams, crashAt time.Time) (live bool) {
	wait := time.Duration(rng.Int64N(int64(5 * time.Second)))
	opts := []AcquireLockOption{WithAdditionalTimeToWaitForLock(wait + time.Millisecond)}
	if rng.IntN(4) == 0 {
		opts = append(opts, FailIfLocked())
	}
	started := time.Now()
	l, err := c.AcquireLock(context.Background(), key, opts...)
	// P8: AcquireLock returns by its deadline plus one RPC timeout, on the
	// client's clock; in real time, allowing for the clock's drift and its
	// millisecond granularity.
	bound := time.Duration(float64(c.leaseDuration+wait+c.rpcTimeout+5*time.Millisecond) /
		(1 - float64(p.driftPPM)/1e6))
	if took := time.Since(started); took > bound {
		log.fail("P8: AcquireLock took %s, bound %s", took, bound)
	}
	if err != nil {
		var lng *LockNotGrantedError
		var de *DecodeError
		if !errors.As(err, &lng) || errors.As(err, &de) {
			log.fail("AcquireLock: unexpected error %v", err)
		}
		return
	}
	fence := l.Fence()
	log.mu.Lock()
	log.acquired = append(log.acquired, action{owner: c.owner, fence: fence, at: time.Now()})
	log.mu.Unlock()

	hold := time.Now().Add(time.Duration(rng.Int64N(int64(15 * time.Second))))
	for time.Now().Before(hold) && time.Now().Before(crashAt) {
		if !l.IsExpired() {
			// Act within the pause bound of the check (A3).
			// Often the longest pause the bound allows.
			pause := time.Duration(rng.Int64N(int64(p.actPause) + 1))
			if rng.IntN(2) == 0 {
				pause = p.actPause
			}
			time.Sleep(pause)
			log.mu.Lock()
			log.actions = append(log.actions, action{owner: c.owner, fence: fence, at: time.Now()})
			log.mu.Unlock()
		}
		if rng.IntN(10) == 0 {
			// A partition: heartbeats fail while the client keeps acting
			// on its own clock's judgement of the lease.
			conn.Cut(time.Duration(rng.Int64N(int64(2 * p.lease))))
		}
		if rng.IntN(5) == 0 {
			// A fenced write: applied only while the item names the
			// session, whatever IsExpired says (P3; checked by the store).
			_, _ = c.FencedWrite(context.Background(), l, []types.TransactWriteItem{{Put: &types.Put{
				TableName: aws.String("data"),
				Item: map[string]types.AttributeValue{
					"key":   &types.AttributeValueMemberS{Value: key},
					"fence": &types.AttributeValueMemberN{Value: strconv.FormatUint(fence, 10)},
				},
			}}})
		}
		if l.isEnded() {
			return
		}
		time.Sleep(time.Duration(rng.Int64N(int64(50 * time.Millisecond))))
	}
	if time.Now().Before(crashAt) && rng.IntN(4) != 0 {
		_, _ = c.ReleaseLock(context.Background(), l)
	}
	return !l.isEnded()
}

// checkP1 is mutual exclusion (spec P1): every action a session took
// because its lease was valid landed before any later session's acquisition
// was applied at the store.
func checkP1(store *sim.Store, log *simLog) []string {
	var out []string
	for _, a := range log.actions {
		for _, acq := range store.Acquisitions {
			if acq.Fence > a.fence && !acq.At.After(a.at) {
				out = append(out, fmt.Sprintf("P1: session (owner %d, fence %d) acted at %s, after fence %d was acquired at %s",
					a.owner, a.fence, a.at.Format(time.StampMilli), acq.Fence, acq.At.Format(time.StampMilli)))
			}
		}
	}
	return out
}

// checkFences: every acquisition AcquireLock reported is one the store
// applied, for that owner (P2: fences are the store's, so they grow).
func checkFences(store *sim.Store, log *simLog) []string {
	var out []string
	for _, a := range log.acquired {
		found := false
		for _, acq := range store.Acquisitions {
			if acq.Fence == a.fence && acq.Owner == a.owner && !acq.At.After(a.at) {
				found = true
			}
		}
		if !found {
			out = append(out, fmt.Sprintf("P2: owner %d acquired fence %d, which the store never applied for it", a.owner, a.fence))
		}
	}
	return out
}

func simSeeds(t *testing.T) []uint64 {
	if v := os.Getenv("SIM_SEED"); v != "" {
		s, err := strconv.ParseUint(v, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		return []uint64{s}
	}
	n := 200
	if testing.Short() {
		n = 20
	}
	if v := os.Getenv("SIM_SEEDS"); v != "" {
		var err error
		if n, err = strconv.Atoi(v); err != nil {
			t.Fatal(err)
		}
	}
	seeds := make([]uint64, n)
	for i := range seeds {
		seeds[i] = uint64(i) + 1
	}
	return seeds
}

func TestSelfCheckingWorkload(t *testing.T) {
	p := defaultSimParams()
	for _, seed := range simSeeds(t) {
		t.Run(fmt.Sprintf("seed=%d", seed), func(t *testing.T) {
			t.Parallel()
			if v := runWorkload(t, seed, p); len(v) > 0 {
				for i, s := range v {
					if i == 10 {
						t.Errorf("... %d more", len(v)-10)
						break
					}
					t.Error(s)
				}
			}
		})
	}
}

// The workload must be able to fail: with clocks drifting past the
// configured bound (A1 broken), or actions landing past the pause bound (A3
// broken), some run violates P1. P2, P3 and P8 do not depend on either
// assumption and must still hold.
func TestSelfCheckingWorkloadCatchesBrokenAssumptions(t *testing.T) {
	for name, sabotage := range map[string]func(*simParams){
		"clock drift past the bound": func(p *simParams) { p.ppm = 0; p.driftPPM = 100000 },
		"pause past the bound":       func(p *simParams) { p.actPause = 2 * time.Second },
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			p := defaultSimParams()
			sabotage(&p)
			p.faults = sim.Faults{MaxLatency: 5 * time.Millisecond}
			found := false
			for seed := uint64(1); seed <= 40 && !found; seed++ {
				for _, v := range runWorkload(t, seed, p) {
					if len(v) > 3 && v[:3] == "P1:" {
						found = true
						t.Logf("seed %d: %s", seed, v)
						break
					} else if v[:3] != "P8:" {
						t.Errorf("seed %d: unexpected violation: %s", seed, v)
					}
				}
			}
			if !found {
				t.Fatal("no run broke P1")
			}
		})
	}
}

// denyPuts fails every PutItem with a fatal error once deny is set.
type denyPuts struct {
	DynamoDBClient
	deny atomic.Bool
}

func (d *denyPuts) PutItem(ctx context.Context, in *dynamodb.PutItemInput, fns ...func(*dynamodb.Options)) (*dynamodb.PutItemOutput, error) {
	if d.deny.Load() {
		return nil, &smithy.GenericAPIError{Code: "AccessDeniedException", Message: "denied"}
	}
	return d.DynamoDBClient.PutItem(ctx, in, fns...)
}

// A session that ended on a fatal error stops being held at once, though
// its hold window has not run out: IsExpired must report it.
func TestIsExpiredAfterFatalHeartbeat(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{})
		d := &denyPuts{DynamoDBClient: store.Connect()}
		origin := time.Now()
		c, err := New(d, "locks", WithLeaseDuration(3*time.Second), WithHeartbeatPeriod(time.Second),
			withClock(func() time.Duration { return time.Since(origin) }, 1, nil))
		if err != nil {
			t.Fatal(err)
		}
		l, err := c.AcquireLock(context.Background(), "k")
		if err != nil {
			t.Fatal(err)
		}
		if l.IsExpired() {
			t.Fatal("expired right after acquiring")
		}
		d.deny.Store(true)
		time.Sleep(1100 * time.Millisecond) // past the first heartbeat, inside the hold window
		if !l.isEnded() {
			t.Fatal("the session did not end on a fatal error")
		}
		if !l.IsExpired() {
			t.Error("IsExpired is false for a session that ended")
		}
		_ = c.Close(context.Background())
		store.Drain()
	})
}
