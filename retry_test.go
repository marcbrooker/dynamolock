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

import (
	"context"
	"testing"
	"testing/synctest"
	"time"

	"cirello.io/dynamolock/v5/internal/sim"
)

func TestRetryBudget(t *testing.T) {
	b := newRetryBudget()
	base, poll := 100*time.Millisecond, time.Second
	// A full bucket: ten budgeted retries, backing off from the base.
	for i := range 10 {
		b.failed()
		want := min(base<<i, poll)
		if d := b.delay(base, poll); d < want/2 || d > want {
			t.Fatalf("retry %d: delay %s, want in [%s, %s]", i, d, want/2, want)
		}
	}
	// Empty: a retry waits the whole poll period (jittered).
	b.failed()
	if d := b.delay(base, poll); d < poll/2 {
		t.Fatalf("empty bucket: delay %s", d)
	}
	// Ten answers refill one token; an answer also resets the backoff.
	for range 10 {
		b.answered()
	}
	b.failed()
	if d := b.delay(base, poll); d > base {
		t.Fatalf("after refill: delay %s, want at most %s", d, base)
	}
}

// failingStoreLoad runs one client against a store with the given faults
// for 60 simulated seconds, acquiring and waiting throughout, and returns
// how many requests of each kind it sent.
func failingStoreLoad(t *testing.T, f sim.Faults, prepare func(*sim.Store)) (reads, writes int) {
	t.Helper()
	synctest.Test(t, func(t *testing.T) {
		store := sim.NewStore(1, "locks", "key", sim.Faults{})
		if prepare != nil {
			prepare(store)
		}
		store.SetFaults(f)
		origin := time.Now()
		c, err := New(store.Connect(), "locks", WithLeaseDuration(3*time.Second),
			WithHeartbeatPeriod(time.Second), withClock(func() time.Duration { return time.Since(origin) }, 0, nil))
		if err != nil {
			t.Fatal(err)
		}
		r0, w0 := store.RequestCount("GetItem"), store.RequestCount("PutItem")
		end := time.Now().Add(60 * time.Second)
		for time.Now().Before(end) {
			_, _ = c.AcquireLock(context.Background(), "k", WithAdditionalTimeToWaitForLock(10*time.Second))
		}
		reads = store.RequestCount("GetItem") - r0
		writes = store.RequestCount("PutItem") - w0
		_ = c.Close(context.Background())
		store.Drain()
	})
	return reads, writes
}

// A store that refuses every read: a waiting client reads about once per
// poll period (1 s here), not once per answer (spec P8's bound still holds,
// tested by the workload).
func TestRetriesBoundedWhenReadsFail(t *testing.T) {
	reads, _ := failingStoreLoad(t, sim.Faults{MaxLatency: time.Millisecond, ThrottleReads: 1}, nil)
	t.Logf("60 s of failing reads: %d reads", reads)
	if reads > 150 {
		t.Fatalf("%d reads in 60 s", reads)
	}
}

// A store that answers reads but refuses every write, on a free lock: the
// client must not write as fast as the store answers.
func TestRetriesBoundedWhenWritesFail(t *testing.T) {
	reads, writes := failingStoreLoad(t, sim.Faults{MaxLatency: time.Millisecond, ThrottleWrites: 1}, nil)
	t.Logf("60 s of failing writes: %d reads, %d writes", reads, writes)
	if writes > 150 || reads > 300 {
		t.Fatalf("%d reads and %d writes in 60 s", reads, writes)
	}
}
