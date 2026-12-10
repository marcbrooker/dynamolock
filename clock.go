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
	"crypto/rand"
	"encoding/binary"
	"time"
)

// clock is the local clock the core reads: elapsed time since an arbitrary
// origin, non-decreasing, at a rate within the configured bound of real
// time (spec A1, 1.4).
type clock func() time.Duration

// processStart anchors the fallback clock.
var processStart = time.Now()

// monotonicClock is Go's monotonic reading, which on Linux is
// CLOCK_MONOTONIC (NTP slews it). Used where rawClock is unavailable, and by
// tests that run under a fake clock (testing/synctest).
func monotonicClock() time.Duration { return time.Since(processStart) }

// millis converts a clock reading to the core's whole milliseconds,
// rounding down. A reading is never negative.
func millis(d time.Duration) uint64 { return uint64(d / time.Millisecond) }

// random63 draws a uniform value in [0, 2^63) from crypto/rand: owner ids
// (A10) and request nonces (A9).
func random63() uint64 {
	var b [8]byte
	if _, err := rand.Read(b[:]); err != nil {
		panic("dynamolock: crypto/rand failed: " + err.Error())
	}
	return binary.LittleEndian.Uint64(b[:]) >> 1
}

// ownerID draws a client's owner id, 1 to 2^63-1.
func ownerID() uint64 {
	for {
		if v := random63(); v != 0 {
			return v
		}
	}
}
