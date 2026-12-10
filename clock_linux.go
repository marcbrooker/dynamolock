//go:build linux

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
	"time"

	"golang.org/x/sys/unix"
)

var rawStart = rawNow()

func rawNow() time.Duration {
	var ts unix.Timespec
	if err := unix.ClockGettime(unix.CLOCK_MONOTONIC_RAW, &ts); err != nil {
		panic("dynamolock: clock_gettime(CLOCK_MONOTONIC_RAW): " + err.Error())
	}
	return time.Duration(ts.Nano())
}

// defaultClock reads CLOCK_MONOTONIC_RAW, which NTP does not adjust (spec
// 1.4).
func defaultClock() time.Duration { return rawNow() - rawStart }
