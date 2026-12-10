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

import "time"

type sessionMonitor struct {
	safeTime time.Duration
	callback func()
}

// monitor runs the session monitor's callback once at most safeTime of the
// hold window remains, unless the lease has already lapsed or the session
// ended.
func (l *Lock) monitor() {
	for {
		left, ok := l.remainingHold()
		if !ok {
			return
		}
		wait := left - l.sessionMonitor.safeTime
		if wait <= 0 {
			go l.sessionMonitor.callback()
			return
		}
		t := time.NewTimer(wait)
		select {
		case <-l.done:
			t.Stop()
			return
		case <-t.C:
		}
	}
}
