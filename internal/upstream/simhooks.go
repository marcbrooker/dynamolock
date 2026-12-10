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

package upstream

// Not upstream code: hooks for running upstream under testing/synctest.
//
// Upstream holds a Lock's semaphore across its heartbeat's DynamoDB
// request, so IsExpired, ReleaseLock and SendHeartbeat block until an
// in-flight heartbeat is answered. A goroutine blocked on a mutex is not
// "durably blocked" for synctest, whose clock then cannot advance to
// deliver the answer: the bubble hangs. These hooks let the workload wait
// for the semaphore by polling with durable sleeps instead, which is the
// same wait.

// TryIsExpired is IsExpired if the lock's semaphore is free (ok), and
// reports ok=false if a heartbeat holds it.
func (l *Lock) TryIsExpired() (expired, ok bool) {
	if !l.semaphore.TryLock() {
		return false, false
	}
	defer l.semaphore.Unlock()
	return l.isExpired(), true
}

// WaitIdle waits, calling sleep between attempts, until the lock's
// semaphore is free.
func (l *Lock) WaitIdle(sleep func()) {
	for !l.semaphore.TryLock() {
		sleep()
	}
	l.semaphore.Unlock()
}
