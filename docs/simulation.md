# The self-checking workload

`sim_test.go` is the fork's end-to-end correctness statement, written as a
program in the style of Holt's self-checking workloads
([arXiv:2612.15270](https://arxiv.org/abs/2612.15270)): it drives real
`Client`s through the public API against a simulated DynamoDB and fails if
the run breaks a property of `docs/spec.md`. It runs under
`testing/synctest`, so two simulated minutes per run cost milliseconds.

```sh
go test -run TestSelfCheckingWorkload .              # 200 seeds (20 with -short)
SIM_SEEDS=2000 go test -run 'TestSelfCheckingWorkload$' .
SIM_SEED=17 go test -run 'TestSelfCheckingWorkload$' -v .
```

## The world

- **Store** (`internal/sim`): linearizable; each request is applied at one
  instant. It understands exactly the requests the client sends (GetItem,
  the two conditional PutItems, the fenced TransactWriteItems).
- **Network**, per request: latency up to 20 ms each way; 5% delayed by up
  to 2 s more (past the 100 ms RPC timeout, so the write lands after the
  client gave up); 5% lost; 5% applied with the answer lost; 5% applied
  twice, the client seeing the second answer (an SDK retry, which fails its
  condition against the first); 30% have their answer delayed by up to 250
  ms (inside the RPC timeout), so a write lands well before the client
  hears of it.
- **Partitions**: while holding, a client's path is cut now and then for up
  to two leases. The client keeps running and keeps judging its lease by its
  own clock: this is the case timing-based exclusion exists for.
- **Crashes**: each client slot crashes at a random time (its path dies;
  the process stops) and is replaced by a new client with a new owner id.
- **Clocks**: each client's clock runs at a fixed rate within ±5% of real
  time, half of the clients at exactly ±5%; the clients are configured with
  that bound (`WithMaxClockRateError`).

Three client slots share one lock with a 3 s lease and a 100 ms pause bound.
Half of the clients heartbeat (and, when waiting, poll) every 1 s, half
every 100 ms. Each acquires (sometimes with `FailIfLocked`), then
repeatedly checks `IsExpired` and, if it is false, acts up to 100 ms later
(half the time exactly 100 ms), at most 50 ms apart;
issues fenced writes; and releases, or not.

## The checks

| Property | Check |
|---|---|
| P1 | every action a session took because `IsExpired` was false landed before the store applied any later session's acquisition |
| P2 | each acquisition the store applies has a fence above every earlier one; every fence `AcquireLock` reports is one the store applied for that client |
| P3 | the fences of applied fenced writes never decrease |
| P8 | `AcquireLock` returns within its deadline plus one RPC timeout, in the client's time |
| A5 | every read is consistent |

Over 500 seeds: 11,626 acquisitions, 218,401 actions and 19,453 applied
fenced writes, with no violation (the counts vary a little between runs).

## Can it fail?

`TestSelfCheckingWorkloadCatchesBrokenAssumptions` breaks one assumption at
a time and requires some run to break P1, and no run to break anything else:

- clocks drifting 10% while the clients are configured for 0 ppm (A1);
- actions landing up to 2 s after their check, with a 100 ms bound (A3).

Both find P1 violations within the first 20 seeds. Before partitions were
added, neither did: without a client that keeps acting while its heartbeats
fail, nothing ever takes over from a live holder.

## Mutants

`scripts/sim_mutants.py` (python3.12) shows that the workload sees protocol
mistakes, not only broken assumptions. Each mutant is an exact
(file, old text, new text) replacement in the core or the driver that must
match once. The script applies it in a git worktree under `target/mutants/`
(HEAD plus your uncommitted changes to tracked files, or HEAD alone with
`--committed`; `local-dynamodb` is symlinked in because `TestMain` starts
DynamoDB Local), runs the mutant's test, and requires it to fail. It first
requires the unmutated tree to pass. Mutants run one at a time, and the
worktree is removed with `git worktree remove`; your checkout is never
edited. It exits non-zero if the baseline fails or a mutant survives.

```
python3.12 scripts/sim_mutants.py              # all, about 4 minutes
python3.12 scripts/sim_mutants.py --list
python3.12 scripts/sim_mutants.py --committed driver-hold-equals-lease
```

A run on 2026-12-10 (200 seeds per workload run; all nine caught):

| Mutant | Test | Caught by | Seconds |
|---|---|---|---|
| `core-renew-at-answer`: a renewed lease dates from the answer, not the send time | `TestSelfCheckingWorkload` | P1 | 9 |
| `core-observe-keeps-timer`: `observe` keeps the old wait timer when the version changed | `TestSelfCheckingWorkload` | P1 | 9 |
| `core-resolve-from-read`: a resolved heartbeat dates the lease from the resolving read | `TestSelfCheckingWorkload` | P1 | 8 |
| `core-decide-no-deadline`: `decide` ignores the deadline | `TestSelfCheckingWorkload` | hang (below) | 139 |
| `core-fence-not-bumped`: an acquiring write's fence is the observed version | `TestSelfCheckingWorkload` | P2 | 9 |
| `driver-hold-equals-lease`: hold window equals the lease | `TestSelfCheckingWorkload` | P1 | 10 |
| `driver-cas-unknown-as-ok`: a write with no answer is reported as applied | `TestSelfCheckingWorkload` | P1 | 12 |
| `driver-expired-ignores-end`: `IsExpired` ignores that the session ended | `TestIsExpiredAfterFatalHeartbeat` | the test | 5 |
| `driver-retry-no-backoff`: failed requests are retried at once | `TestRetriesBoundedWhenReadsFail` | 63,490 reads in 60 s | 9 |

The core mutants also break the Lean proofs; the script runs Go tests only.

What the first run found:

- `core-renew-at-answer` and `core-resolve-from-read` survived. Misdating a
  lease by the answer's delay matters only if a waiter sees the renewal
  within that delay of its landing, so the workload was blind to it: waiters
  polled every 1 s, and answers were delayed by at most the 20 ms network
  latency. The workload now delays 30% of answers by up to 250 ms and gives
  half the clients a 100 ms heartbeat, so a waiter often polls soon after a
  renewal; it also puts half the clocks at the ±5% extreme and half the
  actions at the full pause bound, and partitions more often. With only the
  slower answers and more partitions both mutants still survived; the short
  heartbeat is what exposed them. The unmutated workload still passes 1,000
  seeds.
- `core-decide-no-deadline` is caught only as a hang. Past the deadline the
  wake-up is already due, so the waiter spins without letting simulated time
  advance, and the run is killed by the `go test` timeout (120 s for this
  mutant). The workload's P8 check never gets to run. The script accepts
  this for this mutant by naming the timeout as the expected failure.
- `driver-expired-ignores-end` survived the workload, and rightly: after a
  fatal store error the session ends but its hold window still runs, so
  acting is still safe by P1 and `IsExpired` is only more conservative. It
  is a behaviour, not a safety property, so `TestIsExpiredAfterFatalHeartbeat`
  (`sim_test.go`) pins it: a store that starts refusing writes with
  `AccessDeniedException` ends the session at the next heartbeat, and
  `IsExpired` must then be true.

## Limits

- Goroutine scheduling under `synctest` is not deterministic. A seed fixes
  the faults and choices, not always the interleaving, so a failing seed may
  need several reruns to reproduce.
- The store is not DynamoDB: it is the model of 1.3, and DynamoDB Local
  tests (`fork_test.go`) check the client against the real request formats.
- P5 (no spurious loss) is not checked: it needs the client's tracked
  nonces, which the workload does not see. The Veil model checks it.
- This is a test over many runs, not a proof over all of them. A Holt-style
  proof that the workload never fails would need the Go runtime, the client
  and the store in Perennial's semantics, with clocks; that is not part of
  this fork.
