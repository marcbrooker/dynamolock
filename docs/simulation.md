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
| P8 | `AcquireLock` returns within its deadline plus one RPC timeout, in the client's time; and no client steps its core 10,000 times at one clock reading (a busy loop, which under `synctest` would otherwise hang the run) |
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
| `core-decide-no-deadline`: `decide` ignores the deadline | `TestSelfCheckingWorkload` | P8 busy loop (below; since the driver's one-millisecond wait, P8's `AcquireLock` bound, 7 s) | 16 |
| `core-fence-not-bumped`: an acquiring write's fence is the observed version | `TestSelfCheckingWorkload` | P2 | 9 |
| `driver-hold-equals-lease`: hold window equals the lease | `TestSelfCheckingWorkload` | P1 | 10 |
| `driver-cas-unknown-as-ok`: a write with no answer is reported as applied | `TestSelfCheckingWorkload` | P1 | 12 |
| `driver-expired-ignores-end`: `IsExpired` ignores that the session ended | `TestIsExpiredAfterFatalHeartbeat` | the test | 5 |
| `driver-retry-no-backoff`: failed requests are retried at once | `TestRetriesBoundedWhenReadsFail` | 63,490 reads in 60 s | 9 |

The core mutants also break the Lean proofs; the script runs Go tests only.
`scripts/proof_mutants.py` runs mutants against the proofs instead (18
mutants of the core, the Lean model and the Veil model, each of which must
fail inside a named theorem); see "Mutation check" in
`verification/goose/README.md`.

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
- `core-decide-no-deadline` was at first caught only as a hang. Past the
  deadline the wake-up is already due, so the waiter spins without letting
  simulated time advance, and the run was killed by the `go test` timeout
  after 136 s. The deadline half of P8 never got to run. The workload now
  steps every client's core through a watchdog (`busyLoopWatchdog` in
  `sim_test.go`) that panics with a P8 violation once a client takes 10,000
  steps at one clock reading, so the mutant fails in 16 s with
  `P8: busy loop`. A panic is the only way out: the spinning goroutine is
  inside the driver.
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

# Fuzzing the driver

`FuzzDecode` fuzzes the item decoder alone. `driver_fuzz_test.go` fuzzes the
driver's handling of store answers as a whole: native Go fuzz targets that
run two `Client`s through the public API (`AcquireLock`, heartbeats,
`ReleaseLock`, `Close`, `IsExpired`, `FencedWrite`, `Get`) under
`testing/synctest`, against `internal/sim`'s store.

```sh
go test -run '^$' -fuzz=FuzzDriverNetwork -fuzztime=5m -parallel 8 .
go test -run '^$' -fuzz=FuzzDriverStore   -fuzztime=5m -parallel 8 .
```

An input is two op scripts (one per client: acquire, sleep, act if not
expired, heartbeat, release, fenced write, get, close; the high nibble is an
argument such as a wait), two network scripts, and a configuration byte
(one of four valid lease, heartbeat, pause and clock-error settings).
`FuzzDriverStore` adds a byte string that puts an item in the table at the
start. A network script gives each request of a client one byte, whose
high nibble is the request's fate:

| fate | what happens |
|---|---|
| pass, slow pass | applied; the answer is delayed up to 2.25 s |
| late | the request reaches the store after up to 3 s; the client may have given up |
| applied, error | applied; the client sees throttling, 5xx, a reset, or a cancelled transaction |
| not applied, error | the client sees the same errors; nothing is applied |
| fatal | AccessDenied, Validation, ResourceNotFound, UnrecognizedClient |
| made-up answer | a ConditionalCheckFailed (or a GetItem answer) with the item the store holds, held a request ago, or none; in `FuzzDriverStore`, also malformed items (24 kinds: a missing, mistyped or out-of-range attribute, fence above version, huge or negative numbers, an empty item) |
| twice | applied twice |
| applied, hang | applied; no answer before the client's timeout |
| hang | not applied; no answer |

An exhausted script means every later request passes. The store stays a
correct linearizable model: the fuzzer picks what the network lets the client
see and whether the request reached the store. A made-up answer is either
what the store held or malformed, never a well-formed lie (a well-formed item
that says "released" while the store holds a live lease would make an
exclusion failure the harness's own doing).

## The oracles

| | check |
|---|---|
| no panic | any panic fails the input, including the busy-loop watchdog of `sim_test.go` (10,000 core steps at one clock reading) |
| P1 | as in the workload: no action taken because `IsExpired` was false lands after a later acquisition (`FuzzDriverNetwork` and `FuzzDriverStore` without a seeded malformed item) |
| P2 | every fence `AcquireLock` reports is one the store applied for that client; the store's own checks (a fence never decreases, version steps by one) |
| P3 | the store checks that applied fenced writes have non-decreasing fences |
| P8 | `AcquireLock` returns within lease + wait + RPC timeout; `Get` and `FencedWrite` within an RPC timeout; `SendHeartbeat` and `ReleaseLock` within two leases and four RPC timeouts; `Close` the same per session |
| `IsExpired` | true after `ReleaseLock` returns, after `Close`, after a fatal heartbeat or release error, and whenever the session has ended |
| retries | requests sent by a client stay under `4 + 2*(10 + answered/10) + 4*ops + 4*(elapsed / half a poll)`: ten tokens to start, a tenth per answered request, one unpaced resolving read per paced retry, and a send per half poll |
| P10 | a malformed item delivered to an `AcquireLock` (or `Get`) makes it return a `*DecodeError`, never a lock; with a malformed item in the table no acquisition is applied |

The classification "malformed" uses the driver's own `decode`, so the P10
oracle depends on `FuzzDecode`'s result for `decode` itself.

## Can it fail?

Three mutants of the driver, each caught by the first corpus pass or within
40 s (they were reverted):

- a read of a malformed item is treated as a transient error instead of a
  fatal one (`store.go`): `FuzzDriverStore` fails on a seed (P10);
- `Lock.IsExpired` ignores that the session ended (`lock.go`):
  `FuzzDriverNetwork` fails on a seed (`IsExpired` after a fatal error,
  release and close);
- `retryBudget.delay` always returns zero, a retry storm (`retry.go`):
  `FuzzDriverNetwork` fails within seconds (23 requests in 58 ms).

## Results

5 minutes each, `-parallel 8`, on a host shared with other jobs:

| target | executions | new interesting inputs | findings |
|---|---|---|---|
| `FuzzDriverNetwork` | 3,080,909 | 80 | none |
| `FuzzDriverStore` | 3,216,243 | 85 | none |

**One finding, on a rerun after the merge.** A 60 s rerun of
`FuzzDriverNetwork` on 2026-12-12 failed the retry bound: 129 requests in
5.8 s, every one answered. The input
(`testdata/fuzz/FuzzDriverNetwork/5de69f67a82f97df`, kept as a seed) has a
waiter whose reads are answered at once, with no network delay. At its
deadline the core's wake time is the deadline itself (`wakeAt` caps it
there), so after each read the core asks to sleep until now, and the driver
read again at once. It re-read for as long as the millisecond clock stood
still: about 120 reads at time 5801 ms, until the clock reached 5802 and the
core gave up. With real network latency this is at most a read or two, but
it is a spin. The fix is in the driver (`client.go`, `CmdSleepUntil`): a wake
that is already due waits for the next millisecond, after which the core,
past its deadline, gives up. The core and its proofs are unchanged. The
seed now passes, and both targets then ran 3 minutes each with no failure.
This changed one simulation mutant's symptom: `core-decide-no-deadline` now
fails P8 (`AcquireLock` overruns its bound) instead of tripping the
busy-loop watchdog.

About 10,000 to 17,000 executions per second across 8 workers. The seed
corpus (`f.Add`, 8 inputs for the network target and 33 for the store target)
covers each fate, each malformed-item kind (as a seeded item and as an
answer), and a store that throttles every request.

Earlier runs failed on the oracles themselves, not the driver, and were
fixed: the retry limit counted the unpaced resolving read once (a 27-request
loop of made-up "no item" answers was under the paced limit of 26 by one);
and an action's fence was read from the lock after its check, when the
session could already have ended (fence 0).

## Limits

- The fuzz targets run no DynamoDB Local, so `TestMain` skips starting it
  under `-fuzz` (it would hold the fuzz workers' stdout open and hang the
  coordinator at the end of the run).
- Two clients and one key. A script is as long as the fuzzer makes it; once it
  runs out, requests pass. Op sleeps total a few seconds of simulated time, so
  long waits and many lease expiries are rare.
- The clocks are exact (A1 holds with margin) and actions take at most the
  pause bound, so P1 holding is the expected result, not a test of A1 or A3.
- A well-formed answer that lies is not generated: it would break the
  store's linearizability, which these properties assume (A5).
- The bounds for `SendHeartbeat`, `ReleaseLock` and `Close` are generous
  (two leases); P8's documented bound is for `AcquireLock`.
- Goroutine scheduling under `synctest` is not deterministic, so a failing
  input may need several replays.

# Model monitor

The workload checks properties of a run. The model monitor checks that the
run is a run of the Veil protocol model (`docs/veil-model.md`): it replays
each simulation run of the real driver and core, step by step, through the
model's own transitions, and fails on any step the model refuses. This tests
the hypotheses a refinement of the core to the model rests on, on the real
driver code: the events the core sees are what the store did, the core's
clock is the model's time, and nonces are fresh.

## What it checks

The oracle (`verification/monitor/Oracle.lean`) is the model's executable
extraction, the code `#model_check compiled` runs, as a program that
executes a list of action labels on a model state and prints the state.
`monitor_test.go` keeps one model state for a whole run, with one model
client per client slot (three), and drives it through the run's trace:

| Run event | Model actions |
|---|---|
| core step: Idle, Acquire | `startAcquire` |
| Reading, ReadDone | `recvAcquireRead`, then optionally `sendAcquire` or `giveUp` |
| Reading or Resolving, ReadFailed | `retryRead` or `giveUp` |
| Waiting, Wake | `sendAcquire`, `giveUp`, `poll` or none |
| Writing, CasOk or CasConflict | `recvAcquire`, then optionally `sendAcquire` or `giveUp` |
| Writing, CasUnknown | `acquireTimeout` or `giveUp` |
| Resolving, ReadDone | `recvAcquireResolve`, then optionally `sendAcquire` or `giveUp` |
| Holding, Renew or Release | `sendHeartbeat` or `sendRelease` (or none) |
| Renewing, CasOk or CasConflict | `recvHeartbeat`, then optionally `sendRelease` |
| Renewing, CasUnknown | `heartbeatTimeout` or `crash` (the lease ran out) |
| RenewResolving, ReadDone | `recvHeartbeatResolve`, then optionally `sendRelease` |
| RenewResolving, ReadFailed | `retryRead` or `crash` |
| Releasing, any answer | `finishRelease` |
| store executes a GetItem whose answer the client received | `storeRead` |
| store executes a PutItem for the request in flight | `storeApply` |
| store executes a PutItem the client timed out on | `applyZombie` |
| store executes a request a second time (Duplicate fault) | `sdkRetry` |
| store applies a fenced write | `fencedWrite` |
| a client is killed | `crash` |
| simulated time passes | `tick`, one per millisecond |

Around each core step the monitor requires that: before it, the core state
and the slot's model fields are related (`rCheck`: same phase, version,
fence, lease start, observation, pending write, request and read slots, with
nonces renamed to the model's numbering and the clock offset added) and the
event is what the model's response slot holds (`eCheck`); after it, the
relation holds again and the model sent what the core's command asks for,
at the step's time (`cmdCheck`). The model must have a candidate action
sequence that gets from one to the other. When a store event runs, the
model's lock record must equal the store's, before and after. After every
event the relation is rechecked for all slots, and the model's own ghost
flags (P2 `fenceDecreased`, P3 `resBad`, P5 `lostWrongly`) and P1 over its
`valid` predicate are read.

The relations are written for this monitor from the correspondence above.
They are a hand transcription of `R`, `E` and `CmdR` in
`verification/refinement/DynamoLockRefinement/Relation.lean`, which the
refinement proof uses. A clause missing from the transcription would not
show as a divergence on correct code, so it is checked separately, below.

## Checking the monitor's relations against Lean

`scripts/check-monitor-relation.sh` compares the three Go functions with the
Lean definitions:

1. `DYNAMOLOCK_RELATION_SAMPLES=<file>` makes `TestModelMonitor` write
   samples (`monitor_relation_test.go`). At each core step the replay
   evaluates `rCheck` on the state before and after the step, `eCheck` on
   the event, and `cmdCheck` on the command, against the model client's
   fields. A sample is one such evaluation: the core state, event or
   command (every field of the flat Go struct, times with the clock offset
   added, nonces renamed to the model's), the model client's 31 fields
   (those of `View` in `Veil.lean`), and the monitor's verdict. The
   candidate model steps that the monitor rejects are sampled too. For each
   evaluation the file also holds 31 more, with the view changed in one
   field at a time, each with the monitor's verdict on the changed view.
   Per seed, two evaluations are kept per relation, core kind and verdict.
2. `verification/monitor/RelationCheck.lean` rebuilds the core values and
   the view from each line, evaluates `R`, `E` and `CmdR` with `decide` in
   the Lean interpreter, and fails on any line where the verdict differs.
   It runs in `target/veil`, after `lake build DynamoLockRefinement.Relation`.

The perturbations are what make a missing or misdirected clause visible:
if the Go code never reads a field the Lean definition reads, the samples
that change that field disagree. On 24 seeds (`RELATION_SEEDS`, default 24)
the check reads about 46,000 lines (the number varies by 1 to 2% between
runs, as the traces do): 14,000 `R` that hold and 14,000 that fail, for
example, with `C` and `E` in the same proportion as the table of the last
run printed by the script (`C` holds 9,317 and fails 4,987; `E` holds 10,618
and fails 449; `R` holds 6,687 and fails 14,282, in the run of
2026-12-12). Every line agrees. It takes about 20 s for the Go side and 6 s
for Lean when the refinement is built.

To show the check can fail, one clause was changed in the Go transcription
(`heldR`: the lease-start comparison `v.stamp == s.LeaseStart+off` replaced
by `true || ...`, not committed). The monitor still passes with it: no
replayed step has a lease start that differs. The Lean check fails: 77 of
46,124 samples disagree with `Relation.lean` (the perturbations of `stamp`
in `Holding`, `Renewing` and `RenewResolving` states), and the script exits
with status 1. Reverting the line brings back full agreement.

What the check does not cover: the samples come from the states the
workload reaches, plus one-field changes of them, not from every pair of
core state and view. A clause that matters only for a combination of
fields the runs never produce could be missed. `Relation.lean` also
demands some things the monitor does not need to check on real runs (a
record version of at least 1, a nonce of at least 1, `Version + 1 < 2^64`
for a renewing core); the real runs satisfy them, and no perturbation
changes the core side, so they are not tested.

## Exact clocks

The model has one real time. Monitored runs therefore use clocks that equal
real time: no drift, no pause between an `IsExpired` check and its action
(`monitorParams`), and each client's clock origin is a whole millisecond
after the run's start, so a client's `now` differs from model time by a
constant that the monitor checks at every step. `holdMax` is the client's
hold window and `waitMin` its lease, both in milliseconds. Monitored runs
differ from the workload's in two more ways, both because the model has one
session per client and one owner id per client: a slot keeps its owner id
(slot + 1) when its client is replaced after a crash, and a client that
still holds a lock it did not release stops (is killed) instead of starting
another session beside it.

## Build and run

```sh
scripts/build-veil-oracle.sh                       # about 5 minutes; 30 s to relink
DYNAMOLOCK_MONITOR=1 go test -run TestModelMonitor -v .             # 200 seeds
DYNAMOLOCK_MONITOR=1 SIM_SEEDS=500 go test -run TestModelMonitor -v .
DYNAMOLOCK_MONITOR=1 SIM_SEED=17 go test -run TestModelMonitor -v .
scripts/check-monitor-relation.sh                  # the relations against Lean, ~30 s
```

The script builds `target/veil-oracle/ModelCheckerMain` in its own copy of
the Veil workspace (`target/veil-monitor`), from `Protocol.lean` up to
`#gen_spec`, then `#gen_executable`, and smoke-tests one acquisition. The
test skips without `DYNAMOLOCK_MONITOR` or without the binary
(`DYNAMOLOCK_VEIL_ORACLE` names another path). The driver has one hook for
it, an unexported `Client.stepTrace` called from `Lock.stepWith` (a nil
check per step when unused); the store has a `Trace` callback.

## Results

500 seeds (`SIM_SEEDS=500`, 31 s on 64 cores), two simulated minutes each,
three clients, the faults of the workload:

- 473 runs replayed to the end; 27 stopped outside the model (5.4%); 0
  diverged.
- 750,674 of 770,979 trace events replayed (97.4%), including 379,813 core
  steps, each matched to a model action sequence (none ambiguous), 61.5
  million model ticks, 42,530 `storeApply`, 1,632 `applyZombie`, 1,892
  `sdkRetry` and 37,361 applied fenced writes, 29 of them after their
  session had ended.
- Skipped without a model action: 19,161 GetItem executions whose answer the
  client never saw, 305 writes that landed after the model had forgotten
  them and failed their condition, 7,914 steps of killed clients.
- The model's own properties: no P1, P2, P3 or P5 violation in any replay.

Every outside-the-model stop is the same: **a write that timed out landed
after a newer write of the same client had timed out too**. The model keeps
one such "zombie" write per client and a newer timeout replaces the older
one, so the older write's landing is an environment behaviour the model does
not have. The real client can have two: the replay stops there, and the
events after it are not checked. About one run in twenty reaches this.

### A mutant the property checks miss

Dating a new lease from the answer instead of from the send (in
`internal/core/core.go`, `stepWriting` on `EvCasOk`: `s.Cur.At` replaced by
`now`; not committed) is the model's `stampAtSend := false` (Veil check 5).
With it:

- `TestSelfCheckingWorkload` over 500 seeds passes: the workload does not
  make an acquisition's answer slow enough, at the margin, for P1 to fail.
- `TestModelMonitor` over 500 seeds fails every seed, at the first
  acquisition, with `R after: lease start: core 32 (model time 32), model
  17`: the model started the lease when the request was sent.

The monitor sees the mistake at the step where it is made. The property
checks need a run where the late stamp lets two holders overlap.

## Limits

- The monitor shows that these runs are runs of the model. It does not
  show that every run is: the seeds cover the workload's faults, not every
  interleaving, and goroutine scheduling under `synctest` is not
  deterministic.
- A run stops at the first event outside the model (5.4% of runs) and the
  rest of that run is unchecked.
- The model has three clients, one key, one session per client, one owner
  id per client, and times and versions as the model's bounded naturals; the
  monitored runs avoid what it cannot express (sessions alongside each
  other, a new owner id after a crash) instead of testing it.
- Time is whole milliseconds. Several events in one millisecond are checked
  in the order the trace recorded them, which is a legal order, not the
  only one.
- A divergence is a bug in the core, the driver, the simulated store, the
  oracle, or the monitor's relations. The first three are what the test is
  for; telling them from the last two takes reading the step. The relations
  are checked against `Relation.lean` on samples only (see above).
- The one mutant above shows the monitor catches a lease-start error. It was
  not run against every design flag of the model.
