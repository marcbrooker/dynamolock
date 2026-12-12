# Refinement: the Go core implements the Veil session

Status: 2026-12-11. Covers the whole core: acquisition, heartbeat and
release. Ported from lease-client's `verification/refinement` (its
`docs/refinement.md`), with the Go core's Lean model in place of the Aeneas
translation of the Rust core.

## What is proved

`DynamoLockRefinement.step_sim`
([`verification/refinement/DynamoLockRefinement/Simulation.lean`](../verification/refinement/DynamoLockRefinement/Simulation.lean))
is stated for every core state, event, time and nonce:

```lean
theorem step_sim (hg : Good th cfg) (hR : R st (view s c)) (hE : E me ev (view s c))
    (hnow : s.now = now.toNat) (hn : s.nonceCtr = nonce.toNat) (hn1 : 1 ≤ nonce.toNat) :
    Sim th c s (step cfg me st ev now nonce)
```

`step` is `DynamoLock.M.step`, the Go core's `Step` as a pure Lean function
(`verification/goose/DynamoLock/Model.lean`), which
`verification/goose/DynamoLock/Proof/Core.lean` proves the Goose translation
of `internal/core/core.go` returns. The Veil side is the transition relation
Veil generates for each action (`A.ext.tr`) of
`verification/veil/DynamoLock/Protocol.lean`, the model the model checker
runs and the invariant of `docs/veil-model.md` is proved for.

`step_sim` says that the core's step is matched by zero, one or two actions
of session `c` in the model. The model state afterwards is related to the
core's new state by `R`, and the model session has sent what the core's
command asks for (`CmdR`), at the same model time.

`is_valid_sim` links the core's lease check (`isValid`) to the model's
`valid` predicate, which the `mutual_exclusion` property (P1) is stated
over.

The axiom audit (`DynamoLockRefinement/Audit.lean`) reports `propext`,
`Classical.choice` and `Quot.sound`, and no `sorry`.

### The relations

- `R st v`: by the core state's kind tag (`Kind'`), which model phase the
  session is in, which of its request and read slots are in use, and the
  values the kind uses: the fence, version and lease start of a holder, the
  current request's nonce and send time, the previous observation and the
  one tracked `Unknown` write. The core's `State` is one flat structure; the
  fields a kind does not use are unconstrained. Words map to their `toNat`
  values.
- `E me ev v`: the model's response slot holds what the event carries. An
  absent record is version 0 and released in the model. A present record's
  owner bit is `decide (Owner = me)`, where `me` is the core's owner id; with
  `shareOwner`, sessions of one process share `me`, and the model's
  response then says "mine" for every record.
- `CmdR cmd v now`: a read or conditional write the core asks for is in
  flight in the model with the same expected version, fence, nonce and send
  time; `Acquired` means the model session holds with that fence; the
  outcomes that end a session (`NotAcquired`, `Lost`, `Released`,
  `NotReleased`, `Expired`) mean it is idle.
- `Good th cfg`: every design flag on (`stampAtSend`, `waitFromReceive`,
  `resolveByWriter`, `checkWriterOnConflict`, `checkFence`), the model's
  waiter timeout equal to the configured lease, and the model's version
  bound above every word (`2 ^ 64 < maxVer`). `shareOwner`, `sdkRetries`,
  `fencing` and the time bound are free.

### How the steps correspond

| Core state | Event | Model actions |
|---|---|---|
| Idle | Acquire | startAcquire (or nothing, past the deadline) |
| Reading | ReadDone, the attempt's pending write | recvAcquireRead (becomes holder) |
| Reading | ReadDone, other | recvAcquireRead, then sendAcquire, giveUp or nothing |
| Reading / Resolving | ReadFailed | retryRead, or giveUp |
| Waiting | Wake | sendAcquire, giveUp or poll |
| Writing | CasOk | recvAcquire |
| Writing | CasConflict, own write | recvAcquire |
| Writing | CasConflict, other | recvAcquire, then sendAcquire, giveUp or nothing |
| Writing | CasUnknown | acquireTimeout, or giveUp |
| Resolving | ReadDone, own write | recvAcquireResolve |
| Resolving | ReadDone, other | recvAcquireResolve, then sendAcquire, giveUp or nothing |
| Holding | Renew | sendHeartbeat |
| Holding | Release | sendRelease |
| Renewing | CasOk, or CasConflict with own write | recvHeartbeat, then sendRelease if a release is pending |
| Renewing | CasConflict, a record of this session no tracked write produced | recvHeartbeat (keep the lease start), then sendRelease if a release is pending |
| Renewing | CasConflict, other (Lost) | recvHeartbeat |
| Renewing | CasUnknown | heartbeatTimeout, or crash (lease run out: `Expired`, or `NotReleased` with a release pending) |
| Renewing / RenewResolving | Release | nothing (the request is remembered) |
| RenewResolving | ReadDone | recvHeartbeatResolve (landed, not landed, untracked, or lost), then sendRelease if a release is pending |
| RenewResolving | ReadFailed | retryRead, or crash (lease run out, as above) |
| Releasing | any write outcome | finishRelease |
| any | ignored event | nothing |

"Then sendAcquire, giveUp or nothing" is the waiter's decision (`decideW`),
proved once as `decide_sim`. The own-write correspondence is
`own_of_ownWrite` and `not_own_of_ownWrite`: the core's `ownWrite`
recognises a record exactly when it names the core's owner, is not
released, and was written by a nonce the model session tracks, and both
date the lease from that write's send time.

The holder's checks compare the record's fence with the session's before
anything else (`stepRenewing`, `stepRenewResolving`); that is the model's
`checkFence`, which `Good` requires. With `shareOwner` it is what keeps one
session from taking another's record for its own (U4, model check run 9).

### Mutation check

One-line changes to the Go model's Lean copy make `step_sim` fail:

- **Forgetting a timed-out write.** In `stepResolving`, the mutant passes
  the old pending write to `decideW` instead of the current one
  (`s.HasPending' s.Pending'` for `true s.Cur'`). The proof fails at the
  `Resolving` case: the model's `recvAcquireResolve` tracks the timed-out
  request, and the core no longer does.
- **Matching a holder's record by owner alone** (dropping the fence
  comparison in `stepRenewing`). The proof of the `Renewing` case no longer
  goes through. This one breaks the proof script's structure as well as its
  argument, so it is weaker evidence than the first.

`scripts/proof_mutants.py` runs these and other mutants automatically, in a
separate worktree, and checks which theorem fails (results in
`verification/goose/README.md`).

### Whole runs

`DynamoLockRefinement/Runs.lean` lifts `step_sim` to runs. `Run th cfg me c`
is a joint system whose states pair a core state with a Veil state. Session
`c` is the Go core with owner id `me`, and the Veil model plays everything
else. It has five moves:

- `init`: a fresh core (`mkIdle`) with an initial model state.
- `env`: any model action that is not one of session `c`'s own: the store
  answering or applying a late write, the SDK's retry, `tick`, fenced writes
  (the application issues those, not the core), and every action of every
  other session, whether of this process (same `me`, with `shareOwner`) or
  another.
- `core`: `step` on an event the model's response slots agree with (`E`),
  at the model's time and with its next nonce. The model follows with
  session `c`'s actions.
- `restart`: the process dies and starts again with a fresh core, and the
  model takes `crash`, which parks any in-flight write as one that can
  still land.
- `restartIdle`: the same while the model session is idle, which the model
  sees as no step.

The theorems:

- `env_same` is the frame lemma: no environment action changes any field of
  `c` that `R` reads. A check that its proof constrains something: adding
  the response bit `rsOk` to what the environment must preserve makes it
  fail, at exactly `storeApply` and `sdkRetry`.
- `next_split`: every action of the model Veil assembles (all 22 labels) is
  one of `c`'s or an environment action, so `env` leaves nothing out.
- `run_core`: from any point of a run, a core step on such an event is
  matched by the model, so the run continues. `run_restart`: a restart is
  always possible.
- `run_R` and `run_reachable`: every state of every run is related by `R`,
  and its model state is reachable in Veil's assembled transition system.
- `run_is_valid`: on a run, the core's `isValid` implies the model's
  `valid` in a reachable state, the predicate P1 is stated over.
- `run_fencing` and `run_owner_only`: every model state along every run of
  the core satisfies P2 and P3, and P4, given `checkFence` (which `Good`
  also requires). These combine `run_reachable` with the inductive
  invariant (`reachable_fencing`, `reachable_owner_only`,
  `docs/veil-model.md`), so they hold for any number of sessions and with
  no bound on time, versions or nonces.

Together these say that every run of the core, in any environment the
model allows, is matched step by step by a run of the model, and that the
fencing properties hold along it.

`MultiRuns.lean` (after lease-client's) puts a Go core at every session in
a set `Cores`, session `c` with its own configuration `cfg c` and owner id
`me c`. The model plays the store, the network, the clock, fenced writes
and the sessions outside `Cores`. One core's step is followed by its
session's own model actions, which are environment actions to every other
core. `multiRun_run` projects a multi-core run onto a `Run` for each of its
cores, so the run theorems carry over to all of them at once:
`multiRun_R`, `multiRun_reachable`, `multiRun_is_valid`,
`multiRun_fencing` and `multiRun_owner_only`.

## The Lean version split, and the textual link

The Go core's model is built on Perennial, on Lean 4.36. The Veil workspace
is on Lean 4.35. Lean cannot import across the two, so the refinement does
not import `verification/goose/DynamoLock/Model.lean`. Instead:

- `DynamoLockRefinement/Goose.lean` declares, in plain Lean, the names the
  model uses: `w64 = BitVec 64`, `uint.Z` as Perennial defines it (the
  unsigned value as an `Int`), `GooseExts` (unused, a parameter only), and
  each Goose-generated structure with the same name, fields, field order and
  field types. `zeroValDef` is given by explicit zero values, with a lemma
  for each (`Record.zero_eq`, `Sent.zero_eq`, `Observation.zero_eq`).
- `DynamoLockRefinement/Model.lean` is Model.lean's text from
  `namespace Perennial` to the end, byte for byte, under a different
  header.

**This link is checked by script, not by Lean.**
`scripts/check-model-copy.py` fails unless the copy's text from
`namespace Perennial` on is identical to Model.lean's, every mirrored
structure's field list is identical to the one Goose generates in
`verification/goose/DynamoLock/Code/cirello_io/dynamolock/v5/internal/core.lean`,
and every structure Model.lean names is mirrored. What it trusts: that the
same Lean text means the same functions under Lean 4.35 and 4.36 over these
definitions (the model uses only `BitVec` arithmetic and comparisons,
`Bool`, `Int` and structure projections), and that the mirrored zero values
are Goose's (each is a structure of `0` and `false`, which is what Goose's
generated `zero_val` instances reduce to with Perennial's `ZeroVal w64 = 0`
and `ZeroVal Bool = false`). `scripts/check-refinement.sh` runs the check
before building.

## What is assumed, not proved

These are the hypotheses of `step_sim`. Each is an obligation on something
outside the core.

- **`E`: the event is what the store returned.** Proved from a model of
  the store, except for the parts listed here. The driver builds each event
  with two pure functions of `internal/core`, `ReadEvent` and `CasEvent`,
  from the outcome of the request (found, absent, failed; applied, condition
  failed with or without an `ALL_OLD` item, other error) and the decoded
  record. The Goose proofs say the Go functions return their models
  (`ReadEvent.wp_proof`, `CasEvent.wp_proof`, `RecordValid.wp_proof`).
  `Driver.lean` then proves `E_readEvent` and `E_casEvent`: given that the
  outcome code is faithful to the store's record (`ReadFaithful`,
  `CasFaithful`) and the model's response slots hold that record
  (`SlotsOf`) and say whether the condition held (`rsOk`), the event
  satisfies `E`. So a read event carries the store's record, absent as
  version 0 and released; `CasOk` only when the condition held;
  `CasConflict` only when it failed, with the record the store holds; and a
  present record has version at least 1, from `RecordValid` which `decode`
  runs on every item (`recordValid_version`, `recordValid_spec`). A failure
  whose `ALL_OLD` record satisfies the condition, or a missing record for an
  "absent" condition, becomes `CasUnknown`, never a conflict.

  What stays trusted, as the hypotheses of those theorems:
  - DynamoDB's documented behaviour: a conditional `PutItem` is atomic and
    applies exactly when its condition holds on the current record;
    `ALL_OLD` is that record; a `ConsistentRead` `GetItem` returns the
    current record. The theorems take these as `ReadFaithful`,
    `CasFaithful` and the `rsOk` hypothesis.
  - The AWS SDK: that a nil `Item`, a `ConditionalCheckFailedException` and
    a nil error mean what `store.go` takes them to mean.
  - `store.go` itself: that `read` and `cas` pass `ReadEvent` and
    `CasEvent` the right outcome code and the record `decode` returned,
    and that `lock.go` and `client.go` hand the core the event unchanged.
    This is code review plus the simulation, not a proof.
  - Number parsing (`strconv.ParseUint`) and the DynamoDB number format; the
    encode/decode round trip (the record the store holds is the record
    `encode` was given), which `FuzzDecode` and the simulation test.
  - That the model's response slots hold the store's record at the point the
    request took effect (the Veil model's definition of a response).

- **Clock.** The core's `now` equals the model's real time. That the
  model's single discrete clock is a sound abstraction of drifting clocks
  read in milliseconds is not proved here. What is proved, in
  `verification/goose/DynamoLock/Proof/Clocks.lean`, is the timing
  inequality that abstraction rests on (`docs/spec.md` 3.2): over real
  time and clocks within `[1-ρ, 1+ρ]`, the holder's `isValid` window is
  short enough to precede any `mayWrite` takeover. The abstraction itself is
  still argued.
- **Nonces.** The driver passes the model's next nonce, which is fresh and
  non-zero. In a deployment nonces are random and unique (A9), which maps
  injectively onto the model's counter.
- **The model monitor's relation.** The monitor (`docs/simulation.md`,
  "Model monitor") carries a hand transcription of `R`, `E` and `CmdR`
  in Go (`rCheck`, `eCheck`, `cmdCheck`). It is checked against the Lean
  definitions here, not proved equal: `scripts/check-monitor-relation.sh`
  evaluates both on about 46,000 samples from 24 seeds, each real
  evaluation with 31 variants that change one field of the model view, and
  every verdict agrees. Dropping the lease-start clause from the Go side
  makes 77 samples disagree. The samples are finite, so a clause that
  matters only for field combinations the runs never reach is not
  covered.
- **`Good`.** Every design flag on, `waitMin` equal to the lease, and (for
  `is_valid_sim`) `holdMax` equal to the hold window.

## What is not covered

- **P1 and P5 along runs.** `run_is_valid` takes a run to a reachable model
  state where the core's valid lease is the model's `valid`. P1 and P5
  hold in every reachable state with cvc5's answers trusted
  (`check-veil-invariants.py --p1`, `docs/veil-model.md`), but that result
  is on a separate module (`Models.DynamoLock.P1`) and is not a Lean
  theorem about `Sys`, so no run theorem for them is stated yet.
- **Environments the model cannot produce.** A run's environment is the
  model's, which keeps one timed-out write per session. A real network can
  deliver an older timed-out write after a newer one also timed out; the
  run theorems say nothing about such runs.

## Running it

```sh
python3.12 scripts/check-veil-invariants.py --keep   # once: the Veil module with its invariant, ~19 min
scripts/check-refinement.sh                         # model-copy check, build, axiom audit, ~1 min warm
scripts/check-monitor-relation.sh                   # the monitor's R, E, CmdR against Relation.lean, ~30 s
```

The workspace is `target/veil`, the copy of the Unveil Veil workspace that
`scripts/check-veil.sh` also uses. `check-refinement.sh` adds the
`DynamoLockRefinement` library to its lakefile, pointing at
`verification/refinement` in place, and builds `DynamoLockRefinement.Audit`
and its imports.

## Files

- `DynamoLockRefinement/Base.lean`: the Veil types at their instance, `vsimp`.
- `DynamoLockRefinement/Invariants.lean`: `reachable_inv`, `reachable_fencing`,
  `reachable_owner_only` (`docs/veil-model.md`).
- `DynamoLockRefinement/Veil.lean`: one lemma per Veil session action
  (`*_sim`). Each says the action is enabled and gives the session's fields
  afterwards, proved against Veil's generated transition.
- `DynamoLockRefinement/Goose.lean`, `Model.lean`: the mirrored structures and the
  copy of the Go core's model.
- `DynamoLockRefinement/Relation.lean`: `R`, `E`, `CmdR`, `Good`, `Sim`.
- `DynamoLockRefinement/Driver.lean`: `E_readEvent`, `E_casEvent`,
  `RecR_of_slots`, `recordValid_version`: the event the driver builds from
  the store's reply satisfies `E`.
- `verification/monitor/RelationCheck.lean`: evaluates `R`, `E`, `CmdR` on the
  monitor's samples (`scripts/check-monitor-relation.sh`).
- `DynamoLockRefinement/Simulation.lean`: `decide_sim`, the own-write lemmas,
  one lemma per core state, `step_sim` and `is_valid_sim`.
- `DynamoLockRefinement/Runs.lean`: the joint system `Run`, the frame lemma
  `env_same`, `next_split`, and the run theorems (`run_core`,
  `run_restart`, `run_R`, `run_reachable`, `run_is_valid`, `run_fencing`,
  `run_owner_only`).
- `DynamoLockRefinement/MultiRuns.lean`: the joint system with several cores,
  `MultiRun`, and its theorems (`multiRun_run`, `multiRun_R`,
  `multiRun_reachable`, `multiRun_is_valid`, `multiRun_fencing`,
  `multiRun_owner_only`).
- `DynamoLockRefinement/Audit.lean`: axiom audit.
