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

- **`E`: the event is what the store returned.** For a read or a conflict,
  the model's response slot holds the record the core receives, absent
  records as version 0 and released. Records the protocol writes have
  version at least 1. This is the driver's obligation (`store.go`), tested
  by the simulation, not proved.
- **Clock.** The core's `now` equals the model's real time. That the
  model's single discrete clock is a sound abstraction of drifting clocks
  read in milliseconds is argued (`docs/spec.md` 3.2), not proved here.
- **Nonces.** The driver passes the model's next nonce, which is fresh and
  non-zero. In a deployment nonces are random and unique (A9), which maps
  injectively onto the model's counter.
- **`Good`.** Every design flag on, `waitMin` equal to the lease, and (for
  `is_valid_sim`) `holdMax` equal to the hold window.

## Running it

```sh
python3.12 scripts/check-veil-invariants.py --keep   # once: the Veil module with its invariant, ~19 min
scripts/check-refinement.sh                         # model-copy check, build, axiom audit, ~1 min warm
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
- `DynamoLockRefinement/Simulation.lean`: `decide_sim`, the own-write lemmas,
  one lemma per core state, `step_sim` and `is_valid_sim`.
- `DynamoLockRefinement/Audit.lean`: axiom audit.
