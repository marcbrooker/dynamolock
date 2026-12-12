# Proofs about the Go core

The decision core, `internal/core`, is translated to Lean by
[Goose](https://github.com/mit-pdos/perennial/tree/lean/goose) and proved in
[Perennial](https://github.com/mit-pdos/perennial) (Lean branch, the
revision `lakefile.toml` pins).

| File | What it is |
|---|---|
| `DynamoLock/Code/...`, `DynamoLock/GeneratedProof/...` | Goose's translation of `internal/core` (generated; `scripts/translate.sh`) |
| `DynamoLock/Model.lean` | the core as plain Lean functions, one per Go function, following its control flow |
| `DynamoLock/Proof/Core.lean` | for each of the 44 Go functions, a Hoare triple: the call does not panic and returns its model (generated; `scripts/gen_specs.py`) |
| `DynamoLock/Proof/Props.lean` | `HoldWindow` is exactly the largest window the spec's inequality allows (3.2), computed without wrapping; `HeartbeatFits` is exactly the rule of section 4; `ConditionHolds` is the store's condition (1.3); `RecordValid`, the driver's decode check, gives version at least 1 and fence between 1 and version |
| `DynamoLock/Proof/Step.lean` | one step's guarantees: every write names this client and carries the step's nonce; acquiring writes create fence = version = observed + 1; holder writes keep the fence and write the next version; an acquisition acts only by its deadline, with timers at most a poll away; a holder's lease start is unchanged or the send time of one of its own writes; `Acquired` reports the fence it holds |
| `DynamoLock/Proof/Clocks.lean` | the real-time clock argument for P1 (spec 3.2), for the fork's `isValid`, `mayWrite` and the hold window `holdWindow` returns: clocks whose rate stays within `[1-ρ, 1+ρ]`, read in whole ms; a holder's valid action that takes effect within `δ` precedes any waiter's takeover; one ms past the bound fails. Port of lease-client's `LockCore/Clocks.lean` |
| `DynamoLock/Audit/Axioms.lean` | prints each result's axioms |
| `DynamoLock/Tactics.lean` | the proof automation for `Proof/Core.lean` |

What a Core triple says: from `isPkgInit`, running the Go function on any
arguments terminates without panicking and returns exactly the model's
value, under Goose's semantics of Go and the translation's `Assumptions`
(each Go function's body is its translation). So the properties proved about
the model hold of the Go code. The properties of the protocol across steps
and clients (P1 to P5) are for the Veil model and the refinement
(`verification/veil`, `verification/refinement`). `Proof/Clocks.lean` is the
exception for P1's timing: it proves the inequality behind the Veil model's
discrete clock, not that the discrete clock abstracts every real-time run.

## The clock proof without Mathlib

lease-client's `Clocks.lean` uses Mathlib's reals and `Int.floor`. This
project depends on Perennial, whose lake manifest has Iris, Batteries and
Qq but no Mathlib, and adding Mathlib would mean a large download and a
second set of definitions linked to `Props.lean` by a text check. Instead
`Proof/Clocks.lean` uses only core Lean: time is an `Int` count of ticks of
`1/S` ms for any `S ≥ 1`, the rate bound is multiplied through by `10^6`
(`(10^6 - ppm)(t₂ - t₁) ≤ 10^6 (c t₂ - c t₁) ≤ (10^6 + ppm)(t₂ - t₁)`), and
the whole-millisecond reading is `c t / S`. It imports `Props.lean` and
states its theorem with `HoldOk`, `holdWindow`, `isValid` and `mayWrite`
themselves, so no copy of the inequality can drift from the one the Go code
is proved to compute. The cost is the grid: the theorem holds for every
resolution `S`, but not for a clock with readings off every finite grid.
The proof uses `omega` and `grind`, no Mathlib tactics.

## Mutation check

`scripts/proof_mutants.py` (python3.12) shows that the proofs reject wrong
code, not only accept the right code. Each mutant is an exact
(file, old text, new text) replacement that must match once, in
`internal/core/core.go`, `DynamoLock/Model.lean` (the same text is changed in
its refinement copy), or the Veil model. The script applies it in a git
worktree under `target/proof-mutants/` (HEAD plus your uncommitted changes to
tracked files, or HEAD alone with `--committed`), rebuilds what it affects,
and requires the build to fail inside a named theorem. Your checkout is never
edited; `.lake` and `target/veil` are copy-on-write clones (`cp --reflink`),
so build both in the checkout first. The worktree is removed with
`git worktree remove`. Mutants run one at a time, each Lean job capped at
30 GiB and 8 threads.

```sh
GOOSE_BIN=<dir with goose and proofgen> python3.12 scripts/proof_mutants.py
python3.12 scripts/proof_mutants.py --list
python3.12 scripts/proof_mutants.py wake-at-lease-end
```

Four kinds:

- `goose`: mutate `core.go`, regenerate the translation, build
  `DynamoLock.Proof.Core`. The function's `wp_proof` must fail, because the
  Go function no longer returns its model.
- `model`: mutate `Model.lean`, build `Proof/Props.lean` and `Proof/Step.lean`.
  A property of the model must fail.
- `refinement`: the same mutation, then build `DynamoLockRefinement.Audit`
  in the Veil workspace. A step of the refinement must fail.
- `veil`: mutate `Protocol.lean` and model-check run 1 only; the named
  property must be violated. `scripts/check-veil.sh` already runs the design
  flag mutants (runs 4 to 9: U1, response-time leases, U2, U4 and others), so
  this kind has only mutants of the model's own text.

A run on 2026-12-12 (host with 64 cores; all 18 caught):

| Mutant | Kind | Failed in | Seconds |
|---|---|---|---|
| `acquired-at-response`: acquired lease dated from the response | goose | `stepWriting.wp_proof` | 407 |
| `renewed-at-response`: renewed lease dated from the response | goose | `stepRenewing.wp_proof` | 404 |
| `forget-timed-out-write`: an Unknown write is not kept as pending | goose | `stepResolving.wp_proof` | 401 |
| `read-forever`: an unresolved heartbeat is read past the lease | goose | `stepRenewResolving.wp_proof` | 408 |
| `ignore-release`: a Release during a heartbeat is dropped | goose | `stepRenewing.wp_proof` | 406 |
| `wake-at-lease-end`: a waiter sleeps to the lease end, no polling | goose | `wakeAt.wp_proof` | 400 |
| `write-after-lease`: a waiter writes a millisecond late | goose | `mayWrite.wp_proof` | 395 |
| `hold-equals-lease`: hold window from the lease, not lease-1 (U1) | goose | `HoldWindow.wp_proof` | 195 |
| `heartbeat-fits-no-rate`: heartbeat rule ignores clock rate error | goose | `HeartbeatFits.wp_proof` | 271 |
| `fence-check-dropped`: heartbeat conflict not checked against the fence (U4) | goose | `stepRenewing.wp_proof` | 400 |
| `nonce-check-dropped`: own write recognised by owner alone (U4) | goose | `writtenBy.wp_proof` | 409 |
| `retry-dates-from-latest`: pending heartbeat dated from the latest request (U2) | goose | `ownWrite.wp_proof` | 406 |
| `model-renew-at-response`: the model dates a renewal from the response | model | `step_lease_start` | 42 |
| `model-hold-equals-lease`: the model's hold window has no margin (U1) | model | `holdWindow_spec` | 39 |
| `model-forget-timed-out-write`: the model forgets an Unknown write (P6) | refinement | `step_resolving_sim` | 31 |
| `model-fence-check-dropped`: the model skips the fence check (U4) | refinement | `step_renewing_sim` | 18 |
| `model-nonce-check-dropped`: the model matches by owner alone (U4) | refinement | `own_of_ownWrite`, `not_own_of_ownWrite` (also `step_reading_sim`) | 21 |
| `heartbeat-wrong-fence`: a heartbeat carries another fence (P4) | veil | `owner_only` | 390 |

Two mutants of the driver obligation were added after the driver's event
functions (`ReadEvent`, `CasEvent`, `RecordValid`) were merged, and run alone
on 2026-12-12 (both caught):

| Mutant | Kind | Failed in | Seconds |
|---|---|---|---|
| `cas-event-no-condition-check`: every condition failure with a record is a Conflict, even when the record satisfies the condition | goose | `CasEvent.wp_proof` | 405 |
| `model-cas-event-no-condition-check`: the same in the model | refinement | `E_casEvent` | 70 |

A `goose` mutant takes about 400 s because every proof in `Proof/Core.lean`
rebuilds after the regenerated translation; the whole run took about 2 hours.
Those mutants show the proofs tie `core.go` to the model line by line. The
`model` and `refinement` mutants show the properties and the refinement
depend on the model's content: they fail in a different, named proof.

Not covered: `core.go` and the model are mutated together by no mutant, so a
change to both that keeps them equal is caught only by the properties
(`model` and `refinement` kinds). The driver (`client.go` and others) is
outside the proofs; `scripts/sim_mutants.py` covers it.

## Re-checking

Needs Lean via elan (the toolchain in `lean-toolchain`) and Go (the version
`go.mod` requires).

```sh
cd verification/goose
lake update                 # once: fetches perennial and iris
lake build Perennial        # once: about 4 minutes
scripts/check.sh            # translation and generator up to date, build, axiom audit
```

`scripts/check.sh` fails if the checked-in translation differs from a fresh
one (`scripts/translate.sh` regenerates it), if `Proof/Core.lean` differs from
its generator, if anything uses `sorry`, or if any result depends on an axiom
other than `propext`, `Classical.choice` and `Quot.sound`.

A change to `internal/core` needs: `scripts/translate.sh`, a matching change
to `Model.lean` (and to the table in `scripts/gen_specs.py` for a new or
changed signature), `scripts/gen_specs.py`, then `scripts/check.sh`. Keep the
core in the style that proves cheaply: structs by value, `uint64` and `bool`
fields, `if` and `switch`, direct calls, no loops, maps, slices or 64-bit
literals in comparisons (`hasNext` instead of `MaxU64`).
