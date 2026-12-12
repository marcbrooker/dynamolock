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
