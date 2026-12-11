/-
Runs with several Go cores at once (after lease-client's
LockRefinement/MultiRuns.lean).

`Run` puts one core in the model, as session `c`, and lets the model play
every other session. `MultiRun` puts a core at every session in `Cores`, each
with its own configuration and owner id, and lets the model play the store,
the network, the clock, fenced writes and the sessions outside `Cores`. A
step of one core is followed by that session's own model actions; to every
other core, those are environment actions (`EnvAct`: actions of another
session). So a `MultiRun` projects onto a `Run` for each of its cores
(`multiRun_run`), and every result about runs applies to all of them at
once: each core stays related to its session (`multiRun_R`), every model
state is reachable (`multiRun_reachable`), every core's lease check implies
the model's `valid` (`multiRun_is_valid`), and P2, P3 and P4 hold throughout
(`multiRun_fencing`, `multiRun_owner_only`).
-/
import DynamoLockRefinement.Runs

open Veil DynamoLockProtocol
open Perennial Perennial.DynamoLock.M

namespace DynamoLockRefinement

/-- `rs` with session `c`'s core replaced by `x` (Mathlib's `Function.update`,
which the Veil workspace does not have). -/
def upd (rs : Client → St) (c : Client) (x : St) : Client → St :=
  fun d => if d = c then x else rs d

@[simp] theorem upd_self (rs : Client → St) (c : Client) (x : St) : upd rs c x c = x := by
  simp [upd]

@[simp] theorem upd_ne {rs : Client → St} {c d : Client} {x : St} (h : d ≠ c) :
    upd rs c x d = rs d := by
  simp [upd, h]

/-- The joint system with a Go core at every session in `Cores`, session `c`
running with configuration `cfg c` and owner id `me c`.

* `init`: fresh cores and an initial model state.
* `env`: the model takes an action that is no core's own: one that is an
  environment action for every core.
* `core`: the core at `c ∈ Cores` takes a step exactly as in `Run.core`, and
  the model follows by `c`'s own actions.
* `restart`: the process at `c ∈ Cores` restarts with a fresh core, and the
  model takes `crash` for `c`.
* `restartIdle`: the same, while the model session `c` is idle; the model
  takes no step. -/
inductive MultiRun (th : VT) (cfg : Client → Cfg) (me : Client → w64) (Cores : Client → Prop) :
    (Client → St) → VS → Prop
  | init {s : VS} : Sys.init th s → MultiRun th cfg me Cores (fun _ => mkIdle) s
  | env {rs : Client → St} {s s' : VS} :
      MultiRun th cfg me Cores rs s → Sys.next th s s' → (∀ c, Cores c → EnvAct th c s s') →
      MultiRun th cfg me Cores rs s'
  | core {rs : Client → St} {c : Client} {s s' : VS} {ev : Ev} {now nonce : w64} :
      MultiRun th cfg me Cores rs s → Cores c → E (me c) ev (view s c) → s.now = now.toNat →
      s.nonceCtr = nonce.toNat → Steps th c s s' →
      R (step (cfg c) (me c) (rs c) ev now nonce).S' (view s' c) →
      CmdR (step (cfg c) (me c) (rs c) ev now nonce).C' (view s' c) s'.now → s'.now = s.now →
      MultiRun th cfg me Cores (upd rs c (step (cfg c) (me c) (rs c) ev now nonce).S') s'
  | restart {rs : Client → St} {c : Client} {s s' : VS} :
      MultiRun th cfg me Cores rs s → Cores c → Crash th c s s' →
      MultiRun th cfg me Cores (upd rs c mkIdle) s'
  | restartIdle {rs : Client → St} {c : Client} {s : VS} :
      MultiRun th cfg me Cores rs s → Cores c → s.phase c = .idle →
      MultiRun th cfg me Cores (upd rs c mkIdle) s

section
variable {th : VT} {cfg : Client → Cfg} {me : Client → w64} {Cores : Client → Prop}

/-- Another session's own steps are environment steps for core `c`. -/
theorem run_other_steps {c d : Client} {cf : Cfg} {m : w64} {st : St} {s s' : VS}
    (hne : d ≠ c) (h : Steps th d s s') (hr : Run th cf m c st s) : Run th cf m c st s' := by
  induction h with
  | refl => exact hr
  | head ha _ ih =>
    exact ih (.env hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hne, ha⟩)))))))

/-- **Every core of a multi-core run is on a run of its own.** -/
theorem multiRun_run {rs : Client → St} {s : VS} (h : MultiRun th cfg me Cores rs s) :
    ∀ c, Cores c → Run th (cfg c) (me c) c (rs c) s := by
  induction h with
  | init hi => intro c _; exact .init hi
  | env _ _ henv ih => intro c hc; exact .env (ih c hc) (henv c hc)
  | @core rs d s s' ev now nonce _ _ hE hnow hn hs hR hC hnw ih =>
    intro c hc
    by_cases hcd : c = d
    · subst hcd
      simp only [upd_self]
      exact .core (ih c hc) hE hnow hn hs hR hC hnw
    · simp only [upd_ne hcd]
      exact run_other_steps (Ne.symm hcd) hs (ih c hc)
  | @restart rs d s s' _ _ hcr ih =>
    intro c hc
    by_cases hcd : c = d
    · subst hcd
      simp only [upd_self]
      exact .restart (ih c hc) hcr
    · simp only [upd_ne hcd]
      exact .env (ih c hc)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨d, Ne.symm hcd, ClientAct.ofCrash th d hcr⟩))))))
  | @restartIdle rs d s _ _ hph ih =>
    intro c hc
    by_cases hcd : c = d
    · subst hcd
      simp only [upd_self]
      exact .restartIdle (ih c hc) hph
    · simp only [upd_ne hcd]
      exact ih c hc

/-- Along every multi-core run, every core is related to its session. -/
theorem multiRun_R {rs : Client → St} {s : VS} (h : MultiRun th cfg me Cores rs s)
    {c : Client} (hc : Cores c) : R (rs c) (view s c) :=
  run_R (multiRun_run h c hc)

/-- Every model state on a multi-core run is reachable. -/
theorem multiRun_reachable (hA : Sys.assumptions th) {rs : Client → St} {s : VS}
    (h : MultiRun th cfg me Cores rs s) : Sys.reachable th s := by
  induction h with
  | init hi => exact .init _ hA hi
  | env _ hn _ ih => exact .step _ _ ih hn
  | core _ _ _ _ _ hs _ _ _ ih => exact steps_reachable hs ih
  | @restart rs d s s' _ _ hcr ih => exact .step _ _ ih (clientAct_next (ClientAct.ofCrash th d hcr))
  | restartIdle _ _ _ ih => exact ih

/-- Every core's lease check, along a multi-core run, implies the model's
`valid` for its session. -/
theorem multiRun_is_valid (hA : Sys.assumptions th) {rs : Client → St} {s : VS} {c : Client}
    (h : MultiRun th cfg me Cores rs s) (hc : Cores c) (hhold : th.holdMax = (cfg c).Hold'.toNat)
    {now : w64} (hnow : s.now = now.toNat) (hv : isValid (cfg c) (rs c) now = true) :
    s.holds c = true ∧ s.now ≤ s.stamp c + th.holdMax :=
  (run_is_valid hA hhold (multiRun_run h c hc) hnow hv).2

/-- **P2 and P3 along every multi-core run.** -/
theorem multiRun_fencing {rs : Client → St} {s : VS} (hf : th.checkFence = true)
    (h : MultiRun th cfg me Cores rs s) : s.fenceDecreased = false ∧ s.resBad = false :=
  reachable_fencing (multiRun_reachable (sys_assumptions_iff.mpr hf) h)

/-- **P4 along every multi-core run.** -/
theorem multiRun_owner_only {rs : Client → St} {s : VS} (hf : th.checkFence = true)
    (h : MultiRun th cfg me Cores rs s) : DynamoLockProtocol.owner_only th s :=
  reachable_owner_only (multiRun_reachable (sys_assumptions_iff.mpr hf) h)

end

end DynamoLockRefinement
