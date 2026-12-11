/-
Whole runs: the Go core, run as session `c` inside the Veil model's
environment, stays related to the model, and every model state on the way
is reachable in the model Veil assembles (`relationalTransitionSystem`). So
P2, P3 and P4, which hold in every reachable state (Invariants.lean), hold
along every run of the core.

`step_sim` covers one core step. Two more facts make it a statement about
runs:

* the frame lemma `env_same`: every model action that is not one of session
  `c`'s own (the store, the network, the clock, other sessions, and fenced
  writes, which the application issues rather than the core) leaves `c`'s
  fields as `R` reads them. The only fields of `c` such an action touches
  are its response slots, and it moves a request slot only from in flight to
  answered;
* `clientAct_next` and `envAct_next`: session `c`'s actions and the
  environment's actions are actions of the assembled model, and
  `next_split` shows that together they are all of them.

Ported from lease-client's verification/refinement/LockRefinement/Runs.lean,
with `fencedWrite` in place of `fencedBegin`/`fencedCommit`, and a restart
of an idle core (which the model sees as no step: an idle session has
nothing to crash) as its own case.
-/
import DynamoLockRefinement.Simulation
import DynamoLockRefinement.Invariants

open Veil DynamoLockProtocol
open Perennial Perennial.DynamoLock.M

namespace DynamoLockRefinement

set_option maxHeartbeats 2000000

/-! ## The environment's actions -/

section
variable (th : VT)

def StoreApply (d : Client) (s s' : VS) := storeApply.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam d th s s'
def SdkRetry (d : Client) (s s' : VS) := sdkRetry.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam d th s s'
def ApplyZombie (d : Client) (s s' : VS) := applyZombie.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam d th s s'
def StoreRead (d : Client) (s s' : VS) := storeRead.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam d th s s'
def Tick (s s' : VS) := tick.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam th s s'
def FencedWrite (d : Client) (s s' : VS) := fencedWrite.ext.tr VT VS Client ph_IndT slot_IndT wk_IndT Fam d th s s'

/-- Every model action except session `c`'s own: the store answering or
applying a late write, the SDK's retry, the clock, fenced writes (by any
session: the application issues them, not the core), and every action of
every other session. -/
def EnvAct (c : Client) (s s' : VS) : Prop :=
  (∃ d, StoreApply th d s s') ∨ (∃ d, SdkRetry th d s s') ∨ (∃ d, ApplyZombie th d s s') ∨
  (∃ d, StoreRead th d s s') ∨ Tick th s s' ∨ (∃ d, FencedWrite th d s s') ∨
  (∃ d, d ≠ c ∧ ClientAct th d s s')

end

/-! ## Both kinds of action are actions of the assembled model -/

/-- `Sys` is assembled under `open Classical`, so its transitions carry the
classical decidable-equality instances where the action definitions carry
the types' own. Any two are equal. -/
theorem decEq_eq {α : Type} (i j : DecidableEq α) : i = j := by
  funext a b; exact Subsingleton.elim _ _

/-- `exact h` up to the decidable-equality instances (lease-client uses
Mathlib's `convert`, which the Veil workspace does not have). -/
macro "inst_exact " h:term : tactic => `(tactic| (
  refine cast ?_ $h
  congr <;> first
    | apply decEq_eq
    | exact proof_irrel_heq _ _
    | exact inferInstance
    | (funext x; congr <;> first | apply decEq_eq | exact proof_irrel_heq _ _)))

section
variable {th : VT}

set_option hygiene false in
/-- Closes `Sys.next th s s'` from `h : D … s s'`, an action with label `l`
whose generated transition is `tr` and its equation `deq`. -/
macro "vnext" l:term:max D:ident deq:ident : tactic => `(tactic| (
  refine ⟨$l, ?_⟩
  simp only [Sys, relationalTransitionSystem, Next, NextAct]
  rw [$deq:ident]
  unfold $D:ident at h
  inst_exact h))

theorem clientAct_next {c : Client} {s s' : VS} (h : ClientAct th c s s') : Sys.next th s s' := by
  unfold ClientAct at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · vnext (.startAcquire c) StartAcquire startAcquire.ext.derived_eq
  · vnext (.recvAcquireRead c) RecvAcquireRead recvAcquireRead.ext.derived_eq
  · vnext (.retryRead c) RetryRead retryRead.ext.derived_eq
  · vnext (.poll c) Poll poll.ext.derived_eq
  · vnext (.sendAcquire c) SendAcquire sendAcquire.ext.derived_eq
  · vnext (.recvAcquire c) RecvAcquire recvAcquire.ext.derived_eq
  · vnext (.acquireTimeout c) AcquireTimeout acquireTimeout.ext.derived_eq
  · vnext (.recvAcquireResolve c) RecvAcquireResolve recvAcquireResolve.ext.derived_eq
  · vnext (.giveUp c) GiveUp giveUp.ext.derived_eq
  · vnext (.sendHeartbeat c) SendHeartbeat sendHeartbeat.ext.derived_eq
  · vnext (.recvHeartbeat c) RecvHeartbeat recvHeartbeat.ext.derived_eq
  · vnext (.heartbeatTimeout c) HeartbeatTimeout heartbeatTimeout.ext.derived_eq
  · vnext (.recvHeartbeatResolve c) RecvHeartbeatResolve recvHeartbeatResolve.ext.derived_eq
  · vnext (.sendRelease c) SendRelease sendRelease.ext.derived_eq
  · vnext (.finishRelease c) FinishRelease finishRelease.ext.derived_eq
  · vnext (.crash c) Crash crash.ext.derived_eq

theorem envAct_next {c : Client} {s s' : VS} (h : EnvAct th c s s') : Sys.next th s s' := by
  rcases h with ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | h | ⟨d, h⟩ | ⟨d, -, h⟩
  · vnext (.storeApply d) StoreApply storeApply.ext.derived_eq
  · vnext (.sdkRetry d) SdkRetry sdkRetry.ext.derived_eq
  · vnext (.applyZombie d) ApplyZombie applyZombie.ext.derived_eq
  · vnext (.storeRead d) StoreRead storeRead.ext.derived_eq
  · vnext .tick Tick tick.ext.derived_eq
  · vnext (.fencedWrite d) FencedWrite fencedWrite.ext.derived_eq
  · exact clientAct_next h

set_option hygiene false in
/-- One case of `next_split`: `hl` is the generated transition of an action
of session `d`, with transition `D` and equation `deq`; `inj` injects it into
`ClientAct`. -/
macro "vsplit" D:ident deq:ident inj:ident : tactic => `(tactic| (
  dsimp only at hl
  rw [$deq:ident] at hl
  have hA : $D th d s s' := by unfold $D:ident; inst_exact hl
  by_cases hd : d = c
  · subst hd; exact Or.inl ($inj th d hA)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, $inj th d hA⟩))))))))

set_option hygiene false in
/-- One case of `next_split` for an environment action. `sel` selects the
disjunct of `EnvAct`. -/
macro "venvsplit" D:ident deq:ident sel:term : tactic => `(tactic| (
  dsimp only at hl
  rw [$deq:ident] at hl
  have hA : $D th d s s' := by unfold $D:ident; inst_exact hl
  exact Or.inr ($sel ⟨d, hA⟩)))

/-- Every action of the assembled model is one of session `c`'s actions or
an environment action: `EnvAct` leaves nothing out. -/
theorem next_split {c : Client} {s s' : VS} (h : Sys.next th s s') :
    ClientAct th c s s' ∨ EnvAct th c s s' := by
  obtain ⟨l, hl⟩ := h
  simp only [Sys, relationalTransitionSystem, Next, NextAct] at hl
  cases l with
  | storeApply d => venvsplit StoreApply storeApply.ext.derived_eq Or.inl
  | sdkRetry d => venvsplit SdkRetry sdkRetry.ext.derived_eq (Or.inr ∘ Or.inl)
  | applyZombie d => venvsplit ApplyZombie applyZombie.ext.derived_eq (Or.inr ∘ Or.inr ∘ Or.inl)
  | storeRead d =>
    venvsplit StoreRead storeRead.ext.derived_eq (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
  | tick =>
    dsimp only at hl
    rw [tick.ext.derived_eq] at hl
    have hA : Tick th s s' := by unfold Tick; inst_exact hl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hA)))))
  | fencedWrite d =>
    venvsplit FencedWrite fencedWrite.ext.derived_eq
      (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
  | startAcquire d => vsplit StartAcquire startAcquire.ext.derived_eq ClientAct.ofStartAcquire
  | recvAcquireRead d =>
    vsplit RecvAcquireRead recvAcquireRead.ext.derived_eq ClientAct.ofRecvAcquireRead
  | retryRead d => vsplit RetryRead retryRead.ext.derived_eq ClientAct.ofRetryRead
  | poll d => vsplit Poll poll.ext.derived_eq ClientAct.ofPoll
  | sendAcquire d => vsplit SendAcquire sendAcquire.ext.derived_eq ClientAct.ofSendAcquire
  | recvAcquire d => vsplit RecvAcquire recvAcquire.ext.derived_eq ClientAct.ofRecvAcquire
  | acquireTimeout d => vsplit AcquireTimeout acquireTimeout.ext.derived_eq ClientAct.ofAcquireTimeout
  | recvAcquireResolve d =>
    vsplit RecvAcquireResolve recvAcquireResolve.ext.derived_eq ClientAct.ofRecvAcquireResolve
  | giveUp d => vsplit GiveUp giveUp.ext.derived_eq ClientAct.ofGiveUp
  | sendHeartbeat d => vsplit SendHeartbeat sendHeartbeat.ext.derived_eq ClientAct.ofSendHeartbeat
  | recvHeartbeat d => vsplit RecvHeartbeat recvHeartbeat.ext.derived_eq ClientAct.ofRecvHeartbeat
  | heartbeatTimeout d =>
    vsplit HeartbeatTimeout heartbeatTimeout.ext.derived_eq ClientAct.ofHeartbeatTimeout
  | recvHeartbeatResolve d =>
    vsplit RecvHeartbeatResolve recvHeartbeatResolve.ext.derived_eq ClientAct.ofRecvHeartbeatResolve
  | sendRelease d => vsplit SendRelease sendRelease.ext.derived_eq ClientAct.ofSendRelease
  | finishRelease d => vsplit FinishRelease finishRelease.ext.derived_eq ClientAct.ofFinishRelease
  | crash d => vsplit Crash crash.ext.derived_eq ClientAct.ofCrash

theorem steps_reachable {c : Client} {s s' : VS} (h : Steps th c s s') (hs : Sys.reachable th s) :
    Sys.reachable th s' := by
  induction h with
  | refl => exact hs
  | head ha _ ih => exact ih (.step _ _ hs (clientAct_next ha))

end

/-! ## The frame lemma -/

/-- `w` agrees with `v` on every field `R` reads: all but the response
slots' contents, the request kind, and whether a non-empty slot is in flight
or answered. -/
def EnvSame (v w : View) : Prop :=
  w.phase = v.phase ∧ w.holds = v.holds ∧ w.stamp = v.stamp ∧ w.myFence = v.myFence ∧
  w.myVer = v.myVer ∧ w.obsValid = v.obsValid ∧ w.obsVer = v.obsVer ∧ w.obsRel = v.obsRel ∧
  w.obsTime = v.obsTime ∧ w.pendValid = v.pendValid ∧ w.pendNonce = v.pendNonce ∧
  w.pendSend = v.pendSend ∧ w.rqExpect = v.rqExpect ∧ w.rqFence = v.rqFence ∧
  w.rqSend = v.rqSend ∧ w.rqNonce = v.rqNonce ∧ (w.rq = .empty ↔ v.rq = .empty) ∧
  (w.rd = .empty ↔ v.rd = .empty)

theorem R_env {st : St} {v w : View} (h : EnvSame v w) (hR : R st v) : R st w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  simp only [R, HeldR, CurR, ObsR, PendR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, ne_eq]
  simpa only [R, HeldR, CurR, ObsR, PendR, ne_eq] using hR

section
variable {th : VT} {c d : Client} {s s' : VS}

set_option hygiene false in
/-- Proves `EnvSame (view s c) (view s' c)` from `h : D th d s s'` by
inverting the transition, for `d = c` and `d ≠ c` separately. -/
macro "vframe" D:ident tr:ident : tactic => `(tactic| (
  unfold $D:ident $tr:ident at h; vsimp
  repeat (obtain ⟨_, h⟩ := h)
  all_goals ((try split_ifs at h) <;> (try subst h) <;>
    by_cases hcd : c = d <;> (try subst hcd) <;>
    (try have hdc : d ≠ c := fun e => hcd e.symm) <;> simp_all [EnvSame, view])))

theorem storeApply_same (h : StoreApply th d s s') : EnvSame (view s c) (view s' c) := by
  vframe StoreApply storeApply.ext.tr
theorem sdkRetry_same (h : SdkRetry th d s s') : EnvSame (view s c) (view s' c) := by
  vframe SdkRetry sdkRetry.ext.tr
theorem applyZombie_same (h : ApplyZombie th d s s') : EnvSame (view s c) (view s' c) := by
  vframe ApplyZombie applyZombie.ext.tr
theorem storeRead_same (h : StoreRead th d s s') : EnvSame (view s c) (view s' c) := by
  vframe StoreRead storeRead.ext.tr
theorem fencedWrite_same (h : FencedWrite th d s s') : EnvSame (view s c) (view s' c) := by
  vframe FencedWrite fencedWrite.ext.tr

theorem tick_same (h : Tick th s s') : EnvSame (view s c) (view s' c) := by
  unfold Tick tick.ext.tr at h; vsimp
  repeat (obtain ⟨_, h⟩ := h)
  simp [EnvSame, view]

set_option hygiene false in
/-- `EnvSame (view s c) (view s' c)` for an action `D` of another session
`d ≠ c`. -/
macro "vother" D:ident tr:ident : tactic => `(tactic| (
  unfold $D:ident $tr:ident at h; vsimp
  repeat (obtain ⟨_, h⟩ := h)
  all_goals ((try split_ifs at h) <;> (try subst h) <;>
    simp_all [EnvSame, view, Ne.symm hne])))

set_option maxHeartbeats 4000000 in
/-- An action of another session leaves session `c`'s fields alone. -/
theorem other_same (hne : d ≠ c) (h : ClientAct th d s s') : EnvSame (view s c) (view s' c) := by
  unfold ClientAct at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · vother StartAcquire startAcquire.ext.tr
  · vother RecvAcquireRead recvAcquireRead.ext.tr
  · vother RetryRead retryRead.ext.tr
  · vother Poll poll.ext.tr
  · vother SendAcquire sendAcquire.ext.tr
  · vother RecvAcquire recvAcquire.ext.tr
  · vother AcquireTimeout acquireTimeout.ext.tr
  · vother RecvAcquireResolve recvAcquireResolve.ext.tr
  · vother GiveUp giveUp.ext.tr
  · vother SendHeartbeat sendHeartbeat.ext.tr
  · vother RecvHeartbeat recvHeartbeat.ext.tr
  · vother HeartbeatTimeout heartbeatTimeout.ext.tr
  · vother RecvHeartbeatResolve recvHeartbeatResolve.ext.tr
  · vother SendRelease sendRelease.ext.tr
  · vother FinishRelease finishRelease.ext.tr
  · vother Crash crash.ext.tr

/-- **Frame lemma.** No environment action changes what `R` reads of
session `c`. -/
theorem env_same (h : EnvAct th c s s') : EnvSame (view s c) (view s' c) := by
  rcases h with ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | h | ⟨d, h⟩ | ⟨d, hne, h⟩
  · exact storeApply_same h
  · exact sdkRetry_same h
  · exact applyZombie_same h
  · exact storeRead_same h
  · exact tick_same h
  · exact fencedWrite_same h
  · exact other_same hne h

theorem env_R {st : St} (h : EnvAct th c s s') (hR : R st (view s c)) : R st (view s' c) :=
  R_env (env_same h) hR

/-- Initial model states relate to a fresh core. -/
theorem init_R (h : Sys.init th s) : R mkIdle (view s c) := by
  simp only [Sys, relationalTransitionSystem, Init] at h
  unfold initializer.ext.tr at h
  vsimp
  subst h
  exact R_idle rfl (by simp [view])

/-- After `crash`, session `c` relates to a fresh core. -/
theorem crash_R (h : Crash th c s s') : R mkIdle (view s' c) := by
  unfold Crash crash.ext.tr at h; vsimp
  repeat (obtain ⟨_, h⟩ := h)
  all_goals ((try split_ifs at h) <;> (try subst h) <;>
    exact R_idle rfl (by simp_all [view]))

/-- A core state other than an idle one is related only to a session that is
not idle in the model, so the model's `crash` is enabled. -/
theorem R_not_idle {st : St} {v : View} (hR : R st v) (h : st.Kind' ≠ kIdle) :
    v.phase ≠ .idle := by
  rcases R_cases hR with ⟨hk, -⟩ | ⟨-, hph, -⟩ | ⟨-, hph, -⟩ | ⟨-, hph, -⟩ | ⟨-, hph, -⟩ |
    ⟨-, ⟨hph, -⟩, -⟩ | ⟨-, ⟨hph, -⟩, -⟩ | ⟨-, ⟨hph, -⟩, -⟩ | ⟨-, hph, -⟩
  · exact absurd hk h
  all_goals (rw [hph]; decide)

/-- A session the model has idle relates to a fresh core. -/
theorem R_idle_of_phase {st : St} {v : View} (hR : R st v) (h : v.phase = .idle) :
    R mkIdle v := by
  rcases R_cases hR with ⟨-, hrest⟩ | ⟨-, hph, -⟩ | ⟨-, hph, -⟩ | ⟨-, hph, -⟩ | ⟨-, hph, -⟩ |
    ⟨-, ⟨hph, -⟩, -⟩ | ⟨-, ⟨hph, -⟩, -⟩ | ⟨-, ⟨hph, -⟩, -⟩ | ⟨-, hph, -⟩
  · exact R_idle rfl hrest
  all_goals (rw [hph] at h; cases h)

end

/-! ## Runs -/

/-- The joint system: the Go core as session `c` with owner id `me`, and the
Veil model as everything else.

* `init`: a fresh core and an initial model state.
* `env`: the model takes any action that is not one of `c`'s.
* `core`: the core takes a step on event `ev`, at the model's time, with the
  model's next nonce, and the model's response slots hold what the event
  carries (`E`). The model follows by zero or more of `c`'s actions, ending
  related to the core's new state (`R`) with the core's command carried out
  (`CmdR`) and the clock unchanged. `run_core` shows such a model step
  always exists.
* `restart`: the process dies and restarts with a fresh core. The model
  takes `crash`, which parks any write in flight as one that can still land.
* `restartIdle`: the same, while the model session is idle: there is
  nothing to crash, and the model takes no step. -/
inductive Run (th : VT) (cfg : Cfg) (me : w64) (c : Client) : St → VS → Prop
  | init {s : VS} : Sys.init th s → Run th cfg me c mkIdle s
  | env {st : St} {s s' : VS} : Run th cfg me c st s → EnvAct th c s s' → Run th cfg me c st s'
  | core {st : St} {s s' : VS} {ev : Ev} {now nonce : w64} :
      Run th cfg me c st s → E me ev (view s c) → s.now = now.toNat → s.nonceCtr = nonce.toNat →
      Steps th c s s' → R (step cfg me st ev now nonce).S' (view s' c) →
      CmdR (step cfg me st ev now nonce).C' (view s' c) s'.now → s'.now = s.now →
      Run th cfg me c (step cfg me st ev now nonce).S' s'
  | restart {st : St} {s s' : VS} : Run th cfg me c st s → Crash th c s s' → Run th cfg me c mkIdle s'
  | restartIdle {st : St} {s : VS} : Run th cfg me c st s → s.phase c = .idle →
      Run th cfg me c mkIdle s

section
variable {th : VT} {cfg : Cfg} {me : w64} {c : Client}

/-- Along every run, the core and session `c` of the model are related. -/
theorem run_R {st : St} {s : VS} (h : Run th cfg me c st s) : R st (view s c) := by
  induction h with
  | init hi => exact init_R hi
  | env _ ha ih => exact env_R ha ih
  | core _ _ _ _ _ hR => exact hR
  | restart _ hc => exact crash_R hc
  | restartIdle _ hph ih => exact R_idle_of_phase ih (by simpa [view] using hph)

/-- Every model state on a run is reachable in the model Veil assembles,
given the model's assumption (`checkFence`), which `reachable` requires of
the initial state. -/
theorem run_reachable {st : St} {s : VS} (hA : Sys.assumptions th)
    (h : Run th cfg me c st s) : Sys.reachable th s := by
  induction h with
  | init hi => exact .init _ hA hi
  | env _ ha ih => exact .step _ _ ih (envAct_next ha)
  | core _ _ _ _ hs _ _ _ ih => exact steps_reachable hs ih
  | restart _ hc ih => exact .step _ _ ih (clientAct_next (ClientAct.ofCrash th c hc))
  | restartIdle _ _ ih => exact ih

/-- **Whole runs.** From any point of a run, a core step on an event the
model's response slots agree with, at the model's time and with the model's
next nonce, is matched by the model, and the run continues. -/
theorem run_core (hg : Good th cfg) {st : St} {s : VS} {ev : Ev} {now nonce : w64}
    (h : Run th cfg me c st s) (hE : E me ev (view s c)) (hnow : s.now = now.toNat)
    (hn : s.nonceCtr = nonce.toNat) (hn1 : 1 ≤ nonce.toNat) :
    ∃ s', Run th cfg me c (step cfg me st ev now nonce).S' s' ∧ Steps th c s s' ∧
      CmdR (step cfg me st ev now nonce).C' (view s' c) s'.now ∧ s'.now = s.now := by
  obtain ⟨s', hs, hR, hC, hnw⟩ := step_sim hg (run_R h) hE hnow hn hn1
  exact ⟨s', .core h hE hnow hn hs hR hC hnw, hs, hC, hnw⟩

/-- From any point of a run, the process can restart with a fresh core. -/
theorem run_restart {st : St} {s : VS} (h : Run th cfg me c st s) :
    ∃ s', Steps th c s s' ∧ Run th cfg me c mkIdle s' := by
  by_cases hi : s.phase c = .idle
  · exact ⟨s, .refl s, .restartIdle h hi⟩
  · have ⟨s', hs'⟩ : ∃ s', Crash th c s s' := by
      unfold Crash crash.ext.tr; vsimp; (try simp [*])
      all_goals (try split_ifs) <;> exact ⟨_, rfl⟩
    exact ⟨s', .single th c (ClientAct.ofCrash th c hs'), .restart h hs'⟩

/-- The core's lease check, at any point of a run, implies the model's
`valid` in a reachable state: so the model's `mutual_exclusion` (P1) applies
to the leases the core reports valid. -/
theorem run_is_valid (hA : Sys.assumptions th) (hhold : th.holdMax = cfg.Hold'.toNat)
    {st : St} {s : VS} {now : w64} (h : Run th cfg me c st s) (hnow : s.now = now.toNat)
    (hv : isValid cfg st now = true) :
    Sys.reachable th s ∧ s.holds c = true ∧ s.now ≤ s.stamp c + th.holdMax :=
  ⟨run_reachable hA h, is_valid_sim hhold (run_R h) hnow hv⟩

/-- **P2 and P3 along every run of the Go core.** Run the core as session
`c` inside the model's environment (`Run`): whatever the store, the network,
the clock, the other sessions (of this process or others) and process
restarts do, no model state on the run has the store's fence gone down or a
fenced write committed out of fence order. The hypothesis is the correct
protocol's `checkFence`, which `Good` also requires. -/
theorem run_fencing {st : St} {s : VS} (hf : th.checkFence = true)
    (h : Run th cfg me c st s) : s.fenceDecreased = false ∧ s.resBad = false :=
  reachable_fencing (run_reachable (sys_assumptions_iff.mpr hf) h)

/-- **P4 along every run of the Go core**, under the same hypothesis: a
heartbeat or release write, in flight or delayed, that the store would
apply is by the session the store names, at the store's fence. -/
theorem run_owner_only {st : St} {s : VS} (hf : th.checkFence = true)
    (h : Run th cfg me c st s) : DynamoLockProtocol.owner_only th s :=
  reachable_owner_only (run_reachable (sys_assumptions_iff.mpr hf) h)

end

end DynamoLockRefinement
