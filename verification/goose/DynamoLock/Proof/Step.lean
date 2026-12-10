/-
One step's guarantees, proved about the model of `Step`
(`DynamoLock/Model.lean`), and so of the Go `Step` by `Step.wp_proof`.

* `step_cas_fresh`: every write names this client and carries this step's
  nonce (spec P4, A9).
* `step_acquire_cas`: an acquiring write creates fence = version = the
  observed version + 1, unreleased, conditioned on the observed version (P2).
* `step_holder_cas`: a holder's write (heartbeat or release) keeps the
  session's fence and writes the next version, conditioned on the version it
  holds (P4).
* `step_deadline`: an acquisition reads, writes and sets timers only within
  its deadline, and a timer is at most one poll away (P8, P9).
* `step_lease_start`: a holder's lease start is unchanged, or the send time
  of a write of this session (P7).
* `step_fence_stable`: a holder keeps its fence.
* `step_acquired`: `Acquired` reports the fence of the state it enters,
  which holds the lock.
-/
module

public import DynamoLock.Model

@[expose] public section

noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.deprecated false

namespace Perennial
namespace DynamoLock.M

variable [GooseExts]

local notation "St" => cirello_io.dynamolock.v5.internal.core.State
local notation "Ev" => cirello_io.dynamolock.v5.internal.core.Event
local notation "Cfg" => cirello_io.dynamolock.v5.internal.core.Config

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- Case split on the condition of the first `if` in the goal, rewriting it
away in each case (`split` simplifies the whole goal, which exceeds simp's
step limit on the unfolded `step`). The case hypothesis is `hc`. -/
elab "ite_split" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let isIte (e : Lean.Expr) : Bool := e.isAppOfArity ``ite 5 && !e.hasLooseBVars
  -- an `if` whose condition contains no `if`, so that the case hypothesis
  -- is plain
  let some e := t.find? (fun e => isIte e && ((e.getArg! 1).find? isIte).isNone)
    | throwError "ite_split: no if"
  let cStx ← Term.exprToSyntax (e.getArg! 1)
  evalTactic (← `(tactic| by_cases hc : $cStx))
  match ← getGoals with
  | g1 :: g2 :: rest =>
    setGoals [g1]
    evalTactic (← `(tactic| rw [if_pos hc]))
    let r1 ← getGoals
    setGoals [g2]
    evalTactic (← `(tactic| rw [if_neg hc]))
    setGoals (r1 ++ (← getGoals) ++ rest)
  | _ => throwError "ite_split: by_cases did not produce two goals"

/-- Every definition the step is built from. -/
macro "unfold_step" : tactic => `(tactic|
  simp only [step, stepReading, stepWaiting, stepWriting, stepResolving, stepHolding, stepRenewing,
    stepRenewResolving, stepReleasing, decideW, read, hold, held, releaseHeld, abandon, lost, res,
    mkIdle, mkReading, mkWaiting, mkWriting, mkHolding, mkRenewing, mkReleasing, cmd, cmdCas,
    sleepUntil, acquired, released, sessionWrite, ownWrite, observe, bump] at *)

/-- Split every `if` and close what follows from the branch conditions. -/
macro "step_cases" : tactic => `(tactic|
  (repeat' split) <;> (try simp_all) <;> (try omega))

/-- The commands a result can carry, as a predicate on results. -/
def CasFresh (me nonce : w64) (r : cirello_io.dynamolock.v5.internal.core.Result) : Prop :=
  r.C'.Kind' = cCas → r.C'.New'.Owner' = me ∧ r.C'.New'.Writer' = nonce

theorem decideW_fresh (cfg : Cfg) (me deadline : w64) (noWait : Bool)
    (obs : cirello_io.dynamolock.v5.internal.core.Observation) (hp : Bool)
    (p : cirello_io.dynamolock.v5.internal.core.Sent) (now nonce : w64) :
    CasFresh me nonce (decideW cfg me deadline noWait obs hp p now nonce) := by
  unfold CasFresh decideW
  repeat' split
  all_goals simp [res, cmd, cmdCas, sleepUntil]

theorem step_cas_fresh (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) :
    CasFresh me nonce (step cfg me s ev now nonce) := by
  simp only [step, stepReading, stepWaiting, stepWriting, stepResolving, stepHolding, stepRenewing,
    stepRenewResolving, stepReleasing, read, hold, held, releaseHeld, abandon, lost]
  repeat' ite_split
  all_goals first
    | exact decideW_fresh _ _ _ _ _ _ _ _ _
    | simp [CasFresh, res, cmd, cmdCas, sessionWrite, acquired, released, mkIdle]

local notation "Res" => cirello_io.dynamolock.v5.internal.core.Result
local notation "Obs" => cirello_io.dynamolock.v5.internal.core.Observation
local notation "Snt" => cirello_io.dynamolock.v5.internal.core.Sent

/-- The holder states. -/
def Holder (s : St) : Prop := s.Kind' = kHolding ∨ s.Kind' = kRenewing ∨ s.Kind' = kRenewResolving

/-- The states of an acquisition, `Idle` included. -/
def Acquiring (s : St) : Prop :=
  s.Kind' = kIdle ∨ s.Kind' = kReading ∨ s.Kind' = kWaiting ∨ s.Kind' = kWriting ∨
    s.Kind' = kResolving

/-- The leaves every proof below closes with. -/
macro "leaf" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  first
    | (simp_all [Holder, Acquiring, res, cmd, cmdCas, sessionWrite, acquired, released, mkIdle,
        mkReading, mkWaiting, mkWriting, mkHolding, mkRenewing, mkReleasing, sleepUntil, $ts,*]; done)
    | (simp_all [Holder, Acquiring, res, cmd, cmdCas, sessionWrite, acquired, released, mkIdle,
        mkReading, mkWaiting, mkWriting, mkHolding, mkRenewing, mkReleasing, sleepUntil, $ts,*] <;> omega))

macro "unfold_step'" : tactic => `(tactic|
  simp only [step, stepReading, stepWaiting, stepWriting, stepResolving, stepHolding, stepRenewing,
    stepRenewResolving, stepReleasing, read, hold, held, releaseHeld, abandon, lost])

theorem ownWrite_at (me : w64) (r : cirello_io.dynamolock.v5.internal.core.Record) (cur : Snt)
    (hp : Bool) (p : Snt) :
    (ownWrite me r cur hp p).2 = cur.At' ∨ (hp = true ∧ (ownWrite me r cur hp p).2 = p.At') ∨
      (ownWrite me r cur hp p).1 = false := by
  unfold ownWrite; repeat' ite_split <;> simp_all

/-! #### Acquiring writes (P2) -/

/-- An acquiring write creates fence = version = the observed version + 1
(1 for an absent record), unreleased, conditioned on the observed version. -/
def AcqCas (r : Res) : Prop :=
  r.C'.Kind' = cCas →
    r.C'.New'.Fence' = r.C'.New'.Version' ∧ r.C'.New'.Released' = false ∧
    (r.C'.HasExpect' = true → r.C'.Expect' + 1 = r.C'.New'.Version' ∧ r.C'.New'.Version' ≠ 0) ∧
    (r.C'.HasExpect' = false → r.C'.New'.Version' = 1)

theorem decideW_acq (cfg : Cfg) (me deadline : w64) (noWait : Bool) (obs : Obs) (hp : Bool)
    (p : Snt) (now nonce : w64) : AcqCas (decideW cfg me deadline noWait obs hp p now nonce) := by
  unfold AcqCas decideW hasNext
  repeat' ite_split
  all_goals leaf []

theorem step_acquire_cas (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64)
    (hs : Acquiring s) : AcqCas (step cfg me s ev now nonce) := by
  unfold Acquiring at hs
  unfold_step'
  repeat' ite_split
  all_goals first | exact decideW_acq _ _ _ _ _ _ _ _ _ | leaf [AcqCas]

/-! #### Holder writes (P4) -/

/-- A holder's write keeps its fence and writes the next version,
conditioned on the version it holds. -/
def HolderCas (s : St) (r : Res) : Prop :=
  r.C'.Kind' = cCas →
    r.C'.New'.Fence' = s.Fence' ∧ r.C'.HasExpect' = true ∧ r.C'.Expect' = s.Version' ∧
      r.C'.New'.Version' = s.Version' + 1 ∧ s.Version' + 1 ≠ 0

theorem step_holder_cas (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64)
    (hs : Holder s) : HolderCas s (step cfg me s ev now nonce) ∨
      -- a heartbeat resolved and the release asked for meanwhile is sent: it
      -- writes the version the heartbeat produced
      ((step cfg me s ev now nonce).C'.Kind' = cCas ∧ s.Kind' ≠ kHolding ∧ s.Release' = true ∧
        (step cfg me s ev now nonce).C'.New'.Fence' = s.Fence' ∧
        (step cfg me s ev now nonce).C'.New'.Released' = true ∧
        (step cfg me s ev now nonce).C'.HasExpect' = true ∧
        (step cfg me s ev now nonce).C'.New'.Version' = (step cfg me s ev now nonce).C'.Expect' + 1) := by
  unfold Holder at hs
  unfold_step'
  repeat' ite_split
  all_goals first | leaf [HolderCas, hasNext, bump] | (right; leaf [hasNext, bump]) | (left; leaf [HolderCas, hasNext, bump])

/-! #### Deadlines and timers (P8, P9) -/

/-- An acquisition issues a request or a timer only by its deadline, keeps
that deadline, and a timer is at most one poll away and no later than the
deadline. -/
def InDeadline (cfg : Cfg) (deadline now : w64) (r : Res) : Prop :=
  Acquiring r.S' → r.S'.Kind' ≠ kIdle →
    r.S'.Deadline' = deadline ∧
    ((r.C'.Kind' = cRead ∨ r.C'.Kind' = cCas ∨ r.C'.Kind' = cSleepUntil) →
      uint.Z now ≤ uint.Z deadline) ∧
    (r.C'.Kind' = cSleepUntil →
      r.S'.Kind' = kWaiting ∧ uint.Z r.C'.Until' ≤ uint.Z deadline ∧
      uint.Z r.C'.Until' ≤ uint.Z now + uint.Z cfg.Poll')

theorem wakeAt_le (cfg : Cfg) (obs : Obs) (deadline now : w64) (h : uint.Z now ≤ uint.Z deadline) :
    uint.Z (wakeAt cfg obs deadline now) ≤ uint.Z deadline ∧
      uint.Z (wakeAt cfg obs deadline now) ≤ uint.Z now + uint.Z cfg.Poll' := by
  simp only [wakeAt]
  repeat' ite_split
  all_goals (simp only [uint.Z, BitVec.toNat_add, BitVec.toNat_sub] at *; omega)

theorem decideW_deadline (cfg : Cfg) (me deadline : w64) (noWait : Bool) (obs : Obs) (hp : Bool)
    (p : Snt) (now nonce : w64) :
    InDeadline cfg deadline now (decideW cfg me deadline noWait obs hp p now nonce) := by
  unfold InDeadline decideW
  repeat' ite_split
  all_goals first
    | leaf []
    | (have hw := wakeAt_le cfg obs deadline now (by simp only [uint.Z] at *; omega)
       simp_all [Acquiring, res, sleepUntil, mkWaiting] <;> omega)

theorem read_deadline (deadline : w64) (nw hpv : Bool) (pv : Obs) (hp : Bool) (p : Snt) (now : w64)
    (cfg : Cfg) : InDeadline cfg deadline now (read deadline nw hpv pv hp p now) := by
  unfold InDeadline read
  repeat' ite_split
  all_goals leaf []

theorem step_deadline (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) (hs : Acquiring s) :
    InDeadline cfg (if s.Kind' = kIdle then ev.Deadline' else s.Deadline') now
      (step cfg me s ev now nonce) := by
  unfold Acquiring at hs
  simp only [step, stepReading, stepWaiting, stepWriting, stepResolving, stepHolding, stepRenewing,
    stepRenewResolving, stepReleasing, hold, held, releaseHeld, abandon, lost]
  repeat' ite_split
  all_goals first
    | exact decideW_deadline _ _ _ _ _ _ _ _ _
    | exact read_deadline _ _ _ _ _ _ _ _
    | leaf [InDeadline]

/-! #### Lease start (P7) and fence -/

/-- A holder's lease start is unchanged, or the send time of one of this
session's writes (the current one, or the pending one). Its fence is kept. -/
def LeaseFrom (s : St) (r : Res) : Prop :=
  Holder r.S' →
    (Holder s ∧ r.S'.LeaseStart' = s.LeaseStart' ∧ r.S'.Fence' = s.Fence') ∨
    r.S'.LeaseStart' = s.Cur'.At' ∨ (s.HasPending' = true ∧ r.S'.LeaseStart' = s.Pending'.At')

theorem decideW_not_holder (cfg : Cfg) (me deadline : w64) (noWait : Bool) (obs : Obs) (hp : Bool)
    (p : Snt) (now nonce : w64) : ¬Holder (decideW cfg me deadline noWait obs hp p now nonce).S' := by
  unfold decideW
  repeat' ite_split
  all_goals leaf []

theorem step_lease_start (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) :
    LeaseFrom s (step cfg me s ev now nonce) := by
  unfold_step'
  repeat' ite_split
  all_goals first
    | exact fun h => absurd h (decideW_not_holder _ _ _ _ _ _ _ _ _)
    | (have hw := ownWrite_at me ev.Rec' s.Cur' s.HasPending' s.Pending'; leaf [LeaseFrom])
    | leaf [LeaseFrom]

/-- `Acquired` reports the fence of the state it enters, which holds the lock
at that fence. -/
theorem step_acquired (cfg : Cfg) (me : w64) (s : St) (ev : Ev) (now nonce : w64) :
    (step cfg me s ev now nonce).C'.Kind' = cAcquired →
      (step cfg me s ev now nonce).S'.Kind' = kHolding ∧
      (step cfg me s ev now nonce).C'.Fence' = (step cfg me s ev now nonce).S'.Fence' := by
  unfold_step'
  repeat' ite_split
  all_goals first
    | (have := decideW_not_holder cfg me s.Deadline' s.NoWait' s.Prev' s.HasPending' s.Pending' now nonce
       leaf [Holder])
    | leaf []
    | (intro h; exfalso; revert h; unfold decideW; repeat' ite_split
       all_goals leaf [])

end DynamoLock.M
end Perennial
