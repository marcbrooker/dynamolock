/-
Checks the model monitor's `rCheck`, `eCheck` and `cmdCheck` (monitor_test.go)
against the definitions the refinement proof uses
(verification/refinement/DynamoLockRefinement/Relation.lean).

With DYNAMOLOCK_RELATION_SAMPLES set, TestModelMonitor writes samples
(monitor_relation_test.go): an evaluation of one relation, in the model's
terms, with the monitor's verdict. This file evaluates the Lean definition on
each sample, in the interpreter, and fails if any verdict differs.
scripts/check-monitor-relation.sh runs both.

A sample line is `<verdict> <relation> | <view>`, where the relation is one of

  R <core state>
  E <owner> <core event>
  C <now> <core command>

Core values are the flat Goose structures of the Go core, field by field, in
declaration order, with each nested structure's fields inline (`Record`:
owner fence version released writer; `Sent`: nonce at; `Observation`:
hasVersion version released at). Words are decimal, bools 0 or 1. The view is
the 31 fields of `DynamoLockRefinement.View`, in order.
-/
import DynamoLockRefinement.Relation

open Perennial Perennial.cirello_io.dynamolock.v5.internal.core
open DynamoLockProtocol DynamoLockRefinement

namespace DynamoLockMonitorCheck

/-! ## The relations are decidable -/

instance (hp : Bool) (p : Obs) (v : View) : Decidable (ObsR hp p v) := by
  unfold ObsR; infer_instance
instance (hp : Bool) (q : Snt) (v : View) : Decidable (PendR hp q v) := by
  unfold PendR; infer_instance
instance (st : St) (v : View) : Decidable (HeldR st v) := by unfold HeldR; infer_instance
instance (st : St) (v : View) : Decidable (CurR st v) := by unfold CurR; infer_instance
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
instance (st : St) (v : View) : Decidable (R st v) := by unfold R; infer_instance
instance (me : w64) (pr : Bool) (x : Rec) (m : Bool) (f ver : Nat) (rel : Bool) (w : Nat) :
    Decidable (RecR me pr x m f ver rel w) := by unfold RecR; infer_instance
instance (me : w64) (ev : Ev) (v : View) : Decidable (E me ev v) := by
  unfold E; infer_instance
instance (cmd : Cmd) (v : View) (now : Nat) : Decidable (CmdR cmd v now) := by
  unfold CmdR; infer_instance

/-! ## Parsing -/

abbrev P := StateT (List String) (Except String)

def tok : P String := do
  match ← get with
  | t :: ts => set ts; pure t
  | [] => throw "unexpected end of line"

def nat : P Nat := do
  let t ← tok
  match t.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {t}"

def word : P w64 := do
  let n ← nat
  if n < 2 ^ 64 then pure (BitVec.ofNat 64 n) else throw s!"out of u64 range: {n}"

def bool : P Bool := do
  match ← tok with
  | "0" => pure false
  | "1" => pure true
  | t => throw s!"not a bool: {t}"

def sent : P Snt := return { Nonce' := ← word, At' := ← word }

def obs : P Obs :=
  return { HasVersion' := ← bool, Version' := ← word, Released' := ← bool, At' := ← word }

def record : P Rec :=
  return { Owner' := ← word, Fence' := ← word, Version' := ← word, Released' := ← bool,
           Writer' := ← word }

def state : P St := do
  let kind ← word
  let deadline ← word
  let noWait ← bool
  let hasPrev ← bool
  let prev ← obs
  let hasPending ← bool
  let pending ← sent
  let fence ← word
  let version ← word
  let leaseStart ← word
  let cur ← sent
  let release ← bool
  return { Kind' := kind, Deadline' := deadline, NoWait' := noWait, HasPrev' := hasPrev,
           Prev' := prev, HasPending' := hasPending, Pending' := pending, Fence' := fence,
           Version' := version, LeaseStart' := leaseStart, Cur' := cur, Release' := release }

def event : P Ev := do
  let kind ← word
  let deadline ← word
  let noWait ← bool
  let present ← bool
  let rec_ ← record
  return { Kind' := kind, Deadline' := deadline, NoWait' := noWait, Present' := present,
           Rec' := rec_ }

def command : P Cmd := do
  let kind ← word
  let hasExpect ← bool
  let expect ← word
  let new ← record
  let untilT ← word
  let fence ← word
  let applied ← bool
  return { Kind' := kind, HasExpect' := hasExpect, Expect' := expect, New' := new,
           Until' := untilT, Fence' := fence, Applied' := applied }

def phase : P ph_IndT := do
  match ← tok with
  | "idle" => pure .idle
  | "reading" => pure .reading
  | "waiting" => pure .waiting
  | "acquiring" => pure .acquiring
  | "holding" => pure .holding
  | "releasing" => pure .releasing
  | t => throw s!"not a phase: {t}"

def slot : P slot_IndT := do
  match ← tok with
  | "empty" => pure .empty
  | "inflight" => pure .inflight
  | "answered" => pure .answered
  | t => throw s!"not a slot: {t}"

def kind : P wk_IndT := do
  match ← tok with
  | "acq" => pure .acq
  | "hb" => pure .hb
  | "rel" => pure .rel
  | t => throw s!"not a write kind: {t}"

def view : P View := do
  return {
    phase := ← phase, holds := ← bool, stamp := ← nat, myFence := ← nat, myVer := ← nat,
    obsValid := ← bool, obsVer := ← nat, obsRel := ← bool, obsTime := ← nat,
    pendValid := ← bool, pendNonce := ← nat, pendSend := ← nat,
    rq := ← slot, rqKind := ← kind, rqExpect := ← nat, rqFence := ← nat, rqSend := ← nat,
    rqNonce := ← nat, rsOk := ← bool, rsMine := ← bool, rsFence := ← nat, rsVer := ← nat,
    rsRel := ← bool, rsWriter := ← nat, rd := ← slot, rdSend := ← nat, rdMine := ← bool,
    rdFence := ← nat, rdVer := ← nat, rdRel := ← bool, rdWriter := ← nat }

def expectBar : P Unit := do
  let t ← tok
  unless t == "|" do throw s!"expected | but found {t}"

/-- The Lean verdict on one sample line, and the monitor's. -/
def sample : P (Bool × Bool × String) := do
  let mon ← bool
  let rel ← tok
  match rel with
  | "R" =>
    let st ← state; expectBar; let v ← view
    return (decide (R st v), mon, rel)
  | "E" =>
    let me ← word; let ev ← event; expectBar; let v ← view
    return (decide (E me ev v), mon, rel)
  | "C" =>
    let now ← nat; let cmd ← command; expectBar; let v ← view
    return (decide (CmdR cmd v now), mon, rel)
  | t => throw s!"not a relation: {t}"

def run (path : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.lines path).filter (· ≠ "")
  let mut agree : Std.HashMap (String × Bool) Nat := {}
  let mut bad : Array String := #[]
  for line in lines do
    match (sample.run (line.splitOn " " |>.filter (· ≠ ""))) with
    | .error e => throw <| IO.userError s!"cannot parse ({e}): {line}"
    | .ok ((lean, mon, rel), rest) =>
      unless rest.isEmpty do throw <| IO.userError s!"trailing fields: {line}"
      if lean == mon then
        agree := agree.insert (rel, lean) (agree.getD (rel, lean) 0 + 1)
      else
        bad := bad.push s!"Lean {lean}, monitor {mon}: {line}"
  for ((rel, v), n) in agree.toList.toArray.qsort (fun a b => toString a.1 < toString b.1) do
    IO.println s!"{rel} {if v then "holds" else "fails"}: {n} samples agree"
  unless bad.isEmpty do
    for b in bad.toList.take 20 do IO.eprintln b
    throw <| IO.userError s!"{bad.size} of {lines.size} samples disagree with Relation.lean"
  IO.println s!"all {lines.size} samples agree with Relation.lean"

end DynamoLockMonitorCheck

#eval show IO Unit from do
  let some path ← IO.getEnv "DYNAMOLOCK_RELATION_SAMPLES"
    | throw <| IO.userError "set DYNAMOLOCK_RELATION_SAMPLES to the samples file"
  DynamoLockMonitorCheck.run path
