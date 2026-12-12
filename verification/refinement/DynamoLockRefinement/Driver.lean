/-
The driver's obligation `E`, proved from a model of the store.

`E` (Relation.lean) says the event the core receives is what the store
returned. The driver makes the event from the store's reply with two pure
functions of internal/core, `ReadEvent` and `CasEvent` (Go), whose models are
`readEvent` and `casEvent` (Model.lean; the Go functions are proved to return
them in verification/goose/DynamoLock/Proof/Core.lean). This file proves that
the event they produce satisfies `E`, given facts about the store's reply:

* `ReadFaithful`: the outcome code says what the store did. A consistent
  GetItem that finds no item says the record is absent; one that returns an
  item returns the current record;
* `CasFaithful`: a PutItem that succeeds had its condition hold on the
  current record; a ConditionalCheckFailed without an item says the record is
  absent; one with an ALL_OLD item carries the current record;
* in both, a record the driver hands the core has passed `RecordValid`
  (`recordValid`), which `decode` runs on every item it parses.

and given that the model's response slots hold the store's record (`SlotsOf`)
and say whether the write applied (`rsOk` is true exactly when the condition
held on the current record). Those are the facts about DynamoDB (conditional
PutItem is atomic, ALL_OLD is the record the condition was checked against,
GetItem with ConsistentRead returns the current record) that the proof takes
as given; `docs/refinement.md` lists them.
-/
import DynamoLockRefinement.Relation

open Veil DynamoLockProtocol
open Perennial Perennial.DynamoLock.M

namespace DynamoLockRefinement

/-- The model's slot fields hold the store's record `cur` (absent unless
`present`): absent is version 0 and released. This is `RecR` without the
clause that a present version is at least 1, which the driver proves of every
record it passes on (`recordValid`). -/
def SlotsOf (me : w64) (present : Bool) (cur : Rec) (mine : Bool) (fence ver : Nat) (rel : Bool)
    (writer : Nat) : Prop :=
  if present then
    mine = decide (cur.Owner' = me) ∧ fence = cur.Fence'.toNat ∧ ver = cur.Version'.toNat ∧
      rel = cur.Released' ∧ writer = cur.Writer'.toNat
  else ver = 0 ∧ rel = true

/-- What a read outcome says about the store's record (`present`, `cur`).
`rc` is the record the driver decoded, meaningful for `readFound`. -/
def ReadFaithful (present : Bool) (cur : Rec) (outcome : w64) (rc : Rec) : Prop :=
  (outcome = readAbsent → present = false) ∧
    (outcome = readFound → present = true ∧ rc = cur ∧ recordValid rc = true)

/-- What a PutItem outcome says about the store's record (`present`, `cur`)
and the write's condition. `rc` is the decoded ALL_OLD item, meaningful for
`putCheckFailedItem`. -/
def CasFaithful (present : Bool) (cur : Rec) (hasExpect : Bool) (expect : w64) (outcome : w64)
    (rc : Rec) : Prop :=
  (outcome = putApplied → conditionHolds hasExpect expect present cur = true) ∧
    (outcome = putCheckFailedNoItem → present = false) ∧
    (outcome = putCheckFailedItem → present = true ∧ rc = cur ∧ recordValid rc = true)

/-- Closes `Kind' = evX → _` when the event's kind is a different constant. -/
local macro "kind_ne" : tactic => `(tactic| first
  | (intro h; exact absurd h (by decide))
  | (intro h; revert h; simp [evReadDone, evReadFailed, evCasOk, evCasConflict, evCasUnknown]))

theorem recordValid_version {r : Rec} (h : recordValid r = true) : 1 ≤ r.Version'.toNat := by
  unfold recordValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, uint.Z] at h
  omega

/-- A record the driver passes on, equal to the store's, is related by `RecR`
to the slots that hold the store's record. -/
theorem RecR_of_slots {me : w64} {present : Bool} {cur : Rec} {ev : Ev} {mine : Bool}
    {fence ver : Nat} {rel : Bool} {writer : Nat}
    (hs : SlotsOf me present cur mine fence ver rel writer) (hp : ev.Present' = present)
    (hr : present = true → ev.Rec' = cur) (hv : present = true → recordValid ev.Rec' = true) :
    RecR me ev.Present' ev.Rec' mine fence ver rel writer := by
  rw [hp]
  cases present
  · simpa [RecR, SlotsOf] using hs
  · have hr := hr rfl
    have hv := recordValid_version (hv rfl)
    simp only [SlotsOf, RecR, if_true] at hs ⊢
    rw [hr] at hv ⊢
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, hv⟩

/-- A read's event satisfies `E`: for a found or absent record, the read slot is
answered and holds the store's record; for a failure, the slot is not empty. -/
theorem E_readEvent {me : w64} {v : View} {present : Bool} {cur : Rec} {outcome : w64} {rc : Rec}
    (hf : ReadFaithful present cur outcome rc)
    (hne : v.rd ≠ .empty) (hans : outcome = readAbsent ∨ outcome = readFound → v.rd = .answered)
    (hs : SlotsOf me present cur v.rdMine v.rdFence v.rdVer v.rdRel v.rdWriter) :
    E me (readEvent outcome rc) v := by
  by_cases h0 : outcome = readAbsent
  · have hp := hf.1 h0
    rw [readEvent, if_pos h0]
    refine ⟨fun _ => ⟨hans (Or.inl h0), ?_⟩, ?_, ?_, ?_⟩
    · exact RecR_of_slots hs (by simp [hp]) (by simp [hp]) (by simp [hp])
    all_goals kind_ne
  by_cases h1 : outcome = readFound
  · obtain ⟨hp, hr, hv⟩ := hf.2 h1
    rw [readEvent, if_neg h0, if_pos h1]
    refine ⟨fun _ => ⟨hans (Or.inr h1), ?_⟩, ?_, ?_, ?_⟩
    · exact RecR_of_slots hs hp.symm (fun _ => hr) (fun _ => hv)
    all_goals kind_ne
  · rw [readEvent, if_neg h0, if_neg h1]
    refine ⟨?_, fun _ => hne, ?_, ?_⟩
    all_goals kind_ne

/-- A write's event satisfies `E`: `CasOk` only when the condition held on
the store's record, `CasConflict` only when it failed, with the record the
store holds (absent as version 0, released). `hok` is the model's `rsOk`:
true exactly when the condition held. -/
theorem E_casEvent {me : w64} {v : View} {present : Bool} {cur : Rec} {hasExpect : Bool}
    {expect : w64} {outcome : w64} {rc : Rec}
    (hf : CasFaithful present cur hasExpect expect outcome rc)
    (hans : outcome = putApplied ∨ outcome = putCheckFailedNoItem ∨ outcome = putCheckFailedItem →
      v.rq = .answered)
    (hok : outcome = putApplied ∨ outcome = putCheckFailedNoItem ∨ outcome = putCheckFailedItem →
      (v.rsOk = true ↔ conditionHolds hasExpect expect present cur = true))
    (hs : SlotsOf me present cur v.rsMine v.rsFence v.rsVer v.rsRel v.rsWriter) :
    E me (casEvent outcome hasExpect expect rc) v := by
  have hA := hf.1
  have hN := hf.2.1
  have hI := hf.2.2
  by_cases h0 : outcome = putApplied
  · have hc := hA h0
    rw [casEvent, if_pos h0]
    have := (hok (Or.inl h0)).2 hc
    refine ⟨?_, ?_, fun _ => ⟨hans (Or.inl h0), this⟩, ?_⟩
    all_goals kind_ne
  by_cases h1 : outcome = putCheckFailedNoItem
  · have hp := hN h1
    rw [casEvent, if_neg h0, if_pos h1]
    by_cases hx : hasExpect = true
    · -- the condition expects a version, and the record is absent: it failed
      have hfail : conditionHolds hasExpect expect present cur = false := by
        subst hp; simp [conditionHolds, hx]
      have hrs : v.rsOk = false := by
        cases hh : v.rsOk
        · rfl
        · have := (hok (Or.inr (Or.inl h1))).1 hh
          rw [hfail] at this
          exact absurd this (by decide)
      rw [if_neg (by simp [hx])]
      refine ⟨?_, ?_, ?_, fun _ => ⟨hans (Or.inr (Or.inl h1)), hrs, ?_⟩⟩
      · kind_ne
      · kind_ne
      · kind_ne
      · exact RecR_of_slots hs (by simp [hp]) (by simp [hp]) (by simp [hp])
    · have hx' : hasExpect = false := by simpa using hx
      rw [if_pos (by simp [hx'])]
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals kind_ne
  by_cases h2 : outcome = putCheckFailedItem
  · obtain ⟨hp, hr, hv⟩ := hI h2
    rw [casEvent, if_neg h0, if_neg h1, if_pos h2]
    by_cases hc : conditionHolds hasExpect expect true rc = true
    · rw [if_pos hc]
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals kind_ne
    · rw [if_neg hc]
      have hfail : conditionHolds hasExpect expect present cur = false := by
        subst hp; subst hr; simpa using hc
      have hrs : v.rsOk = false := by
        cases hh : v.rsOk
        · rfl
        · have := (hok (Or.inr (Or.inr h2))).1 hh
          rw [hfail] at this
          exact absurd this (by decide)
      refine ⟨?_, ?_, ?_, fun _ => ⟨hans (Or.inr (Or.inr h2)), hrs, ?_⟩⟩
      · kind_ne
      · kind_ne
      · kind_ne
      · exact RecR_of_slots hs hp.symm (fun _ => hr) (fun _ => hv)
  · rw [casEvent, if_neg h0, if_neg h1, if_neg h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals kind_ne

end DynamoLockRefinement
