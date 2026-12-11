/-
The Goose-generated types of the Go core, mirrored in plain Lean.

The Go core's Lean model (`verification/goose/DynamoLock/Model.lean`) is
built on Perennial, which is on Lean 4.36; the Veil workspace is on Lean
4.35, so the refinement proof cannot import it. This file declares, for the
4.35 side, exactly the names the model uses:

* `w64` is `BitVec 64` and `uint.Z` is the unsigned value as an `Int`, as
  Perennial defines them (Perennial/Std/Word.lean);
* `GooseExts` stands for Perennial's class of the same name. The model takes
  an instance only as a parameter and never uses it;
* `ZeroVal` and `zeroValDef` as Perennial declares them, with the zero values
  given explicitly: `0` for a word, `false` for a `Bool`, and a structure of
  zeroes for a structure, which is what Goose's generated `zero_val`
  instances amount to;
* each structure with the same name, fields and field order as the one Goose
  generates (verification/goose/DynamoLock/Code/cirello_io/dynamolock/v5/internal/core.lean).

scripts/check-model-copy.py fails unless the structures' field lists match
Goose's and `DynamoLockRefinement/Model.lean` is textually Model.lean. That
link is checked by the script, not by Lean.
-/

namespace Perennial

abbrev w64 := BitVec 64

namespace uint
/-- Unsigned interpretation. -/
abbrev Z {n : Nat} (w : BitVec n) : Int := (w.toNat : Int)
end uint

/-- Stands for Perennial's list of language extensions; unused here. -/
class GooseExts where

instance : GooseExts := ⟨⟩

class ZeroVal (V : Type) where
  zeroValDef : V

export ZeroVal (zeroValDef)

namespace cirello_io.dynamolock.v5.internal.core

structure Config [GooseExts] where
  mk ::
  Lease' : w64
  Hold' : w64
  Poll' : w64

structure Record [GooseExts] where
  mk ::
  Owner' : w64
  Fence' : w64
  Version' : w64
  Released' : Bool
  Writer' : w64

structure Sent [GooseExts] where
  mk ::
  Nonce' : w64
  At' : w64

structure Observation [GooseExts] where
  mk ::
  HasVersion' : Bool
  Version' : w64
  Released' : Bool
  At' : w64

structure State [GooseExts] where
  mk ::
  Kind' : w64
  Deadline' : w64
  NoWait' : Bool
  HasPrev' : Bool
  Prev' : Observation
  HasPending' : Bool
  Pending' : Sent
  Fence' : w64
  Version' : w64
  LeaseStart' : w64
  Cur' : Sent
  Release' : Bool

structure Event [GooseExts] where
  mk ::
  Kind' : w64
  Deadline' : w64
  NoWait' : Bool
  Present' : Bool
  Rec' : Record

structure Command [GooseExts] where
  mk ::
  Kind' : w64
  HasExpect' : Bool
  Expect' : w64
  New' : Record
  Until' : w64
  Fence' : w64
  Applied' : Bool

structure Result [GooseExts] where
  mk ::
  S' : State
  C' : Command

variable [GooseExts]

instance Record.zero_val : ZeroVal Record := ⟨Record.mk 0 0 0 false 0⟩
instance Sent.zero_val : ZeroVal Sent := ⟨Sent.mk 0 0⟩
instance Observation.zero_val : ZeroVal Observation := ⟨Observation.mk false 0 false 0⟩

theorem Record.zero_eq : (zeroValDef : Record) = Record.mk 0 0 0 false 0 := rfl
theorem Sent.zero_eq : (zeroValDef : Sent) = Sent.mk 0 0 := rfl
theorem Observation.zero_eq : (zeroValDef : Observation) = Observation.mk false 0 false 0 := rfl

end cirello_io.dynamolock.v5.internal.core

end Perennial
