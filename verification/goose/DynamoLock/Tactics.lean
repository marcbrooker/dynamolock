/-
Proof automation for the core's specs (`DynamoLock/Proof/Core.lean`).

Every Go function of the core has a spec of one shape: from `isPkgInit`, the
call returns a value equal to the function's model in `DynamoLock/Model.lean`.
A proof walks the function's body with three moves until it reaches a value:

* split an `if:` (`wp_if_destruct`);
* generalize a computed Boolean condition (a struct field such as
  `ev.Present'`, or a callee's result) to a variable, so that it can be split
  (`wp_gen_bool`, after `wp_if_bool` in `Perennial/Proof/math/Base.lean`);
* apply the spec of the called Go function `f`, the theorem `f.wp_proof`
  (`wp_core_call`).

and then closes each branch by unfolding the model (`core_finish`).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory

@[expose] public section

namespace Perennial

open Lean Elab Tactic Meta Iris.ProofMode in
/-- Generalize the first computed Boolean value `#b` of the WP expression
(neither a literal, a variable nor a `decide`) to a variable. -/
elab "wp_gen_bool" : tactic => withMainContext do
  let some g := parseIrisGoal? (← instantiateMVars (← getMainTarget))
    | throwError "wp_gen_bool: not in the Iris proof mode"
  let some wp ← parseGooseWp? g.goal | throwError "wp_gen_bool: not a WP"
  let t ← instantiateMVars wp.e
  let computed (s : Lean.Expr) : Bool :=
    s.isAppOfArity ``GoGlobalContext.intoVal 4 && (s.getArg! 2).isConstOf ``Bool &&
      (let b := (s.getArg! 3).consumeMData
       !b.hasLooseBVars && !b.hasMVar && !b.isFVar && !b.isConstOf ``Bool.true &&
         !b.isConstOf ``Bool.false && !b.isAppOf ``Decidable.decide)
  let some v := t.find? computed | throwError "wp_gen_bool: no computed Boolean value"
  let bStx ← Term.exprToSyntax ((v.getArg! 3).consumeMData)
  evalTactic (← `(tactic| generalize hb : $bStx:term = b))

open Lean Elab Tactic Meta in
/-- Apply the spec `f.wp_proof` of the first Go function `f` called in the
WP expression (a `functions f []`), introducing its result `r` and the
equation `r = model`. -/
elab "wp_core_call" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let isCall (s : Lean.Expr) : Bool :=
    s.isAppOf ``GoSemanticsFunctions.functions && s.getAppNumArgs ≥ 2 &&
      (s.getArg! (s.getAppNumArgs - 2)).consumeMData.getAppFn.isConst
  let some c := t.find? isCall | throwError "wp_core_call: no call"
  let f := (c.getArg! (c.getAppNumArgs - 2)).consumeMData.getAppFn.constName!
  let lem := mkIdent (f ++ `wp_proof)
  -- the core's functions with two results
  if [`ownWrite, `HoldWindow, `Fence].contains (Name.mkSimple (f.componentsRev.head!.toString)) then
    evalTactic (← `(tactic| wp_apply $lem:ident as %r1 %r2 %Hr))
  else
    evalTactic (← `(tactic| wp_apply $lem:ident as %r %Hr))

/-- `MaxU64` as an integer. Rewriting with it before a split keeps
`wp_if_destruct` from reducing the literal (which exceeds the recursion
limit). -/
theorem uint_Z_W64_max : uint.Z (W64 18446744073709551615) = 18446744073709551615 := by decide
theorem uint_Z_max : uint.Z (18446744073709551615 : w64) = 18446744073709551615 := by decide

/-- Arithmetic on words: unfold `uint.Z` and `W64` and decide with `bv_omega`. -/
macro "word_omega" : tactic => `(tactic|
  (simp only [uint.Z, W64] at *; simp [BitVec.toNat_mul, BitVec.toNat_add] at *; omega))

/-- Discharge the divide-by-zero check of a Go `/` (`if uint.Z d = 0 then
Panic ...`) when the branch's hypotheses bound the divisor away from zero. -/
macro "wp_div_ok" : tactic => `(tactic| simp (disch := word_omega) only [if_neg])

/-- Walk the body: split conditions and apply callee specs, as far as they go. -/
macro "core_walk" : tactic => `(tactic|
  repeat' (first | wp_core_call | ((try simp only [uint_Z_W64_max]); wp_if_destruct) |
    (wp_div_ok; wp_auto) | wp_gen_bool))

set_option hygiene false in
/-- Close a branch at its return value by unfolding the model (`HΦ` is the
postcondition `wp_start` introduces): unfold the model and the callee results,
decide each `if` of the model by the branch's hypotheses (`omega`), then
simplify. -/
macro "core_finish" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  all_goals ((iapply HΦ) <;> (
    ipureintro
    subst_vars
    try simp only [uint_Z_W64_max, uint_Z_max, $ts,*]
    try simp (disch := omega) only [if_pos, if_neg]
    try simp_all
    try simp (disch := omega) only [if_pos, if_neg]
    try omega
    try rfl
    try trivial)))

end Perennial
