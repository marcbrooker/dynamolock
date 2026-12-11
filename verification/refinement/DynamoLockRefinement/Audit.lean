/-
Axiom audit. scripts/check-refinement.sh fails if any theorem below depends
on `sorryAx` or on any axiom other than `propext`, `Classical.choice` and
`Quot.sound`.
-/
import DynamoLockRefinement.Invariants

#print axioms DynamoLockRefinement.reachable_inv
#print axioms DynamoLockRefinement.sys_assumptions_iff
#print axioms DynamoLockRefinement.reachable_fencing
#print axioms DynamoLockRefinement.reachable_owner_only
