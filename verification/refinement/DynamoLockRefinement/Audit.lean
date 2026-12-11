/-
Axiom audit. scripts/check-refinement.sh fails if any theorem below depends
on `sorryAx` or on any axiom other than `propext`, `Classical.choice` and
`Quot.sound`.
-/
import DynamoLockRefinement.Invariants
import DynamoLockRefinement.Simulation

#print axioms DynamoLockRefinement.step_sim
#print axioms DynamoLockRefinement.decide_sim
#print axioms DynamoLockRefinement.own_of_ownWrite
#print axioms DynamoLockRefinement.not_own_of_ownWrite
#print axioms DynamoLockRefinement.is_valid_sim
#print axioms DynamoLockRefinement.reachable_inv
#print axioms DynamoLockRefinement.sys_assumptions_iff
#print axioms DynamoLockRefinement.reachable_fencing
#print axioms DynamoLockRefinement.reachable_owner_only
