/-
Axiom audit. scripts/check-refinement.sh fails if any theorem below depends
on `sorryAx` or on any axiom other than `propext`, `Classical.choice` and
`Quot.sound`.
-/
import DynamoLockRefinement.Invariants
import DynamoLockRefinement.Simulation
import DynamoLockRefinement.Runs
import DynamoLockRefinement.MultiRuns
import DynamoLockRefinement.Driver

#print axioms DynamoLockRefinement.step_sim
#print axioms DynamoLockRefinement.decide_sim
#print axioms DynamoLockRefinement.own_of_ownWrite
#print axioms DynamoLockRefinement.not_own_of_ownWrite
#print axioms DynamoLockRefinement.is_valid_sim
#print axioms DynamoLockRefinement.env_same
#print axioms DynamoLockRefinement.next_split
#print axioms DynamoLockRefinement.run_R
#print axioms DynamoLockRefinement.run_reachable
#print axioms DynamoLockRefinement.run_core
#print axioms DynamoLockRefinement.run_restart
#print axioms DynamoLockRefinement.run_is_valid
#print axioms DynamoLockRefinement.run_fencing
#print axioms DynamoLockRefinement.run_owner_only
#print axioms DynamoLockRefinement.multiRun_run
#print axioms DynamoLockRefinement.multiRun_R
#print axioms DynamoLockRefinement.multiRun_reachable
#print axioms DynamoLockRefinement.multiRun_is_valid
#print axioms DynamoLockRefinement.multiRun_fencing
#print axioms DynamoLockRefinement.multiRun_owner_only
#print axioms DynamoLockRefinement.reachable_inv
#print axioms DynamoLockRefinement.sys_assumptions_iff
#print axioms DynamoLockRefinement.reachable_fencing
#print axioms DynamoLockRefinement.reachable_owner_only
#print axioms DynamoLockRefinement.recordValid_version
#print axioms DynamoLockRefinement.RecR_of_slots
#print axioms DynamoLockRefinement.E_readEvent
#print axioms DynamoLockRefinement.E_casEvent
