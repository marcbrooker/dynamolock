/-
Prints the axioms of every top-level result. scripts/check.sh fails unless
each depends only on propext, Classical.choice and Quot.sound.
-/
module

public import DynamoLock

namespace Perennial
open cirello_io.dynamolock.v5.internal.core
#print axioms Step.wp_proof
#print axioms HoldWindow.wp_proof
#print axioms HeartbeatFits.wp_proof
#print axioms ConditionHolds.wp_proof
#print axioms IsValid.wp_proof
#print axioms Fence.wp_proof
#print axioms RecordValid.wp_proof
#print axioms ReadEvent.wp_proof
#print axioms CasEvent.wp_proof
#print axioms DynamoLock.M.holdWindow_spec
#print axioms DynamoLock.M.heartbeatFits_spec
#print axioms DynamoLock.M.conditionHolds_spec
#print axioms DynamoLock.M.recordValid_spec
#print axioms DynamoLock.M.step_cas_fresh
#print axioms DynamoLock.M.step_acquire_cas
#print axioms DynamoLock.M.step_holder_cas
#print axioms DynamoLock.M.step_deadline
#print axioms DynamoLock.M.step_lease_start
#print axioms DynamoLock.M.step_acquired
#print axioms DynamoLock.M.Clocks.holdOk_int
#print axioms DynamoLock.M.Clocks.holder_acts_before_takeover
#print axioms DynamoLock.M.isValid_elapsed
#print axioms DynamoLock.M.mayWrite_elapsed
#print axioms DynamoLock.M.model_holder_acts_before_takeover
#print axioms DynamoLock.M.hold_one_ms_past_fails
end Perennial
