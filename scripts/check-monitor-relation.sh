#!/usr/bin/env bash
# Checks the model monitor's rCheck, eCheck and cmdCheck (monitor_test.go)
# against the definitions the refinement proof uses
# (verification/refinement/DynamoLockRefinement/Relation.lean).
#
# 1. Monitored simulation runs write samples: evaluations of the three
#    relations in the model's terms, with the monitor's verdict, and for
#    each, the same evaluation with the model view changed in one field at a
#    time (monitor_relation_test.go, DYNAMOLOCK_RELATION_SAMPLES).
# 2. verification/monitor/RelationCheck.lean evaluates the Lean definitions
#    on every sample, in the interpreter, and fails on any disagreement.
#
# Step 2 runs in the refinement's workspace, target/veil, and needs
# DynamoLockRefinement.Relation built there (scripts/check-refinement.sh
# builds it; this script builds only that module and what it imports).
# Step 1 needs the Veil oracle (scripts/build-veil-oracle.sh) and DynamoDB
# Local's port, so it runs under the shared lock when
# DYNAMOLOCK_TEST_LOCK names one.
#
#   scripts/check-monitor-relation.sh
#
# Environment: RELATION_SEEDS (monitored runs, default 24).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WS="${DYNAMOLOCK_VEIL_WS:-$ROOT/target/veil}"
SAMPLES="$ROOT/target/monitor-relation-samples.txt"
LOG="$ROOT/target/monitor-relation.log"
export PATH="$HOME/.elan/bin:$PATH"

[[ -f "$WS/lakefile.lean" ]] || { echo "no Veil workspace at $WS: run scripts/check-refinement.sh" >&2; exit 1; }

cd "$ROOT"
rm -f "$SAMPLES"
run=(go test -count=1 -run TestModelMonitor -v .)
[[ -n "${DYNAMOLOCK_TEST_LOCK:-}" ]] && run=(flock "$DYNAMOLOCK_TEST_LOCK" "${run[@]}")
DYNAMOLOCK_MONITOR=1 DYNAMOLOCK_RELATION_SAMPLES="$SAMPLES" SIM_SEEDS="${RELATION_SEEDS:-24}" \
  "${run[@]}" > "$LOG" 2>&1 || { tail -30 "$LOG"; exit 1; }
grep -E "relation samples" "$LOG" || true
[[ -s "$SAMPLES" ]] || { echo "no samples written; log: $LOG" >&2; exit 1; }

cd "$WS"
lake build DynamoLockRefinement.Relation >> "$LOG" 2>&1 \
  || { grep -E "error" -A10 "$LOG" | head -40; exit 1; }
DYNAMOLOCK_RELATION_SAMPLES="$SAMPLES" lake env lean "$ROOT/verification/monitor/RelationCheck.lean" \
  > "$LOG.lean" 2>&1 || { tail -30 "$LOG.lean"; exit 1; }
cat "$LOG.lean"
