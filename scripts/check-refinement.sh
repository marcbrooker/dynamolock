#!/usr/bin/env bash
# Builds the Lean proofs over the Veil protocol model in the Veil workspace
# (target/veil, Lean 4.35.0), DynamoLockRefinement/Audit.lean and everything
# it imports (the inductive invariant for P2, P3 and P4,
# DynamoLockRefinement/Invariants.lean, and the refinement from the Go core's
# model to the Veil model, Simulation.lean and Runs.lean), then audits their
# axioms.
#
# The Veil model is imported as `Models.DynamoLock.Spec`, which
# scripts/veil_spec.py derives from verification/veil/DynamoLock/Protocol.lean:
# the module part, up to and including `#gen_spec`, without the model checks,
# with the inductive invariant, whose verification conditions Veil proves with
# cvc5 and reconstructs for the Lean kernel. The proofs are built from
# verification/refinement in place.
#
#   scripts/check-refinement.sh
#
# Environment: VEIL_MEM_GIB (memory cap, default 30), REFINE_THREADS (default 8),
# DYNAMOLOCK_VEIL (Veil workspace to copy), DYNAMOLOCK_VEIL_WS (default target/veil).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
arch="$(uname -m)"
[[ "$arch" == arm64 ]] && arch=aarch64
os="$(uname -s | tr '[:upper:]' '[:lower:]')"
VEIL_SRC="${DYNAMOLOCK_VEIL:-$HOME/.cache/unveil/skill/7277d7f05700-$arch-$os}"
WS="${DYNAMOLOCK_VEIL_WS:-$ROOT/target/veil}"
PY="${PYTHON:-$(command -v python3.12 || command -v python3.11 || command -v python3)}"
export PATH="$HOME/.elan/bin:$PATH"

# The Go core's model is used through a textual copy
# (DynamoLockRefinement/Model.lean), because it is built on Perennial, which
# is on Lean 4.36; check the copy first.
"$PY" "$ROOT/scripts/check-model-copy.py"

if [[ ! -f "$WS/lakefile.lean" ]]; then
  mkdir -p "$(dirname "$WS")"
  cp -R --reflink=auto "$VEIL_SRC" "$WS" 2>/dev/null || cp -Rc "$VEIL_SRC" "$WS"
fi
if ! grep -q "lean_lib DynamoLockRefinement" "$WS/lakefile.lean"; then
  rel="$("$PY" -c 'import os,sys; print(os.path.relpath(sys.argv[1], sys.argv[2]))' \
    "$ROOT/verification/refinement" "$WS")"
  printf '\n-- Added by scripts/check-refinement.sh.\nlean_lib DynamoLockRefinement where\n  srcDir := "%s"\n  globs := #[.submodules `DynamoLockRefinement]\n  moreLeanArgs := #["-j", "8"]\n' \
    "$rel" >> "$WS/lakefile.lean"
fi

mkdir -p "$WS/Models/DynamoLock"
"$PY" "$ROOT/scripts/veil_spec.py" "$ROOT/verification/veil/DynamoLock/Protocol.lean" \
  "$WS/Models/DynamoLock/Spec.lean"

LOG="$ROOT/target/refinement-build.log"
guard_args=(--mem-gib "${VEIL_MEM_GIB:-30}")
cd "$WS"
if ! LEAN_NUM_THREADS="${REFINE_THREADS:-8}" "$PY" "$ROOT/scripts/memguard.py" "${guard_args[@]}" "$WS" -- \
    lake build DynamoLockRefinement.Audit > "$LOG" 2>&1; then
  grep -E "^error" -A20 "$LOG" | head -80
  echo "refinement build failed; log: $LOG" >&2
  exit 1
fi
# Lean wraps long axiom lists; join each one back onto its line first.
audit=$(awk '/depends on axioms/ { if (b != "") print b; b = $0; next }
             /^ / && b != "" { b = b $0; next }
             { if (b != "") print b; b = "" }
             END { if (b != "") print b }' "$LOG")
printf '%s\n' "$audit" | grep "depends on axioms" || true
if grep -q "sorry" "$LOG"; then
  echo "a proof uses sorry; log: $LOG" >&2
  exit 1
fi
if grep -q "Trusting SMT solver" "$LOG"; then
  echo "an SMT result was trusted instead of reconstructed; log: $LOG" >&2
  exit 1
fi
n=$(printf '%s\n' "$audit" | grep -c "depends on axioms" || true)
if [[ "$n" -eq 0 ]]; then
  echo "no axiom audit in the log; log: $LOG" >&2
  exit 1
fi
extra=$(printf '%s\n' "$audit" | grep "depends on axioms" \
  | sed -e 's/.*depends on axioms: \[//' -e 's/\]//' | tr ',' '\n' | sed 's/ //g' \
  | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [[ -n "$extra" ]]; then
  echo "unexpected axioms: $extra" >&2
  exit 1
fi
echo "refinement proofs checked: $n theorems audited, axioms only propext, Classical.choice, Quot.sound; no sorry."
