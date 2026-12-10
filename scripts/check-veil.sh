#!/usr/bin/env bash
# Builds the Veil protocol model, runs its model checks, and fails unless
# every check gives the result its `-- expect:` comment states.
#
# The model is elaborated inside a private copy of the pinned Veil workspace
# the Unveil skill installs (Veil commit 7277d7f05700, Lean 4.35.0), in
# target/veil, so the shared cache is never modified. The model sources stay
# in verification/veil/DynamoLock and are copied into the workspace's Models
# library for each build.
#
# A model-check violation is a result, not a Lean error, so the build alone
# succeeds whatever the checks find. scripts/veil_expect.py compares each
# result with its expectation: the correct protocol must pass, and each
# mutation must violate exactly the property it is meant to break.
#
#   scripts/check-veil.sh [Module]      default Module: Protocol
#
# Environment: VEIL_MEM_GIB (memory cap), VEIL_TIMEOUT (seconds),
# DYNAMOLOCK_VEIL (Veil workspace to copy), DYNAMOLOCK_VEIL_WS (where to copy
# it, default target/veil), UNVEIL_SKILL (where veil_build.py lives).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
arch="$(uname -m)"
[[ "$arch" == arm64 ]] && arch=aarch64
os="$(uname -s | tr '[:upper:]' '[:lower:]')"
VEIL_SRC="${DYNAMOLOCK_VEIL:-$HOME/.cache/unveil/skill/7277d7f05700-$arch-$os}"
WS="${DYNAMOLOCK_VEIL_WS:-$ROOT/target/veil}"
BUILD="${UNVEIL_SKILL:-$HOME/.kiro/skills/unveil}/scripts/veil_build.py"
MODULE="${1:-Protocol}"
# The scripts need Python 3.10 or later.
PY="${PYTHON:-$(command -v python3.12 || command -v python3.11 || command -v python3)}"
LOG="$WS/.unveil/logs/Models.DynamoLock.$MODULE.log"

# The gate's own tests: cheap, and a broken parser would pass anything.
"$PY" "$ROOT/scripts/veil_expect_test.py" -q 2>&1 | tail -1

if [[ ! -f "$WS/lakefile.lean" ]]; then
  mkdir -p "$(dirname "$WS")"
  cp -R --reflink=auto "$VEIL_SRC" "$WS" 2>/dev/null || cp -Rc "$VEIL_SRC" "$WS"
fi

mkdir -p "$WS/Models/DynamoLock"
cp "$ROOT"/verification/veil/DynamoLock/*.lean "$WS/Models/DynamoLock/"

# Never judge a stale log.
rm -f "$LOG"

# The memory guard stops the run cleanly if it outgrows VEIL_MEM_GIB
# (default 40% of physical memory) instead of exhausting the machine.
guard_args=()
if [[ -n "${VEIL_MEM_GIB:-}" ]]; then
  guard_args=(--mem-gib "$VEIL_MEM_GIB")
fi
"$PY" "$ROOT/scripts/memguard.py" "${guard_args[@]}" "$WS" -- \
  "$PY" "$BUILD" build "$WS" "Models/DynamoLock/$MODULE.lean" --no-beam --timeout "${VEIL_TIMEOUT:-3600}"

"$PY" "$ROOT/scripts/veil_expect.py" check "$ROOT/verification/veil/DynamoLock/$MODULE.lean" "$LOG"
