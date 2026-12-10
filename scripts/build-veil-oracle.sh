#!/usr/bin/env bash
# Builds the Veil oracle, target/veil-oracle/ModelCheckerMain: the protocol
# model's transitions as a native program, for the simulation monitor
# (monitor_test.go, docs/simulation.md "Model monitor").
#
# The model is verification/veil/DynamoLock/Protocol.lean up to `#gen_spec`,
# unchanged, followed by `#gen_executable`: the executable extraction that
# `#model_check compiled` runs. verification/monitor/Oracle.lean adds the loop
# that executes labels and links the binary the way `#model_check compiled`
# does.
#
# It builds in target/veil-monitor, its own copy of the pinned Veil
# workspace, so it never contends with target/veil (the model checks).
# The model module is rebuilt only when Protocol.lean changes.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
arch="$(uname -m)"
[[ "$arch" == arm64 ]] && arch=aarch64
os="$(uname -s | tr '[:upper:]' '[:lower:]')"
VEIL_SRC="${DYNAMOLOCK_VEIL:-$HOME/.cache/unveil/skill/7277d7f05700-$arch-$os}"
WS="$ROOT/target/veil-monitor"
OUT="$ROOT/target/veil-oracle"
PROTO="$ROOT/verification/veil/DynamoLock/Protocol.lean"

if [[ ! -f "$WS/lakefile.lean" ]]; then
  mkdir -p "$ROOT/target"
  cp -R --reflink=auto "$VEIL_SRC" "$WS" 2>/dev/null || cp -Rc "$VEIL_SRC" "$WS"
fi

model="$WS/Models/DynamoLock/MonitorModel.lean"
mkdir -p "$(dirname "$model")"
tmp="$(mktemp)"
n="$(grep -n '^#gen_spec' "$PROTO" | head -1 | cut -d: -f1)"
{
  echo "-- GENERATED from verification/veil/DynamoLock/Protocol.lean (up to #gen_spec)"
  echo "-- by scripts/build-veil-oracle.sh. Do not edit."
  head -n "$n" "$PROTO"
  echo
  echo "#gen_executable"
  echo
  echo "end DynamoLockProtocol"
} > "$tmp"
if ! cmp -s "$tmp" "$model"; then mv "$tmp" "$model"; else rm "$tmp"; fi
cp "$ROOT/verification/monitor/Oracle.lean" "$WS/Models/DynamoLock/Oracle.lean"

LOG="$ROOT/target/veil-oracle-build.log"
cd "$WS"
export PATH="$HOME/.elan/bin:$PATH"
fail() { grep -E "error" -A10 "$LOG" | head -60; exit 1; }
lake build Models.DynamoLock.MonitorModel > "$LOG" 2>&1 || fail
mkdir -p "$OUT"
DYNAMOLOCK_MONITOR_BUILD="$OUT" lake env lean Models/DynamoLock/Oracle.lean >> "$LOG" 2>&1 || fail
if grep -q "error" "$LOG"; then fail; fi

# Smoke test: one acquisition through the model's own actions.
answer="$(printf 'init 1 2\nrun startAcquire 0;storeRead 0;recvAcquireRead 0;sendAcquire 0;storeApply 0;recvAcquire 0\nquit\n' \
  | "$OUT/ModelCheckerMain" | tail -1)"
[[ "$answer" == "S 0 0 1 1 0 1 2 "*" holding 1 "* ]] \
  || { echo "oracle smoke test failed: $answer" >&2; exit 1; }
echo "Veil oracle ready: $OUT/ModelCheckerMain"
