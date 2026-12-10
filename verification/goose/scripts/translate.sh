#!/usr/bin/env bash
# Translate internal/core into Lean with Goose (Perennial's lean branch, at the
# revision lakefile.toml pins). With --check, fail if the checked-in
# translation differs from a fresh one.
#
# GOOSE_BIN: directory holding the goose and proofgen binaries, built from
# that revision with the Go version go.mod requires (default: build them into
# .lake/goose-bin from the Lake checkout of perennial).
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
repo="$(cd "$here/../.." && pwd)"
bin="${GOOSE_BIN:-$here/.lake/goose-bin}"
if [[ ! -x "$bin/goose" || ! -x "$bin/proofgen" ]]; then
  src="$here/.lake/packages/perennial"
  [[ -d "$src/goose" ]] || { echo "run 'lake update' in $here first" >&2; exit 1; }
  mkdir -p "$bin"
  (cd "$src" && go build -o "$bin/" ./goose/cmd/goose ./goose/cmd/proofgen)
fi

out="$here/DynamoLock"
if [[ "${1:-}" == "--check" ]]; then
  out="$(mktemp -d)"
  cp -R "$here/DynamoLock/Code" "$out/Code"
fi
cd "$repo"
"$bin/goose" -out "$out/Code" -configdir "$out/Code" -dir . \
  -lean-root cirello.io/dynamolock/v5=DynamoLock ./internal/core
"$bin/proofgen" -out "$out/GeneratedProof" -configdir "$out/Code" -dir . \
  -lean-root cirello.io/dynamolock/v5=DynamoLock ./internal/core
if [[ "${1:-}" == "--check" ]]; then
  diff -r "$here/DynamoLock/Code" "$out/Code"
  diff -r "$here/DynamoLock/GeneratedProof" "$out/GeneratedProof"
  echo "translation matches internal/core"
fi
