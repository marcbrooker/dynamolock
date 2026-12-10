#!/usr/bin/env bash
# Re-check the core's proofs:
#   1. the checked-in Goose translation matches internal/core (translate.sh --check);
#   2. Proof/Core.lean matches its generator (gen_specs.py --check);
#   3. everything builds, with no `sorry`;
#   4. every result depends only on Lean's standard axioms.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
cd "$here"
export PATH="$HOME/.elan/bin:$PATH"

scripts/translate.sh --check
python3 scripts/gen_specs.py --check
log="$(mktemp)"
if ! lake build DynamoLock DynamoLock.Audit.Axioms >"$log" 2>&1; then
  grep -E '^error' "$log" | head -20 >&2
  echo "lake build failed (full log: $log)" >&2
  exit 1
fi
if grep -q 'declaration uses `sorry`' "$log"; then
  grep 'declaration uses `sorry`' "$log" >&2
  exit 1
fi
python3 - "$log" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
ok = {"propext", "Classical.choice", "Quot.sound"}
found = re.findall(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text, re.S)
if len(found) < 15:
    sys.exit(f"axiom audit: expected 15 results, found {len(found)}")
bad = []
for name, _, axioms in found:
    used = {a.strip() for a in axioms.replace("\n", " ").split(",") if a.strip()}
    if not used <= ok:
        bad.append((name, sorted(used - ok)))
if bad:
    for name, extra in bad:
        print(f"{name}: non-standard axioms {extra}", file=sys.stderr)
    sys.exit(1)
print(f"axiom audit: {len(found)} results, standard axioms only")
PY
