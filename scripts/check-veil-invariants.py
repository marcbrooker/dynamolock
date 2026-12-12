#!/usr/bin/env python3
"""Checks the Veil model's inductive invariant for P2, P3 and P4, at every size.

It builds Models/DynamoLock/Spec.lean, which scripts/veil_spec.py derives from
verification/veil/DynamoLock/Protocol.lean (see there for exactly what
changes), in the Veil workspace. That is the module the refinement proof
imports, so scripts/check-refinement.sh proves the same invariant as part of
its build and then uses it; this script is a faster way to see which clause
fails for which action. Veil checks each verification condition with cvc5 and
reconstructs the proof for the Lean kernel (`veil.smt.trust false`).

--p1: P1 and P5 as well. It builds Models/DynamoLock/P1.lean, the same model
with the P1 and P5 clauses added (scripts/veil_spec.py, INVARIANTS_P1).
cvc5's answers are trusted, not reconstructed: this is a check for editing
the clauses, as in lease-client.

  python3.12 scripts/check-veil-invariants.py [--p1] [--dry-run] [--keep]

Exit status 0 only if every clause is proved for every action.
"""

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from veil_spec import spec_text  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "verification/veil/DynamoLock/Protocol.lean"
WS = Path(os.environ.get("DYNAMOLOCK_VEIL_WS", ROOT / "target/veil"))
VEIL_SRC = Path(os.environ.get("DYNAMOLOCK_VEIL",
                               Path.home() / ".cache/unveil/skill/7277d7f05700-aarch64-linux"))
BUILD = Path(os.environ.get("UNVEIL_SKILL", Path.home() / ".kiro/skills/unveil")) / "scripts/veil_build.py"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dry-run", action="store_true", help="print the derived module and stop")
    ap.add_argument("--keep", action="store_true",
                    help="keep the build products (the refinement build imports Spec)")
    ap.add_argument("--p1", action="store_true",
                    help="check the P1 and P5 clauses too, with cvc5's answers trusted")
    a = ap.parse_args()
    module = "P1" if a.p1 else "Spec"
    derived = spec_text(SRC.read_text(), p1=a.p1)
    if a.dry_run:
        print(derived)
        return 0
    if not (WS / "lakefile.lean").exists():
        WS.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["cp", "-R", "--reflink=auto", str(VEIL_SRC), str(WS)], check=True)
    target = WS / "Models/DynamoLock" / f"{module}.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists() or target.read_text() != derived:
        target.write_text(derived)
    log = WS / f".unveil/logs/Models.DynamoLock.{module}.log"
    if log.exists():
        log.unlink()
    keep = ["--keep"] if a.keep else []
    p = subprocess.run(
        [sys.executable, str(ROOT / "scripts/memguard.py"),
         *(["--mem-gib", os.environ["VEIL_MEM_GIB"]] if "VEIL_MEM_GIB" in os.environ else []),
         str(WS), "--",
         sys.executable, str(BUILD), "build", str(WS), f"Models/DynamoLock/{module}.lean",
         "--no-beam", *keep, "--timeout", os.environ.get("VEIL_TIMEOUT", "3600")])
    if not log.exists():
        print("no build log; the build failed before Veil ran", file=sys.stderr)
        return 1
    text = log.read_text()
    failed = [l for l in text.splitlines()
              if "❌" in l or "💥" in l or re.search(r"\berror:", l)
              or (not a.p1 and ("declaration uses `sorry`" in l or "Trusting SMT solver" in l))]
    proved = [l for l in text.splitlines() if "✅" in l]
    print(f"{len(proved)} verification conditions proved, {len(failed)} failed")
    for l in failed:
        print(l)
    if p.returncode != 0 or failed or not proved:
        print(f"invariants NOT proved (build exit {p.returncode}); log: {log}")
        return 1
    how = "cvc5's answers trusted" if a.p1 else "with kernel-checked proofs"
    print(f"all invariant clauses proved, {how}; log: {log}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
