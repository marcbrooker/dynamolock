#!/usr/bin/env python3.12
"""Mutation checks for the proofs.

Each mutant is an exact (file, old, new) text replacement in the Go core, the
core's Lean model or the Veil model, which a named proof must reject. For each
mutant this script applies the change, rebuilds what it affects, and requires
the build to fail inside one of the named theorems. Kinds:

- goose: mutate internal/core/core.go, regenerate the Goose translation
  (verification/goose/scripts/translate.sh), build DynamoLock.Proof.Core, and
  require an error in the wp_proof of the mutated function. The proofs show
  each Go function returns its model (DynamoLock/Model.lean), so a core.go
  mutant must break the proof of the function it changes.
- model: mutate the model, Model.lean (the same text in its copy in the
  refinement is changed too), and build the properties of the model
  (DynamoLock.Proof.Props and DynamoLock.Proof.Step) in verification/goose.
  Require an error in a named theorem of those files.
- refinement: the same mutation of the model, then build
  DynamoLockRefinement.Audit in the Veil workspace (target/veil, as
  scripts/check-refinement.sh does) and require an error in a named theorem.
- veil: mutate verification/veil/DynamoLock/Protocol.lean and model-check
  run 1 only (the standard instance), requiring the named property to be
  violated. scripts/check-veil.sh covers the design-flag mutants (runs 4-9)
  already, so these are other mutations.

A mutant that builds cleanly (or, for veil, shows no violation) means the
proofs no longer constrain that behaviour. A mutant marked `survives` is the
reverse: it documents that the proofs do not constrain it, and is required to
build cleanly, so the note cannot go stale.

The mutants are applied in a separate git worktree, never in your checkout:
target/proof-mutants/worktree, a detached checkout of HEAD plus your
uncommitted changes to tracked files (or HEAD alone with --committed). Its
Lean workspaces are copy-on-write clones (cp --reflink=always) of the
checkout's built ones: build verification/goose (`lake build Perennial`, then
verification/goose/scripts/check.sh) and the refinement workspace
(scripts/check-refinement.sh) in the checkout first. The worktree is removed
with `git worktree remove` at the end. If the script is killed midway, your
files are untouched; the next run replaces the worktree. Mutants run one at a
time, each Lean job capped at 30 GiB and 8 threads.

  python3.12 scripts/proof_mutants.py              # all mutants
  python3.12 scripts/proof_mutants.py --committed  # HEAD only
  python3.12 scripts/proof_mutants.py --list
  python3.12 scripts/proof_mutants.py wake-at-lease-end

Environment: GOOSE_BIN (directory with the goose and proofgen binaries built
with the Go version go.mod requires), VEIL_MEM_GIB (default 30).

Exit status 0 only if every selected mutant behaves as expected.
"""

import argparse
import fcntl
import os
import re
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / "target" / "proof-mutants"
CORE = "internal/core/core.go"
MODEL = "verification/goose/DynamoLock/Model.lean"
MODEL_COPY = "verification/refinement/DynamoLockRefinement/Model.lean"
PROTOCOL = "verification/veil/DynamoLock/Protocol.lean"
GOOSE = "verification/goose"
MEM_GIB = os.environ.get("VEIL_MEM_GIB", "30")


@dataclass
class Mutant:
    name: str
    why: str
    kind: str  # "goose", "model", "refinement" or "veil"
    file: str
    old: str
    new: str
    # goose, model, refinement: theorems one of which must fail; veil: the
    # property the model check must report violated.
    expect: list[str]
    # survives: the proofs legitimately do not constrain this mutant.
    survives: bool = False


MUTANTS = [
    Mutant(
        "acquired-at-response",
        "an acquired lease is dated from the response, not the send (P7)",
        "goose", CORE,
        "return res(mkHolding(s.Fence, s.Fence, s.Cur.At, false, Sent{}), acquired(s.Fence))",
        "return res(mkHolding(s.Fence, s.Fence, now, false, Sent{}), acquired(s.Fence))",
        ["stepWriting.wp_proof"],
    ),
    Mutant(
        "renewed-at-response",
        "a renewed lease is dated from the response, not the send (P7)",
        "goose", CORE,
        "return held(me, s.Fence, bump(s.Version), s.Cur.At, s.HasPending, s.Pending, s.Release, nonce)",
        "return held(me, s.Fence, bump(s.Version), now, s.HasPending, s.Pending, s.Release, nonce)",
        ["stepRenewing.wp_proof"],
    ),
    Mutant(
        "forget-timed-out-write",
        "a write whose outcome was Unknown is forgotten, not kept as pending (P6)",
        "goose", CORE,
        "		return decide(cfg, me, s.Deadline, s.NoWait, obs, true, s.Cur, now, nonce)",
        "		return decide(cfg, me, s.Deadline, s.NoWait, obs, s.HasPending, s.Pending, now, nonce)",
        ["stepResolving.wp_proof"],
    ),
    Mutant(
        "read-forever",
        "an unresolved heartbeat is read for ever, past the lease",
        "goose", CORE,
        """	if ev.Kind == EvReadFailed {
		if !IsValid(cfg, s, now) {
			return abandon(s.Release)
		}
		return res(s, cmd(CmdRead))""",
        """	if ev.Kind == EvReadFailed {
		if false {
			return abandon(s.Release)
		}
		return res(s, cmd(CmdRead))""",
        ["stepRenewResolving.wp_proof"],
    ),
    Mutant(
        "ignore-release",
        "a Release during an outstanding heartbeat is dropped",
        "goose", CORE,
        "		return res(mkRenewing(Renewing, s.Fence, s.Version, s.LeaseStart, s.Cur, s.HasPending, s.Pending, true),",
        "		return res(mkRenewing(Renewing, s.Fence, s.Version, s.LeaseStart, s.Cur, s.HasPending, s.Pending, s.Release),",
        ["stepRenewing.wp_proof"],
    ),
    Mutant(
        "wake-at-lease-end",
        "a waiter sleeps to the lease's end instead of polling (P9)",
        "goose", CORE,
        """	if now <= leaseEnd && leaseEnd-now > cfg.Poll {
		return now + cfg.Poll
	}
	return leaseEnd""",
        """	return leaseEnd""",
        ["wakeAt.wp_proof"],
    ),
    Mutant(
        "write-after-lease",
        "a waiter writes only once the lease is strictly exceeded, a millisecond late (P9)",
        "goose", CORE,
        "now >= obs.At && now-obs.At >= cfg.Lease",
        "now >= obs.At && now-obs.At > cfg.Lease",
        ["mayWrite.wp_proof"],
    ),
    Mutant(
        "hold-equals-lease",
        "the hold window has no margin: it is computed from the lease, not lease-1 (U1)",
        "goose", CORE,
        "budget := (lease - 1) * (million - ppm) * million",
        "budget := lease * (million - ppm) * million",
        ["HoldWindow.wp_proof"],
    ),
    Mutant(
        "heartbeat-fits-no-rate",
        "the heartbeat rule ignores the clock rate error",
        "goose", CORE,
        "raw := (timers*million + (million - ppm) - 1) / (million - ppm)",
        "raw := (timers*million + million - 1) / million",
        ["HeartbeatFits.wp_proof"],
    ),
    Mutant(
        "fence-check-dropped",
        "a heartbeat conflict is not checked against the session's fence (U4)",
        "goose", CORE,
        "if !ev.Present || r.Fence != s.Fence {\n			return lost()\n		}\n		ok, at := ownWrite",
        "if !ev.Present {\n			return lost()\n		}\n		ok, at := ownWrite",
        ["stepRenewing.wp_proof"],
    ),
    Mutant(
        "nonce-check-dropped",
        "a write is recognised as its own by owner alone, not by its nonce (U4)",
        "goose", CORE,
        "return r.Owner == me && !r.Released && r.Writer == s.Nonce",
        "return r.Owner == me && !r.Released",
        ["writtenBy.wp_proof"],
    ),
    Mutant(
        "retry-dates-from-latest",
        "a landed pending heartbeat is dated from the latest request, not its own (U2)",
        "goose", CORE,
        "	if hasPending && writtenBy(me, r, pending) {\n		return true, pending.At",
        "	if hasPending && writtenBy(me, r, pending) {\n		return true, cur.At",
        ["ownWrite.wp_proof"],
    ),
    Mutant(
        "model-renew-at-response",
        "the model dates a renewed lease from the response: Step.lean's lease-start property fails",
        "model", MODEL,
        "held me s.Fence' (bump s.Version') s.Cur'.At' s.HasPending' s.Pending' s.Release' nonce",
        "held me s.Fence' (bump s.Version') now s.HasPending' s.Pending' s.Release' nonce",
        ["step_lease_start"],
    ),
    Mutant(
        "model-hold-equals-lease",
        "the model's hold window has no margin (U1): holdWindow_spec fails",
        "model", MODEL,
        "let budget := (lease - 1) * (million - ppm) * million",
        "let budget := lease * (million - ppm) * million",
        ["holdWindow_spec"],
    ),
    Mutant(
        "model-forget-timed-out-write",
        "the model forgets a write whose outcome was Unknown (P6): the refinement fails",
        "refinement", MODEL,
        "      true s.Cur' now nonce",
        "      s.HasPending' s.Pending' now nonce",
        ["step_resolving_sim", "step_sim"],
    ),
    Mutant(
        "model-fence-check-dropped",
        "the model does not check a heartbeat conflict's fence (U4): the refinement fails",
        "refinement", MODEL,
        "    if !ev.Present' || ev.Rec'.Fence' ≠ s.Fence' then lost\n    else\n      let ow := ownWrite me ev.Rec' s.Cur'",
        "    if !ev.Present' then lost\n    else\n      let ow := ownWrite me ev.Rec' s.Cur'",
        ["step_renewing_sim", "step_sim"],
    ),
    Mutant(
        "model-nonce-check-dropped",
        "the model recognises a write by owner alone (U4): the refinement fails",
        "refinement", MODEL,
        " && !r.Released' && Decidable.decide (r.Writer' = s.Nonce')",
        " && !r.Released'",
        ["own_of_ownWrite", "not_own_of_ownWrite", "step_sim"],
    ),
    Mutant(
        "cas-event-no-condition-check",
        "the driver reports every condition failure with a record as a Conflict, "
        "even one whose record satisfies the condition (E)",
        "goose", CORE,
        "		if ConditionHolds(hasExpect, expect, true, rec) {\n			return Event{Kind: EvCasUnknown}\n		}\n		return Event{Kind: EvCasConflict, Present: true, Rec: rec}",
        "		return Event{Kind: EvCasConflict, Present: true, Rec: rec}",
        ["CasEvent.wp_proof"],
    ),
    Mutant(
        "model-cas-event-no-condition-check",
        "the model of the driver's event reports a Conflict whose record satisfies "
        "the condition: the driver obligation fails",
        "refinement", MODEL,
        "    if conditionHolds hasExpect expect true rc then Ev.mk_ evCasUnknown 0 false false zRecord\n    else Ev.mk_ evCasConflict 0 false true rc",
        "    Ev.mk_ evCasConflict 0 false true rc",
        ["E_casEvent"],
    ),
    Mutant(
        "heartbeat-wrong-fence",
        "a heartbeat carries a fence other than its session's (P4)",
        "veil", PROTOCOL,
        "  sendWrite c hb (myVer c) (myFence c)",
        "  sendWrite c hb (myVer c) (myFence c + 1)",
        ["owner_only"],
    ),
]


def git(*args: str, cwd: Path = ROOT, **kw) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, **kw)


def remove_worktree(wt: Path) -> None:
    if wt.exists():
        subprocess.run(["git", "worktree", "remove", "--force", str(wt)], cwd=ROOT,
                       capture_output=True)
    subprocess.run(["git", "worktree", "prune"], cwd=ROOT, capture_output=True)


def clone(src: Path, dst: Path) -> None:
    """A copy-on-write clone (reflink), so a built workspace costs no space."""
    if not src.exists():
        sys.exit(f"{src} is missing; build it in the checkout first (see --help)")
    dst.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["cp", "-a", "--reflink=always", str(src), str(dst)], check=True)


def prepare_worktree(committed: bool, kinds: set[str]) -> Path:
    wt = DIR / "worktree"
    remove_worktree(wt)
    git("worktree", "add", "--detach", str(wt), "HEAD")
    if not committed:
        diff = git("diff", "HEAD", "--binary").stdout
        if diff:
            git("apply", "--whitespace=nowarn", cwd=wt, input=diff)
    if kinds & {"goose", "model"}:
        clone(ROOT / GOOSE / ".lake", wt / GOOSE / ".lake")
    if kinds & {"refinement", "veil"}:
        clone(ROOT / "target/veil", wt / "target/veil")
    return wt


def reset(wt: Path) -> None:
    """Undo a mutant: the tracked files, including regenerated ones."""
    git("checkout", "--", ".", cwd=wt)


def declarations(path: Path) -> list[tuple[int, str]]:
    """(line, name) of each top-level declaration in a Lean file."""
    out = []
    pat = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?"
                     r"(theorem|lemma|def|abbrev|example|instance|structure|inductive)\b\s*(\S*)")
    for i, line in enumerate(path.read_text().splitlines(), 1):
        m = pat.match(line)
        if m:
            out.append((i, m.group(2) or m.group(1)))
    return out


def failing(log: str, base: Path) -> set[str]:
    """Names of the declarations the build log reports errors in."""
    names = set()
    cache: dict[Path, list[tuple[int, str]]] = {}
    for m in re.finditer(r"error: (\S+\.lean):(\d+):\d+:", log):
        f = (base / m.group(1)).resolve()
        if not f.exists():
            names.add(m.group(1))
            continue
        decls = cache.setdefault(f, declarations(f))
        before = [n for (l, n) in decls if l <= int(m.group(2))]
        names.add(before[-1] if before else f.name)
    return names


def lean_env() -> dict:
    env = dict(os.environ, PATH=f"{Path.home()}/.elan/bin:{os.environ['PATH']}")
    env["LEAN_NUM_THREADS"] = "8"
    env.setdefault("GOSUMDB", "sum.golang.org")
    env.setdefault("GOTOOLCHAIN", "go1.27.5")
    return env


def guarded(ws: Path, cmd: list[str], cwd: Path, wt: Path) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, str(wt / "scripts/memguard.py"), "--mem-gib", MEM_GIB,
                           str(ws), "--", *cmd],
                          cwd=cwd, env=lean_env(), capture_output=True, text=True)


def lake_build(wt: Path, targets: list[str]) -> tuple[int, str, Path]:
    base = wt / GOOSE
    p = guarded(base, ["lake", "build", *targets], base, wt)
    return p.returncode, p.stdout + p.stderr, base


def build_goose(wt: Path) -> tuple[int, str, Path] | str:
    bin_dir = os.environ.get("GOOSE_BIN")
    if not bin_dir:
        return "GOOSE_BIN is not set"
    p = subprocess.run([str(wt / GOOSE / "scripts/translate.sh")], cwd=wt, env=lean_env(),
                       capture_output=True, text=True)
    if p.returncode != 0:
        return "translation failed:\n" + (p.stdout + p.stderr)[-1500:]
    return lake_build(wt, ["DynamoLock.Proof.Core"])


def build_model(wt: Path) -> tuple[int, str, Path]:
    return lake_build(wt, ["DynamoLock.Proof.Props", "DynamoLock.Proof.Step"])


def build_refinement(wt: Path) -> tuple[int, str, Path]:
    """scripts/check-refinement.sh's workspace and target, without its audit."""
    ws = wt / "target/veil"
    if not (ws / "Models/DynamoLock/Spec.lean").exists():
        sys.exit("target/veil has no Models/DynamoLock/Spec.lean; run scripts/check-refinement.sh first")
    p = guarded(ws, ["lake", "build", "DynamoLockRefinement.Audit"], ws, wt)
    return p.returncode, p.stdout + p.stderr, ws


def veil_only_run1(src: str, prop: str) -> str:
    """The model with only model check 1, expected to violate `prop`."""
    m = re.search(r"^-- 2\. ", src, re.M)
    if not m or "-- expect: no violation" not in src[:m.start()]:
        sys.exit("veil mutant: could not find model checks 1 and 2 in the model")
    head = src[:m.start()].replace("-- expect: no violation", f"-- expect: violates {prop}", 1)
    return head + "end DynamoLockProtocol\n"


def run_veil(wt: Path) -> tuple[int, str]:
    """scripts/check-veil.sh's build and check, without its self-test."""
    ws = wt / "target/veil"
    (ws / "Models/DynamoLock").mkdir(parents=True, exist_ok=True)
    shutil.copy2(wt / PROTOCOL, ws / "Models/DynamoLock/Protocol.lean")
    log = ws / ".unveil/logs/Models.DynamoLock.Protocol.log"
    log.unlink(missing_ok=True)
    build = Path(os.environ.get("UNVEIL_SKILL", Path.home() / ".kiro/skills/unveil")) / "scripts/veil_build.py"
    py = sys.executable
    subprocess.run([py, str(wt / "scripts/memguard.py"), "--mem-gib", MEM_GIB, str(ws), "--", py,
                    str(build), "build", str(ws), "Models/DynamoLock/Protocol.lean", "--no-beam",
                    "--timeout", "3600"],
                   cwd=wt, env=lean_env(), capture_output=True, text=True)
    if not log.exists():
        return 1, "no model-check log; the build failed before Veil ran"
    p = subprocess.run([py, str(wt / "scripts/veil_expect.py"), "check", str(wt / PROTOCOL), str(log)],
                       cwd=wt, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def apply(m: Mutant, wt: Path) -> str | None:
    """Writes the mutation; returns an error message, or None."""
    files = [m.file]
    if m.kind in ("model", "refinement"):
        files.append(MODEL_COPY)
    for f in files:
        path = wt / f
        text = path.read_text()
        if text.count(m.old) != 1:
            return f"the text to mutate was not found exactly once in {f}"
        text = text.replace(m.old, m.new, 1)
        if m.kind == "veil":
            text = veil_only_run1(text, m.expect[0])
        path.write_text(text)
    return None


def run(m: Mutant, wt: Path) -> tuple[str, float, str]:
    """Returns (verdict, seconds, detail); verdict is caught, survived or error."""
    t0 = time.monotonic()

    def done(verdict: str, detail: str) -> tuple[str, float, str]:
        return verdict, time.monotonic() - t0, detail

    try:
        err = apply(m, wt)
        if err:
            return done("error", err)
        if m.kind == "veil":
            code, out = run_veil(wt)
            if code == 0:
                return done("caught", f"model check 1 violates {m.expect[0]}")
            line = next((l.strip() for l in out.splitlines() if "expected" in l), out[-300:])
            return done("survived", line)
        build = {"goose": build_goose, "model": build_model, "refinement": build_refinement}[m.kind]
        r = build(wt)
        if isinstance(r, str):
            return done("error", r)
        code, log, base = r
        names = failing(log, base)
        if m.survives:
            if code == 0:
                return done("survives", "builds cleanly, as documented")
            return done("error", f"marked survives, but fails in {', '.join(sorted(names))}")
        if code == 0:
            return done("survived", "builds cleanly")
        if not names:
            return done("error", "the build failed outside any theorem:\n" + log[-800:])
        hit = sorted(names & set(m.expect))
        if not hit:
            return done("error", f"failed, but not in {', '.join(m.expect)}: in {', '.join(sorted(names))}")
        also = sorted(names - set(m.expect))
        return done("caught", f"{', '.join(hit)}" + (f"; also {', '.join(also)}" if also else ""))
    finally:
        reset(wt)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", help="mutants to run (default: all)")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--committed", action="store_true",
                    help="mutate HEAD only, ignoring uncommitted changes")
    a = ap.parse_args()
    if a.list:
        for m in MUTANTS:
            print(f"{m.name:30} {m.kind:10} {', '.join(m.expect):36} {m.why}")
        return 0
    unknown = set(a.names) - {m.name for m in MUTANTS}
    if unknown:
        print(f"unknown mutants: {', '.join(sorted(unknown))}", file=sys.stderr)
        return 2
    chosen = [m for m in MUTANTS if not a.names or m.name in a.names]
    DIR.mkdir(parents=True, exist_ok=True)
    with open(DIR / ".lock", "w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print(f"another run is using {DIR}", file=sys.stderr)
            return 2
        what = "HEAD" if a.committed else "HEAD plus local changes"
        print(f"{len(chosen)} mutant(s), in a worktree of {what}; each must fail where expected:",
              flush=True)
        rows = []
        try:
            wt = prepare_worktree(a.committed, {m.kind for m in chosen})
            for m in chosen:
                verdict, secs, detail = run(m, wt)
                rows.append((m.name, verdict, secs, detail))
                print(f"  {m.name}: {verdict} ({secs:.0f}s) {detail}", flush=True)
        finally:
            remove_worktree(DIR / "worktree")
    print(f"\n{'mutant':30} {'result':9} {'seconds':>7}  failed in")
    for name, verdict, secs, detail in rows:
        print(f"{name:30} {verdict:9} {secs:7.0f}  {detail.splitlines()[0] if detail else ''}")
    ok = {"caught", "survives"}
    bad = [r for r in rows if r[1] not in ok]
    print("all as expected" if not bad else f"{len(bad)} not as expected")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
