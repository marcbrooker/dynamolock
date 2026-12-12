#!/usr/bin/env python3.12
"""Mutation checks for the simulation's oracles.

Each mutant is a small source change to the core or the driver that breaks a
protocol rule. For each, this script applies the change in a temporary git
worktree, runs the Go test that should fail, and requires it to fail (and
not merely fail to build). A mutant the tests do not catch means an oracle,
or the fault it depends on, has stopped working. The unmutated tree must pass
the same tests first.

The worktree is target/mutants/worktree: a detached checkout of HEAD plus
your uncommitted changes to tracked files (or HEAD alone with --committed).
local-dynamodb is symlinked into it, because TestMain starts DynamoDB Local.
Mutants run one at a time. Your checkout is never edited. If the script is
killed midway, the next run replaces the worktree.

  python3.12 scripts/sim_mutants.py              # all mutants
  python3.12 scripts/sim_mutants.py --committed  # HEAD only
  python3.12 scripts/sim_mutants.py --list
  python3.12 scripts/sim_mutants.py core-renew-at-answer   # one mutant

Exit status 0 only if the baseline passes and every selected mutant is caught.
"""

import argparse
import fcntl
import os
import re
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MUTANTS_DIR = ROOT / "target" / "mutants"
WORKLOAD = r"TestSelfCheckingWorkload$"
RETRIES = r"TestRetriesBoundedWhenReadsFail$"
ENDED = r"TestIsExpiredAfterFatalHeartbeat$"


@dataclass
class Mutant:
    name: str
    why: str
    file: str
    old: str
    new: str
    run: str  # go test -run pattern
    expect: str  # the property the failure should mention ("" for any)
    seeds: int = 200
    timeout: int = 600  # seconds; a test that hangs is killed after this


CORE = "internal/core/core.go"

MUTANTS = [
    Mutant(
        "core-renew-at-answer",
        "a renewed lease dates from the answer, not the write's send time",
        CORE,
        "return held(me, s.Fence, bump(s.Version), s.Cur.At, s.HasPending",
        "return held(me, s.Fence, bump(s.Version), now, s.HasPending",
        WORKLOAD, "P1",
    ),
    Mutant(
        "core-observe-keeps-timer",
        "observe keeps the old wait timer even when the version changed",
        CORE,
        "if hasPrev && prev.HasVersion == hasVersion && prev.Version == version {",
        "if hasPrev {",
        WORKLOAD, "P1",
    ),
    Mutant(
        "core-resolve-from-read",
        "a resolved heartbeat dates the lease from the resolving read",
        CORE,
        """			return held(me, s.Fence, r.Version, at, false, Sent{}, s.Release, nonce)
		}
		// An untracked write of this session landed; the old lease start""",
        """			return held(me, s.Fence, r.Version, now+at*0, false, Sent{}, s.Release, nonce)
		}
		// An untracked write of this session landed; the old lease start""",
        WORKLOAD, "P1",
    ),
    Mutant(
        "core-decide-no-deadline",
        "decide ignores the acquisition deadline",
        CORE,
        """	if now > deadline {
		return res(mkIdle(), cmd(CmdNotAcquired))
	}
	if mayWrite(cfg, obs, now) {""",
        """	if mayWrite(cfg, obs, now) {""",
        # Past the deadline the waiter's wake-up is already due. The driver
        # waits a millisecond before such a wake (client.go), so the waiter
        # keeps polling past its deadline and AcquireLock overruns its
        # bound (P8). Before that pause it spun, and the workload's
        # busy-loop watchdog stopped it (sim_test.go, busyLoopWatchdog).
        WORKLOAD, "P8: AcquireLock took", timeout=120,
    ),
    Mutant(
        "core-fence-not-bumped",
        "an acquiring write's fence is the observed version, not version+1",
        CORE,
        "rec := Record{Owner: me, Fence: v, Version: v,",
        "rec := Record{Owner: me, Fence: obs.Version, Version: v,",
        WORKLOAD, "P2",
    ),
    Mutant(
        "driver-hold-equals-lease",
        "the hold window equals the lease: no margin for drift or pauses",
        "client.go",
        "c.cfg = core.Config{Lease: c.leaseMs, Hold: hold, Poll: poll}",
        "c.cfg = core.Config{Lease: c.leaseMs, Hold: c.leaseMs, Poll: poll}",
        WORKLOAD, "P1",
    ),
    Mutant(
        "driver-cas-unknown-as-ok",
        "a conditional write that got no answer is reported as applied",
        "store.go",
        """	c.budget.failed()
	return casResult{ev: core.CasEvent(core.PutOtherError, hasExpect, expect, core.Record{}), err: err}
}""",
        """	c.budget.failed()
	return casResult{ev: core.CasEvent(core.PutApplied, hasExpect, expect, core.Record{})}
}""",
        WORKLOAD, "",
    ),
    Mutant(
        "driver-expired-ignores-end",
        "IsExpired ignores that the session ended (lost)",
        "lock.go",
        "return l.ended != nil || !core.IsValid(l.client.cfg, l.st, now)\n}\n\n// remainingHold",
        "return !core.IsValid(l.client.cfg, l.st, now)\n}\n\n// remainingHold",
        # The workload cannot see this: the hold window still protects P1 after
        # a fatal error, so ending the session only makes IsExpired more
        # conservative. A front-door test pins the behaviour.
        ENDED, "",
    ),
    Mutant(
        "driver-retry-no-backoff",
        "a failed request is retried at once, without the budget's backoff",
        "retry.go",
        "return min(now+ceilMillis(c.budget.delay(base, poll)), last)",
        "_ = poll\n\treturn min(now, last)",
        RETRIES, "",
    ),
]


def git(*args, cwd=ROOT, **kw):
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, **kw)


def remove_worktree(wt: Path) -> None:
    if wt.exists():
        subprocess.run(["git", "worktree", "remove", "--force", str(wt)], cwd=ROOT,
                       capture_output=True)
    subprocess.run(["git", "worktree", "prune"], cwd=ROOT, capture_output=True)


def prepare_worktree(committed: bool) -> Path:
    wt = MUTANTS_DIR / "worktree"
    remove_worktree(wt)
    git("worktree", "add", "--detach", str(wt), "HEAD")
    if not committed:
        diff = git("diff", "HEAD", "--binary", text=False).stdout
        if diff:
            git("apply", "--whitespace=nowarn", cwd=wt, input=diff)
    link = wt / "local-dynamodb"
    if not link.exists():
        link.symlink_to((ROOT / "local-dynamodb").resolve())
    return wt


def go_test(tree: Path, pattern: str, seeds: int, timeout: int) -> tuple[int, str]:
    env = dict(os.environ, SIM_SEEDS=str(seeds))
    env.setdefault("GOSUMDB", "sum.golang.org")
    env.setdefault("GOTOOLCHAIN", "go1.27.5")
    env.pop("SIM_SEED", None)
    try:
        p = subprocess.run(
            ["go", "test", "-count=1", "-run", pattern, f"-timeout={timeout}s", "."],
            cwd=tree, env=env, capture_output=True, text=True, timeout=timeout + 60)
    except subprocess.TimeoutExpired:
        return 1, "test timed out"
    return p.returncode, p.stdout + p.stderr


def run_mutant(m: Mutant, tree: Path) -> tuple[str, float, str]:
    """Returns (verdict, seconds, detail); verdict is caught, survived or error."""
    path = tree / m.file
    original = path.read_text()
    n = original.count(m.old)
    if n != 1:
        return "error", 0.0, f"old text found {n} times in {m.file}, want exactly once"
    t0 = time.monotonic()
    try:
        path.write_text(original.replace(m.old, m.new, 1))
        code, out = go_test(tree, m.run, m.seeds, m.timeout)
    finally:
        path.write_text(original)
    secs = time.monotonic() - t0
    if code == 0:
        return "survived", secs, m.why
    if "[build failed]" in out or "[setup failed]" in out:
        return "error", secs, "the mutant does not compile"
    lines = [l.strip() for l in out.splitlines()]
    detail = next((l for l in lines if m.expect and m.expect in l), "")
    if not detail:
        detail = next((l for l in lines if re.search(r"_test.go:\d+: (P\d|.*(unexpected|never|took))", l)), "")
        detail = detail or next((l for l in lines if l.startswith(("sim_test.go:", "retry_test.go:", "panic:"))), "")
        detail = detail or next((l for l in lines if l.startswith("--- FAIL")), "")
        if m.expect:
            return "error", secs, f"failed, but never mentioned {m.expect}: {detail}"
    return "caught", secs, detail[:100]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", help="mutants to run (default: all)")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--committed", action="store_true",
                    help="test HEAD as committed, without local changes")
    a = ap.parse_args()
    if a.list:
        for m in MUTANTS:
            print(f"{m.name:28} {m.run:36} {m.why}")
        return 0
    unknown = set(a.names) - {m.name for m in MUTANTS}
    if unknown:
        print(f"unknown mutants: {sorted(unknown)}", file=sys.stderr)
        return 2
    chosen = [m for m in MUTANTS if not a.names or m.name in a.names]
    MUTANTS_DIR.mkdir(parents=True, exist_ok=True)
    with open(MUTANTS_DIR / ".lock", "w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print(f"another run is using {MUTANTS_DIR}", file=sys.stderr)
            return 2
        rows = []
        try:
            tree = prepare_worktree(a.committed)
            for pattern in dict.fromkeys(m.run for m in chosen):
                seeds = max(m.seeds for m in chosen if m.run == pattern)
                t0 = time.monotonic()
                code, out = go_test(tree, pattern, seeds, 600)
                secs = time.monotonic() - t0
                print(f"baseline {pattern}: {'pass' if code == 0 else 'FAIL'} ({secs:.0f}s)",
                      flush=True)
                if code != 0:
                    print(out[-3000:])
                    return 1
            for m in chosen:
                verdict, secs, detail = run_mutant(m, tree)
                rows.append((m.name, m.run.rstrip("$"), verdict, secs, detail))
                print(f"  {m.name}: {verdict} ({secs:.0f}s) {detail}", flush=True)
        finally:
            remove_worktree(MUTANTS_DIR / "worktree")
    print(f"\n{'mutant':28} {'test':36} {'result':9} {'seconds':>7}")
    for name, test, verdict, secs, _ in rows:
        print(f"{name:28} {test:36} {verdict:9} {secs:7.0f}")
    bad = [r for r in rows if r[2] != "caught"]
    print("all caught" if not bad else f"{len(bad)} not caught")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
