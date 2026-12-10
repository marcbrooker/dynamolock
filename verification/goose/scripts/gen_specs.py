#!/usr/bin/env python3
"""Generate DynamoLock/Proof/Core.lean: one spec and proof per Go function of
internal/core, saying the call returns the function's model (Model.lean).

The table below lists each function in callee-first order with its Go
parameters and results. A proof that the uniform tactic script does not close
gets its own script in PROOF_OVERRIDES.

Usage: scripts/gen_specs.py [--check]
"""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "DynamoLock" / "Proof" / "Core.lean"
Q = "cirello_io.dynamolock.v5.internal.core."

TYPES = {
    "u": "w64", "b": "Bool",
    "Config": Q + "Config", "Record": Q + "Record", "Sent": Q + "Sent",
    "Observation": Q + "Observation", "State": Q + "State", "Event": Q + "Event",
    "Command": Q + "Command", "Result": Q + "Result",
}

# (Go name, model name, [(param, type)], [result types])
FUNCS = [
    ("mkIdle", "mkIdle", [], ["State"]),
    ("mkReading", "mkReading", [("deadline", "u"), ("noWait", "b"), ("hasPrev", "b"),
                                ("prev", "Observation"), ("hasPending", "b"), ("pending", "Sent")], ["State"]),
    ("mkWaiting", "mkWaiting", [("deadline", "u"), ("noWait", "b"), ("obs", "Observation"),
                                ("hasPending", "b"), ("pending", "Sent")], ["State"]),
    ("mkWriting", "mkWriting", [("kind", "u"), ("deadline", "u"), ("noWait", "b"), ("fence", "u"),
                                ("cur", "Sent"), ("hasPending", "b"), ("pending", "Sent")], ["State"]),
    ("mkHolding", "mkHolding", [("fence", "u"), ("version", "u"), ("leaseStart", "u"),
                                ("hasPending", "b"), ("pending", "Sent")], ["State"]),
    ("mkRenewing", "mkRenewing", [("kind", "u"), ("fence", "u"), ("version", "u"), ("leaseStart", "u"),
                                  ("cur", "Sent"), ("hasPending", "b"), ("pending", "Sent"),
                                  ("release", "b")], ["State"]),
    ("mkReleasing", "mkReleasing", [], ["State"]),
    ("cmd", "cmd", [("kind", "u")], ["Command"]),
    ("cmdCas", "cmdCas", [("hasExpect", "b"), ("expect", "u"), ("rec", "Record")], ["Command"]),
    ("res", "res", [("s", "State"), ("c", "Command")], ["Result"]),
    ("hasNext", "hasNext", [("v", "u")], ["b"]),
    ("writtenBy", "writtenBy", [("me", "u"), ("r", "Record"), ("s", "Sent")], ["b"]),
    ("ownWrite", "ownWrite", [("me", "u"), ("r", "Record"), ("cur", "Sent"), ("hasPending", "b"),
                              ("pending", "Sent")], ["b", "u"]),
    ("observe", "observe", [("present", "b"), ("r", "Record"), ("hasPrev", "b"),
                            ("prev", "Observation"), ("now", "u")], ["Observation"]),
    ("mayWrite", "mayWrite", [("cfg", "Config"), ("obs", "Observation"), ("now", "u")], ["b"]),
    ("wakeAt", "wakeAt", [("cfg", "Config"), ("obs", "Observation"), ("deadline", "u"), ("now", "u")], ["u"]),
    ("decide", "decideW", [("cfg", "Config"), ("me", "u"), ("deadline", "u"), ("noWait", "b"),
                           ("obs", "Observation"), ("hasPending", "b"), ("pending", "Sent"),
                           ("now", "u"), ("nonce", "u")], ["Result"]),
    ("acquired", "acquired", [("fence", "u")], ["Command"]),
    ("hold", "hold", [("r", "Record"), ("at", "u")], ["Result"]),
    ("read", "read", [("deadline", "u"), ("noWait", "b"), ("hasPrev", "b"), ("prev", "Observation"),
                      ("hasPending", "b"), ("pending", "Sent"), ("now", "u")], ["Result"]),
    ("sessionWrite", "sessionWrite", [("me", "u"), ("fence", "u"), ("version", "u"), ("released", "b"),
                                      ("nonce", "u")], ["Record"]),
    ("releaseHeld", "releaseHeld", [("me", "u"), ("fence", "u"), ("version", "u"), ("leaseStart", "u"),
                                    ("hasPending", "b"), ("pending", "Sent"), ("nonce", "u")], ["Result"]),
    ("held", "held", [("me", "u"), ("fence", "u"), ("version", "u"), ("leaseStart", "u"),
                      ("hasPending", "b"), ("pending", "Sent"), ("release", "b"), ("nonce", "u")], ["Result"]),
    ("abandon", "abandon", [("release", "b")], ["Result"]),
    ("bump", "bump", [("v", "u")], ["u"]),
    ("lost", "lost", [], ["Result"]),
    ("IsValid", "isValid", [("cfg", "Config"), ("s", "State"), ("now", "u")], ["b"]),
    ("IsHolder", "isHolder", [("s", "State")], ["b"]),
    ("stepHolding", "stepHolding", [("me", "u"), ("s", "State"), ("ev", "Event"), ("now", "u"),
                                    ("nonce", "u")], ["Result"]),
    ("stepRenewing", "stepRenewing", [("cfg", "Config"), ("me", "u"), ("s", "State"), ("ev", "Event"),
                                      ("now", "u"), ("nonce", "u")], ["Result"]),
    ("stepRenewResolving", "stepRenewResolving", [("cfg", "Config"), ("me", "u"), ("s", "State"),
                                                  ("ev", "Event"), ("now", "u"), ("nonce", "u")], ["Result"]),
    ("stepReleasing", "stepReleasing", [("s", "State"), ("ev", "Event")], ["Result"]),
    ("stepReading", "stepReading", [("cfg", "Config"), ("me", "u"), ("s", "State"), ("ev", "Event"),
                                    ("now", "u"), ("nonce", "u")], ["Result"]),
    ("stepWaiting", "stepWaiting", [("cfg", "Config"), ("me", "u"), ("s", "State"), ("ev", "Event"),
                                    ("now", "u"), ("nonce", "u")], ["Result"]),
    ("stepWriting", "stepWriting", [("cfg", "Config"), ("me", "u"), ("s", "State"), ("ev", "Event"),
                                    ("now", "u"), ("nonce", "u")], ["Result"]),
    ("stepResolving", "stepResolving", [("cfg", "Config"), ("me", "u"), ("s", "State"), ("ev", "Event"),
                                        ("now", "u"), ("nonce", "u")], ["Result"]),
    ("Step", "step", [("cfg", "Config"), ("me", "u"), ("s", "State"), ("ev", "Event"), ("now", "u"),
                      ("nonce", "u")], ["Result"]),
    ("HoldWindow", "holdWindow", [("lease", "u"), ("pause", "u"), ("ppm", "u")], ["u", "b"]),
    ("HeartbeatFits", "heartbeatFits", [("heartbeat", "u"), ("rpc", "u"), ("ppm", "u"), ("hold", "u")], ["b"]),
    ("ConditionHolds", "conditionHolds", [("hasExpect", "b"), ("expect", "u"), ("present", "b"),
                                          ("current", "Record")], ["b"]),
    ("Fence", "fence", [("s", "State")], ["u", "b"]),
]

# Model definitions to unfold when closing a branch, besides the function's own.
EXTRA_UNFOLD = {}

PROOF_OVERRIDES = {}

HEADER = """-- generated by scripts/gen_specs.py; do not edit
/-
One spec per Go function of internal/core: from `isPkgInit`, a call returns
the function's model (`DynamoLock/Model.lean`). Each proof uses its callees'
specs (`wp_core_call` applies `f.wp_proof`), so the model's call structure
mirrors the Go code's.
-/
module

public import DynamoLock.GeneratedProof.cirello_io.dynamolock.v5.internal.core
public import DynamoLock.Model
public import DynamoLock.Tactics

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.deprecated false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : cirello_io.dynamolock.v5.internal.core.Assumptions]

local notation "pkg" => pkg_id.cirello_io.dynamolock.v5.internal.core

namespace cirello_io.dynamolock.v5.internal.core

instance : IsPkgInit (IProp GF) pkg := define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg := build_get_is_pkg_init_wf

"""

FOOTER = """
end cirello_io.dynamolock.v5.internal.core
end proof
end Perennial
"""


RENAME = {"at": "t_", "version": "ver", "rec": "rc"}


def lean_param(p):
    # Lean keywords and `#`-commands (`#version`) cannot be parameter names.
    return RENAME.get(p, p)


def spec(name, model, params, results):
    binders = " ".join(f"({lean_param(p)} : {TYPES[t]})" for p, t in params)
    call = "(Val (@! %s))" % name
    if not params:
        call = f"(App {call} (Val #()))"
    for p, _ in params:
        call = f"(App {call} (Val #{lean_param(p)}))"
    margs = " ".join(lean_param(p) for p, _ in params)
    mcall = f"DynamoLock.M.{model} {margs}".rstrip()
    if len(results) == 1:
        post = f"(ret : {TYPES[results[0]]}), RET #ret; ⌜ret = {mcall}⌝"
    else:
        post = (f"(ret1 : {TYPES[results[0]]}) (ret2 : {TYPES[results[1]]}), RET (PairV #ret1 #ret2); "
                f"⌜({mcall}).1 = ret1 ∧ ({mcall}).2 = ret2⌝")
    quant = f"∀ {binders}," if params else ""
    return (f"abbrev {name}.spec : Prop :=\n  {quant}\n"
            f"    {{{{ isPkgInit (PROP := IProp GF) pkg }}}}\n"
            f"      {call}\n"
            f"    {{{{ {post} }}}}\n")


def proof(name, model, params):
    args = " ".join(lean_param(p) for p, _ in params) or "_"
    if not params:
        intro = ""
    else:
        intro = f"fun {args} => "
    leaves = ["cmd", "sleepUntil", "acquired", "released", "zSent", "zObs", "zRecord"]
    unfold = ", ".join(dict.fromkeys([f"DynamoLock.M.{model}"] + [f"DynamoLock.M.{l}" for l in leaves]
                                     + EXTRA_UNFOLD.get(name, [])))
    body = PROOF_OVERRIDES.get(name)
    if body is None:
        body = f"""  wp_start
  try wp_auto
  core_walk
  core_finish [{unfold}]"""
    return f"theorem {name}.wp_proof : {name}.spec (GF := GF) (hG := hG) := {intro}by\n{body}\n"


def render():
    parts = [HEADER]
    for name, model, params, results in FUNCS:
        parts.append(spec(name, model, params, results))
        parts.append("\n")
        parts.append(proof(name, model, params))
        parts.append("\n")
    parts.append(FOOTER)
    return "".join(parts)


def main():
    text = render()
    if "--check" in sys.argv:
        if OUT.read_text() != text:
            print(f"{OUT} is out of date; run scripts/gen_specs.py", file=sys.stderr)
            sys.exit(1)
        return
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(text)


if __name__ == "__main__":
    main()
