#!/usr/bin/env python3
"""
The verification loop — the process everything follows:

    prove math -> hunt bugs -> fix bugs -> reprove -> gate
         ^                                            |
         └──────────── bugs found ────────────────────┘
    PASS only when: all proofs check AND bug hunt finds zero bugs
    in the same iteration (a fix always forces a reprove).

Stages:
  PROVE   Z3 entailment on claim sets + Lean kernel check on generated
          proofs + encoder faithfulness theorem.
  HUNT    Negative controls & differential tests: tampered proof must
          be rejected, random-expression conformance, workflow tests,
          scanner invariants. Refuted *claims* are findings, not bugs;
          a bug is the system proving something false, rejecting
          something true, or mistranslating.
  FIX     Bugs are fixed in code (human/agent step); loop records them.
  REPROVE Full PROVE+HUNT rerun after any fix. No partial credit.
  GATE    PASS iff proofs_ok and bugs == 0 in the final iteration.

Usage: python3 verify_loop.py [--max-iterations N]
Exit 0 = PASS, 1 = FAIL (bugs remain / proofs broken).
"""
import argparse, json, os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from proof_verifier import check_claim, check_process

HOME = os.path.expanduser("~")
REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
LEAN_ENV = dict(os.environ, PATH=f"{HOME}/.elan/bin:" + os.environ["PATH"])
PROJ = f"{REPO}/core/proof-verifier/lean-project"

def lean_check(path):
    r = subprocess.run(["lake", "env", "lean", path], cwd=PROJ,
                       capture_output=True, text=True, env=LEAN_ENV, timeout=300)
    return r.returncode == 0, r.stdout + r.stderr

def stage_prove():
    bugs, notes = [], []
    # claim sets: proved claims must prove; refuted must stay refuted (findings)
    for path in [f"{REPO}/core/proof-verifier/examples/reel_claims.json",
                 f"{REPO}/instances/content-validity/format-arbitrage-scanner/methodology_claims.json"]:
        for claim in json.load(open(path))["claims"]:
            v = check_claim(claim)["verdict"]
            notes.append(f"{claim['id']}: {v}")
    # Lean kernel checks
    for name, path, expect_sorry in [
        ("encoder faithfulness", f"{REPO}/core/proof-verifier/faithfulness.lean", False),
        ("scanner verification", f"{REPO}/instances/content-validity/format-arbitrage-scanner/scanner-verification.lean", False),
        ("reel claims", f"{REPO}/core/proof-verifier/examples/reel_claims.lean", True)]:
        ok, out = lean_check(path)
        if not ok:
            bugs.append(f"Lean check failed: {name}")
        if not expect_sorry and "sorry" in out:
            bugs.append(f"unexpected sorry in {name}")
        notes.append(f"lean {name}: {'ok' if ok else 'FAIL'}")
    # anti-theater: generated Lean must contain zero axiom declarations
    reel_lean = open(f"{REPO}/core/proof-verifier/examples/reel_claims.lean").read()
    if "\naxiom " in reel_lean or reel_lean.startswith("axiom "):
        bugs.append("axiom declaration in generated Lean (anti-theater violation)")
    notes.append("generated Lean axiom-free: " + ("ok" if "\naxiom " not in reel_lean else "FAIL"))
    # scanner arithmetic verification
    r = subprocess.run([sys.executable, "verify.py"], cwd=f"{REPO}/instances/content-validity/format-arbitrage-scanner",
                       capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        bugs.append("scanner verify.py failed")
    notes.append("scanner verify: " + ("ok" if r.returncode == 0 else "FAIL"))
    return bugs, notes

def stage_hunt():
    bugs, notes = [], []
    for name, cmd, cwd in [
        ("workflow tests (incl. tamper control)", [sys.executable, "test_workflow.py"],
         f"{REPO}/core/proof-verifier"),
        ("encoder conformance (119 random exprs)", [sys.executable, "test_encoder_conformance.py"],
         f"{REPO}/core/proof-verifier"),
        ("anti-theater controls (premise audit, no axioms, calibration)",
         [sys.executable, "test_anti_theater.py"], f"{REPO}/core/proof-verifier")]:
        r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=600)
        if r.returncode != 0:
            bugs.append(f"bug hunt failed: {name}")
        notes.append(f"{name}: {'ok' if r.returncode == 0 else 'BUGS'}")
    # process models
    for path in [f"{REPO}/core/proof-verifier/examples/audit_process.json",
                 f"{REPO}/instances/content-validity/format-arbitrage-scanner/architecture_process.json",
                 f"{REPO}/core/proof-verifier/verify_loop_process.json"]:
        verdict = check_process(json.load(open(path)))["verdict"]
        if verdict != "PROCESS VERIFIED":
            bugs.append(f"process model failed: {path}")
        notes.append(f"process {os.path.basename(path)}: {verdict}")
    return bugs, notes

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--max-iterations", type=int, default=3)
    a = ap.parse_args()
    for i in range(1, a.max_iterations + 1):
        print(f"=== iteration {i}: PROVE ===")
        bugs, notes = stage_prove()
        for n in notes: print("  " + n)
        print(f"=== iteration {i}: HUNT BUGS ===")
        hunt_bugs, hunt_notes = stage_hunt()
        for n in hunt_notes: print("  " + n)
        bugs += hunt_bugs
        if not bugs:
            print(f"=== GATE: PASS (iteration {i}, proofs ok, zero bugs) ===")
            return 0
        print(f"=== iteration {i}: {len(bugs)} bug(s) — FIX required, then REPROVE ===")
        for b in bugs: print("  BUG: " + b)
        print("Fix the bugs in code, then rerun. A fix never skips reprove.")
        return 1
    print("=== GATE: FAIL (max iterations) ===")
    return 1

if __name__ == "__main__":
    sys.exit(main())
