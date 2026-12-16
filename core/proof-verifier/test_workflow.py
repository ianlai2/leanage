#!/usr/bin/env python3
"""End-to-end Lean workflow test: encode -> Z3 -> Lean kernel check.
Includes negative controls: a false claim must NOT prove in Lean,
and a tampered proof must be rejected."""
import json, os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from proof_verifier import check_claim, check_process, encode_lean
REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))

LEAN_ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
PROJ = os.path.join(REPO,"core/proof-verifier/lean-project")

def lean_check(path):
    r = subprocess.run(["lake", "env", "lean", path], cwd=PROJ,
                       capture_output=True, text=True, env=LEAN_ENV, timeout=300)
    return r.returncode, (r.stdout + r.stderr)

results = []
def record(name, ok, detail=""):
    results.append((name, ok, detail)); print(f"{'PASS' if ok else 'FAIL'}  {name}  {detail}")

# 1. toolchain present
r = subprocess.run(["lean", "--version"], capture_output=True, text=True, env=LEAN_ENV)
record("lean toolchain", r.returncode == 0, r.stdout.strip())

# 2. fresh true claim: encode -> Z3 proved -> Lean accepts, no sorry
doc = {"claims": [{
  "id": "workflow_true_claim",
  "statement": "If RPM score component rises and others fixed, payout score rises",
  "variables": {"r1": "Real", "r2": "Real", "rest": "Real"},
  "premises": [{"id": "rise", "expr": "r2 > r1", "kind": "assumption", "source": "test"}],
  "conclusion": "0.40*r2 + rest > 0.40*r1 + rest"}]}
v = check_claim(doc["claims"][0])
record("z3 proves true claim", v["verdict"].startswith("PROVED"), v["verdict"])
open("/tmp/workflow_true.lean", "w").write(encode_lean(doc))
code, out = lean_check("/tmp/workflow_true.lean")
record("lean accepts true proof", code == 0 and "sorry" not in out, f"exit={code}")

# 3. negative control: false claim -> countermodel, Lean file has sorry obligation only
doc2 = {"claims": [{
  "id": "workflow_false_claim",
  "statement": "Higher CPM always means higher total revenue regardless of views",
  "variables": {"cpm1": "Real", "cpm2": "Real", "views1": "Real", "views2": "Real"},
  "premises": [{"id": "p", "expr": "cpm2 > cpm1 and views1 > 0 and views2 > 0",
                "kind": "assumption", "source": "test"}],
  "conclusion": "cpm2 * views2 > cpm1 * views1"}]}
v2 = check_claim(doc2["claims"][0])
record("z3 refutes false claim w/ countermodel",
       "NOT ENTAILED" in v2["verdict"] and "countermodel" in v2, str(v2.get("countermodel")))
open("/tmp/workflow_false.lean", "w").write(encode_lean(doc2))
code, out = lean_check("/tmp/workflow_false.lean")
record("lean file flags refuted claim as sorry obligation (not proved)",
       code == 0 and "sorry" in out and "_obligation" in open("/tmp/workflow_false.lean").read())

# 4. tamper control: hand-written false theorem must be REJECTED by Lean kernel
open("/tmp/workflow_tamper.lean", "w").write(
  "import Mathlib.Data.Real.Basic\n"
  "theorem tampered (x : ℝ) : x > x + 1 := by linarith\n")
code, out = lean_check("/tmp/workflow_tamper.lean")
record("lean kernel rejects tampered/false proof", code != 0, f"exit={code}")

# 5. existing artifacts still check
for name, path in [("reel claims", os.path.join(REPO,"core/proof-verifier/examples/reel_claims.lean")),
                   ("scanner verification", os.path.join(REPO,"instances/content-validity/format-arbitrage-scanner/scanner-verification.lean"))]:
    code, out = lean_check(path)
    record(f"lean checks {name}", code == 0, f"exit={code}, sorry={'sorry' in out}")

# 6. process checker positive + negative
proc = json.load(open(os.path.join(REPO,"core/proof-verifier/examples/audit_process.json")))
record("process verified (audit)", check_process(proc)["verdict"] == "PROCESS VERIFIED")
bad = json.loads(json.dumps(proc)); bad["states"]["reported"]["touched_protected"] = True
record("process checker catches invariant violation",
       check_process(bad)["verdict"] == "PROCESS ISSUES FOUND")

print(f"\n{sum(ok for _,ok,_ in results)}/{len(results)} passed")
sys.exit(0 if all(ok for _, ok, _ in results) else 1)
