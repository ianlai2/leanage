#!/usr/bin/env python3
"""End-to-end Lean workflow test: encode -> Z3 -> Lean kernel check.
Includes negative controls: a false claim must NOT prove in Lean,
and a tampered proof must be rejected."""
import atexit, json, os, shutil, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from proof_verifier import check_claim, check_process, encode_lean
from verify_loop import HANDWRITTEN, lean_audit, lean_check, lean_output_bugs
REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))

TMP = tempfile.mkdtemp(); atexit.register(shutil.rmtree, TMP, ignore_errors=True)
def write(name, text):
    path = os.path.join(TMP, name)
    with open(path, "w", encoding="utf-8") as f: f.write(text)
    return path

results = []
def record(name, ok, detail=""):
    results.append((name, ok, detail)); print(f"{'PASS' if ok else 'FAIL'}  {name}  {detail}")

# 1. toolchain present
ok, out = lean_check(write("toolchain.lean", "#eval Lean.versionString\n"))
record("lean toolchain", ok, out.strip()[:200])

# 2. fresh true claim: encode -> Z3 proved -> Lean accepts, no sorry
doc = {"claims": [{
  "id": "workflow_true_claim",
  "statement": "If RPM score component rises and others fixed, payout score rises",
  "variables": {"r1": "Real", "r2": "Real", "rest": "Real"},
  "premises": [{"id": "rise", "expr": "r2 > r1", "kind": "assumption", "source": "test"}],
  "conclusion": "0.40*r2 + rest > 0.40*r1 + rest"}]}
v = check_claim(doc["claims"][0])
record("z3 proves true claim", v["verdict"].startswith("PROVED"), v["verdict"])
ok, out = lean_check(write("workflow_true.lean", encode_lean(doc)))
record("lean accepts true proof", ok and "sorry" not in out)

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
false_lean = encode_lean(doc2)
ok, out = lean_check(write("workflow_false.lean", false_lean))
record("lean file flags refuted claim as sorry obligation (not proved)",
       ok and "sorry" in out and "_obligation" in false_lean)

# 4. tamper control: hand-written false theorem must be REJECTED by Lean kernel
tampered = write("workflow_tamper.lean",
  "import Mathlib.Basic.Real.Basic\nimport Mathlib.Tactic.Linarith\n"
  "theorem tampered (x : ℝ) : x > x + 1 := by linarith\n")
ok, out = lean_check(tampered)
# rejected by the proof itself, not by a missing tool or import
record("lean kernel rejects tampered/false proof", not ok and "linarith failed" in out)

# 4b. axioms and sorry hidden from a source scan: Lean's own list must show them
def audited(name, body):
    ok, out = lean_audit(write(name, "import Mathlib.Basic.Real.Basic\nset_option warn.sorry false\n" + body))
    return ok, out, lean_output_bugs(next(iter(HANDWRITTEN)), out)
ok, out, bugs = audited("audit_clean.lean", "theorem fine : (1 : ℝ) = 1 := rfl\n")
record("axiom audit accepts an honest proof", ok and "'fine' depends" in out and not bugs, str(bugs))
ok, out, bugs = audited("audit_sorry.lean", "-- /-\ntheorem bad' : (1 : ℝ) = 2 := by sorry\n-- -/\n")
record("axiom audit finds a hidden sorry", ok and any("sorryAx" in b for b in bugs), str(bugs))
ok, out, bugs = audited("audit_axiom.lean", "-- /-\naxiom cheat : False\ntheorem bad : (1 : ℝ) = 2 := cheat.elim\n-- -/\n")
record("axiom audit finds a hidden axiom", ok and any("bad rests on cheat" in b for b in bugs), str(bugs))
ok, out, bugs = audited("audit_exit.lean", "theorem bad : (1 : ℝ) = 2 := by sorry\n#exit\n")
record("a file cannot stop Lean before the audit", not ok and "did not run" in out, out.strip()[:200])

# 5. existing artifacts still check
for name, path in [("reel claims", os.path.join(REPO,"core/proof-verifier/examples/reel_claims.lean")),
                   ("scanner verification", os.path.join(REPO,"instances/content-validity/format-arbitrage-scanner/scanner-verification.lean"))]:
    ok, out = lean_check(path)
    record(f"lean checks {name}", ok, f"sorry={'sorry' in out}")

# 6. process checker positive + negative
with open(os.path.join(REPO,"core/proof-verifier/examples/audit_process.json"), encoding="utf-8") as f:
    proc = json.load(f)
record("process verified (audit)", check_process(proc)["verdict"] == "PROCESS VERIFIED")
bad = json.loads(json.dumps(proc)); bad["states"]["reported"]["touched_protected"] = True
record("process checker catches invariant violation",
       check_process(bad)["verdict"] == "PROCESS ISSUES FOUND")

print(f"\n{sum(ok for _,ok,_ in results)}/{len(results)} passed")
sys.exit(0 if all(ok for _, ok, _ in results) else 1)
