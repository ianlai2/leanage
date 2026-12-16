#!/usr/bin/env python3
"""Anti-theater controls: weak premises must not launder into strong
verdicts, and Lean output must contain no axioms."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from proof_verifier import check_claim, encode_lean
from calibration import score

results = []
def record(name, ok, detail=""):
    results.append(ok); print(f"{'PASS' if ok else 'FAIL'}  {name}  {detail}")

BASE = {"id": "t", "statement": "x exceeds 5", "variables": {"x": "Real"},
        "conclusion": "x > 5"}
FORMAL = {"scope": "test population", "time_window": "2026-12",
          "back_translation": "x is greater than five"}
GOOD_EV = {"id": "ev", "expr": "x > 10", "kind": "evidence",
           "source": "primary measurement", "source_url": "https://example.com/data",
           "observed_at": "2026-12-15", "scope": "test population",
           "method": "direct read", "confidence": 0.95}

# 1. load-bearing assumption -> conditional only, never decision-ready
r = check_claim({**BASE, "premises": [
    {"id": "a", "expr": "x > 10", "kind": "assumption", "source": "vibes"}]})
record("assumption-dependent claim downgraded",
       r["logic_status"] == "proved" and not r["decision_ready"]
       and r["empirical_status"] == "ASSUMPTION_DEPENDENT", r["verdict"])

# 2. free-text source alone is not evidence
r = check_claim({**BASE, "premises": [
    {"id": "ev", "expr": "x > 10", "kind": "evidence", "source": "some docs"}]})
record("bare source string = incomplete evidence",
       not r["decision_ready"] and r["empirical_status"] == "INCOMPLETE_EVIDENCE")

# 3. complete evidence + audited formalization -> decision-ready
r = check_claim({**BASE, "formalization": FORMAL, "premises": [GOOD_EV]})
record("complete evidence is decision-ready",
       r["decision_ready"] and r["empirical_status"] == "SUPPORTED", r["verdict"])

# 4. complete evidence but unaudited formalization -> not ready
r = check_claim({**BASE, "premises": [GOOD_EV]})
record("unaudited formalization blocks decision-ready",
       not r["decision_ready"] and r["empirical_status"] == "FORMALIZATION_UNAUDITED")

# 5. redundant weak premise does not downgrade (ablation, not premise count)
r = check_claim({**BASE, "formalization": FORMAL, "premises": [
    GOOD_EV, {"id": "junk", "expr": "x > 0", "kind": "assumption", "source": "vibes"}]})
record("redundant assumption ignored via ablation",
       r["decision_ready"] and r["premise_audit"]["redundant"] == ["junk"])

# 6. definition smuggling caught
r = check_claim({**BASE, "premises": [
    {"id": "d", "expr": "x > 10", "kind": "definition"}]})
record("inequality tagged definition = smuggling, grade F",
       not r["decision_ready"]
       and r["premise_audit"]["premises"][0]["grade"] == "F")

# 7. point estimate without uncertainty = false precision
r = check_claim({**BASE, "formalization": FORMAL, "premises": [
    {**GOOD_EV, "expr": "x == 12.0", "kind": "estimate"}]})
record("point estimate without uncertainty flagged",
       not r["decision_ready"] and any("false_precision" in i
       for i in r["premise_audit"]["premises"][0]["issues"]))

# 8. expired evidence downgraded
r = check_claim({**BASE, "formalization": FORMAL, "premises": [
    {**GOOD_EV, "expires_at": "2020-01-01"}]})
record("expired evidence downgraded", not r["decision_ready"])

# 9. conditional math: hypotheses explicit, decision-ready as math;
#    relabeling evidence as conditional math does not pass
r = check_claim({**BASE, "claim_type": "conditional_math", "premises": [
    {"id": "h", "expr": "x > 10", "kind": "assumption", "source": "hypothesis"}]})
record("conditional math ready as math", r["decision_ready"])
r = check_claim({**BASE, "claim_type": "conditional_math", "premises": [GOOD_EV]})
record("evidence relabeled conditional_math rejected", not r["decision_ready"])

# 10. Lean output: no axioms, hypotheses only, #print axioms present
lean = encode_lean({"claims": [{**BASE, "premises": [GOOD_EV]}]})
record("lean has no axiom declarations",
       "\naxiom " not in lean and "#print axioms t" in lean)

# 11. calibration metrics behave (perfect forecaster scores 0)
s = score([{"p": 1.0, "outcome": 1}, {"p": 0.0, "outcome": 0},
           {"interval": [0, 10], "actual": 5},
           {"decision_ready": True, "held": True}])
record("calibration: perfect predictions score clean",
       s["brier"] == 0 and s["interval_coverage"] == 1.0
       and s["false_pass_rate"] == 0)

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
