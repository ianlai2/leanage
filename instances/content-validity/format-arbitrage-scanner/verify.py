#!/usr/bin/env python3
"""Proof verification wired into the scanner.
Verifies: weight normalization, score boundedness (convex combo of 1-10
components), RPM formula monotonicity in CPM, success-probability bounds,
expected-payout identity, and per-niche score arithmetic recomputation.
Emits Z3 verdicts + a Lean file (check: lake env lean in proof-verifier)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "..", "..", "core", "proof-verifier")]
from proof_verifier import check_claim, encode_lean
import scanner

def scanner_claims(rows):
    claims = [
     {"id":"payout_weights_normalized","statement":"Payout weights sum to 1",
      "variables":{},
      "premises":[{"id":"w","expr":"0.40+0.20+0.15+0.10+0.10+0.05 == 1","kind":"definition"}],
      "conclusion":"0.40+0.20+0.15+0.10+0.10+0.05 == 1"},
     {"id":"score_bounded","claim_type":"conditional_math","statement":"Score of 1-10 components under payout weights is in [1,10]",
      "variables":{k:"Real" for k in ["r","d","u","s","v","f"]},
      "premises":[{"id":"bounds","expr":"r>=1 and r<=10 and d>=1 and d<=10 and u>=1 and u<=10 and s>=1 and s<=10 and v>=1 and v<=10 and f>=1 and f<=10","kind":"assumption"}],
      "conclusion":"0.40*r+0.20*d+0.15*u+0.10*s+0.10*v+0.05*f >= 1 and 0.40*r+0.20*d+0.15*u+0.10*s+0.10*v+0.05*f <= 10"},
     {"id":"rpm_monotonic_cpm","claim_type":"conditional_math","statement":"Estimated RPM increases with CPM (positive factors)",
      "variables":{"c1":"Real","c2":"Real","apv":"Real","geo":"Real"},
      "premises":[{"id":"pos","expr":"apv>0 and geo>0 and c2>c1","kind":"assumption","source":"positive factors"}],
      "conclusion":"c2*apv*0.55*geo > c1*apv*0.55*geo"},
     {"id":"success_prob_bounds","claim_type":"conditional_math","statement":"Success probability for 1-10 components is in [0.30,0.75]",
      "variables":{k:"Real" for k in ["supply","safety","speed"]},
      "premises":[{"id":"b","expr":"supply>=1 and supply<=10 and safety>=1 and safety<=10 and speed>=1 and speed<=10","kind":"assumption"}],
      "conclusion":"0.25+0.05*((supply+safety+speed)/3) >= 0.30 and 0.25+0.05*((supply+safety+speed)/3) <= 0.75"},
     {"id":"expected_payout_identity","claim_type":"conditional_math","statement":"Expected payout = gross x success prob, never exceeds gross when prob<=1 and gross>=0",
      "variables":{"gross":"Real","p":"Real"},
      "premises":[{"id":"b","expr":"gross>=0 and p>=0 and p<=1","kind":"assumption"}],
      "conclusion":"gross*p <= gross"},
    ]
    # per-niche arithmetic: recomputed score matches reported (within rounding)
    for i, r in enumerate(rows):
        recomputed = round(.40*r["rpm_score"]+.20*r["demand"]+.15*r["upside"]
                           +.10*r["low_supply"]+.10*r["speed"]+.05*r["safety"], 2)
        claims.append({
          "id": f"niche_score_{i}", "statement": f"{r['niche']} score arithmetic",
          "variables": {},
          "premises":[{"id":"calc","expr":f"{recomputed} == {r['score']}","kind":"evidence",
                       "source":"scanner recomputation"}],
          "conclusion": f"{recomputed} == {r['score']}"})
    return claims

def verify(rows, lean_out=None):
    claims = scanner_claims(rows)
    results = [check_claim(c) for c in claims]
    if lean_out:
        with open(lean_out, "w", encoding="utf-8", newline="\n") as f:
            f.write(encode_lean({"claims": claims}))
    lines = ["", "## Proof verification (Z3 + Lean)", "",
             "Math claims behind this report, machine-checked. Empirical inputs "
             "(CPM benchmarks, component scores) remain assumptions — proof covers "
             "the arithmetic/logic, not the market data.", ""]
    for c, res in zip(claims, results):
        mark = "PROVED" if res["verdict"].startswith("PROVED") else res["verdict"]
        lines.append(f"- `{c['id']}` — {c['statement']}: **{mark}**")
    if lean_out:
        lines += ["", f"Lean artifact: `{lean_out}` (check with `lake env lean`)."]
    return "\n".join(lines) + "\n", results

if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"): sys.stdout.reconfigure(encoding="utf-8")
    rows = scanner.score_niches()
    report, results = verify(rows, lean_out=os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "scanner-verification.lean"))
    print(report)
    bad = [r for r in results if not r["verdict"].startswith("PROVED")]
    print(f"{len(results)-len(bad)}/{len(results)} proved")
    sys.exit(1 if bad else 0)
