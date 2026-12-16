#!/usr/bin/env python3
"""Measure verifier accuracy against outcomes — the empirical half of
anti-theater. A verification system that never scores itself against
reality is precise-looking, not accurate.

Prediction records (JSONL, one per pre-registered claim):
  {"id": ..., "p": 0.8, "outcome": 1,            # probabilistic claim
   "interval": [lo, hi], "actual": 12.3,          # interval claim
   "decision_ready": true, "held": false}         # gate claim
Metrics: Brier score, log loss, interval coverage (target = stated
level, default 90%), and false-pass rate among decision_ready claims.
Pre-register p/interval/decision_ready BEFORE the outcome is known;
scoring retrofitted predictions measures nothing.
"""
import json, math, sys

def score(records, interval_level=0.90):
    probs = [(r["p"], r["outcome"]) for r in records
             if isinstance(r.get("p"), (int, float)) and r.get("outcome") in (0, 1)]
    ivals = [(r["interval"], r["actual"]) for r in records
             if r.get("interval") and isinstance(r.get("actual"), (int, float))]
    gated = [r for r in records if r.get("decision_ready") and "held" in r]
    out = {"n_records": len(records)}
    if probs:
        out["brier"] = sum((p - o) ** 2 for p, o in probs) / len(probs)
        out["log_loss"] = -sum(o * math.log(max(p, 1e-12)) +
                               (1 - o) * math.log(max(1 - p, 1e-12))
                               for p, o in probs) / len(probs)
        out["n_probabilistic"] = len(probs)
    if ivals:
        out["interval_coverage"] = sum(lo <= a <= hi for (lo, hi), a in ivals) / len(ivals)
        out["interval_level"] = interval_level
        out["n_intervals"] = len(ivals)
    if gated:
        out["false_pass_rate"] = sum(1 for r in gated if not r["held"]) / len(gated)
        out["n_decision_ready"] = len(gated)
    return out

if __name__ == "__main__":
    records = [json.loads(line) for line in open(sys.argv[1]) if line.strip()]
    print(json.dumps(score(records), indent=1))
