#!/usr/bin/env python3
"""Differential conformance: Python encoder output vs DSL semantics.
Random expressions -> evaluate DSL in Python -> generate Lean theorem
asserting encoded expression equals that value / truth -> Lean kernel
checks all of them. Catches Python-side translation bugs the abstract
faithfulness proof cannot see."""
import os, random, re, subprocess, sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from proof_verifier import to_lean_expr
REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))

random.seed(20261215)
VARS = {"x": 3.0, "y": -1.5, "z": 0.25}
def rexpr(d):
    if d == 0 or random.random() < 0.3:
        return random.choice(list(VARS) + ["2", "0.5", "10"])
    op = random.choice(["+", "-", "*", "/"])
    return f"({rexpr(d-1)} {op} {rexpr(d-1)})"
def pexpr(d):
    if d == 0 or random.random() < 0.4:
        return f"{rexpr(1)} {random.choice(['<','<=','>','>=','==','!='])} {rexpr(1)}"
    k = random.choice(["and", "or", "implies", "not"])
    if k == "not": return f"not ({pexpr(d-1)})"
    if k == "implies": return f"implies({pexpr(d-1)}, {pexpr(d-1)})"
    return f"({pexpr(d-1)}) {k} ({pexpr(d-1)})"

lines = ["import Mathlib.Tactic.Linarith", "import Mathlib.Tactic.NormNum",
         "import Mathlib.Data.Real.Basic", "import Mathlib.Tactic.Tauto", ""]
n = 0
for i in range(60):
    e = rexpr(3)
    exact = re.sub(r"\d+\.\d+|\d+", lambda m: f"Fraction('{m.group(0)}')", e)
    env = {k: Fraction(str(v)) for k, v in VARS.items()}
    try: val = eval(exact, {"__builtins__": {}, "Fraction": Fraction}, env)
    except ZeroDivisionError: continue
    if abs(val) > 10**6: continue
    val = f"({val.numerator} / {val.denominator} : ℝ)"
    lines.append(f"theorem conf_r{i} (x y z : ℝ) (hx : x = 3) (hy : y = -1.5) (hz : z = 0.25) : "
                 f"{to_lean_expr(e)} = {val} := by norm_num [hx, hy, hz]")
    n += 1
for i in range(60):
    e = pexpr(2)
    exact = re.sub(r"\d+\.\d+|\d+", lambda m: f"Fraction('{m.group(0)}')", e)
    env = {k: Fraction(str(v)) for k, v in VARS.items()}
    try:
        val = eval(exact.replace("implies(", "IMP("), {"__builtins__": {}, "IMP": lambda a, b: (not a) or b, "Fraction": Fraction}, env)
    except ZeroDivisionError:
        continue
    lines.append(f"theorem conf_p{i} (x y z : ℝ) (hx : x = 3) (hy : y = -1.5) (hz : z = 0.25) : "
                 f"({to_lean_expr(e)}) ↔ {'True' if val else 'False'} := by norm_num [hx, hy, hz] <;> aesop")
    n += 1
open("/tmp/conformance.lean", "w").write("\n".join(lines) + "\n")
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
r = subprocess.run(["lake", "env", "lean", "/tmp/conformance.lean"],
                   cwd=os.path.join(REPO,"core/proof-verifier/lean-project"),
                   capture_output=True, text=True, env=env, timeout=300)
errs = [l for l in (r.stdout + r.stderr).splitlines() if "error" in l]
print(f"{n} random expressions; lean exit={r.returncode}; errors={len(errs)}")
for e in errs[:5]: print(e)
sys.exit(0 if r.returncode == 0 else 1)
