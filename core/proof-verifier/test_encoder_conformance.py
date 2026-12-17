#!/usr/bin/env python3
"""Three readings of one expression must agree: plain Python over exact
fractions, the Z3 encoder, and the Lean encoder judged by the Lean kernel.
Random expressions over fixed variable values cover every operator for every
sort it accepts. Catches Python-side translation bugs the abstract
faithfulness proof cannot see."""
import collections, os, random, re, sys, tempfile
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from proof_verifier import LEAN_TYPE, check_claim, to_lean_expr
from verify_loop import lean_check

random.seed(20261215)
VALUES = {"x": ("Real", "3"), "y": ("Real", "-1.5"), "z": ("Real", "0.25"),
          "n": ("Int", "-7"), "m": ("Int", "4"), "p": ("Bool", "True"), "q": ("Bool", "False")}
SORTS = {v: s for v, (s, _) in VALUES.items()}
PYTHON = {v: Fraction(t) if s != "Bool" else t == "True" for v, (s, t) in VALUES.items()}
PREMISES = [f"{v} == {t}" for v, (_, t) in VALUES.items()]
used = collections.Counter()

def pick(sort, options):
    op = random.choice(options); used[sort, op] += 1
    return op
def number(sort, d):
    """A random Real or Int expression."""
    if d == 0 or random.random() < 0.2:
        return random.choice(["x", "y", "z", "2", "0.5", "10"] if sort == "Real" else ["n", "m", "n", "2", "3"])
    op = pick(sort, ["+", "-", "*", "**", "neg", "/" if sort == "Real" else "%"])
    a = number(sort, d - 1)
    if op == "neg": return f"(-{a})"
    if op == "**": return f"({random.choice(['', '-'])}{a} ** {random.randint(0, 3)})"
    if op == "%": return f"((n + {a}) % {random.randint(1, 5)})"
    return f"({a} {op} {number(sort, d - 1)})"
def truth(d):
    """A random true/false expression."""
    if d == 0 or random.random() < 0.3:
        sort = random.choice(["Real", "Int", "Bool"])
        if sort == "Bool": return random.choice(["p", "q", "True", "False"])
        ops = ["<", "<=", ">", ">=", "==", "!="]
        out = f"{number(sort, 1)} {pick(sort, ops)} {number(sort, 1)}"
        return f"({out} {pick(sort, ops)} {number(sort, 1)})" if random.random() < 0.2 else f"({out})"
    op = pick("Bool", ["and", "or", "not", "implies", "iff", "==", "!="])
    if op == "not": return f"(not {truth(d - 1)})"
    a, b = truth(d - 1), truth(d - 1)
    return f"{op}({a}, {b})" if op in ("implies", "iff") else f"({a} {op} {b})"

def value(expr):
    """What Python says, over fractions; None where it divides by zero or grows large."""
    exact = re.sub(r"\d+(\.\d+)?", lambda m: f"Fraction('{m.group(0)}')", expr)
    try:
        v = eval(exact, {"__builtins__": {}, "Fraction": Fraction, "implies": lambda a, b: not a or b,
                         "iff": lambda a, b: a == b}, PYTHON)
    except ZeroDivisionError:
        return None
    return v if isinstance(v, bool) or abs(v) <= 10**6 else None
def z3_says(conclusion):
    return check_claim({"id": "t", "variables": SORTS, "conclusion": conclusion,
                        "premises": [{"id": f"p{i}", "expr": e} for i, e in enumerate(PREMISES)]})["logic_status"]

errors, n = [], 0
lines = ["import Mathlib.Tactic.Linarith", "import Mathlib.Tactic.NormNum",
         "import Mathlib.Basic.Real.Basic", "import Mathlib.Tactic.Tauto", ""]
binders = " ".join(f"({v} : {LEAN_TYPE[s]})" for v, s in SORTS.items())
binders += " " + " ".join(f"(h{v} : {to_lean_expr(e)})" for v, e in zip(VALUES, PREMISES))
hyps = ", ".join(f"h{v}" for v in VALUES)
for sort, make in (("Real", lambda: number("Real", 3)), ("Int", lambda: number("Int", 3)), ("Bool", lambda: truth(3))):
    for i in range(80):
        e = make(); v = value(e)
        if v is None: continue
        n += 1
        if sort == "Bool":
            right, wrong = (e, f"not {e}") if v else (f"not {e}", e)
            goal = f"({to_lean_expr(e)}) ↔ {v}"
        else:
            num = f"({v.numerator} / {v.denominator})" if sort == "Real" else f"({v.numerator})"
            right, wrong = f"({e}) == {num}", f"({e}) == {num} + 1"
            goal = f"{to_lean_expr(e)} = ({num} : {LEAN_TYPE[sort]})"
        got = z3_says(right), z3_says(wrong)
        if got != ("proved", "not_entailed"): errors.append(f"Z3 disagrees with Python ({got[0]}, {got[1]}): {e} is {v}")
        lines.append(f"theorem conf_{sort}_{i} {binders} : {goal} := by norm_num [{hyps}] <;> aesop  -- {e}")

numeric = ["+", "-", "*", "**", "neg", "<", "<=", ">", ">=", "==", "!="]
for key in [("Real", o) for o in numeric + ["/"]] + [("Int", o) for o in numeric + ["%"]] + \
           [("Bool", o) for o in ("and", "or", "not", "implies", "iff", "==", "!=")]:
    if used[key] < 3: errors.append(f"operator barely tested: {key}")
with tempfile.TemporaryDirectory() as d:
    path = os.path.join(d, "conformance.lean")
    with open(path, "w", encoding="utf-8") as f: f.write("\n".join(lines) + "\n")
    ok, out = lean_check(path)
for m in re.finditer(r":(\d+):\d+: error", out):
    errors.append(f"Lean disagrees with Python: {lines[int(m.group(1)) - 1].split('  -- ')[-1]}")
if not ok and not errors: errors.append(out[:300])
print(f"{n} random expressions, {len(used)} operator/sort pairs; errors={len(errors)}")
for e in errors[:10]: print(e)
sys.exit(1 if errors else 0)
