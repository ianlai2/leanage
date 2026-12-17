#!/usr/bin/env python3
"""
Math-proof-based claim & process verifier.

Three layers:
1. ENCODER: structured claim/process JSON -> Lean 4 source (conditional
   theorems, proof obligations). Empirical premises are NEVER axioms:
   they enter Lean only as theorem hypotheses, so the kernel proves
   "premises -> conclusion" and nothing about the premises themselves.
   `#print axioms` is emitted so any hidden axiom/sorry is visible.
1b. PREMISE AUDIT (anti-theater): logic verdict and empirical verdict are
   separate. Load-bearing premises (ablation-tested) are graded on
   provenance completeness, freshness, confidence, and false precision;
   a claim resting on an assumption or incomplete evidence is
   CONDITIONAL ONLY, never decision-ready. See ../ANTI-THEATER.md.
2. CHECKER (runs now, no Lean toolchain needed):
   - Entailment: premises |= conclusion via Z3 (SMT). If invalid, returns
     a concrete countermodel.
   - Proof-step checking: natural-deduction steps (modus ponens, and/or
     intro/elim, arithmetic steps discharged by Z3, evidence citations).
   - Process checking: state machines, invariants, safety properties,
     bounded reachability (BFS), deadlock detection.
3. LEAN OUTPUT: generated .lean files are checkable with `lean` once a
   toolchain is installed; until then Z3 + step checker is the kernel.

Claim DSL expressions are Python-like: variables, + - * / ** %, comparisons,
and/or/not, implies(a,b), iff(a,b). Types declared per variable: Real/Int/Bool.
Z3 and Lean must read an expression alike, so whatever they could read in two
ways is refused: Int mixed with Real, dividing an Int, an exponent that is not a
bare whole literal, and % by anything but a positive whole literal.

Usage:
  python3 proof_verifier.py check examples/reel_claims.json
  python3 proof_verifier.py encode examples/reel_claims.json --out out.lean
  python3 proof_verifier.py process examples/audit_process.json
"""
import argparse, ast, datetime, json, keyword, operator, os, re, sys
from fractions import Fraction
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "pylibs"))
import z3

# ---------- expression DSL -> Z3 ----------
SOLVER_TIMEOUT_MS = 10_000
MAX_EXPONENT = 64
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")  # claim ids and variables are written into Lean source
SORTS = {"Real": z3.Real, "Int": z3.Int, "Bool": z3.Bool}
COMPARE = {ast.Lt: operator.lt, ast.LtE: operator.le, ast.Gt: operator.gt,
           ast.GtE: operator.ge, ast.Eq: operator.eq, ast.NotEq: operator.ne}
NUMBER = re.compile(r"[0-9]+(\.[0-9]+)?")
ARITH = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
         ast.Div: operator.truediv, ast.Mod: operator.mod}
BAD_INPUT = (ValueError, SyntaxError, KeyError, TypeError, AttributeError, RecursionError, z3.Z3Exception)

def _parse(expr):
    """The syntax tree of an expression. Python rounds a decimal as it reads it,
    so each number also keeps its own text, in `kind`."""
    tree = ast.parse(expr, mode="eval")
    for n in ast.walk(tree):
        if isinstance(n, ast.Constant) and not isinstance(n.value, bool):
            n.kind = ast.get_source_segment(expr, n) or ""
            if not NUMBER.fullmatch(n.kind):
                raise ValueError(f"write {n.kind} as a plain decimal number")
    return tree

def _whole(n):
    """The value of a bare whole literal, else None."""
    return int(n.kind) if isinstance(n, ast.Constant) and n.kind and n.kind.isdigit() else None

def _call(n, name, args):
    return (isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == name
            and len(n.args) == args and not n.keywords)

class Encoder:
    """A number's sort follows from how it is written, never from its value, as
    in Lean: whole literals fit Int and Real, and anything with a decimal point
    or a division is Real. Whole constants are Python ints until they meet
    something with a sort."""
    def __init__(self, variables):
        self.vars = {}
        for name, typ in variables.items():
            if not NAME.fullmatch(name) or name in ("implies", "iff") or keyword.iskeyword(name):
                raise ValueError(f"bad variable name {name!r}")
            if typ not in SORTS:
                raise ValueError(f"unknown type {typ!r} for {name}")
            self.vars[name] = SORTS[typ](name)
    def enc(self, expr):
        return self._truth(self._node(_parse(expr).body))
    @staticmethod
    def _truth(v):
        if not isinstance(v, z3.BoolRef):
            raise ValueError("a number is used where a true/false value is needed")
        return v
    @staticmethod
    def _numbers(l, r):
        for v in (l, r):
            if not isinstance(v, (int, z3.ArithRef)):
                raise ValueError("a true/false value is used where a number is needed")
        if isinstance(l, int) and isinstance(r, int): return l, r
        if isinstance(l, int): return (z3.IntVal if r.is_int() else z3.RealVal)(l), r
        if isinstance(r, int): return l, (z3.IntVal if l.is_int() else z3.RealVal)(r)
        if l.is_int() != r.is_int():
            raise ValueError("Int and Real do not mix; declare the variables Real")
        return l, r
    def _node(self, n):
        if isinstance(n, ast.Constant):
            if isinstance(n.value, bool): return z3.BoolVal(n.value)
            whole = _whole(n)
            return z3.RealVal(str(Fraction(n.kind))) if whole is None else whole
        if isinstance(n, ast.Name):
            if n.id not in self.vars: raise ValueError(f"undeclared variable {n.id!r}")
            return self.vars[n.id]
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow):
            base, exp = self._node(n.left), _whole(n.right)
            if exp is None or exp > MAX_EXPONENT:
                raise ValueError(f"an exponent must be a whole literal from 0 to {MAX_EXPONENT}")
            out = 1
            for _ in range(exp):
                l, r = self._numbers(out, base)
                out = l * r
            return out
        if isinstance(n, ast.BinOp) and type(n.op) in ARITH:
            l, r = self._numbers(self._node(n.left), self._node(n.right))
            if isinstance(n.op, ast.Mod) and not (isinstance(l, z3.ArithRef) and l.is_int() and _whole(n.right)):
                raise ValueError("% needs an Int on its left and a positive whole literal on its right")
            if isinstance(n.op, ast.Div):
                if any(isinstance(v, z3.ArithRef) and v.is_int() for v in (l, r)):
                    raise ValueError("dividing an Int is ambiguous; declare the variables Real")
                l, r = (z3.RealVal(v) if isinstance(v, int) else v for v in (l, r))
                if z3.is_true(z3.simplify(r == 0)):
                    raise ValueError("division by the constant zero")
            return ARITH[type(n.op)](l, r)
        if isinstance(n, ast.UnaryOp):
            v = self._node(n.operand)
            if isinstance(n.op, ast.Not): return z3.Not(self._truth(v))
            if isinstance(n.op, (ast.USub, ast.UAdd)):
                self._numbers(v, v)
                return -v if isinstance(n.op, ast.USub) else v
        if isinstance(n, ast.BoolOp):
            vals = [self._truth(self._node(v)) for v in n.values]
            return z3.And(*vals) if isinstance(n.op, ast.And) else z3.Or(*vals)
        if isinstance(n, ast.Compare):
            l = self._node(n.left); out = []
            for op, comp in zip(n.ops, n.comparators):
                if type(op) not in COMPARE: raise ValueError(f"unsupported comparison {type(op).__name__}")
                r = self._node(comp)
                if isinstance(l, z3.BoolRef) and isinstance(r, z3.BoolRef):
                    if not isinstance(op, (ast.Eq, ast.NotEq)):
                        raise ValueError("true/false values have no order")
                    out.append(COMPARE[type(op)](l, r))
                else:
                    a, b = self._numbers(l, r)
                    res = COMPARE[type(op)](a, b)
                    out.append(z3.BoolVal(res) if isinstance(res, bool) else res)
                l = r
            return z3.And(*out) if len(out) > 1 else out[0]
        if _call(n, "implies", 2):
            return z3.Implies(self._truth(self._node(n.args[0])), self._truth(self._node(n.args[1])))
        if _call(n, "iff", 2):
            return self._truth(self._node(n.args[0])) == self._truth(self._node(n.args[1]))
        raise ValueError(f"unsupported expression: {ast.dump(n)}")

def _solver():
    s = z3.Solver(); s.set("timeout", SOLVER_TIMEOUT_MS)
    return s

def _equivalent(enc, a, b):
    """Whether two statements say the same thing, however written. Undecided counts as yes."""
    s = _solver(); s.add(enc.enc(a) != enc.enc(b))
    return s.check() != z3.sat

def _same_expr(a, b):
    return ast.dump(_parse(a)) == ast.dump(_parse(b))

def _premise_ids(premises):
    return [p.get("id", f"p{i}") for i, p in enumerate(premises)]

# ---------- premise audit (anti-theater) ----------
# Lean/Z3 prove entailment, not empirical truth. The audit prices the
# premises a conclusion actually rests on, so proof strength can never
# launder weak evidence into a strong-sounding verdict.
EVIDENCE_REQUIRED = ("source", "observed_at", "scope", "method")
FORMALIZATION_REQUIRED = ("scope", "time_window", "back_translation")

def _entails(enc, premise_exprs, conclusion_expr):
    """Returns (status, countermodel): status in proved|not_entailed|unknown|contradictory."""
    s = _solver()
    for e in premise_exprs:
        s.add(enc.enc(e))
    consistent = s.check()
    if consistent == z3.unsat:
        return "contradictory", None
    if consistent == z3.unknown:  # the proof could be vacuous
        return "unknown", None
    s.add(z3.Not(enc.enc(conclusion_expr)))
    res = s.check()
    if res == z3.unsat:
        return "proved", None
    if res == z3.sat:
        m = s.model()
        return "not_entailed", {str(d): str(m[d]) for d in m.decls()}
    return "unknown", None

def _definition_parts(expr):
    """Yield (left, right) for each equality/iff a definition states."""
    def parts(n):
        if isinstance(n, ast.BoolOp) and isinstance(n.op, ast.And):
            for v in n.values: yield from parts(v)
        elif isinstance(n, ast.Compare) and len(n.ops) == 1 and isinstance(n.ops[0], ast.Eq):
            yield n.left, n.comparators[0]
        elif _call(n, "iff", 2):
            yield n.args[0], n.args[1]
        else:
            raise ValueError("non-equality premise tagged definition")
    yield from parts(_parse(expr).body)

def _names(node):
    return {n.id for n in ast.walk(node) if isinstance(n, ast.Name)} - {"implies", "iff"}

def _is_constant(enc, node):
    """Whether an expression has the same value whatever its variables are
    (10, or 10 + 0*y). Undecided counts as constant."""
    here = enc._node(node)
    if isinstance(here, int): return True
    fresh = [(v, z3.FreshConst(v.sort())) for v in enc.vars.values()]
    s = _solver(); s.add(here != z3.substitute(here, *fresh))
    return s.check() != z3.sat

def _definition_issues(enc, premises):
    """A definition names one new variable by an expression over others. It may
    not bound anything, pin a number or a truth value, define a variable twice,
    or run in a circle: each of those asserts a fact with no evidence.
    Returns {premise index: issue}."""
    issues, defined = {}, {}
    for i, p in enumerate(premises):
        if p.get("kind") != "definition": continue
        try:
            for left, right in _definition_parts(p["expr"]):
                if not _names(left) | _names(right): continue  # arithmetic: true or contradictory
                sides = [(a, b) for a, b in ((left, right), (right, left))
                         if isinstance(a, ast.Name) and a.id not in _names(b)]
                if not sides: raise ValueError("a definition needs a variable alone on one side")
                free = [(a, b) for a, b in sides if a.id not in defined]
                if not free: raise ValueError(f"{sides[0][0].id} is already defined")
                var, body = free[0]
                if _is_constant(enc, body):
                    raise ValueError(f"{var.id} is pinned to a fixed value; that needs evidence")
                todo, seen = _names(body), set()
                while todo:
                    v = todo.pop()
                    if v == var.id: raise ValueError(f"the definition of {var.id} is circular")
                    if v not in seen:
                        seen.add(v); todo |= defined.get(v, set())
                defined[var.id] = _names(body)
        except ValueError as e:
            issues[i] = f"definition_smuggling: {e}"
    return issues

def _point_estimate(expr):
    """Equality pinning a variable to a numeric constant: false precision
    unless the premise carries an uncertainty/interval."""
    n = ast.parse(expr, mode="eval").body
    if isinstance(n, ast.Compare) and len(n.ops) == 1 and isinstance(n.ops[0], ast.Eq):
        sides = [n.left, n.comparators[0]]
        has_var = any(isinstance(s, ast.Name) for s in sides)
        has_num = any(isinstance(s, ast.Constant) and isinstance(s.value, (int, float))
                      for s in sides)
        return has_var and has_num
    return False

MIN_CONFIDENCE = 0.8

def _grade_premise(p, claim, definition_issue=None):
    """Grade one premise A (sound) .. F (carries unverified empirical risk)."""
    kind = p.get("kind", "assumption")
    issues = []
    if kind == "definition":
        if definition_issue:
            return "F", [definition_issue]
        return "A", issues
    if kind == "assumption":
        return "F", ["assumption: no evidence supplied"]
    if kind in ("evidence", "measurement", "estimate", "policy"):
        for f in EVIDENCE_REQUIRED:
            if not p.get(f):
                issues.append(f"missing {f}")
        if not (p.get("source_url") or p.get("source_id")):
            issues.append("missing source locator (source_url/source_id)")
        if p.get("observed_at"):
            try:
                if datetime.date.fromisoformat(str(p["observed_at"])[:10]) > datetime.date.today():
                    issues.append("observed_at is in the future")
            except ValueError:
                issues.append("observed_at not ISO date")
        # A claim may ask for more confidence than the gate, never for less.
        gate = max(MIN_CONFIDENCE, claim.get("min_confidence", MIN_CONFIDENCE))
        conf = p.get("confidence")
        if isinstance(conf, bool) or not isinstance(conf, (int, float)) or not 0 <= conf <= 1:
            issues.append("missing/invalid confidence (0..1)")
        elif conf < gate:
            issues.append(f"confidence {conf} below gate {gate}")
        exp = p.get("expires_at")
        if exp:
            try:
                if datetime.date.fromisoformat(str(exp)) < datetime.date.today():
                    issues.append(f"evidence expired {exp}")
            except ValueError:
                issues.append("expires_at not ISO date")
        if kind == "estimate" and _point_estimate(p["expr"]) and not p.get("uncertainty"):
            issues.append("false_precision: point estimate without uncertainty/interval")
        if not issues:
            return "A", issues
        return ("C" if len(issues) <= 2 else "D"), issues
    return "F", [f"unknown premise kind {kind!r}"]

def _support(enc, premises, grades, conclusion):
    """The premises the proof rests on: a minimal set that still proves the
    conclusion, found by dropping the weakest first. Dropping one premise at a
    time would call two copies of the same assumption both redundant."""
    rank = {"F": 0, "D": 1, "C": 2, "A": 3}
    order = sorted(range(len(premises)),
                   key=lambda i: (rank[grades[i]], premises[i].get("kind") == "definition"))
    keep = set(order)
    for i in order:
        rest = [premises[j]["expr"] for j in sorted(keep - {i})]
        if _entails(enc, rest, conclusion)[0] == "proved":
            keep.discard(i)
    return keep

def audit_premises(claim, logic_status):
    """Find which premises are load-bearing, grade them, and decide whether the
    claim is empirically decision-ready. A redundant weak premise does not
    downgrade; a load-bearing one always does."""
    enc = Encoder(claim.get("variables", {}))
    premises = claim.get("premises", [])
    bad_defs = _definition_issues(enc, premises)
    graded = [_grade_premise(p, claim, bad_defs.get(i)) for i, p in enumerate(premises)]
    support = (_support(enc, premises, [g for g, _ in graded], claim["conclusion"])
               if logic_status == "proved" else None)
    rows = [{"id": pid, "kind": p.get("kind", "assumption"), "grade": grade, "issues": issues,
             "load_bearing": None if support is None else i in support}
            for i, (pid, p, (grade, issues)) in enumerate(zip(_premise_ids(premises), premises, graded))]
    lb = [r for r in rows if r["load_bearing"]]
    circular = support is not None and any(
        _equivalent(enc, premises[i]["expr"], claim["conclusion"]) for i in support)
    formal = claim.get("formalization", {})
    formal_issues = [f"formalization missing {f}" for f in FORMALIZATION_REQUIRED
                     if not formal.get(f)]
    if not claim.get("statement"):
        formal_issues.append("missing natural-language statement")
    empirical_lb = [r for r in lb if r["kind"] != "definition"]
    if logic_status == "proved" and claim.get("claim_type") == "conditional_math":
        # Hypotheses are part of the theorem statement, not empirical claims.
        # Guard: relabeling evidence as "conditional math" does not pass.
        if any(r["kind"] in ("evidence", "measurement", "estimate", "policy") for r in lb):
            status, ready = "MISLABELED_CONDITIONAL (evidence premise in conditional_math claim)", False
        elif any(r["grade"] == "F" and r["kind"] == "definition" for r in lb):
            status, ready = "ASSUMPTION_DEPENDENT", False
        elif circular:
            status, ready = "CIRCULAR (a hypothesis restates the conclusion)", False
        else:
            status, ready = "NOT_APPLICABLE (conditional math; hypotheses explicit)", True
        return {"premises": rows, "load_bearing": [r["id"] for r in lb],
                "redundant": [r["id"] for r in rows if r["load_bearing"] is False],
                "weakest_load_bearing_grade": max((r["grade"] for r in lb), default=None),
                "formalization_issues": [], "empirical_status": status,
                "decision_ready": ready}
    if logic_status != "proved":
        status, ready = "NOT_APPLICABLE (logic did not prove)", False
    elif any(r["grade"] == "F" for r in lb):
        status, ready = "ASSUMPTION_DEPENDENT", False
    elif any(r["grade"] != "A" for r in lb):
        status, ready = "INCOMPLETE_EVIDENCE", False
    elif empirical_lb and formal_issues:
        status, ready = "FORMALIZATION_UNAUDITED", False
    elif not empirical_lb:
        status, ready = "NOT_APPLICABLE (pure definition/conditional math)", True
    else:
        status, ready = "SUPPORTED", True
    return {"premises": rows,
            "load_bearing": [r["id"] for r in lb],
            "redundant": [r["id"] for r in rows if r["load_bearing"] is False],
            "weakest_load_bearing_grade": max((r["grade"] for r in lb), default=None),
            "formalization_issues": formal_issues if empirical_lb else [],
            "empirical_status": status,
            "decision_ready": ready}

# ---------- entailment + countermodel ----------
def check_claim(claim):
    """A claim that cannot be read is reported as malformed, never as a pass."""
    try:
        if not NAME.fullmatch(str(claim["id"])):
            raise ValueError(f"bad claim id {claim['id']!r}")
        ids = _premise_ids(claim.get("premises", []))
        if len(set(ids)) != len(ids):
            raise ValueError("two premises share an id")
        return _check_claim(claim)
    except BAD_INPUT as e:
        why = f"{type(e).__name__}: {e}"
        claim = claim if isinstance(claim, dict) else {}
        return {"id": claim.get("id"), "statement": claim.get("statement", ""),
                "verdict": f"MALFORMED — {why}", "logic_status": "malformed",
                "empirical_status": "NOT_APPLICABLE (malformed claim)", "decision_ready": False,
                "premise_audit": {"premises": [], "load_bearing": [], "redundant": [],
                                  "weakest_load_bearing_grade": None, "formalization_issues": [],
                                  "empirical_status": "NOT_APPLICABLE (malformed claim)",
                                  "decision_ready": False},
                "assumptions": []}

def _check_claim(claim):
    enc = Encoder(claim.get("variables", {}))
    premises = claim.get("premises", [])          # [{expr, kind, source, ...}]
    status, countermodel = _entails(enc, [p["expr"] for p in premises],
                                     claim["conclusion"])
    audit = audit_premises(claim, status)
    verdict = {"proved": "PROVED (from stated premises)",
               "not_entailed": "NOT ENTAILED — countermodel exists",
               "unknown": "UNKNOWN (solver timeout/undecided)",
               "contradictory": "PREMISES CONTRADICTORY — proof vacuous"}[status]
    if status == "proved" and not audit["decision_ready"]:
        verdict += f"; empirical: {audit['empirical_status']} — CONDITIONAL ONLY"
    out = {"id": claim["id"], "statement": claim.get("statement", ""),
           "verdict": verdict,
           "logic_status": status,
           "empirical_status": audit["empirical_status"],
           "decision_ready": audit["decision_ready"],
           "premise_audit": audit,
           "assumptions": [p for p in premises if p.get("kind") != "definition"]}
    if countermodel is not None:
        out["countermodel"] = countermodel
    return out

def claim_problems(claim, result):
    """Compare a result with the one the claim file commits to:
    "expect": {"logic": "proved" | "not_entailed", "decision_ready": bool}."""
    want = claim.get("expect")
    if not isinstance(want, dict) or set(want) != {"logic", "decision_ready"}:
        return [f"{claim.get('id')}: no expected result (logic, decision_ready)"]
    if want["logic"] not in ("proved", "not_entailed") or not isinstance(want["decision_ready"], bool):
        return [f"{claim.get('id')}: expected result must be proved or not_entailed, and true or false"]
    got = {"logic": result["logic_status"], "decision_ready": result["decision_ready"]}
    return [f"{claim['id']}: {k} is {got[k]}, expected {want[k]}" for k in want if got[k] != want[k]]

# ---------- proof-step checker ----------
def check_proof(claim):
    """Steps: {id, expr, rule, from:[ids]}
    Rules: premise and evidence (must restate a declared premise), modus_ponens,
    and_intro, and_elim_l/r, or_intro_l/r, arith (Z3: cited steps |= expr),
    assume (a hypothesis to discharge; a goal that rests on one is not proved)."""
    enc = Encoder(claim.get("variables", {}))
    premises = claim.get("premises", [])
    known = {pid: p["expr"] for pid, p in zip(_premise_ids(premises), premises)}
    open_ = {}  # step id -> the undischarged assumptions it rests on
    results = []
    for step in claim.get("proof", []):
        rule, expr, frm = step["rule"], step["expr"], step.get("from", [])
        ok, why = False, ""
        try:
            if rule == "assume":
                enc.enc(expr)
                ok, why = True, "assumed; a goal resting on this is not proved"
            elif rule in ("premise", "evidence"):
                ok = any(_same_expr(expr, p["expr"]) for p in premises)
                why = "declared premise" if ok else f"{rule} step states no declared premise — rejected"
            elif rule == "modus_ponens" and len(frm) == 2:
                s = _solver(); s.add(enc.enc(known[frm[0]]), enc.enc(known[frm[1]]),
                                        z3.Not(enc.enc(expr)))
                ok, why = s.check() == z3.unsat, "MP checked by SMT"
            elif rule in ("and_intro","and_elim_l","and_elim_r","or_intro_l","or_intro_r","arith"):
                s = _solver()
                for f in frm: s.add(enc.enc(known[f]))
                s.add(z3.Not(enc.enc(expr)))
                ok, why = s.check() == z3.unsat, f"{rule} checked by SMT"
            else:
                why = f"unknown/malformed rule {rule}"
        except Exception as e:
            why = f"error: {e}"
        results.append({"step": step["id"], "expr": expr, "rule": rule, "ok": ok, "why": why})
        if ok and step["id"] in known:
            results[-1].update(ok=False, why=f"id {step['id']!r} is already used")
        elif ok:
            known[step["id"]] = expr
            open_[step["id"]] = ({step["id"]} if rule == "assume" else
                                 set().union(*(open_.get(f, set()) for f in frm)))
    proved = any(r["ok"] and _same_expr(r["expr"], claim["conclusion"]) and not open_[r["step"]]
                 for r in results)
    return {"id": claim["id"], "steps": results,
            "verdict": "PROOF VALID" if proved and all(r["ok"] for r in results)
                       else "PROOF INCOMPLETE/INVALID"}

# ---------- process checker ----------
def _holds(expr, props):
    """Evaluate a process expression over a state's properties. Reads the syntax
    tree itself: process files may come from an agent, so nothing is executed."""
    def ev(n):
        if isinstance(n, ast.Constant) and isinstance(n.value, (bool, int, float, str)): return n.value
        if isinstance(n, ast.Name):
            if n.id not in props: raise ValueError(f"unknown property {n.id!r}")
            return props[n.id]
        if isinstance(n, ast.UnaryOp):
            v = ev(n.operand)
            if isinstance(n.op, ast.Not): return not truth(v)
            if isinstance(n.op, ast.USub): return -v
            if isinstance(n.op, ast.UAdd): return +v
        if isinstance(n, ast.BinOp) and type(n.op) in ARITH:
            l, r = ev(n.left), ev(n.right)
            if any(isinstance(v, bool) or not isinstance(v, (int, float)) for v in (l, r)):
                raise ValueError("arithmetic needs numbers")
            return ARITH[type(n.op)](l, r)
        if isinstance(n, ast.BoolOp):
            vals = [truth(ev(v)) for v in n.values]
            return all(vals) if isinstance(n.op, ast.And) else any(vals)
        if isinstance(n, ast.Compare) and all(type(op) in COMPARE for op in n.ops):
            vals = [ev(v) for v in [n.left, *n.comparators]]
            return all(COMPARE[type(op)](a, b) for op, a, b in zip(n.ops, vals, vals[1:]))
        if _call(n, "implies", 2): return not truth(ev(n.args[0])) or truth(ev(n.args[1]))
        if _call(n, "iff", 2): return truth(ev(n.args[0])) == truth(ev(n.args[1]))
        raise ValueError(f"unsupported expression: {type(n).__name__}")
    def truth(v):
        if not isinstance(v, bool): raise ValueError("expected a true/false value")
        return v
    return truth(ev(ast.parse(expr, mode="eval").body))

EVAL_ERRORS = (ValueError, SyntaxError, TypeError, ArithmeticError, RecursionError)

def check_process(proc):
    states = proc["states"]; trans = proc["transitions"]
    invariants = proc.get("invariants", [])
    errors = [f"undeclared state {s!r}" for s in sorted(
        ({proc["initial"]} | {t[k] for t in trans for k in ("from", "to")} | set(proc.get("terminal", [])))
        - set(states))]
    if not invariants:
        errors.append("no invariants: nothing is checked")
    for inv in invariants:
        try:
            names = _names(ast.parse(inv["expr"], mode="eval"))
        except (SyntaxError, RecursionError) as e:
            errors.append(f"invariant {inv['id']}: {e}"); continue
        if not names:
            errors.append(f"invariant {inv['id']} mentions no state property")
    adj = {}
    for t in trans: adj.setdefault(t["from"], []).append(t)
    # BFS reachability from initial
    seen, stack = set(), [proc["initial"]]
    while stack:
        s = stack.pop()
        if s in seen or s not in states: continue
        seen.add(s)
        for t in adj.get(s, []): stack.append(t["to"])
    unreachable = [s for s in states if s not in seen]
    deadlocks = [s for s in seen if s not in adj and s not in proc.get("terminal", [])]
    violations = []
    def check(expr, state, where):
        try:
            if _holds(expr, {**states[state], "state": state}): return
        except EVAL_ERRORS as e:
            where = {**where, "error": f"{type(e).__name__}: {e}"}
        violations.append(where)
    for s in sorted(seen):
        for inv in invariants:
            check(inv["expr"], s, {"state": s, "invariant": inv["id"], "expr": inv["expr"]})
    # transition guards/effects: check declared postconditions hold in target
    for t in trans:
        if "ensures" in t and t["to"] in states:
            check(t["ensures"], t["to"], {"transition": f"{t['from']}->{t['to']}",
                                          "ensures_failed": t["ensures"]})
    return {"process": proc["id"], "reachable": sorted(seen),
            "unreachable": unreachable, "deadlocks": deadlocks,
            "violations": violations, "errors": errors,
            "verdict": "PROCESS VERIFIED" if not (unreachable or deadlocks or violations or errors)
                       else "PROCESS ISSUES FOUND"}

# ---------- Lean encoder ----------
LEAN_TYPE = {"Real": "ℝ", "Int": "ℤ", "Bool": "Prop"}
LEAN_KEYWORDS = set("""_ abbrev at attribute axiom by calc class def deriving do elab else end example
    export extends forall fun have if import in include inductive infix infixl infixr instance lemma let
    local macro match mutual namespace notation omit open partial postfix prefix private protected
    public rec return scoped section set_option show structure suffices syntax termination_by then
    theorem unsafe universe unless variable where""".split())
def _lean_name(name):
    return f"«{name}»" if name in LEAN_KEYWORDS else name
def _is_truth(n):
    """Whether an expression without variables is a true/false value, not a number."""
    return (isinstance(n, (ast.BoolOp, ast.Compare, ast.Call)) or isinstance(n, ast.Constant) and isinstance(n.value, bool)
            or isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not))
def to_lean_expr(expr):
    """AST-based DSL -> Lean 4 expression translation, for an expression that
    Encoder accepts: the refusals there are what makes this reading the same."""
    def node(n):
        if isinstance(n, ast.Constant): return n.kind or str(n.value)
        if isinstance(n, ast.Name): return _lean_name(n.id)
        if isinstance(n, ast.BinOp):
            op = {ast.Add:"+",ast.Sub:"-",ast.Mult:"*",ast.Div:"/",ast.Pow:"^",ast.Mod:"%"}[type(n.op)]
            return f"({node(n.left)} {op} {node(n.right)})"
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.UAdd): return node(n.operand)
            return f"(-{node(n.operand)})" if isinstance(n.op, ast.USub) else f"(¬{node(n.operand)})"
        if isinstance(n, ast.BoolOp):
            op = " ∧ " if isinstance(n.op, ast.And) else " ∨ "
            return "(" + op.join(node(v) for v in n.values) + ")"
        if isinstance(n, ast.Compare):
            parts, l = [], n.left
            for op, comp in zip(n.ops, n.comparators):
                sym = {ast.Lt:"<",ast.LtE:"≤",ast.Gt:">",ast.GtE:"≥",ast.Eq:"=",ast.NotEq:"≠"}[type(op)]
                left = node(l)
                if not _names(l) | _names(comp) and not _is_truth(l):  # bare decimals would default to Float, not the reals
                    left = f"({left} : ℝ)"
                parts.append(f"({left} {sym} {node(comp)})"); l = comp
            return parts[0] if len(parts) == 1 else "(" + " ∧ ".join(parts) + ")"
        if isinstance(n, ast.Call) and n.func.id == "implies":
            return f"({node(n.args[0])} → {node(n.args[1])})"
        if isinstance(n, ast.Call) and n.func.id == "iff":
            return f"({node(n.args[0])} ↔ {node(n.args[1])})"
        raise ValueError(f"unsupported: {ast.dump(n)}")
    return node(_parse(expr).body)
def _comment(text):
    """One line of Lean comment: no line break may end it early."""
    return " ".join(str(text).split())
def encode_lean(doc):
    lines = ["-- Generated by proof_verifier.py — premises are hypotheses, NEVER axioms.",
             "-- Lean proves premises -> conclusion only; empirical truth lives in the premise audit.",
             "-- #print axioms after each theorem exposes any hidden axiom/sorry.",
             "import Mathlib.Tactic.Linarith", "import Mathlib.Tactic.NormNum", "import Mathlib.Basic.Real.Basic", "import Mathlib.Tactic.Tauto", "import Mathlib.Tactic.GCongr", "set_option linter.unreachableTactic false",
             "set_option linter.unusedTactic false", ""]
    for claim in doc.get("claims", []):
        result = check_claim(claim)
        verdict = result["verdict"]
        if result["logic_status"] == "malformed":
            raise ValueError(f"claim {claim.get('id')!r}: {verdict}")
        lines.append(f"-- Claim: {claim['id']}: {_comment(claim.get('statement',''))}")
        lines.append(f"-- Z3 verdict: {verdict}")
        lines.append(f"-- Empirical status: {result['empirical_status']}"
                     f" | decision_ready={result['decision_ready']}"
                     f" | load-bearing: {result['premise_audit']['load_bearing']}")
        vs = claim.get("variables", {})
        binders = " ".join(f"({_lean_name(v)} : {LEAN_TYPE[t]})" for v, t in vs.items())
        audit_rows = {r["id"]: r for r in result["premise_audit"]["premises"]}
        for prem in claim.get("premises", []):
            if prem.get("kind") != "definition":
                row = audit_rows.get(prem.get("id"), {})
                lines.append(f"-- premise {_comment(prem.get('id'))} [{_comment(prem.get('kind'))}, grade {row.get('grade')},"
                             f" load_bearing={row.get('load_bearing')}]"
                             f" ({_comment(prem.get('source','unsourced'))}): {_comment(prem['expr'])}")
                for issue in row.get("issues", []):
                    lines.append(f"--   audit issue: {_comment(issue)}")
        hyps = " → ".join(f"({to_lean_expr(prem['expr'])})" for prem in claim.get("premises", []))
        goal = to_lean_expr(claim["conclusion"])
        stmt = f"{hyps} → {goal}" if hyps else goal
        if verdict.startswith("PROVED"):
            n = len(claim.get("premises", []))
            intros = " ".join(f"h{i+1}" for i in range(n))
            lines.append(f"theorem {_lean_name(claim['id'])} {binders} : {stmt} := by")
            if n: lines.append(f"  intro {intros}")
            def conjuncts(expr):
                n = ast.parse(expr, mode="eval").body
                if isinstance(n, ast.BoolOp) and isinstance(n.op, ast.And):
                    return sum(conjuncts(ast.unparse(v)) for v in n.values)
                return 1
            def projections(h, k):
                if k == 1: return [h]
                terms, prefix = [], h
                for _ in range(k - 1):
                    terms.append(prefix + ".1"); prefix += ".2"
                terms.append(prefix)
                return terms
            proj = []
            for i, prem in enumerate(claim.get("premises", [])):
                proj += projections(f"h{i+1}", conjuncts(prem["expr"]))
            proj_str = ", ".join(proj)
            lines.append("  first")
            lines.append("    | (omega; done)")
            lines.append("    | (norm_num; done)")
            if proj:
                lines.append(f"    | (linarith [{proj_str}]; done)")
                lines.append(f"    | (constructor <;> linarith [{proj_str}]; done)")
                lines.append(f"    | (nlinarith [{proj_str}]; done)")
            for i, prem in enumerate(claim.get("premises", [])):
                k = conjuncts(prem["expr"])
                if 2 <= k <= 6:
                    names = ", ".join(f"x{j+1}" for j in range(k))
                    lines.append(f"    | ((rcases h{i+1} with ⟨{names}⟩; gcongr); done)")
                    rfls = ", ".join(["rfl"] * k)
                    lines.append(f"    | ((rcases h{i+1} with ⟨{rfls}⟩; norm_num); done)")
            lines.append("    | (aesop; done)")
            lines.append("    | (grind; done)")
            lines.append(f"#print axioms {_lean_name(claim['id'])}")
        else:
            lines.append(f"-- NOT ENTAILED. Countermodel: {result.get('countermodel', {})}")
            lines.append(f"-- No proof exists from these premises; statement kept as obligation:")
            lines.append(f"theorem {claim['id']}_obligation {binders} : {stmt} := by")
            lines.append("  sorry -- refuted by countermodel above; do not use")
            lines.append(f"#print axioms {claim['id']}_obligation")
        lines.append("")
    return "\n".join(lines)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["check", "encode", "process"])
    ap.add_argument("file"); ap.add_argument("--out"); ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    if hasattr(sys.stdout, "reconfigure"): sys.stdout.reconfigure(encoding="utf-8")
    with open(a.file, encoding="utf-8") as f: doc = json.load(f)
    if a.cmd == "encode":
        lean = encode_lean(doc)
        if a.out:
            with open(a.out, "w", encoding="utf-8", newline="\n") as f: f.write(lean)
        print(lean); return 0
    if a.cmd == "process":
        r = check_process(doc); print(json.dumps(r, indent=1))
        return 0 if r["verdict"] == "PROCESS VERIFIED" else 1
    results, bad = [], False
    for claim in doc.get("claims", []):
        r = check_claim(claim)
        if claim.get("proof") and r["logic_status"] != "malformed":
            r["proof_check"] = check_proof(claim)
        r["problems"] = claim_problems(claim, r)
        bad = bad or r["logic_status"] == "malformed" or ("expect" in claim and bool(r["problems"]))
        results.append(r)
    if a.json:
        print(json.dumps(results))
    else:
        for r in results:
            print(json.dumps(r, indent=1))
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
