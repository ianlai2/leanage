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

Claim DSL expressions are Python-like: variables, + - * / **, comparisons,
and/or/not, implies(a,b). Types declared per variable: Real/Int/Bool.

Usage:
  python3 proof_verifier.py check examples/reel_claims.json
  python3 proof_verifier.py encode examples/reel_claims.json --out out.lean
  python3 proof_verifier.py process examples/audit_process.json
"""
import argparse, ast, datetime, json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "pylibs"))
import z3

# ---------- expression DSL -> Z3 ----------
class Encoder:
    def __init__(self, variables):
        self.vars = {}
        for name, typ in variables.items():
            self.vars[name] = {"Real": z3.Real, "Int": z3.Int, "Bool": z3.Bool}[typ](name)
    def enc(self, expr):
        return self._node(ast.parse(expr, mode="eval").body)
    def _node(self, n):
        if isinstance(n, ast.Constant): return n.value
        if isinstance(n, ast.Name):
            if n.id in ("True","False"): return n.id == "True"
            return self.vars[n.id]
        if isinstance(n, ast.BinOp):
            l, r = self._node(n.left), self._node(n.right)
            return {ast.Add: lambda: l+r, ast.Sub: lambda: l-r, ast.Mult: lambda: l*r,
                    ast.Div: lambda: l/r, ast.Pow: lambda: l**r,
                    ast.Mod: lambda: l % r}[type(n.op)]()
        if isinstance(n, ast.UnaryOp):
            v = self._node(n.operand)
            return -v if isinstance(n.op, ast.USub) else z3.Not(v)
        if isinstance(n, ast.BoolOp):
            vals = [self._node(v) for v in n.values]
            return z3.And(*vals) if isinstance(n.op, ast.And) else z3.Or(*vals)
        if isinstance(n, ast.Compare):
            l = self._node(n.left); out = []
            for op, comp in zip(n.ops, n.comparators):
                r = self._node(comp)
                out.append({ast.Lt: l<r, ast.LtE: l<=r, ast.Gt: l>r, ast.GtE: l>=r,
                            ast.Eq: l==r, ast.NotEq: l!=r}[type(op)])
                l = r
            return z3.And(*out) if len(out) > 1 else out[0]
        if isinstance(n, ast.Call) and n.func.id == "implies":
            return z3.Implies(self._node(n.args[0]), self._node(n.args[1]))
        if isinstance(n, ast.Call) and n.func.id == "iff":
            return self._node(n.args[0]) == self._node(n.args[1])
        raise ValueError(f"unsupported expression: {ast.dump(n)}")

# ---------- premise audit (anti-theater) ----------
# Lean/Z3 prove entailment, not empirical truth. The audit prices the
# premises a conclusion actually rests on, so proof strength can never
# launder weak evidence into a strong-sounding verdict.
EVIDENCE_REQUIRED = ("source", "observed_at", "scope", "method")
FORMALIZATION_REQUIRED = ("scope", "time_window", "back_translation")

def _entails(enc, premise_exprs, conclusion_expr):
    """Returns (status, countermodel): status in proved|not_entailed|unknown|contradictory."""
    s = z3.Solver()
    for e in premise_exprs:
        s.add(enc.enc(e))
    if s.check() == z3.unsat:
        return "contradictory", None
    s.add(z3.Not(enc.enc(conclusion_expr)))
    res = s.check()
    if res == z3.unsat:
        return "proved", None
    if res == z3.sat:
        m = s.model()
        return "not_entailed", {str(d): str(m[d]) for d in m.decls()}
    return "unknown", None

def _is_definition_expr(expr):
    """A definition may only stipulate equality/iff. Inequalities,
    implications, or bounds smuggle an empirical claim in for free."""
    def ok(n):
        if isinstance(n, ast.BoolOp) and isinstance(n.op, ast.And):
            return all(ok(v) for v in n.values)
        if isinstance(n, ast.Compare):
            return all(isinstance(op, ast.Eq) for op in n.ops)
        if isinstance(n, ast.Call) and getattr(n.func, "id", "") == "iff":
            return True
        return False
    try:
        return ok(ast.parse(expr, mode="eval").body)
    except SyntaxError:
        return False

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

def _grade_premise(p, claim):
    """Grade one premise A (sound) .. F (carries unverified empirical risk)."""
    kind = p.get("kind", "assumption")
    issues = []
    if kind == "definition":
        if not _is_definition_expr(p["expr"]):
            issues.append("definition_smuggling: non-equality premise tagged definition")
            return "F", issues
        return "A", issues
    if kind == "assumption":
        return "F", ["assumption: no evidence supplied"]
    if kind in ("evidence", "measurement", "estimate", "policy"):
        for f in EVIDENCE_REQUIRED:
            if not p.get(f):
                issues.append(f"missing {f}")
        if not (p.get("source_url") or p.get("source_id")):
            issues.append("missing source locator (source_url/source_id)")
        conf = p.get("confidence")
        if not isinstance(conf, (int, float)) or not 0 <= conf <= 1:
            issues.append("missing/invalid confidence (0..1)")
        elif conf < claim.get("min_confidence", 0.8):
            issues.append(f"confidence {conf} below gate {claim.get('min_confidence', 0.8)}")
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

def audit_premises(claim, logic_status):
    """Ablation-test which premises are load-bearing, grade them, and
    decide whether the claim is empirically decision-ready. A redundant
    weak premise does not downgrade; a load-bearing one always does."""
    enc = Encoder(claim.get("variables", {}))
    premises = claim.get("premises", [])
    rows = []
    for i, p in enumerate(premises):
        grade, issues = _grade_premise(p, claim)
        load_bearing = None
        if logic_status == "proved":
            rest = [q["expr"] for j, q in enumerate(premises) if j != i]
            load_bearing = _entails(enc, rest, claim["conclusion"])[0] != "proved"
        rows.append({"id": p.get("id", f"p{i}"), "kind": p.get("kind", "assumption"),
                     "grade": grade, "issues": issues, "load_bearing": load_bearing})
    lb = [r for r in rows if r["load_bearing"]]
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

# ---------- proof-step checker ----------
def check_proof(claim):
    """Steps: {id, expr, rule, from:[ids], source?}
    Rules: premise, modus_ponens, and_intro, and_elim_l/r, or_intro_l/r,
    arith (Z3: cited steps |= expr), evidence (tagged assumption)."""
    enc = Encoder(claim.get("variables", {}))
    known = {}
    for p in claim.get("premises", []):
        known[p["id"]] = p["expr"]
    results = []
    for step in claim.get("proof", []):
        rule, expr, frm = step["rule"], step["expr"], step.get("from", [])
        ok, why = False, ""
        try:
            if rule in ("premise", "evidence"):
                if rule == "evidence" and not step.get("source"):
                    ok, why = False, "evidence step without source — rejected (anti-theater)"
                else:
                    ok, why = True, "assumed (" + step.get("source", "hypothesis") + ")"
            elif rule == "modus_ponens" and len(frm) == 2:
                s = z3.Solver(); s.add(enc.enc(known[frm[0]]), enc.enc(known[frm[1]]),
                                        z3.Not(enc.enc(expr)))
                ok, why = s.check() == z3.unsat, "MP checked by SMT"
            elif rule in ("and_intro","and_elim_l","and_elim_r","or_intro_l","or_intro_r","arith"):
                s = z3.Solver()
                for f in frm: s.add(enc.enc(known[f]))
                s.add(z3.Not(enc.enc(expr)))
                ok, why = s.check() == z3.unsat, f"{rule} checked by SMT"
            else:
                why = f"unknown/malformed rule {rule}"
        except Exception as e:
            why = f"error: {e}"
        results.append({"step": step["id"], "expr": expr, "rule": rule, "ok": ok, "why": why})
        if ok: known[step["id"]] = expr
    goal = claim["conclusion"]
    proved = any(r["ok"] and r["expr"] == goal for r in results)
    return {"id": claim["id"], "steps": results,
            "verdict": "PROOF VALID" if proved and all(r["ok"] for r in results)
                       else "PROOF INCOMPLETE/INVALID"}

# ---------- process checker ----------
def check_process(proc):
    states = proc["states"]; trans = proc["transitions"]
    adj = {}
    for t in trans: adj.setdefault(t["from"], []).append(t)
    # BFS reachability from initial
    seen, stack = set(), [proc["initial"]]
    while stack:
        s = stack.pop()
        if s in seen: continue
        seen.add(s)
        for t in adj.get(s, []): stack.append(t["to"])
    unreachable = [s for s in states if s not in seen]
    deadlocks = [s for s in seen if s not in adj and s not in proc.get("terminal", [])]
    # invariant / safety: evaluate python exprs over state props
    violations = []
    for s in seen:
        props = dict(states[s]); props["state"] = s
        for inv in proc.get("invariants", []):
            if not eval(inv["expr"], {"__builtins__": {}}, props):
                violations.append({"state": s, "invariant": inv["id"], "expr": inv["expr"]})
    # transition guards/effects: check declared postconditions hold in target
    for t in trans:
        if "ensures" in t:
            props = dict(states[t["to"]]); props["state"] = t["to"]
            if not eval(t["ensures"], {"__builtins__": {}}, props):
                violations.append({"transition": f"{t['from']}->{t['to']}",
                                   "ensures_failed": t["ensures"]})
    return {"process": proc["id"], "reachable": sorted(seen),
            "unreachable": unreachable, "deadlocks": deadlocks,
            "violations": violations,
            "verdict": "PROCESS VERIFIED" if not (unreachable or deadlocks or violations)
                       else "PROCESS ISSUES FOUND"}

# ---------- Lean encoder ----------
LEAN_TYPE = {"Real": "ℝ", "Int": "ℤ", "Bool": "Prop"}
def to_lean_expr(expr):
    """AST-based DSL -> Lean 4 expression translation."""
    def node(n):
        if isinstance(n, ast.Constant):
            return "True" if n.value is True else "False" if n.value is False else repr(n.value)
        if isinstance(n, ast.Name): return n.id
        if isinstance(n, ast.BinOp):
            op = {ast.Add:"+",ast.Sub:"-",ast.Mult:"*",ast.Div:"/",ast.Pow:"^",ast.Mod:"%"}[type(n.op)]
            return f"({node(n.left)} {op} {node(n.right)})"
        if isinstance(n, ast.UnaryOp):
            return f"(-{node(n.operand)})" if isinstance(n.op, ast.USub) else f"(¬{node(n.operand)})"
        if isinstance(n, ast.BoolOp):
            op = " ∧ " if isinstance(n.op, ast.And) else " ∨ "
            return "(" + op.join(node(v) for v in n.values) + ")"
        if isinstance(n, ast.Compare):
            parts, l = [], n.left
            for op, comp in zip(n.ops, n.comparators):
                sym = {ast.Lt:"<",ast.LtE:"≤",ast.Gt:">",ast.GtE:"≥",ast.Eq:"=",ast.NotEq:"≠"}[type(op)]
                parts.append(f"({node(l)} {sym} {node(comp)})"); l = comp
            return " ∧ ".join(parts)
        if isinstance(n, ast.Call) and n.func.id == "implies":
            return f"({node(n.args[0])} → {node(n.args[1])})"
        if isinstance(n, ast.Call) and n.func.id == "iff":
            return f"({node(n.args[0])} ↔ {node(n.args[1])})"
        raise ValueError(f"unsupported: {ast.dump(n)}")
    return node(ast.parse(expr, mode="eval").body)
def encode_lean(doc):
    lines = ["-- Generated by proof_verifier.py — premises are hypotheses, NEVER axioms.",
             "-- Lean proves premises -> conclusion only; empirical truth lives in the premise audit.",
             "-- #print axioms after each theorem exposes any hidden axiom/sorry.",
             "import Mathlib.Tactic.Linarith", "import Mathlib.Tactic.NormNum", "import Mathlib.Basic.Real.Basic", "import Mathlib.Tactic.Tauto", "import Mathlib.Tactic.GCongr", "set_option linter.unreachableTactic false",
             "set_option linter.unusedTactic false", ""]
    for claim in doc.get("claims", []):
        result = check_claim(claim)
        verdict = result["verdict"]
        lines.append(f"-- Claim: {claim['id']}: {str(claim.get('statement','')).replace(chr(10),' ')}")
        lines.append(f"-- Z3 verdict: {verdict}")
        lines.append(f"-- Empirical status: {result['empirical_status']}"
                     f" | decision_ready={result['decision_ready']}"
                     f" | load-bearing: {result['premise_audit']['load_bearing']}")
        vs = claim.get("variables", {})
        binders = " ".join(f"({v} : {LEAN_TYPE[t]})" for v, t in vs.items())
        audit_rows = {r["id"]: r for r in result["premise_audit"]["premises"]}
        for prem in claim.get("premises", []):
            if prem.get("kind") != "definition":
                row = audit_rows.get(prem.get("id"), {})
                lines.append(f"-- premise {prem.get('id')} [{prem.get('kind')}, grade {row.get('grade')},"
                             f" load_bearing={row.get('load_bearing')}]"
                             f" ({str(prem.get('source','unsourced')).replace(chr(10),' ')}): {prem['expr']}")
                for issue in row.get("issues", []):
                    lines.append(f"--   audit issue: {issue}")
        hyps = " → ".join(f"({to_lean_expr(prem['expr'])})" for prem in claim.get("premises", []))
        goal = to_lean_expr(claim["conclusion"])
        stmt = f"{hyps} → {goal}" if hyps else goal
        if verdict.startswith("PROVED"):
            n = len(claim.get("premises", []))
            intros = " ".join(f"h{i+1}" for i in range(n))
            lines.append(f"theorem {claim['id']} {binders} : {stmt} := by")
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
            lines.append(f"#print axioms {claim['id']}")
        else:
            cm = check_claim(claim).get("countermodel", {})
            lines.append(f"-- NOT ENTAILED. Countermodel: {cm}")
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
    doc = json.load(open(a.file))
    if a.cmd == "encode":
        lean = encode_lean(doc)
        if a.out: open(a.out, "w").write(lean)
        print(lean); return
    if a.cmd == "process":
        print(json.dumps(check_process(doc), indent=1)); return
    results = []
    for claim in doc.get("claims", []):
        r = check_claim(claim)
        if claim.get("proof"):
            r["proof_check"] = check_proof(claim)
        results.append(r)
    if a.json:
        print(json.dumps(results))
    else:
        for r in results:
            print(json.dumps(r, indent=1))

if __name__ == "__main__":
    main()
