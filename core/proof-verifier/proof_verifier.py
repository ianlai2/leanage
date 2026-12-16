#!/usr/bin/env python3
"""
Math-proof-based claim & process verifier.

Three layers:
1. ENCODER: structured claim/process JSON -> Lean 4 source (theorems,
   definitions, explicit axioms for evidence, proof obligations).
   Evidence is NEVER silently assumed: every empirical premise becomes a
   named `axiom` in Lean and a tagged assumption here, so a "proof" shows
   exactly what it rests on.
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
import argparse, ast, json, os, sys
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

# ---------- entailment + countermodel ----------
def check_claim(claim):
    enc = Encoder(claim.get("variables", {}))
    premises = claim.get("premises", [])          # [{expr, kind: definition|evidence|assumption, source}]
    s = z3.Solver()
    for p in premises:
        s.add(enc.enc(p["expr"]))
    concl = enc.enc(claim["conclusion"])
    s.push(); s.add(z3.Not(concl))
    res = s.check()
    out = {"id": claim["id"], "statement": claim.get("statement",""),
           "assumptions": [p for p in premises if p.get("kind") != "definition"]}
    if res == z3.unsat:
        out["verdict"] = "PROVED (from stated premises)"
    elif res == z3.sat:
        m = s.model()
        out["verdict"] = "NOT ENTAILED — countermodel exists"
        out["countermodel"] = {str(d): str(m[d]) for d in m.decls()}
    else:
        out["verdict"] = "UNKNOWN (solver timeout/undecided)"
    s.pop()
    # premise consistency: contradictory premises prove anything (ex falso)
    if s.check() == z3.unsat:
        out["verdict"] = "PREMISES CONTRADICTORY — proof vacuous"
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
                ok, why = True, "assumed (" + step.get("source","no source") + ")"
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
    lines = ["-- Generated by proof_verifier.py — evidence premises are explicit axioms.",
             "-- A theorem here is only as strong as its axioms. Check: lake env lean this_file.lean",
             "import Mathlib.Tactic.Linarith", "import Mathlib.Tactic.NormNum", "import Mathlib.Basic.Real.Basic", "import Mathlib.Tactic.Tauto", "import Mathlib.Tactic.GCongr", "set_option linter.unreachableTactic false",
             "set_option linter.unusedTactic false", ""]
    for claim in doc.get("claims", []):
        verdict = check_claim(claim)["verdict"]
        lines.append(f"-- Claim: {claim['id']}: {str(claim.get('statement','')).replace(chr(10),' ')}")
        lines.append(f"-- Z3 verdict: {verdict}")
        vs = claim.get("variables", {})
        binders = " ".join(f"({v} : {LEAN_TYPE[t]})" for v, t in vs.items())
        for prem in claim.get("premises", []):
            if prem.get("kind") in ("evidence", "assumption"):
                lines.append(f"-- {prem['kind']} ({str(prem.get('source','unsourced')).replace(chr(10),' ')}): {prem['expr']}")
                lines.append(f"axiom {claim['id']}_{prem['id']} {binders} : {to_lean_expr(prem['expr'])}")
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
        else:
            cm = check_claim(claim).get("countermodel", {})
            lines.append(f"-- NOT ENTAILED. Countermodel: {cm}")
            lines.append(f"-- No proof exists from these premises; statement kept as obligation:")
            lines.append(f"theorem {claim['id']}_obligation {binders} : {stmt} := by")
            lines.append("  sorry -- refuted by countermodel above; do not use")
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
