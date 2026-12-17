#!/usr/bin/env python3
"""Regression controls: cheats that once passed the verifier must not.
Needs Z3 only, no Lean toolchain."""
import contextlib, io, json, os, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from proof_verifier import check_claim, check_process, check_proof, claim_problems, encode_lean, to_lean_expr

results = []
def check(name, fn):
    try:
        ok, detail = bool(fn()), ""
    except Exception as e:
        ok, detail = False, f"{type(e).__name__}: {e}"
    results.append(ok); print(f"{'PASS' if ok else 'FAIL'}  {name}  {detail}")

def claim(premises, conclusion="x > 5", variables=None, **extra):
    return {"id": "t", "statement": "t", "variables": variables or {"x": "Real"},
            "premises": premises, "conclusion": conclusion, **extra}
def prem(id, expr, kind="assumption", **extra):
    return {"id": id, "expr": expr, "kind": kind, **extra}
def ready(*a, **k): return check_claim(claim(*a, **k))["decision_ready"]
def status(*a, **k): return check_claim(claim(*a, **k))["logic_status"]

FORMAL = {"scope": "s", "time_window": "w", "back_translation": "b"}
GOOD = dict(kind="evidence", source="s", source_url="https://example.com", observed_at="2026-12-15",
            scope="s", method="m", confidence=0.95)

# --- premises ---
check("duplicate assumption is not decision-ready", lambda:
      check_claim(claim([prem("a", "x > 10"), prem("b", "x > 10")]))["empirical_status"] == "ASSUMPTION_DEPENDENT")
check("two overlapping assumptions are not decision-ready", lambda: not ready([prem("a", "x > 10"), prem("b", "x > 11")]))
check("sound evidence beside duplicate assumptions stays ready", lambda: ready(
      [prem("ev", "x > 10", **GOOD), prem("a", "x > 10"), prem("b", "x > 10")], formalization=FORMAL))
check("definition cannot assert a fact through iff(.., True)", lambda: not ready([prem("a", "iff(x >= 10, True)", "definition")]))
check("definition cannot assert a fact through == True", lambda: not ready([prem("a", "(x >= 10) == True", "definition")]))
check("definition cannot pin a number", lambda: not ready([prem("a", "x == 10", "definition")]))
check("definition cannot hide a pinned number", lambda: not ready(
      [prem("a", "x == 10 + 0*y", "definition")], variables={"x": "Real", "y": "Real"}))
check("a variable cannot be defined twice", lambda: not ready(
      [prem("a", "x == y", "definition"), prem("b", "x == 20 - y", "definition")], variables={"x": "Real", "y": "Real"}))
check("definitions cannot be circular", lambda: not ready(
      [prem("a", "x == y + 1", "definition"), prem("b", "y == 20 - x", "definition")], variables={"x": "Real", "y": "Real"}))
check("a real definition still works", lambda: ready(
      [prem("a", "x == y * y + 6", "definition")], variables={"x": "Real", "y": "Real"}))
check("a claim cannot lower its own confidence gate", lambda: not ready(
      [prem("ev", "x > 10", **{**GOOD, "confidence": 0.1})], formalization=FORMAL, min_confidence=0))
check("conditional math cannot assume its conclusion", lambda: not ready([prem("a", "x > 5")], claim_type="conditional_math"))
check("nor assume it in other words", lambda: not any(
      ready([prem("a", e)], claim_type="conditional_math") for e in ("5 < x", "x > 5 and True", "not (x <= 5)")))
check("future evidence is not evidence", lambda: not ready(
      [prem("ev", "x > 10", **{**GOOD, "observed_at": "2999-01-01"})], formalization=FORMAL))

# --- proof steps ---
def steps(proof, premises=()): return check_proof(claim(list(premises), proof=proof))["verdict"]
check("a proof cannot assume its goal", lambda: steps([dict(id="s", expr="x > 5", rule="premise")]) != "PROOF VALID")
check("a proof cannot cite undeclared evidence", lambda:
      steps([dict(id="s", expr="x > 5", rule="evidence", source="trust me")]) != "PROOF VALID")
check("a proof from a declared premise is valid", lambda: steps(
      [dict(id="s1", expr="x > 10", rule="premise"), dict(id="s2", expr="x > 5", rule="arith", **{"from": ["s1"]})],
      [prem("a", "x > 10")]) == "PROOF VALID")

# --- expressions ---
check("unary plus", lambda: status([prem("a", "x > 10")], "+x > 5") == "proved" and "¬" not in to_lean_expr("+x > 5"))
check("flag == True", lambda: status([prem("a", "p == True")], "p", {"p": "Bool"}) == "proved")
check("constants are exact decimals", lambda: status([], "0.1 + 0.2 == 0.3") == "proved")
check("not over a chained comparison keeps its brackets in Lean", lambda:
      to_lean_expr("not (1 < x < 5)") == "(¬((1 < x) ∧ (x < 5)))")
check("literal arithmetic is over the reals in Lean, not Float", lambda: to_lean_expr("0.1 + 0.2 == 0.3") == "(((0.1 + 0.2) : ℝ) = 0.3)")
check("no digit of a literal is lost", lambda: status([], "1 == 1.00000000000000000001") == "not_entailed"
      and status([prem("a", "x == 0.30000000000000000001")], "x == 0.3") == "not_entailed"
      and to_lean_expr("x > 0.30000000000000000001") == "(x > 0.30000000000000000001)")
check("a proof step cannot restate a premise with another literal", lambda: [check_proof(claim(
      [prem("a", e)], "x == 1.0", proof=[dict(id="s", expr="x == 1.0", rule="premise")]))["verdict"] == "PROOF VALID"
      for e in ("x == 1.0", "x == 1.00000000000000000001")] == [True, False])
check("only plain decimals are numbers", lambda: all(
      status([], f"x == x + 0 * {n}") == "malformed" for n in ("1e-7", "1_000", "0x10", ".5", "5.", "1j", "'1'")))
NM = {"n": "Int", "m": "Int", "r": "Real", "p": "Bool"}
def bad(*exprs): return [e for e in exprs if status([], e, NM) != "malformed"] == []
check("whole numbers do not divide", lambda: bad("n / 2 == 0", "1 / n == 0", "n / m == 1", "r == n / 2", "n / (4/2) == 1"))
check("whole numbers do not mix with reals", lambda: bad(
      "r > n", "n * r > 0", "n >= 1/2", "(1/2) * n == 1", "n > 0.5", "n == 4/2", "n == 2.0"))
check("% takes a whole number and a positive whole literal", lambda: bad(
      "n % -3 == 2", "n % 0 == 0", "n % m == 0", "7 % 3 == 1", "r % 2 == 0", "n % (1+1) == 0", "n % 2.0 == 0")
      and status([prem("a", "n == -7")], "n % 3 == 2", NM) == "proved")
check("an exponent is a bare whole literal", lambda: bad(
      "r ** (3/2*2) == r", "r ** (1-2+2) == r", "r ** 2.0 == r", "r ** -1 == r", "r ** True == r", "r ** 65 == r", "r ** n == r")
      and status([prem("a", "r == 3")], "r ** 2 == 9 and 2 ** 3 == 8 and r ** 0 == 1", NM) == "proved")
check("true/false literals stay true/false in Lean", lambda: to_lean_expr("True == True") == "(True = True)"
      and to_lean_expr("(1 < 2) == (2 < 3)") == "(((1 : ℝ) < 2) = ((2 : ℝ) < 3))")
check("a Lean keyword is a usable name", lambda: "(«at» : ℝ)" in encode_lean(
      {"claims": [claim([prem("a", "at > 10")], "at > 5", {"at": "Real"})]}) and to_lean_expr("at > 5") == "(«at» > 5)")
check("a variable cannot take the name of a Python literal", lambda: status([], "x == x", {"x": "Real", "True": "Bool"}) == "malformed")
check("a file can only expect proved or not_entailed", lambda: all(
      claim_problems({"id": "t", "expect": {"logic": l, "decision_ready": d}}, {"logic_status": l, "decision_ready": d})
      for l, d in (("unknown", False), ("contradictory", False), ("malformed", False), ("proved", 1))))
check("a malformed claim is reported, not a crash", lambda: all(
      check_claim(c)["logic_status"] == "malformed" and not check_claim(c)["decision_ready"] for c in
      [claim([], "nope > 1"), claim([], "x >"), claim([], "x"), claim([], "x ** y > 0"),
       claim([prem("a", "x > 1"), prem("a", "x > 2")]), {"id": "t"}]))
def injected():
    try: encode_lean({"claims": [claim([], "x == x", id="a : True := trivial\naxiom b")]})
    except ValueError: return True
check("a claim id cannot inject Lean code", injected)
check("a source cannot inject Lean code", lambda: "\raxiom" not in encode_lean(
      {"claims": [claim([prem("a", "x > 10", source="s\raxiom b : False")])]}))

# --- processes ---
def proc(**k):
    return check_process({"id": "p", "initial": "a", "states": {"a": {"ok": True}}, "transitions": [],
                          "terminal": ["a"], "invariants": [{"id": "i", "expr": "ok == True"}], **k})["verdict"]
VERIFIED = "PROCESS VERIFIED"
check("a sound process is verified", lambda: proc() == VERIFIED)
check("no invariants is not verified", lambda: proc(invariants=[]) != VERIFIED)
check("an invariant about nothing is not verified", lambda: proc(invariants=[{"id": "i", "expr": "1 < 2"}]) != VERIFIED)
check("an undeclared state is reported", lambda: proc(transitions=[{"from": "a", "to": "zz"}]) != VERIFIED)
check("an undeclared initial state is reported", lambda: proc(initial="zz") != VERIFIED)
def no_code_runs():
    with tempfile.TemporaryDirectory() as d:
        mark = os.path.join(d, "ran")
        evil = ("[c for c in ().__class__.__base__.__subclasses__() if c.__name__ == '_wrap_close'][0]"
                f".__init__.__globals__['mkdir']({mark!r}) == None")
        seen = [proc(invariants=[{"id": "i", "expr": evil}]),
                proc(transitions=[{"from": "a", "to": "a", "ensures": evil}])]
        return VERIFIED not in seen and not os.path.exists(mark)
check("process expressions cannot run code", no_code_runs)

# --- what the Lean kernel says about axioms ---
from verify_loop import lean_output_bugs, lean_code
GEN, HAND = "core/proof-verifier/examples/reel_claims.lean", "core/proof-verifier/faithfulness.lean"
def says(path, name, axioms): return lean_output_bugs(path, f"'{name}' depends on axioms: [{axioms}]\n")
check("Lean's own axioms are allowed", lambda: says(GEN, "t", "propext, Classical.choice, Quot.sound") == []
      and lean_output_bugs(GEN, "'t' does not depend on any axioms\n") == [])
check("sorryAx under a theorem is a bug", lambda: says(GEN, "t", "propext, sorryAx"))
check("sorryAx under a refuted claim's obligation is expected", lambda: says(GEN, "t_obligation", "sorryAx") == [])
check("an obligation may not add other axioms", lambda: says(GEN, "t_obligation", "sorryAx, cheat"))
check("sorryAx in a handwritten proof is a bug", lambda: says(HAND, "t_obligation", "sorryAx"))
check("an empty axiom list is clean", lambda: says(HAND, "t", "") == [])
check("a name with a prime is read", lambda: says(HAND, "t'", "sorryAx"))
check("comment markers inside a line comment hide nothing", lambda: "sorry" in lean_code("-- /-\ntheorem t : False := sorry\n-- -/\n"))
check("an extra axiom in a wrapped list is a bug", lambda: "cheat" in says(GEN, "t", "propext,\n Classical.choice,\n cheat")[0])

# --- the gate, on a copy of this repo, with Lean and the sub-scripts assumed to pass ---
GATE = r"""
import sys
sys.path.insert(0, sys.argv[1])
import verify_loop as L
L.lean_audit = lambda p: (True, "")
class OK: returncode = 0; stdout = stderr = ""
L.subprocess.run = lambda *a, **k: OK()
sys.argv = ["verify_loop.py"]
sys.exit(L.main())
"""
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
SCANNER = "instances/content-validity/format-arbitrage-scanner"
def gate(edit=None):
    with tempfile.TemporaryDirectory() as d:
        repo = os.path.join(d, "r")
        shutil.copytree(REPO, repo, ignore=shutil.ignore_patterns(".git", ".lake", "__pycache__", "pylibs"))
        if edit: edit(repo)
        libs = os.pathsep.join(p for p in sys.path if p)
        r = subprocess.run([sys.executable, "-c", GATE, os.path.join(repo, "core", "proof-verifier")],
                           capture_output=True, text=True, encoding="utf-8",
                           env=dict(os.environ, PYTHONUTF8="1", PYTHONPATH=libs.replace(HERE, "")))
        return r.returncode, r.stdout + r.stderr
def blocked(edit, why):
    code, out = gate(edit)
    return code == 1 and why in out
def rewrite(path, fn):
    def edit(repo):
        p = os.path.join(repo, path)
        with open(p, encoding="utf-8") as f: text = fn(f.read())
        with open(p, "w", encoding="utf-8") as f: f.write(text)
    return edit
def every_claim(**change):
    def fn(text):
        doc = json.loads(text)
        for c in doc["claims"]: c.update(change)
        return json.dumps(doc)
    return fn
def drop_expect(text):
    doc = json.loads(text); doc["claims"][0].pop("expect", None); return json.dumps(doc)
check("gate passes the repo as committed", lambda: gate()[0] == 0)
check("gate fails when claims stop holding", lambda: blocked(
      rewrite(f"{SCANNER}/methodology_claims.json", every_claim(conclusion="1 > 2")), "expected"))
check("gate fails on a claim with no expected result", lambda: blocked(
      rewrite(f"{SCANNER}/platform_model_claims.json", drop_expect), "no expected result"))
check("gate fails on a claim file that never reaches Lean", lambda: blocked(
      lambda repo: shutil.copy(os.path.join(repo, SCANNER, "platform_model_claims.json"), os.path.join(repo, "extra.json")),
      "no Lean file"))
check("gate fails on another version of Z3", lambda: blocked(
      rewrite("core/proof-verifier/requirements.txt", lambda t: "z3-solver==1.2.3.4\n"), "Z3"))
check("gate fails on an axiom in any Lean file", lambda: blocked(
      rewrite(f"{SCANNER}/platform-model.lean", lambda t: t + "\naxiom cheat : False\n"), "axiom"))
check("gate fails on a Lean file that no longer matches its claims", lambda: blocked(
      rewrite(f"{SCANNER}/platform-model.lean", lambda t: t.replace("0.5", "0.6", 1)), "stale"))
check("gate fails on a Lean file nobody registered", lambda: blocked(
      lambda repo: open(os.path.join(repo, "extra.lean"), "w").close(), "not registered"))

print(f"\n{sum(results)}/{len(results)} passed")
sys.exit(0 if all(results) else 1)
