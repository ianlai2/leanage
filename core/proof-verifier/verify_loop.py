#!/usr/bin/env python3
"""
The verification loop — the process everything follows:

    prove math -> hunt bugs -> fix bugs -> reprove -> gate
         ^                                            |
         └──────────── bugs found ────────────────────┘
    PASS only when: all proofs check AND bug hunt finds zero bugs
    in the same iteration (a fix always forces a reprove).

Stages:
  PROVE   Every claim set in the repo gives exactly the results its file
          commits to ("expect"); every Lean file is registered, free of
          axioms, in step with the claims it was generated from, and accepted
          by the Lean kernel.
  HUNT    Negative controls & differential tests: tampered proof must
          be rejected, random-expression conformance, workflow tests,
          known cheats, process models. A refuted *claim* that its file
          expects to be refuted is a finding, not a bug; a bug is the system
          proving something false, rejecting something true, or mistranslating.
  FIX     Bugs are fixed in code (human/agent step), then this is rerun.
  REPROVE Full PROVE+HUNT rerun after any fix. No partial credit.
  GATE    PASS iff no bug was found in this run. A missing tool is a bug.

Usage: python3 verify_loop.py
Exit 0 = PASS, 1 = FAIL (bugs remain / proofs broken).
"""
import json, os, re, secrets, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
SCANNER = os.path.join(REPO, "instances", "content-validity", "format-arbitrage-scanner")
sys.path[:0] = [HERE, SCANNER]
from proof_verifier import check_claim, check_process, check_proof, claim_problems, encode_lean, z3

LEAN_ENV = dict(os.environ, PYTHONUTF8="1",
                PATH=os.path.expanduser(os.path.join("~", ".elan", "bin")) + os.pathsep + os.environ["PATH"])
PROJ = os.path.join(HERE, "lean-project")
SKIP_DIRS = {".git", ".lake", "pylibs", "__pycache__", ".worktrees"}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Every .lean file in the repo is one of these; an unregistered one fails the gate,
# and so does a claim file that no Lean file here is generated from.
GENERATED = {  # Lean file -> the claim file it is generated from (None: the scanner's own claims)
    "core/proof-verifier/examples/reel_claims.lean": "core/proof-verifier/examples/reel_claims.json",
    "instances/content-validity/format-arbitrage-scanner/platform-model.lean":
        "instances/content-validity/format-arbitrage-scanner/platform_model_claims.json",
    "instances/content-validity/format-arbitrage-scanner/methodology-claims.lean":
        "instances/content-validity/format-arbitrage-scanner/methodology_claims.json",
    "instances/content-validity/format-arbitrage-scanner/scanner-verification.lean": None}
HANDWRITTEN = {"core/proof-verifier/faithfulness.lean"}
LAKE_FILES = {"core/proof-verifier/lean-project/lakefile.lean", "core/proof-verifier/lean-project/ProofVerifier.lean"}

def lean_check(path):
    """Run the Lean kernel on one file: (accepted, output)."""
    lake = shutil.which("lake", path=LEAN_ENV["PATH"])
    if lake is None:
        return False, "`lake` is not installed (see README: install elan)"
    try:
        r = subprocess.run([lake, "env", "lean", path], cwd=PROJ, capture_output=True,
                           text=True, encoding="utf-8", env=LEAN_ENV, timeout=600)
    except subprocess.TimeoutExpired:
        return False, "Lean did not finish in 600 seconds (is the Mathlib cache installed? see README)"
    return r.returncode == 0, r.stdout + r.stderr

# Appended to a Lean file: Lean itself lists what every declaration rests on.
AXIOM_AUDIT = """
open Lean Elab Command in
run_cmd do
  for (name, _) in (← getEnv).constants.map₂.toList do
    logInfo s!"'{name}' depends on axioms: {(← liftCoreM (collectAxioms name)).toList}"
  logInfo "NONCE"
"""

def lean_audit(path):
    """lean_check, plus the axioms of every declaration. A source scan can be
    fooled by comment markers; the closing mark, new on each run, shows that
    the file did not stop Lean before the audit."""
    nonce = secrets.token_hex(16)
    with open(path, encoding="utf-8") as f: text = f.read()
    with tempfile.TemporaryDirectory() as d:
        copy = os.path.join(d, os.path.basename(path))
        with open(copy, "w", encoding="utf-8") as f: f.write(text + AXIOM_AUDIT.replace("NONCE", nonce))
        ok, out = lean_check(copy)
    if ok and nonce not in out: return False, "the axiom audit did not run to its end"
    return ok, out

def read(path):
    with open(os.path.join(REPO, path), encoding="utf-8") as f:
        return f.read()

def repo_files(suffix):
    for root, dirs, files in os.walk(REPO):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for f in sorted(files):
            if f.endswith(suffix):
                yield os.path.relpath(os.path.join(root, f), REPO).replace(os.sep, "/")

def documents(key):
    """Every JSON file in the repo that holds claims or a process model."""
    for path in repo_files(".json"):
        doc = json.loads(read(path))
        if isinstance(doc, dict) and key in doc:
            yield path, doc

def lean_code(text):
    """Lean source without its comments."""
    return re.sub(r"--[^\n]*|/-.*?-/", "", text, flags=re.S)

def lean_source_bugs(path):
    """What is wrong with a Lean file before the kernel sees it."""
    text = read(path); code = lean_code(text); bugs = []
    if re.search(r"\baxiom\b", code):
        bugs.append(f"{path}: axiom declaration (anti-theater violation)")
    if path in HANDWRITTEN:
        bugs += [f"{path}: `{w}` in a handwritten proof" for w in ("sorry", "admit", "native_decide")
                 if re.search(rf"\b{w}\b", code)]
    if path in GENERATED:
        lines = lambda t: [l.rstrip() for l in lean_code(t).splitlines() if l.strip()]
        if lines(text) != lines(encode_lean(generated_claims(path))):
            bugs.append(f"{path}: stale, its claims now encode differently")
    return bugs

def generated_claims(path):
    if GENERATED[path]: return json.loads(read(GENERATED[path]))
    import scanner, verify
    return {"claims": verify.scanner_claims(scanner.score_niches())}

def lean_output_bugs(path, out):
    """Axioms the kernel reports beyond Lean's own. A refuted claim's obligation
    is the one place `sorry` may show."""
    bugs = []
    for name, axioms in re.findall(r"'(.+?)' depends on axioms: \[([^\]]*)\]", out):
        extra = {a.strip() for a in axioms.split(",")} - STANDARD_AXIOMS - {""}
        if path in GENERATED and name.endswith("_obligation"): extra.discard("sorryAx")
        if extra: bugs.append(f"{path}: {name} rests on {', '.join(sorted(extra))}")
    return bugs

def z3_bugs():
    """The Z3 in use is the one the repo pins, wherever it was imported from."""
    with open(os.path.join(HERE, "requirements.txt"), encoding="utf-8") as f:
        want = re.search(r"z3-solver==(\S+)", f.read()).group(1)
    got = z3.get_full_version().split()[0]
    return [] if got == want else [f"Z3 is {got}, requirements.txt pins {want}"]

def stage_prove():
    bugs, notes = z3_bugs(), []
    for path, doc in documents("claims"):
        if path not in GENERATED.values(): bugs.append(f"{path}: no Lean file is generated from it (see GENERATED)")
        if not doc["claims"]: bugs.append(f"{path}: no claims")
        for claim in doc["claims"]:
            r = check_claim(claim)
            notes.append(f"{claim.get('id')}: {r['verdict']}")
            bugs += [f"{path}: {p}" for p in claim_problems(claim, r)]
            if claim.get("proof") and r["logic_status"] != "malformed":
                verdict = check_proof(claim)["verdict"]
                if verdict != "PROOF VALID": bugs.append(f"{path}: {claim['id']}: {verdict}")
    # the scanner's claims come from its current output, so they must simply hold
    scanner_lean = next(p for p, src in GENERATED.items() if src is None)
    for claim in generated_claims(scanner_lean)["claims"]:
        r = check_claim(claim)
        if r["logic_status"] != "proved": bugs.append(f"scanner {claim['id']}: {r['verdict']}")
    for path in repo_files(".lean"):
        if path in LAKE_FILES: continue
        if path not in GENERATED and path not in HANDWRITTEN:
            bugs.append(f"{path}: not registered in verify_loop.py, so nothing checks it"); continue
        found = lean_source_bugs(path)
        ok, out = lean_audit(os.path.join(REPO, path))
        if not ok:
            found.append(f"{path}: Lean check failed: {' '.join(out.split())[:300]}")
        found += lean_output_bugs(path, out)
        bugs += found
        notes.append(f"lean {path}: {'FAIL' if found else 'ok'}")
    return bugs, notes

def stage_hunt():
    bugs, notes = [], []
    for name, script in [
        ("workflow tests (incl. tamper control)", "test_workflow.py"),
        ("encoder conformance (random exprs)", "test_encoder_conformance.py"),
        ("anti-theater controls (premise audit, no axioms, calibration)", "test_anti_theater.py"),
        ("known cheats stay caught", "test_false_passes.py")]:
        r = subprocess.run([sys.executable, script], cwd=HERE, capture_output=True, text=True,
                           encoding="utf-8", env=LEAN_ENV, timeout=900)
        if r.returncode != 0:
            bugs.append(f"bug hunt failed: {name}")
        notes.append(f"{name}: {'ok' if r.returncode == 0 else 'BUGS'}")
    for path, doc in documents("transitions"):
        r = check_process(doc)
        if r["verdict"] != "PROCESS VERIFIED":
            bugs.append(f"process model failed: {path}")
        notes.append(f"process {path}: {r['verdict']}")
    return bugs, notes

def main():
    if hasattr(sys.stdout, "reconfigure"): sys.stdout.reconfigure(encoding="utf-8")
    bugs = []
    for title, stage in (("PROVE", stage_prove), ("HUNT BUGS", stage_hunt)):
        print(f"=== {title} ===")
        found, notes = stage()
        for n in notes: print("  " + n)
        bugs += found
    if not bugs:
        print("=== GATE: PASS (proofs ok, zero bugs) ===")
        return 0
    print(f"=== GATE: FAIL, {len(bugs)} bug(s): fix, then rerun everything ===")
    for b in bugs: print("  BUG: " + b)
    return 1

if __name__ == "__main__":
    sys.exit(main())
