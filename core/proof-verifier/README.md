# Proof verifier — claim & process verification

Translator/encoder + math-proof checker for content claims and processes.

## Layers
1. **Encoder** (`encode`): structured claim JSON -> Lean 4 source.
   Empirical premises become named `axiom`s with sources — a theorem is
   only as strong as its axioms, and they are never hidden.
2. **Checker** (`check`): Z3 SMT entailment (premises |= conclusion) with
   concrete countermodels when a claim does not follow; natural-deduction
   proof-step checking (modus ponens, and/or rules, arithmetic steps).
   Contradictory premises are flagged (ex falso protection).
3. **Process checker** (`process`): state machines with invariants,
   safety properties, transition postconditions, reachability, deadlocks.

## Claim format
```json
{"claims": [{
  "id": "ad_slots_triple_rpm",
  "statement": "Placing ad slots every 30s at least doubles RPM",
  "variables": {"rpm": "Real", "cpm": "Real"},
  "premises": [
    {"id":"rpm_def","expr":"rpm == cpm * ads * 0.55","kind":"definition"},
    {"id":"cap","expr":"ads <= 1.2","kind":"evidence","source":"YouTube docs"}],
  "conclusion": "rpm >= 2 * base_rpm",
  "proof": [{"id":"s1","expr":"...","rule":"modus_ponens","from":["a","b"]}]
}]}
```
Premise kinds: `definition` (free), `evidence` (sourced empirical),
`assumption` (unsourced — flagged in every verdict).

## Run
    python3 proof_verifier.py check examples/reel_claims.json
    python3 proof_verifier.py encode examples/reel_claims.json --out claims.lean
    python3 proof_verifier.py process examples/audit_process.json

Z3 is vendored in `pylibs/`. Lean 4.37 + Mathlib installed 2026-12-15
(elan at ~/.elan, project in `lean-project/`). Check generated proofs:
    export PATH="$HOME/.elan/bin:$PATH"
    cd lean-project && lake env lean ../examples/reel_claims.lean
Encoder emits real tactic proofs (grind/omega/norm_num/nlinarith/linarith)
for Z3-proved claims; refuted claims are emitted as `sorry` obligations
with the countermodel in comments — never as proved theorems.

## What proof can and cannot do here
It proves conclusions *from premises* and refutes non-sequiturs with
countermodels. It cannot make an empirical premise true — that is what
the evidence/assumption tagging and source research are for. A claim
verdict is therefore always: PROVED-from-premises / NOT-ENTAILED
(countermodel) / premises contradictory, plus the assumption list.

## The loop (mandatory process)
prove math -> hunt bugs -> fix bugs -> reprove -> gate.
PASS only when proofs check AND bug hunt finds zero bugs in the same
iteration; any fix resets proved=false and forces a full reprove.
Refuted claims are findings, not bugs. Run: `python3 verify_loop.py`
(exit 0 = PASS). Loop safety proved in faithfulness.lean
(`gate_pass_implies_clean`, `fix_forces_reprove`) and modeled in
verify_loop_process.json (PROCESS VERIFIED).
