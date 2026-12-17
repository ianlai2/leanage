# Proof verifier — claim & process verification

Translator/encoder + math-proof checker for content claims and processes.

## Layers
1. **Encoder** (`encode`): structured claim JSON -> Lean 4 source.
   Empirical premises are theorem hypotheses, never `axiom`s — Lean
   proves premises -> conclusion only. `#print axioms` after each
   theorem exposes any hidden axiom/sorry.
1b. **Premise audit** (`../ANTI-THEATER.md`): ablation finds the
   load-bearing premises; each is graded on provenance completeness,
   freshness, confidence, false precision. Logic verdict and empirical
   verdict are separate; `decision_ready` needs both. Weak-premise
   claims are CONDITIONAL ONLY however clean the proof.
2. **Checker** (`check`): Z3 SMT entailment (premises |= conclusion) with
   concrete countermodels when a claim does not follow; natural-deduction
   proof-step checking (modus ponens, and/or rules, arithmetic steps).
   Contradictory premises are flagged (ex falso protection).
3. **Process checker** (`process`): state machines with invariants,
   safety properties, transition postconditions, reachability, deadlocks.
   Its expressions are read, never executed. A process with no invariants,
   or one that mentions no state property, is not verified.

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
  "expect": {"logic": "not_entailed", "decision_ready": false},
  "proof": [{"id":"s1","expr":"...","rule":"modus_ponens","from":["a","b"]}]
}]}
```
`expect` is the result the file commits to. The gate fails on any other
result, and on a claim without one. Proof steps may use `premise`/`evidence`
(restating a declared premise) and `assume` (a hypothesis; a goal that rests
on one is not proved).

Expressions use `+ - * / ** %`, comparisons, `and`/`or`/`not`, `implies(a,b)`
and `iff(a,b)`. Z3 and Lean must read each one alike, so a claim is malformed if
it does any of these:
- mixes `Int` with `Real`, or divides an `Int` (declare the variable `Real`).
  A number with a decimal point or a `/` is Real, whatever its value;
- uses an exponent other than a bare whole literal from 0 to 64;
- uses `%` other than as an `Int` expression `%` a positive whole literal;
- writes a number as anything but a plain decimal (`0.25`, not `.25` or `1e-7`).

Premise kinds: `definition` (names one new variable by an expression over
others — bounds and pinned values tagged definition grade F), `evidence`/`measurement`/`estimate`/`policy`
(need source+locator, observed_at, scope, method, confidence;
estimates need uncertainty/intervals), `assumption` (load-bearing
assumption = CONDITIONAL ONLY). `claim_type: conditional_math` marks
pure math with explicit hypotheses.

## Run
    python3 -m pip install -r requirements.txt   # unless vendored in pylibs/
    python3 proof_verifier.py check examples/reel_claims.json
    python3 proof_verifier.py encode examples/reel_claims.json --out claims.lean
    python3 proof_verifier.py process examples/audit_process.json

`check` exits 1 on a malformed claim or a missed `expect`; `process` exits 1
unless the process is verified.

Z3 may be vendored in `pylibs/` (not committed). Either way the gate fails
unless it is the version that `requirements.txt` pins.

Lean setup, once per machine: install elan (https://github.com/leanprover/elan),
then fetch the pinned Lean 4.37.0 and the prebuilt Mathlib v4.37.0 (several GB):
    export PATH="$HOME/.elan/bin:$PATH"
    cd lean-project && lake exe cache get
On Windows, clone to a short path: Mathlib's own paths are long. Check one
generated file by hand with `lake env lean ../examples/reel_claims.lean`.

Encoder emits real tactic proofs (grind/omega/norm_num/nlinarith/linarith)
for Z3-proved claims; refuted claims are emitted as `sorry` obligations
with the countermodel in comments — never as proved theorems.

## What proof can and cannot do here
It proves conclusions *from premises* and refutes non-sequiturs with
countermodels. It cannot make an empirical premise true — so it refuses
to call weak premises strong: every verdict carries logic_status,
empirical_status, decision_ready, and the per-premise audit. Accuracy
is measured against outcomes with calibration.py (Brier, interval
coverage, false-pass rate), not asserted from proof count.

## The loop (mandatory process)
prove math -> hunt bugs -> fix bugs -> reprove -> gate.
PASS only when proofs check AND bug hunt finds zero bugs in the same
iteration; any fix resets proved=false and forces a full reprove.
Claims their file expects to be refuted are findings, not bugs. Run:
`python3 verify_loop.py` (exit 0 = PASS). It finds every claim set, process
model and Lean file in the repo; a Lean file must be registered at the top of
verify_loop.py, hold no axioms and match the claims it was generated from, and
every claim file must have one. Lean
itself lists the axioms of every declaration, so a comment trick that hides an
`axiom` or a `sorry` from a source scan does not pass. That list is made inside
the file's own Lean run, so a file written to cheat can still forge it: read any
new handwritten Lean file yourself before you register it. A missing Lean
toolchain fails the gate. Loop safety proved in faithfulness.lean
(`gate_pass_implies_clean`, `fix_forces_reprove`) and modeled in
verify_loop_process.json (PROCESS VERIFIED).
