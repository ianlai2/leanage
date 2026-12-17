# Agentic Verification Process (generalized)

Domain-agnostic core extracted from the content-validity workflow
(2026-12-15). Nothing here knows about Instagram, scanners, or RPM.
Any agent workflow that makes claims or follows a process can plug in.

## The loop (mandatory, domain-independent)
prove -> hunt bugs -> fix bugs -> reprove -> gate
PASS only when proofs check AND zero bugs in the same iteration.
Any fix forces full reprove. Gate theorems proved in faithfulness.lean:
gate_pass_implies_clean, fix_forces_reprove.

## Layers
1. Claim layer: structured claim JSON (variables, tagged premises
   definition/evidence/assumption with provenance records, conclusion)
   -> Z3 entailment + countermodels -> Lean 4 encoding, kernel-checked.
   Empirical premises are theorem hypotheses, NEVER axioms; refuted
   claims become sorry obligations, never asserted theorems.
1b. Premise audit (ANTI-THEATER.md): logic verdict and empirical verdict
   are separate. Load-bearing premises (ablation-tested) are graded on
   provenance/freshness/confidence/precision; decision_ready requires
   both verdicts. Calibration (calibration.py) scores pre-registered
   claims against outcomes — false-pass rate is the real error rate.
2. Process layer: state machines (states, transitions, invariants,
   safety, reachability, deadlock) checked by proof_verifier.py process.
3. Encoder faithfulness: proved by induction (faithfulness.lean) for a model
   of the encoder with reals and propositions. The Python encoder itself, and
   `Int`, `**` and `%`, rest on conformance tests: random expressions that
   Python, Z3 and Lean must read alike.
4. Hunt layer: tamper controls (false theorem must be rejected),
   negative controls, invariant violation injection.
5. Gate: server/CLI computed, never self-reported by the agent being
   verified. Separation: verifier cannot edit the artifact it verifies.

## Domain adapter contract
A domain plugs in by supplying:
- claim sets (JSON) for its assertions
- process models (JSON) for its workflows
- hunt tests (domain invariants, tamper cases)
- evidence records for premises (source+locator, observed_at, scope,
  method, confidence, expiry — see ANTI-THEATER.md)
Everything else — encoder, checker, loop, gate — is shared.

## What generalization does NOT give you
- Empirical truth: priors/benchmarks remain assumptions in any domain.
- Optimality: proved = internally consistent + dominance-preserving,
  not "best possible move" (countermodels exist whenever outcomes
  depend on unmeasured facts).
- Judgment: choosing what to claim, weights, thresholds stays human.

## Instances
- Content validity workflow: scanner math, platform/topic models,
  reel claims, audit process (first instance, fully wired).
- Next candidates: trading/risk rules, agent tool-use policies,
  deployment pipelines, research claim checking.
