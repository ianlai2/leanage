# Anti-theater protocol

The critique: Lean proves arithmetic, not truth. Axioms carry all the
empirical risk behind impressive proofs. Correct — so the system is
built so proof strength can never launder weak premises.

## The separation (non-negotiable)

Every claim gets **two verdicts**, never one:

1. **Logic verdict** — Z3 entailment + Lean kernel: does the conclusion
   follow from the premises? This is all proof can ever say.
2. **Empirical verdict** — premise audit: are the premises the
   conclusion actually rests on true, current, and in-scope?

`decision_ready` requires both. A proved claim resting on an assumption
or incomplete evidence is labeled **CONDITIONAL ONLY** in every output,
including the generated Lean file header.

## Rules

1. **No axioms, ever.** Empirical premises enter Lean only as theorem
   hypotheses. The kernel proves `premises -> conclusion`. Every
   generated file ends theorems with `#print axioms`; anything beyond
   Lean's standard axioms (propext, Classical.choice, Quot.sound) —
   especially `sorryAx` — is visible in the check output.
2. **Ablation, not premise counting.** The *load-bearing* premises are a
   minimal set that still proves the conclusion, found by dropping the
   weakest first (Z3 re-check per drop), so stating one assumption twice
   does not make both copies look redundant. Only load-bearing premises
   gate the verdict; redundant weak premises are
   reported but do not downgrade, and a long premise list cannot hide
   the one weak premise doing all the work. The weakest load-bearing
   grade is the claim's empirical grade (weakest link, never averaged).
3. **Evidence is a record, not a string.** A load-bearing evidence
   premise needs: source + locator (URL/id), observed_at, scope
   (population/conditions it covers), method, confidence 0..1
   (>= gate, 0.8; a claim may raise it, never lower it), and expires_at where the fact can rot.
   Missing fields grade C/D and block decision-ready. Expired evidence
   blocks. A bare "YouTube docs" source grades D.
4. **Definitions can't smuggle.** A `definition` premise may only
   name one new variable by an expression over others (equality/iff). An
   inequality, an implication, a number or truth value pinned to a
   variable, a second definition of the same variable, or a circular one
   grades F — that is an empirical claim wearing a costume.
5. **No false precision.** Estimates must carry uncertainty or be
   stated as intervals; a point equality (`rpm == 12.0`) without
   uncertainty is flagged. Prefer interval premises (`8 <= rpm <= 16`)
   so Z3/Lean propagate the uncertainty into the conclusion — if the
   conclusion only holds at the point estimate, it does not hold.
6. **Formalization is audited.** The natural-language -> expression
   translation is itself a risk surface (wrong scope, units, population,
   time window). Empirical claims need a formalization record: scope,
   time_window, and a back-translation of the formal claim into plain
   language that a reader can diff against the original statement.
   Missing record = FORMALIZATION_UNAUDITED, not decision-ready.
7. **Conditional math is labeled, not punished.** Pure math with
   explicit hypotheses (`claim_type: conditional_math`) is
   decision-ready *as math*. Relabeling an evidence premise as
   conditional math is detected and rejected, and so is a hypothesis that
   restates the conclusion.
8. **Consistency + countermodels.** Contradictory premises (ex falso)
   are flagged vacuous. Non-entailed claims return concrete
   countermodels and become `sorry` obligations in Lean — never
   asserted theorems.

## Accuracy is measured, not asserted

Precision (tight intervals, exact arithmetic) is worthless without
accuracy (premises match reality). The system scores itself:

- **Pre-register** every decision-ready claim before the outcome:
  probability, interval, decision_ready flag (`calibration.py`).
- **Score** after outcomes land: Brier score and log loss for
  probabilities, interval coverage vs stated level (90% intervals must
  contain the truth ~90% of the time — 60% coverage means the system
  is overconfident and confidence gates tighten), and **false-pass
  rate**: fraction of decision-ready claims that did not hold. That
  number is the system's real error rate; if it is not near zero, the
  gate is theater regardless of proof count.
- **Seeded controls**: known-false claims, tampered proofs, and
  definition-smuggling attempts must be caught (test_anti_theater.py,
  test_false_passes.py, test_workflow.py tamper control) in the hunt stage of every loop
  iteration. A verifier that has never caught anything is not verified.
- **Sensitivity / break-even**: for load-bearing numeric premises,
  report how far the premise can move before the conclusion flips.
  A conclusion that flips inside the premise's own uncertainty band is
  fragile and must be reported as such, however clean the proof.

## What this still cannot do

- Make a premise true. It can only refuse to call weak premises strong.
- Catch a formalization that is internally consistent, well-sourced,
  and about the wrong thing — that is what back-translation and human
  review are for.
- Prove optimality or future outcomes. Those stay pre-registered
  predictions scored by calibration, never theorems.
