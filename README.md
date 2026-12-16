# Agentic Verification

Domain-agnostic verification process for agent workflows:
prove -> hunt bugs -> fix bugs -> reprove -> gate.
PASS only when proofs check AND zero bugs in the same iteration.

- core/ — claim/process verifier (Z3 + Lean 4), encoder faithfulness,
  verification loop, gate theorems. No domain knowledge.
- instances/content-validity/ — first instance: format-arbitrage
  scanner (platform/topic/payout models), video watch, claim sets.

Verify everything: install elan, `lake exe cache get` in
core/proof-verifier/lean-project, then run the loop CLI.
Empirical premises are tagged assumptions/axioms throughout;
proof covers math and process, not benchmark truth.
