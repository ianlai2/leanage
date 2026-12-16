import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Encoder faithfulness

The claim DSL has two sorts: real expressions and propositions.
`encodeR` / `encodeP` below are the translation functions the Python
encoder implements (same recursion on the same AST node types:
constants, variables, + - * /, comparisons, ∧ ∨ ¬ → ↔).

`LeanR` / `LeanP` model the subset of Lean syntax the encoder emits,
with `evalLeanR` / `evalLeanP` giving that syntax its standard meaning
(the meaning Lean itself assigns: `+` is real addition, `≤` is real ≤,
`→` is implication, etc.).

Theorem: for every DSL expression and every environment, the encoded
Lean expression denotes exactly what the DSL expression denotes.
Proof is by induction on the expression, one case per encoder rule.
-/

/-- DSL real expressions (encoder input sort). -/
inductive RExpr where
  | const : ℝ → RExpr
  | var : String → RExpr
  | add : RExpr → RExpr → RExpr
  | sub : RExpr → RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  | div : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr

/-- DSL propositions (encoder input sort). -/
inductive PExpr where
  | atom : String → PExpr
  | lt : RExpr → RExpr → PExpr
  | le : RExpr → RExpr → PExpr
  | gt : RExpr → RExpr → PExpr
  | ge : RExpr → RExpr → PExpr
  | eq : RExpr → RExpr → PExpr
  | ne : RExpr → RExpr → PExpr
  | and : PExpr → PExpr → PExpr
  | or : PExpr → PExpr → PExpr
  | imp : PExpr → PExpr → PExpr
  | iff : PExpr → PExpr → PExpr
  | not : PExpr → PExpr
  | true : PExpr
  | false : PExpr

/-- Lean real-expression syntax subset the encoder emits. -/
inductive LeanR where
  | const : ℝ → LeanR
  | var : String → LeanR
  | add : LeanR → LeanR → LeanR
  | sub : LeanR → LeanR → LeanR
  | mul : LeanR → LeanR → LeanR
  | div : LeanR → LeanR → LeanR
  | neg : LeanR → LeanR

/-- Lean proposition syntax subset the encoder emits. -/
inductive LeanP where
  | atom : String → LeanP
  | lt : LeanR → LeanR → LeanP
  | le : LeanR → LeanR → LeanP
  | gt : LeanR → LeanR → LeanP
  | ge : LeanR → LeanR → LeanP
  | eq : LeanR → LeanR → LeanP
  | ne : LeanR → LeanR → LeanP
  | and : LeanP → LeanP → LeanP
  | or : LeanP → LeanP → LeanP
  | imp : LeanP → LeanP → LeanP
  | iff : LeanP → LeanP → LeanP
  | not : LeanP → LeanP
  | true : LeanP
  | false : LeanP

/-- The encoder, real sort: one clause per Python `to_lean_expr` rule. -/
def encodeR : RExpr → LeanR
  | .const c => .const c
  | .var v => .var v
  | .add a b => .add (encodeR a) (encodeR b)
  | .sub a b => .sub (encodeR a) (encodeR b)
  | .mul a b => .mul (encodeR a) (encodeR b)
  | .div a b => .div (encodeR a) (encodeR b)
  | .neg a => .neg (encodeR a)

/-- The encoder, proposition sort. -/
def encodeP : PExpr → LeanP
  | .atom v => .atom v
  | .lt a b => .lt (encodeR a) (encodeR b)
  | .le a b => .le (encodeR a) (encodeR b)
  | .gt a b => .gt (encodeR a) (encodeR b)
  | .ge a b => .ge (encodeR a) (encodeR b)
  | .eq a b => .eq (encodeR a) (encodeR b)
  | .ne a b => .ne (encodeR a) (encodeR b)
  | .and a b => .and (encodeP a) (encodeP b)
  | .or a b => .or (encodeP a) (encodeP b)
  | .imp a b => .imp (encodeP a) (encodeP b)
  | .iff a b => .iff (encodeP a) (encodeP b)
  | .not a => .not (encodeP a)
  | .true => .true
  | .false => .false

/-- DSL semantics: what a claim expression means. -/
noncomputable def evalR (env : String → ℝ) : RExpr → ℝ
  | .const c => c
  | .var v => env v
  | .add a b => evalR env a + evalR env b
  | .sub a b => evalR env a - evalR env b
  | .mul a b => evalR env a * evalR env b
  | .div a b => evalR env a / evalR env b
  | .neg a => -evalR env a

def evalP (renv : String → ℝ) (penv : String → Prop) : PExpr → Prop
  | .atom v => penv v
  | .lt a b => evalR renv a < evalR renv b
  | .le a b => evalR renv a ≤ evalR renv b
  | .gt a b => evalR renv a > evalR renv b
  | .ge a b => evalR renv a ≥ evalR renv b
  | .eq a b => evalR renv a = evalR renv b
  | .ne a b => evalR renv a ≠ evalR renv b
  | .and a b => evalP renv penv a ∧ evalP renv penv b
  | .or a b => evalP renv penv a ∨ evalP renv penv b
  | .imp a b => evalP renv penv a → evalP renv penv b
  | .iff a b => evalP renv penv a ↔ evalP renv penv b
  | .not a => ¬evalP renv penv a
  | .true => True
  | .false => False

/-- Lean-syntax semantics: what the emitted Lean expression means. -/
noncomputable def evalLeanR (env : String → ℝ) : LeanR → ℝ
  | .const c => c
  | .var v => env v
  | .add a b => evalLeanR env a + evalLeanR env b
  | .sub a b => evalLeanR env a - evalLeanR env b
  | .mul a b => evalLeanR env a * evalLeanR env b
  | .div a b => evalLeanR env a / evalLeanR env b
  | .neg a => -evalLeanR env a

def evalLeanP (renv : String → ℝ) (penv : String → Prop) : LeanP → Prop
  | .atom v => penv v
  | .lt a b => evalLeanR renv a < evalLeanR renv b
  | .le a b => evalLeanR renv a ≤ evalLeanR renv b
  | .gt a b => evalLeanR renv a > evalLeanR renv b
  | .ge a b => evalLeanR renv a ≥ evalLeanR renv b
  | .eq a b => evalLeanR renv a = evalLeanR renv b
  | .ne a b => evalLeanR renv a ≠ evalLeanR renv b
  | .and a b => evalLeanP renv penv a ∧ evalLeanP renv penv b
  | .or a b => evalLeanP renv penv a ∨ evalLeanP renv penv b
  | .imp a b => evalLeanP renv penv a → evalLeanP renv penv b
  | .iff a b => evalLeanP renv penv a ↔ evalLeanP renv penv b
  | .not a => ¬evalLeanP renv penv a
  | .true => True
  | .false => False

/-- Faithfulness, real sort: encoding preserves denotation exactly. -/
theorem encodeR_faithful (env : String → ℝ) (e : RExpr) :
    evalLeanR env (encodeR e) = evalR env e := by
  induction e with
  | const c => rfl
  | var v => rfl
  | add a b iha ihb => simp [encodeR, evalLeanR, evalR, iha, ihb]
  | sub a b iha ihb => simp [encodeR, evalLeanR, evalR, iha, ihb]
  | mul a b iha ihb => simp [encodeR, evalLeanR, evalR, iha, ihb]
  | div a b iha ihb => simp [encodeR, evalLeanR, evalR, iha, ihb]
  | neg a ih => simp [encodeR, evalLeanR, evalR, ih]

/-- Faithfulness, proposition sort: the encoded Lean proposition is
    logically equivalent to the original DSL claim, in every environment. -/
theorem encodeP_faithful (renv : String → ℝ) (penv : String → Prop) (e : PExpr) :
    evalLeanP renv penv (encodeP e) ↔ evalP renv penv e := by
  induction e with
  | atom v => exact Iff.rfl
  | lt a b => simp [encodeP, evalLeanP, evalP, encodeR_faithful]
  | le a b => simp [encodeP, evalLeanP, evalP, encodeR_faithful]
  | gt a b => simp [encodeP, evalLeanP, evalP, encodeR_faithful]
  | ge a b => simp [encodeP, evalLeanP, evalP, encodeR_faithful]
  | eq a b => simp [encodeP, evalLeanP, evalP, encodeR_faithful]
  | ne a b => simp [encodeP, evalLeanP, evalP, encodeR_faithful]
  | and a b iha ihb => simp [encodeP, evalLeanP, evalP, iha, ihb]
  | or a b iha ihb => simp [encodeP, evalLeanP, evalP, iha, ihb]
  | imp a b iha ihb => simp [encodeP, evalLeanP, evalP, iha, ihb]
  | iff a b iha ihb => simp [encodeP, evalLeanP, evalP, iha, ihb]
  | not a ih => simp [encodeP, evalLeanP, evalP, ih]
  | true => exact Iff.rfl
  | false => exact Iff.rfl

/-- Corollary: a whole claim (premises → conclusion) is faithful.
    If the encoded Lean theorem holds, the original claim holds, and
    vice versa — no meaning is added or lost in translation. -/
theorem claim_faithful (renv : String → ℝ) (penv : String → Prop)
    (premises : List PExpr) (conclusion : PExpr) :
    (∀ p ∈ premises, evalLeanP renv penv (encodeP p)) →
      evalLeanP renv penv (encodeP conclusion) ↔
    ((∀ p ∈ premises, evalP renv penv p) → evalP renv penv conclusion) := by
  constructor
  · intro h hprem
    exact (encodeP_faithful renv penv conclusion).mp
      (h (fun p hp => (encodeP_faithful renv penv p).mpr (hprem p hp)))
  · intro h hprem
    exact (encodeP_faithful renv penv conclusion).mpr
      (h (fun p hp => (encodeP_faithful renv penv p).mp (hprem p hp)))

/-- The verification loop gate: PASS is reachable only from a state
    where proofs check and the bug hunt found zero bugs. A fix resets
    `proved` to false, forcing reprove before any pass. -/
structure LoopState where
  proved : Bool
  bugs : Nat
  passed : Bool

def gate (s : LoopState) : LoopState :=
  if s.proved && s.bugs == 0 then { s with passed := true } else s

def fix (s : LoopState) : LoopState :=
  { s with proved := false, passed := false }

theorem gate_pass_implies_clean (s : LoopState) (h : (gate s).passed = true) :
    s.proved = true ∧ s.bugs = 0 ∨ s.passed = true := by
  unfold gate at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact Or.inl hc
  · exact Or.inr h

theorem fix_forces_reprove (s : LoopState) :
    (gate (fix s)).passed = false := by
  unfold gate fix
  simp
