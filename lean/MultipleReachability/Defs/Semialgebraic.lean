/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic

/-!
# Quantifier-free semialgebraic formulas

Section 2.1 of the paper presents a semialgebraic set by a quantifier-free Boolean combination of
polynomial equalities `P = 0` and strict inequalities `P > 0`. `SemialgFormula d` is such a formula
in the `d` real variables `x 0, …, x (d-1)`, and `SemialgFormula.Holds φ x` says `x` satisfies it.
Coefficients are real (the paper's real algebraic coefficients are a special case).
-/

@[expose] public section

namespace MultipleReachability

/-- A quantifier-free formula in `d` real variables: a Boolean combination of polynomial equations
`P = 0` and strict polynomial inequalities `P > 0`. -/
inductive SemialgFormula (d : ℕ) : Type
  /-- The strict inequality `P > 0`. -/
  | pos : MvPolynomial (Fin d) ℝ → SemialgFormula d
  /-- The equation `P = 0`. -/
  | eqZero : MvPolynomial (Fin d) ℝ → SemialgFormula d
  /-- Negation. -/
  | not : SemialgFormula d → SemialgFormula d
  /-- Conjunction. -/
  | and : SemialgFormula d → SemialgFormula d → SemialgFormula d
  /-- Disjunction. -/
  | or : SemialgFormula d → SemialgFormula d → SemialgFormula d

/-- `φ.Holds x`: the point `x ∈ ℝ^d` satisfies the formula `φ`. -/
def SemialgFormula.Holds {d : ℕ} : SemialgFormula d → (Fin d → ℝ) → Prop
  | .pos P, x => 0 < MvPolynomial.eval x P
  | .eqZero P, x => MvPolynomial.eval x P = 0
  | .not φ, x => ¬ φ.Holds x
  | .and φ ψ, x => φ.Holds x ∧ ψ.Holds x
  | .or φ ψ, x => φ.Holds x ∨ ψ.Holds x

end MultipleReachability
