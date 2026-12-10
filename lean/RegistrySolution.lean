/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MultipleReachability.Slope
import MultipleReachability.RealSpectrum

/-!
# Palomar comparator solution

Complete proofs of the two challenge declarations in `RegistryChallenge.lean`, linking directly
to `MultipleReachability.Slope` and `MultipleReachability.RealSpectrum`.
-/

@[expose] public section

namespace MultipleReachabilityRegistry

open Matrix
open scoped IntermediateField

/-! ### Definitions for Lemma 6.1 (transcendental slope splitting) -/

/-- The integer points `ℤⁿ ⊆ ℝⁿ`. -/
def intPoints (n : ℕ) : Set (Fin n → ℝ) :=
  Set.range fun κ : Fin n → ℤ => fun j => (κ j : ℝ)

/-- The coordinatewise inclusion `ℚⁿ → ℝⁿ`, a `ℚ`-linear map. -/
noncomputable def ratIncl (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] Fin n → ℝ :=
  (Algebra.linearMap ℚ ℝ).compLeft (Fin n)

/-- The rational points `S ∩ ℚⁿ` of a real subspace `S ⊆ ℝⁿ`, a `ℚ`-subspace of `ℚⁿ`. -/
noncomputable def ratPoints {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) : Submodule ℚ (Fin n → ℚ) :=
  (S.restrictScalars ℚ).comap (ratIncl n)

/-- A real subspace `S ⊆ ℝⁿ` is *rational* if it is the real span of its rational points. -/
def IsRationalSubspace {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) : Prop :=
  Submodule.span ℝ (ratIncl n '' (ratPoints S : Set (Fin n → ℚ))) = S

/-- The orthogonal complement `S^⊥ = {w : u · w = 0 for all u ∈ S}` for the dot product. -/
noncomputable def dotPerp {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin ℝ ℝ) S

/-- The matrix `V = A + θ B ∈ (ℤ + θℤ)^{s×k}`. -/
noncomputable def slopeMatrix {s k : ℕ} (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) :
    Matrix (Fin s) (Fin k) ℝ :=
  A.map (Int.cast : ℤ → ℝ) + θ • B.map (Int.cast : ℤ → ℝ)

/-- `Λ* = {y ∈ ℝˢ : yᵀ V ∈ ℤᵏ}`. -/
def dualLattice {s k : ℕ} (V : Matrix (Fin s) (Fin k) ℝ) : Set (Fin s → ℝ) :=
  {y | y ᵥ* V ∈ intPoints k}

/-- `F_E = Aᵀ E + Bᵀ E ⊆ ℚᵏ` for a subspace `E ⊆ ℚˢ` (row vectors `eᵀ A` and `eᵀ B`, `e ∈ E`). -/
noncomputable def pencilImage {s k : ℕ} (A B : Matrix (Fin s) (Fin k) ℤ)
    (E : Submodule ℚ (Fin s → ℚ)) : Submodule ℚ (Fin k → ℚ) :=
  E.map (A.map (Int.cast : ℤ → ℚ)).vecMulLinear ⊔ E.map (B.map (Int.cast : ℤ → ℚ)).vecMulLinear

/-- `{x ∈ ℝᵏ : f · x = 0 for all f ∈ F}` for a subspace `F ⊆ ℚᵏ`. -/
noncomputable def ratAnnihilator {k : ℕ} (F : Submodule ℚ (Fin k → ℚ)) : Submodule ℝ (Fin k → ℝ) :=
  ⨅ f ∈ F, LinearMap.ker (dotProductBilin ℝ ℝ (ratIncl k f))

/-- `U = span_ℝ Λ*` for `V = A + θ B`. -/
noncomputable def slopeU {s k : ℕ} (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) :
    Submodule ℝ (Fin s → ℝ) :=
  Submodule.span ℝ (dualLattice (slopeMatrix θ A B))

/-- `W_ℝ = U^⊥`. -/
noncomputable def slopeW {s k : ℕ} (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) :
    Submodule ℝ (Fin s → ℝ) :=
  dotPerp (slopeU θ A B)

/-- `U_ℚ = U ∩ ℚˢ`. -/
noncomputable def slopeUq {s k : ℕ} (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) :
    Submodule ℚ (Fin s → ℚ) :=
  ratPoints (slopeU θ A B)

/-- `W_ℚ = W_ℝ ∩ ℚˢ`. -/
noncomputable def slopeWq {s k : ℕ} (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) :
    Submodule ℚ (Fin s → ℚ) :=
  ratPoints (slopeW θ A B)

/-- `F_U = Aᵀ U_ℚ + Bᵀ U_ℚ ⊆ ℚᵏ`. -/
noncomputable def slopeF {s k : ℕ} (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) :
    Submodule ℚ (Fin k → ℚ) :=
  pencilImage A B (slopeUq θ A B)

/-- `K_U = {x ∈ ℝᵏ : f · x = 0 for all f ∈ F_U}`. -/
noncomputable def slopeK {s k : ℕ} (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) :
    Submodule ℝ (Fin k → ℝ) :=
  ratAnnihilator (slopeF θ A B)

/-! ### Definitions for Proposition 7.2 (quantifier-free semialgebraic formulas) -/

/-- A quantifier-free formula in `d` real variables: a Boolean combination of polynomial equations
`P = 0` and strict polynomial inequalities `P > 0` with real coefficients. -/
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

/-! ### Private bridge between challenge and library `SemialgFormula` -/

private def toLibFormula {d : ℕ} : SemialgFormula d → MultipleReachability.SemialgFormula d
  | .pos P => .pos P
  | .eqZero P => .eqZero P
  | .not φ => .not (toLibFormula φ)
  | .and φ ψ => .and (toLibFormula φ) (toLibFormula ψ)
  | .or φ ψ => .or (toLibFormula φ) (toLibFormula ψ)

private def fromLibFormula {d : ℕ} : MultipleReachability.SemialgFormula d → SemialgFormula d
  | .pos P => .pos P
  | .eqZero P => .eqZero P
  | .not φ => .not (fromLibFormula φ)
  | .and φ ψ => .and (fromLibFormula φ) (fromLibFormula ψ)
  | .or φ ψ => .or (fromLibFormula φ) (fromLibFormula ψ)

private lemma holds_toLibFormula {d : ℕ} (φ : SemialgFormula d) (x : Fin d → ℝ) :
    (toLibFormula φ).Holds x ↔ φ.Holds x := by
  induction φ with
  | pos P => rfl
  | eqZero P => rfl
  | not φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

private lemma holds_fromLibFormula {d : ℕ} (φ : MultipleReachability.SemialgFormula d)
    (x : Fin d → ℝ) : (fromLibFormula φ).Holds x ↔ φ.Holds x := by
  induction φ with
  | pos P => rfl
  | eqZero P => rfl
  | not φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-! ### Compared theorems -/

/-- **Lemma 6.1 (Parts (1)–(4), transcendental slope rationality and fiber density).** -/
theorem lemma_6_1_slope_structure {s k : ℕ} {θ : ℝ} {A B : Matrix (Fin s) (Fin k) ℤ}
    (hθ : Transcendental ℚ θ) (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    (IsRationalSubspace (slopeU θ A B) ∧ IsRationalSubspace (slopeW θ A B) ∧
      Module.finrank ℚ (slopeWq θ A B) + Module.finrank ℚ (slopeUq θ A B) = s) ∧
    (Module.finrank ℚ (slopeF θ A B) = Module.finrank ℚ (slopeUq θ A B) ∧
      Set.BijOn (fun z : Fin s → ℝ => z ᵥ* slopeMatrix θ A B)
        (Submodule.span ℚ⟮θ⟯ (ratIncl s '' (slopeUq θ A B : Set (Fin s → ℚ))) :
          Set (Fin s → ℝ))
        (Submodule.span ℚ⟮θ⟯ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ))) :
          Set (Fin k → ℝ))) ∧
    ((∀ x : Fin k → ℝ, slopeMatrix θ A B *ᵥ x = 0 → x ∈ slopeK θ A B) ∧
      IsRationalSubspace (slopeK θ A B) ∧
      closure ((fun x : Fin k → ℝ => slopeMatrix θ A B *ᵥ x) ''
          ((slopeK θ A B : Set (Fin k → ℝ)) ∩ intPoints k)) =
        (slopeW θ A B : Set (Fin s → ℝ))) ∧
    (∀ (a b : Fin k → ℤ) (y : Fin s → ℝ),
      y ᵥ* slopeMatrix θ A B = (fun j => (a j : ℝ) + θ * b j) →
      ∃ r ∈ slopeWq θ A B, y - ratIncl s r ∈ slopeU θ A B ∧
        ∃ f ∈ slopeF θ A B, ∃ g ∈ slopeF θ A B,
          (fun j => (a j : ℝ) + θ * b j) - ratIncl s r ᵥ* slopeMatrix θ A B =
            ratIncl k f + θ • ratIncl k g) :=
  ⟨MultipleReachability.slope_rationality hθ hV,
   MultipleReachability.slope_dimension_iso hθ hV,
   MultipleReachability.slope_fiber_density hθ hV,
   fun a b y hy => MultipleReachability.slope_W_component hθ hV a b y hy⟩

/-- **Proposition 7.2 (semialgebraic characterization step over `ℝ`).** -/
theorem prop_7_2_real_spectrum_inf {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∃ P : Matrix (Fin d) (Fin d) ℝ, IsUnit P ∧ Matrix.IsDiag (P⁻¹ * M * P))
    (T : SemialgFormula d) :
    ∃ Φ : SemialgFormula d, ∀ x : Fin d → ℝ,
      Φ.Holds x ↔ {n : ℕ | T.Holds ((M ^ n) *ᵥ x)}.Infinite := by
  obtain ⟨Φ, hΦ⟩ := MultipleReachability.prop_7_2 M hM (toLibFormula T)
  refine ⟨fromLibFormula Φ, fun x => ?_⟩
  rw [holds_fromLibFormula, hΦ x]
  simp only [holds_toLibFormula]

end MultipleReachabilityRegistry
