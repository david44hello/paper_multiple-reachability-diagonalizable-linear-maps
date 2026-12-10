/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Definitions for the slope lemma (Lemma 6.1)

For `θ ∈ ℝ` and integer matrices `A, B ∈ ℤ^{s×k}` the paper sets `V = A + θ B` and
`Λ* = {y ∈ ℝˢ : yᵀ V ∈ ℤᵏ}`, `U = span_ℝ Λ*`, `W_ℝ = U^⊥`, `U_ℚ = U ∩ ℚˢ`, `W_ℚ = W_ℝ ∩ ℚˢ`,
`F_U = Aᵀ U_ℚ + Bᵀ U_ℚ ⊆ ℚᵏ` and `K_U = {x ∈ ℝᵏ : f · x = 0 for all f ∈ F_U}`.

Vectors are functions `Fin n → ℝ`; the row vector `yᵀ V` is `y ᵥ* V` and `V x` is `V *ᵥ x`.
A rational vector `q ∈ ℚⁿ` is seen in `ℝⁿ` through the coordinatewise inclusion `ratIncl n`.
-/

@[expose] public section

namespace MultipleReachability

open Matrix

variable {s k n : ℕ}

/-- The integer points `ℤⁿ ⊆ ℝⁿ`. -/
def intPoints (n : ℕ) : Set (Fin n → ℝ) :=
  Set.range fun κ : Fin n → ℤ => fun j => (κ j : ℝ)

/-- The coordinatewise inclusion `ℚⁿ → ℝⁿ`, a `ℚ`-linear map. -/
noncomputable def ratIncl (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] Fin n → ℝ :=
  (Algebra.linearMap ℚ ℝ).compLeft (Fin n)

/-- The rational points `S ∩ ℚⁿ` of a real subspace `S ⊆ ℝⁿ`, a `ℚ`-subspace of `ℚⁿ`. -/
noncomputable def ratPoints (S : Submodule ℝ (Fin n → ℝ)) : Submodule ℚ (Fin n → ℚ) :=
  (S.restrictScalars ℚ).comap (ratIncl n)

/-- A real subspace `S ⊆ ℝⁿ` is *rational* if it is the real span of its rational points. -/
def IsRationalSubspace (S : Submodule ℝ (Fin n → ℝ)) : Prop :=
  Submodule.span ℝ (ratIncl n '' (ratPoints S : Set (Fin n → ℚ))) = S

/-- The orthogonal complement `S^⊥ = {w : u · w = 0 for all u ∈ S}` for the dot product. -/
noncomputable def dotPerp (S : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin ℝ ℝ) S

/-- The matrix `V = A + θ B ∈ (ℤ + θℤ)^{s×k}`. -/
noncomputable def slopeMatrix (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) :
    Matrix (Fin s) (Fin k) ℝ :=
  A.map (Int.cast : ℤ → ℝ) + θ • B.map (Int.cast : ℤ → ℝ)

/-- `Λ* = {y ∈ ℝˢ : yᵀ V ∈ ℤᵏ}`. -/
def dualLattice (V : Matrix (Fin s) (Fin k) ℝ) : Set (Fin s → ℝ) :=
  {y | y ᵥ* V ∈ intPoints k}

/-- `F_E = Aᵀ E + Bᵀ E ⊆ ℚᵏ` for a subspace `E ⊆ ℚˢ` (row vectors `eᵀ A` and `eᵀ B`, `e ∈ E`). -/
noncomputable def pencilImage (A B : Matrix (Fin s) (Fin k) ℤ) (E : Submodule ℚ (Fin s → ℚ)) :
    Submodule ℚ (Fin k → ℚ) :=
  E.map (A.map (Int.cast : ℤ → ℚ)).vecMulLinear ⊔ E.map (B.map (Int.cast : ℤ → ℚ)).vecMulLinear

/-- `{x ∈ ℝᵏ : f · x = 0 for all f ∈ F}` for a subspace `F ⊆ ℚᵏ`. -/
noncomputable def ratAnnihilator (F : Submodule ℚ (Fin k → ℚ)) : Submodule ℝ (Fin k → ℝ) :=
  ⨅ f ∈ F, LinearMap.ker (dotProductBilin ℝ ℝ (ratIncl k f))

/-- `U = span_ℝ Λ*` for `V = A + θ B`. -/
noncomputable def slopeU (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) : Submodule ℝ (Fin s → ℝ) :=
  Submodule.span ℝ (dualLattice (slopeMatrix θ A B))

/-- `W_ℝ = U^⊥`. -/
noncomputable def slopeW (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) : Submodule ℝ (Fin s → ℝ) :=
  dotPerp (slopeU θ A B)

/-- `U_ℚ = U ∩ ℚˢ`. -/
noncomputable def slopeUq (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) : Submodule ℚ (Fin s → ℚ) :=
  ratPoints (slopeU θ A B)

/-- `W_ℚ = W_ℝ ∩ ℚˢ`. -/
noncomputable def slopeWq (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) : Submodule ℚ (Fin s → ℚ) :=
  ratPoints (slopeW θ A B)

/-- `F_U = Aᵀ U_ℚ + Bᵀ U_ℚ ⊆ ℚᵏ`. -/
noncomputable def slopeF (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) : Submodule ℚ (Fin k → ℚ) :=
  pencilImage A B (slopeUq θ A B)

/-- `K_U = {x ∈ ℝᵏ : f · x = 0 for all f ∈ F_U}`. -/
noncomputable def slopeK (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) : Submodule ℝ (Fin k → ℝ) :=
  ratAnnihilator (slopeF θ A B)

end MultipleReachability
