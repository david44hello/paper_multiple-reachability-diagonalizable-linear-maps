/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Slope.Fiber
public import MultipleReachability.Slope.WComponent
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lemma 6.1 (rationality and fiber density)

Let `θ ∈ ℝ` be transcendental over `ℚ` and let `V = A + θ B` with `A, B ∈ ℤ^{s×k}` have full row
rank `s` (its rows are linearly independent over `ℝ`). With the notation of
`MultipleReachability.Defs.Slope`:

1. (Rationality) `U` and `W_ℝ` are rational subspaces of `ℝˢ`, and `d_W + d_U = s`.
2. (Dimension and isomorphism) `dim_ℚ F_U = d_U`, and `z ↦ zᵀ V` maps `U_ℚ ⊗ ℚ(θ)` bijectively onto
   `F_U ⊗ ℚ(θ)`. Here `E ⊗ ℚ(θ)` is realized as the `ℚ(θ)`-span of `E` inside `ℝⁿ`.
3. (Fiber density) `K_U` contains `ker V`, is rational, and the closure of `V (K_U ∩ ℤᵏ)` is `W_ℝ`.
4. (Rationality of the `W`-component) for `w = a + θ b ∈ (ℤ + θℤ)ᵏ` and every `y` with `yᵀ V = w`,
   there is `r ∈ W_ℚ` with `y - r ∈ U` and `w - rᵀ V ∈ F_U + θ F_U`.

The paper's hypothesis `1 ≤ s ≤ k - 1` is not needed. The words "effectively computable" in (1)
and (4) are not formalized: the Lean states existence.
-/

@[expose] public section

namespace MultipleReachability

open Matrix
open scoped IntermediateField

variable {s k : ℕ} {θ : ℝ} {A B : Matrix (Fin s) (Fin k) ℤ}

/-- **Lemma 6.1 (1)**, rationality: `U = span_ℝ U_ℚ`, `W_ℝ = span_ℝ W_ℚ`, and `d_W + d_U = s`. -/
theorem slope_rationality (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    IsRationalSubspace (slopeU θ A B) ∧ IsRationalSubspace (slopeW θ A B) ∧
      Module.finrank ℚ (slopeWq θ A B) + Module.finrank ℚ (slopeUq θ A B) = s :=
  slope_rationality_aux hθ hV

/-- **Lemma 6.1 (2)**, dimension and isomorphism: `dim_ℚ F_U = d_U`, and `z ↦ zᵀ V` is a bijection
from `U_ℚ ⊗ ℚ(θ)` onto `F_U ⊗ ℚ(θ)` (both realized as `ℚ(θ)`-spans inside `ℝˢ` and `ℝᵏ`). -/
theorem slope_dimension_iso (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    Module.finrank ℚ (slopeF θ A B) = Module.finrank ℚ (slopeUq θ A B) ∧
      Set.BijOn (fun z : Fin s → ℝ => z ᵥ* slopeMatrix θ A B)
        (Submodule.span ℚ⟮θ⟯ (ratIncl s '' (slopeUq θ A B : Set (Fin s → ℚ))) :
          Set (Fin s → ℝ))
        (Submodule.span ℚ⟮θ⟯ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ))) :
          Set (Fin k → ℝ)) :=
  slope_dimension_iso_aux hθ hV

/-- **Lemma 6.1 (3)**, fiber density: `ker V ⊆ K_U`, `K_U` is rational, and
`closure (V (K_U ∩ ℤᵏ)) = W_ℝ`. -/
theorem slope_fiber_density (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    (∀ x : Fin k → ℝ, slopeMatrix θ A B *ᵥ x = 0 → x ∈ slopeK θ A B) ∧
      IsRationalSubspace (slopeK θ A B) ∧
      closure ((fun x : Fin k → ℝ => slopeMatrix θ A B *ᵥ x) ''
          ((slopeK θ A B : Set (Fin k → ℝ)) ∩ intPoints k)) =
        (slopeW θ A B : Set (Fin s → ℝ)) :=
  slope_fiber_density_aux hθ hV

/-- **Lemma 6.1 (4)**, rationality of the `W`-component: if `yᵀ V = a + θ b` with `a, b ∈ ℤᵏ`,
then some `r ∈ W_ℚ` has `y - r ∈ U` and `(a + θ b) - rᵀ V = f + θ g` with `f, g ∈ F_U`. -/
theorem slope_W_component (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i)
    (a b : Fin k → ℤ) (y : Fin s → ℝ)
    (hy : y ᵥ* slopeMatrix θ A B = fun j => (a j : ℝ) + θ * b j) :
    ∃ r ∈ slopeWq θ A B, y - ratIncl s r ∈ slopeU θ A B ∧
      ∃ f ∈ slopeF θ A B, ∃ g ∈ slopeF θ A B,
        (fun j => (a j : ℝ) + θ * b j) - ratIncl s r ᵥ* slopeMatrix θ A B =
          ratIncl k f + θ • ratIncl k g :=
  slope_W_component_aux hθ hV a b y hy

end MultipleReachability
