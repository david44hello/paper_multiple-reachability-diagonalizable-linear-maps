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

/-!
# Standalone Palomar challenge statements

Standalone Mathlib-only challenge statements for two unconditional core engines from
"Multiple reachability is decidable for diagonalizable linear maps of the plane and for rotations
in every dimension" (Dave Goel, v1.05):

1. `lemma_6_1_slope_structure` (**Lemma 6.1, Parts (1)–(4)**): transcendental-slope rationality,
   dimension and `ℚ(θ)`-span isomorphism, fiber density `closure (V (K_U ∩ ℤᵏ)) = W_ℝ`, and
   rationality of the `W`-component for a full-row-rank pencil `V = A + θ B` with `θ`
   transcendental over `ℚ`. Existence is stated (effective computability is not formalized).
2. `prop_7_2_real_spectrum_inf` (**Proposition 7.2, characterization step**): for any real
   `d × d` matrix `M` diagonalizable over `ℝ` and any quantifier-free semialgebraic formula `T`
   over `ℝ`, there exists a quantifier-free semialgebraic formula `Φ` over `ℝ` characterizing the
   set of starting points `x ∈ ℝ^d` whose orbit `Mⁿ x` visits `T` infinitely often. Computability
   over `ℝ_alg` and the Tarski–Seidenberg decision procedure are not formalized.

This file is Comparator statement-side scaffolding carrying 2 deliberate open-proof placeholders;
the complete proofs live in `lean/MultipleReachability/` and `lean/RegistrySolution.lean`
(complete proofs with zero open placeholders, strictly Lean's three standard kernel foundations).
The companion library `lean/MultipleReachability/` also formalizes Lemma 5.1, Kronecker duality,
the clustering step, Section 2.3 heights and Lemma 2.2 (finiteness and place-support bound),
Examples 3.5, 5.3, 6.3 and Remark 7.4, and Theorem 3.1 (existence of a uniform S-unit height
bound, conditional on an unrefereed restatement `AlpogeSubspace` of Theorem 2.1, never compared
here). The paper's main decidability theorems (Theorems 1.1–1.3) and all effective-computability
and explicit-enumeration claims are not formalized in Lean.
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

/-! ### Compared theorems -/

/-- **Lemma 6.1 (Parts (1)–(4), transcendental slope rationality and fiber density).**
Let `θ ∈ ℝ` be transcendental over `ℚ` and let `V = A + θ B` with `A, B ∈ ℤ^{s×k}` have full row
rank `s` (its rows are linearly independent over `ℝ`). Then:
1. `U = span_ℝ Λ*` and `W_ℝ = U^⊥` are rational subspaces of `ℝˢ`, with `d_W + d_U = s`.
2. `dim_ℚ F_U = d_U`, and `z ↦ zᵀ V` maps `U_ℚ ⊗ ℚ(θ)` bijectively onto `F_U ⊗ ℚ(θ)` (both
   realized as `ℚ(θ)`-spans inside `ℝˢ` and `ℝᵏ`).
3. `ker V ⊆ K_U`, `K_U` is rational, and `closure (V (K_U ∩ ℤᵏ)) = W_ℝ`.
4. For every `a, b ∈ ℤᵏ` and `y ∈ ℝˢ` with `yᵀ V = a + θ b`, there exists `r ∈ W_ℚ` with
   `y - r ∈ U` and `(a + θ b) - rᵀ V = f + θ g` for some `f, g ∈ F_U`.

Unconditional, Mathlib-only; the paper's side condition `1 ≤ s ≤ k - 1` is not needed, and
effective computability in (1) and (4) is not formalized (Lean states existence). -/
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
  sorry

/-- **Proposition 7.2 (semialgebraic characterization step over `ℝ`).**
Let `M` be a real `d × d` matrix diagonalizable over `ℝ` (`P⁻¹ M P` diagonal for an invertible
real matrix `P`) and let `T` be a quantifier-free semialgebraic formula over `ℝ`. Then there
exists a quantifier-free semialgebraic formula `Φ` over `ℝ` such that for every `x ∈ ℝ^d`,
`Φ.Holds x ↔ {n : ℕ | T.Holds ((M ^ n) *ᵥ x)}.Infinite`.

Unconditional, Mathlib-only; computability of `Φ` over `ℝ_alg` and the Tarski–Seidenberg decision
of `∃ x ∈ S, Φ(x)` are not formalized. -/
theorem prop_7_2_real_spectrum_inf {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∃ P : Matrix (Fin d) (Fin d) ℝ, IsUnit P ∧ Matrix.IsDiag (P⁻¹ * M * P))
    (T : SemialgFormula d) :
    ∃ Φ : SemialgFormula d, ∀ x : Fin d → ℝ,
      Φ.Holds x ↔ {n : ℕ | T.Holds ((M ^ n) *ᵥ x)}.Infinite :=
  sorry

end MultipleReachabilityRegistry
