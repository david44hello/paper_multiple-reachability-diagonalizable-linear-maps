/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Defs.Slope
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Rational-function representation of a solution of `yᵀ V = a + θ b`

In the proof of Lemma 6.1 a solution `y ∈ ℝˢ` of `yᵀ (A + θ B) = a + θ b` (with `a, b` rational and
`V` of full row rank) lies in `ℚ(θ)ˢ`, so `y = P(θ) / q(θ)` with `P ∈ ℚ[Y]ˢ` and a common monic
denominator `q`. Since `θ` is transcendental, the identity `Pᵀ (A + Y B) = q (a + Y b)` holds in `ℚ[Y]ᵏ`.
-/

@[expose] public section

namespace MultipleReachability

open Matrix Polynomial

variable {s k : ℕ} {θ : ℝ} {A B : Matrix (Fin s) (Fin k) ℤ}

/-- An entry of `V = A + θ B`. -/
private lemma slopeMatrix_apply (i : Fin s) (j : Fin k) :
    slopeMatrix θ A B i j = (A i j : ℝ) + θ * (B i j : ℝ) := by
  simp [slopeMatrix]

/-- A `ℚ(θ)`-linear retraction `π : ℝ → ℚ(θ)` of the inclusion. -/
private lemma exists_adjoin_retraction (θ : ℝ) :
    ∃ π : ℝ →ₗ[IntermediateField.adjoin ℚ ({θ} : Set ℝ)] IntermediateField.adjoin ℚ ({θ} : Set ℝ),
      ∀ x : IntermediateField.adjoin ℚ ({θ} : Set ℝ), π (x : ℝ) = x := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (IntermediateField.adjoin ℚ ({θ} : Set ℝ)) ℝ)
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ⟨π, fun x => LinearMap.congr_fun hπ x⟩

/-- A member of `ℚ(θ)` is `r(θ)/d(θ)` with `d ≠ 0`, written without division. -/
private lemma exists_frac {x : ℝ} (hx : x ∈ IntermediateField.adjoin ℚ ({θ} : Set ℝ)) :
    ∃ r d : ℚ[X], d ≠ 0 ∧ x * aeval θ d = aeval θ r := by
  obtain ⟨r, d, h⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ x).mp hx
  by_cases hd : aeval θ d = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    rw [h, hd, div_zero]
    simp
  · refine ⟨r, d, fun h0 => hd (by simp [h0]), ?_⟩
    rw [h, div_mul_cancel₀ _ hd]

/-- Elements of `ℚ(θ)ˢ` have a common monic denominator. -/
private lemma exists_common_denom {x : Fin s → ℝ}
    (hx : ∀ i, x i ∈ IntermediateField.adjoin ℚ ({θ} : Set ℝ)) :
    ∃ (P : Fin s → ℚ[X]) (q : ℚ[X]), q.Monic ∧ ∀ i, x i * aeval θ q = aeval θ (P i) := by
  classical
  choose r d hd hrd using fun i => exists_frac (hx i)
  set q0 : ℚ[X] := ∏ i, d i with hq0def
  have hq0 : q0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  refine ⟨fun i => r i * (∏ i' ∈ Finset.univ.erase i, d i') * C q0.leadingCoeff⁻¹,
    q0 * C q0.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hq0, fun i => ?_⟩
  have hq0i : aeval θ q0 = aeval θ (d i) * aeval θ (∏ i' ∈ Finset.univ.erase i, d i') := by
    rw [← map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [map_mul, map_mul, map_mul, hq0i, ← hrd i]
  ring

/-- Every coordinate of the solution `y` lies in `ℚ(θ)`. -/
theorem mem_adjoin_of_vecMul_eq (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i)
    (a b : Fin k → ℚ) (y : Fin s → ℝ)
    (hy : y ᵥ* slopeMatrix θ A B = fun j => (a j : ℝ) + θ * b j) (i : Fin s) :
    y i ∈ IntermediateField.adjoin ℚ ({θ} : Set ℝ) := by
  set K := IntermediateField.adjoin ℚ ({θ} : Set ℝ) with hK
  have hθK : θ ∈ K := IntermediateField.mem_adjoin_simple_self ℚ θ
  have hratK : ∀ r : ℚ, (r : ℝ) ∈ K := fun r => by
    simp
  have hVK : ∀ i j, slopeMatrix θ A B i j ∈ K := fun i j => by
    rw [slopeMatrix_apply]
    exact K.add_mem (K.intCast_mem _) (K.mul_mem hθK (K.intCast_mem _))
  have hwK : ∀ j, (a j : ℝ) + θ * b j ∈ K := fun j =>
    K.add_mem (hratK _) (K.mul_mem hθK (hratK _))
  obtain ⟨π, hπ⟩ := exists_adjoin_retraction θ
  have hπmul : ∀ (v x : ℝ), v ∈ K → ((π (v * x) : K) : ℝ) = v * π x := fun v x hv => by
    have h1 : v * x = (⟨v, hv⟩ : K) • x := by
      rw [IntermediateField.smul_def, smul_eq_mul]
    rw [h1, map_smul, smul_eq_mul, IntermediateField.coe_mul]
  set y' : Fin s → ℝ := fun i => (π (y i) : ℝ) with hy'
  have key : y' ᵥ* slopeMatrix θ A B = y ᵥ* slopeMatrix θ A B := by
    funext j
    have h1 : (y' ᵥ* slopeMatrix θ A B) j = ((π ((y ᵥ* slopeMatrix θ A B) j) : K) : ℝ) := by
      simp only [vecMul, dotProduct, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (y i), hπmul _ _ (hVK i j), hy', mul_comm]
    rw [h1, hy]
    have h2 := congrArg (fun z : K => (z : ℝ)) (hπ ⟨_, hwK j⟩)
    exact h2
  have hinj := Matrix.vecMul_injective_iff.mpr hV
  have hyi := congrFun (hinj key) i
  rw [← hyi]
  exact (π (y i)).2

/-- `y = P(θ)/q(θ)` with `q` monic, and `Pᵀ (A + Y B) = q (a + Y b)` in `ℚ[Y]ᵏ`. -/
theorem exists_poly_rep (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i)
    (a b : Fin k → ℚ) (y : Fin s → ℝ)
    (hy : y ᵥ* slopeMatrix θ A B = fun j => (a j : ℝ) + θ * b j) :
    ∃ (P : Fin s → ℚ[X]) (q : ℚ[X]), q.Monic ∧ (∀ i, y i * aeval θ q = aeval θ (P i)) ∧
      ∀ j, ∑ i, P i * (C (A i j : ℚ) + X * C (B i j : ℚ)) = q * (C (a j) + X * C (b j)) := by
  obtain ⟨P, q, hq, hPq⟩ :=
    exists_common_denom fun i => mem_adjoin_of_vecMul_eq hV a b y hy i
  refine ⟨P, q, hq, hPq, fun j => ?_⟩
  rw [← sub_eq_zero]
  apply transcendental_iff.mp hθ
  have hj := congrFun hy j
  simp only [vecMul, dotProduct, slopeMatrix_apply] at hj
  have e : aeval θ (∑ i, P i * (C (A i j : ℚ) + X * C (B i j : ℚ)) - q * (C (a j) + X * C (b j)))
      = aeval θ q * (∑ i, y i * ((A i j : ℝ) + θ * (B i j : ℝ)) - ((a j : ℝ) + θ * b j)) := by
    simp only [map_sub, map_sum, map_mul, map_add, aeval_C, aeval_X, ← hPq, mul_sub,
      Finset.mul_sum, eq_ratCast, Rat.cast_intCast]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hj, sub_self, mul_zero]

end MultipleReachability
