/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Defs.Slope
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Field

/-!
# Comparing coefficients in `Pᵀ (A + Y B) = q κ`

The step of the proof of Lemma 6.1 (1) that compares coefficients of powers of `Y`: if
`Pᵀ (A + Y B) = q κ` in `ℚ[Y]ᵏ` with `q ≠ 0`, and `E` is the `ℚ`-span of the coefficient vectors of
`P`, then `dim_ℚ (Aᵀ E + Bᵀ E) ≤ dim_ℚ E`. Also: if `y q(θ) = P(θ)` with `q(θ) ≠ 0`, then `y` lies in
the real span of `E`.
-/

@[expose] public section

namespace MultipleReachability

open Matrix Polynomial Module

variable {s k : ℕ}

/-- The `ℚ`-span of the coefficient vectors `(P i).coeff m`, `m ∈ ℕ`, of `P ∈ ℚ[Y]ˢ`. -/
noncomputable def coeffSpan (P : Fin s → ℚ[X]) : Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ (Set.range fun m : ℕ => fun i => (P i).coeff m)

private lemma coeff_identity_zero (A B : Matrix (Fin s) (Fin k) ℤ) (P : Fin s → ℚ[X])
    (q : ℚ[X]) (κ : Fin k → ℚ)
    (h : ∀ j, ∑ i, P i * (C (A i j : ℚ) + X * C (B i j : ℚ)) = q * C (κ j)) :
    (fun i => (P i).coeff 0) ᵥ* A.map (Int.cast : ℤ → ℚ) = q.coeff 0 • κ := by
  funext j
  have hj := congrArg (fun p => Polynomial.coeff p 0) (h j)
  simp only [finsetSum_coeff, mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_X_zero,
    zero_mul, add_zero] at hj
  simpa [vecMul, dotProduct] using hj

private lemma coeff_identity_succ (A B : Matrix (Fin s) (Fin k) ℤ) (P : Fin s → ℚ[X])
    (q : ℚ[X]) (κ : Fin k → ℚ)
    (h : ∀ j, ∑ i, P i * (C (A i j : ℚ) + X * C (B i j : ℚ)) = q * C (κ j)) (m : ℕ) :
    (fun i => (P i).coeff (m + 1)) ᵥ* A.map (Int.cast : ℤ → ℚ) +
      (fun i => (P i).coeff m) ᵥ* B.map (Int.cast : ℤ → ℚ) = q.coeff (m + 1) • κ := by
  funext j
  have hj := congrArg (fun p => Polynomial.coeff p (m + 1)) (h j)
  simp only [finsetSum_coeff, mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_X,
    Finset.sum_add_distrib] at hj
  simpa [vecMul, dotProduct] using hj

/-- Comparing coefficients: `dim_ℚ F_E ≤ dim_ℚ E` for `E` the span of the coefficients of `P`. -/
theorem finrank_pencilImage_coeffSpan_le (A B : Matrix (Fin s) (Fin k) ℤ) (P : Fin s → ℚ[X])
    (q : ℚ[X]) (hq : q ≠ 0) (κ : Fin k → ℚ)
    (h : ∀ j, ∑ i, P i * (C (A i j : ℚ) + X * C (B i j : ℚ)) = q * C (κ j)) :
    finrank ℚ (pencilImage A B (coeffSpan P)) ≤ finrank ℚ (coeffSpan P) := by
  have h0 := coeff_identity_zero A B P q κ h
  have hsucc := coeff_identity_succ A B P q κ h
  set Aq := A.map (Int.cast : ℤ → ℚ) with hAq
  set Bq := B.map (Int.cast : ℤ → ℚ) with hBq
  set E := coeffSpan P with hE
  set c : ℕ → Fin s → ℚ := fun m i => (P i).coeff m with hc
  set L := E.map Aq.vecMulLinear with hL
  have hcE : ∀ m, c m ∈ E := fun m => Submodule.subset_span ⟨m, rfl⟩
  have hAL : ∀ v ∈ E, v ᵥ* Aq ∈ L := fun v hv => Submodule.mem_map_of_mem hv
  have hle : pencilImage A B E ≤ (ℚ ∙ κ) ⊔ L := by
    refine sup_le le_sup_right ?_
    rw [hE, coeffSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    have hB : Bq.vecMulLinear (c m) = q.coeff (m + 1) • κ - c (m + 1) ᵥ* Aq := by
      rw [← hsucc m]; simp [hc]
    rw [SetLike.mem_coe, hB]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self κ)))
      (Submodule.mem_sup_right (hAL _ (hcE (m + 1))))
  refine (Submodule.finrank_mono hle).trans ?_
  by_cases hκ : κ ∈ L
  · rw [sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hκ)]
    exact Submodule.finrank_map_le _ _
  · have hκ0 : κ ≠ 0 := fun h0' => hκ (h0' ▸ L.zero_mem)
    obtain ⟨v, hvE, hv0, hvA⟩ : ∃ v ∈ E, v ≠ 0 ∧ v ᵥ* Aq = 0 := by
      by_contra hcon
      push Not at hcon
      have step : ∀ v ∈ E, ∀ a : ℚ, v ᵥ* Aq = a • κ → a = 0 ∧ v = 0 := by
        intro v hv a hva
        have ha : a = 0 := by
          by_contra ha
          apply hκ
          have : κ = a⁻¹ • (v ᵥ* Aq) := by rw [hva, smul_smul, inv_mul_cancel₀ ha, one_smul]
          rw [this]
          exact L.smul_mem _ (hAL v hv)
        refine ⟨ha, ?_⟩
        by_contra hv0
        exact hcon v hv hv0 (by rw [hva, ha, zero_smul])
      have key : ∀ m, q.coeff m = 0 ∧ c m = 0 := by
        intro m
        induction m with
        | zero => exact step (c 0) (hcE 0) (q.coeff 0) h0
        | succ m ih =>
          refine step (c (m + 1)) (hcE (m + 1)) (q.coeff (m + 1)) ?_
          have hm : (fun i => (P i).coeff m) = 0 := ih.2
          rw [← hsucc m, hm, Matrix.zero_vecMul, add_zero]
      exact hq (Polynomial.ext fun m => by simp [(key m).1])
    set g := Aq.vecMulLinear ∘ₗ E.subtype with hg
    have hrange : LinearMap.range g = L := by
      rw [hg, LinearMap.range_comp, Submodule.range_subtype]
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange] at hrn
    have hker : 0 < finrank ℚ (LinearMap.ker g) := by
      refine Nat.pos_of_ne_zero fun hz => hv0 ?_
      have hmem : (⟨v, hvE⟩ : E) ∈ LinearMap.ker g := by simpa [hg] using hvA
      rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at hmem
      simpa using congrArg Subtype.val hmem
    calc finrank ℚ ↥((ℚ ∙ κ) ⊔ L) ≤ finrank ℚ (ℚ ∙ κ) + finrank ℚ L :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ = 1 + finrank ℚ L := by rw [finrank_span_singleton hκ0]
      _ ≤ finrank ℚ E := by omega

/-- If `y q(θ) = P(θ)` coordinatewise and `q(θ) ≠ 0`, then `y ∈ span_ℝ (coeffSpan P)`. -/
theorem mem_span_coeffSpan (P : Fin s → ℚ[X]) (q : ℚ[X]) (θ : ℝ) (y : Fin s → ℝ)
    (hq : aeval θ q ≠ 0) (hy : ∀ i, y i * aeval θ q = aeval θ (P i)) :
    y ∈ Submodule.span ℝ (ratIncl s '' (coeffSpan P : Set (Fin s → ℚ))) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, (P i).natDegree < N :=
    ⟨Finset.univ.sup (fun i => (P i).natDegree) + 1, fun i =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i))⟩
  have hgen : ∀ m, ratIncl s (fun i => (P i).coeff m) ∈
      Submodule.span ℝ (ratIncl s '' (coeffSpan P : Set (Fin s → ℚ))) := fun m =>
    Submodule.subset_span ⟨_, Submodule.subset_span ⟨m, rfl⟩, rfl⟩
  have hyeq : y = ∑ m ∈ Finset.range N,
      (θ ^ m / aeval θ q) • ratIncl s (fun i => (P i).coeff m) := by
    funext i
    rw [Finset.sum_apply, eq_div_of_mul_eq hq (hy i), aeval_eq_sum_range' (hN i), Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [ratIncl, Algebra.smul_def]
    ring
  rw [hyeq]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hgen m)

end MultipleReachability
