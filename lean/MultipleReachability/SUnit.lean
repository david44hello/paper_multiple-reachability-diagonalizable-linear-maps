/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.SUnit.SubspaceStep

/-!
# Theorem 3.1 (the paper's effective `S`-unit theorem), given Theorem 2.1

Theorem 3.1 is derived from Theorem 2.1 in Appendix A.1. Here Theorem 2.1 enters as the explicit
hypothesis `AlpogeSubspace` (statement only, UNREFEREED), so `theorem_3_1` is proved GIVEN that
statement. Lean states the EXISTENCE of a bound `B_unit` that depends only on `m`, `d = [K : ℚ]`,
`log |disc K|`, `Σ_S` and `H_a` and is non-decreasing in its last three arguments. Its explicit
computability, the point of "effective", is not formalized (the existence of such a uniform bound
also follows from classical ineffective results).
-/

@[expose] public section

namespace MultipleReachability

open NumberField Height

section Heights

variable {K : Type} [Field K] [NumberField K]

/-! ### Height facts on Mathlib's unnormalized heights `logHeight = d · h` -/

private lemma finrank_pos_real : (0 : ℝ) < Module.finrank ℚ K := by
  exact_mod_cast Module.finrank_pos

/-- `h(α) = logHeight₁ α / d`. -/
private lemma hgt₁_eq_logHeight₁ (α : K) : hgt₁ α = logHeight₁ α / Module.finrank ℚ K := by
  rw [hgt₁, hgt, logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma hgt₁_nonneg (α : K) : 0 ≤ hgt₁ α := by
  rw [hgt₁_eq_logHeight₁]
  exact div_nonneg (zero_le_logHeight₁ α) finrank_pos_real.le

private lemma logHeight₁_le_of_hgt₁_le {α : K} {H : ℝ} (h : hgt₁ α ≤ H) :
    logHeight₁ α ≤ Module.finrank ℚ K * H := by
  rw [hgt₁_eq_logHeight₁, div_le_iff₀ finrank_pos_real] at h
  rwa [mul_comm]

private lemma hgt₁_le_of_logHeight₁_le {α : K} {H : ℝ}
    (h : logHeight₁ α ≤ Module.finrank ℚ K * H) : hgt₁ α ≤ H := by
  rw [hgt₁_eq_logHeight₁, div_le_iff₀ finrank_pos_real, mul_comm]
  exact h

/-- Projection to two coordinates: `h(x_i / x_j) ≤ h(x)`. -/
private lemma logHeight₁_div_le {ι : Type*} [Finite ι] (x : ι → K) (i j : ι) :
    logHeight₁ (x i / x j) ≤ logHeight x := by
  have hx : ![x i, x j] = x ∘ ![i, j] := by
    ext k
    fin_cases k <;> rfl
  rw [logHeight₁_div_eq_logHeight, hx]
  exact logHeight_comp_le _ _

private lemma logHeight₁_div_le_add (u v : K) :
    logHeight₁ (u / v) ≤ logHeight₁ u + logHeight₁ v := by
  rw [div_eq_mul_inv, ← logHeight₁_inv v]
  exact logHeight₁_mul_le u v⁻¹

/-- `h(Σ_{i ∈ s} f_i) ≤ log #s + Σ_{i ∈ s} h(f_i)`, unnormalized. -/
private lemma logHeight₁_sum_le_finrank {α : Type*} (s : Finset α) (f : α → K) :
    logHeight₁ (∑ i ∈ s, f i) ≤
      Module.finrank ℚ K * Real.log s.card + ∑ i ∈ s, logHeight₁ (f i) := by
  have h := logHeight₁_sum_le s f
  rwa [totalWeight_eq_finrank] at h

private lemma logHeight_prod_le {ι α : Type*} [Finite ι] (s : Finset α) (g : α → ι → K) :
    logHeight (∏ c ∈ s, g c) ≤ ∑ c ∈ s, logHeight (g c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact (logHeight_mul_le _ _).trans (add_le_add le_rfl ih)

private lemma logHeight_mulSingle_le {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι) (u : K) :
    logHeight (Pi.mulSingle i u) ≤ logHeight₁ u := by
  have h : (Pi.mulSingle i u : ι → K) = ![u, 1] ∘ fun j => if j = i then 0 else 1 := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [h, logHeight₁_eq_logHeight]
  exact logHeight_comp_le _ _

/-- `h(x) ≤ Σ_i h(x_i)`, unnormalized. -/
private lemma logHeight_le_sum {ι : Type*} [Fintype ι] (x : ι → K) :
    logHeight x ≤ ∑ i, logHeight₁ (x i) := by
  classical
  calc logHeight x = logHeight (∏ i, Pi.mulSingle i (x i)) := by
        rw [Finset.univ_prod_mulSingle]
    _ ≤ ∑ i, logHeight (Pi.mulSingle i (x i)) := logHeight_prod_le _ _
    _ ≤ ∑ i, logHeight₁ (x i) := Finset.sum_le_sum fun i _ => logHeight_mulSingle_le i (x i)

/-- `h(x) ≤ Σ_i h(x_i / x_j)` for `x_j ≠ 0`, unnormalized. -/
private lemma logHeight_le_sum_div {ι : Type*} [Fintype ι] (x : ι → K) {j : ι} (hj : x j ≠ 0) :
    logHeight x ≤ ∑ i, logHeight₁ (x i / x j) := by
  rw [← logHeight_smul_eq_logHeight x (inv_ne_zero hj)]
  refine (logHeight_le_sum _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-! ### Nondegenerate solutions on an arbitrary finite index type -/

/-- `x` is an `S`-unit solution of `Σ a_i x_i = 0` with nonzero coefficients and without a proper
non-empty vanishing subsum. -/
private def IsNondegSol {ι : Type} [Fintype ι] (S : Finset (FinitePlace K)) (a x : ι → K) :
    Prop :=
  (∀ i, a i ≠ 0) ∧ (∀ i, IsSUnit S (x i)) ∧ ∑ i, a i * x i = 0 ∧
    ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i * x i ≠ 0

private lemma reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    {S : Finset (FinitePlace K)} {a x : ι → K} (h : IsNondegSol S a x) :
    IsNondegSol S (a ∘ e) (x ∘ e) := by
  classical
  obtain ⟨ha, hx, hsum, hnd⟩ := h
  refine ⟨fun k => ha (e k), fun k => hx (e k), (Equiv.sum_comp e fun i => a i * x i).trans hsum,
    fun I hI hIu => ?_⟩
  have hmap : ∑ i ∈ I.map e.toEmbedding, a i * x i = ∑ k ∈ I, a (e k) * x (e k) :=
    Finset.sum_map I e.toEmbedding fun i => a i * x i
  intro h0
  refine hnd _ hI.map (fun hu => hIu ?_) (hmap.trans h0)
  ext k
  have hk : e k ∈ I.map e.toEmbedding := by
    rw [hu]
    exact Finset.mem_univ _
  simpa using hk

/-- The subsystem on a vanishing subsum without proper vanishing subsums. -/
private lemma isNondegSol_restrict {ι : Type} [Fintype ι] (S : Finset (FinitePlace K))
    (b x : ι → K) (P : Finset ι) (hb : ∀ i ∈ P, b i ≠ 0) (hx : ∀ i, IsSUnit S (x i))
    (hsum : ∑ i ∈ P, b i * x i = 0)
    (hmin : ∀ Q ⊆ P, Q.Nonempty → Q ≠ P → ∑ i ∈ Q, b i * x i ≠ 0) :
    IsNondegSol S (fun i : P => b i) (fun i : P => x i) := by
  classical
  refine ⟨fun i => hb i i.2, fun i => hx i, (Finset.sum_coe_sort P fun i => b i * x i).trans hsum,
    fun Q hQ hQu => ?_⟩
  have hmap : ∑ i ∈ Q.map (Function.Embedding.subtype (· ∈ P)), b i * x i =
      ∑ i ∈ Q, b i * x i :=
    Finset.sum_map Q (Function.Embedding.subtype (· ∈ P)) fun i => b i * x i
  intro h0
  refine hmin _ (fun i hi => ?_) hQ.map (fun hQP => ?_) (hmap.trans h0)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    exact j.2
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ Q := by
      by_contra hall
      exact hQu (Finset.eq_univ_iff_forall.mpr fun j => by
        by_contra hj
        exact hall ⟨j, hj⟩)
    have hjm : (j : ι) ∈ Q.map (Function.Embedding.subtype (· ∈ P)) := by
      rw [hQP]
      exact j.2
    obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp hjm
    have hkj' : k = j := Subtype.ext hkj
    exact hj (hkj' ▸ hk)

omit [NumberField K] in
/-- A vanishing subsum of `Σ c_i x_i = 0` (all `x_i ≠ 0`) of minimal size, supported where
`c ≠ 0`; it has no proper non-empty vanishing subsum. -/
private lemma exists_minimal_vanishing {ι : Type} [Fintype ι] (c x : ι → K) (hc : c ≠ 0)
    (hsum : ∑ i, c i * x i = 0) :
    ∃ I : Finset ι, I.Nonempty ∧ (∀ i ∈ I, c i ≠ 0) ∧ ∑ i ∈ I, c i * x i = 0 ∧
      ∀ Q ⊆ I, Q.Nonempty → Q ≠ I → ∑ i ∈ Q, c i * x i ≠ 0 := by
  classical
  let F : Finset (Finset ι) := Finset.univ.filter fun P =>
    P.Nonempty ∧ (∀ i ∈ P, c i ≠ 0) ∧ ∑ i ∈ P, c i * x i = 0
  have hF : F.Nonempty := by
    refine ⟨Finset.univ.filter fun i => c i ≠ 0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · rw [Finset.sum_filter_of_ne fun i _ h => left_ne_zero_of_mul h]
      exact hsum
  obtain ⟨I, hIF, hImin⟩ := Finset.exists_min_image F Finset.card hF
  obtain ⟨-, hIne, hIc, hIsum⟩ := Finset.mem_filter.mp hIF
  refine ⟨I, hIne, hIc, hIsum, fun Q hQI hQne hQI' hQsum => hQI' ?_⟩
  exact Finset.eq_of_subset_of_card_le hQI (hImin Q (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hQne, fun i hi => hIc i (hQI hi), hQsum⟩))

end Heights

/-! ### The bound `B_unit`, by recursion on the number of terms -/

/-- The bound `B_0 = SB(r, r+1, d, 0) (1 + (r+1) H + D + s + 2 (r+1) d H)` of the Subspace step. -/
private noncomputable def bound0 (d : ℕ) (D s : ℝ) (r : ℕ) (H : ℝ) : ℝ :=
  (subspaceBound r (r + 1) d 0 : ℝ) * (1 + (r + 1) * H + D + s + 2 * (r + 1) * d * H)

/-- The height bound `4^r (r+1)² (1 + (r+1) H)` of the hyperplane in the Subspace step. -/
private noncomputable def boundY (r : ℕ) (H : ℝ) : ℝ :=
  4 ^ r * (r + 1) ^ 2 * (1 + (r + 1) * H)

/-- The bound for `r + 1` terms in the first alternative of the Subspace step. -/
private noncomputable def boundA (d : ℕ) (D s : ℝ) (r : ℕ) (H : ℝ) : ℝ :=
  2 * r * (bound0 d D s r H + H) + Real.log r

/-- The bound for `r + 1` terms, given the bound `B` (as a function of `H`) for at most `r`
terms: first alternative, or the two applications of `B` in the second alternative. -/
private noncomputable def stepBound (d : ℕ) (D s : ℝ) (B : ℝ → ℝ) (r : ℕ) (H : ℝ) : ℝ :=
  max (boundA d D s r H) ((r + 1 : ℕ) * max (B (boundY r H))
    (B (max H (Real.log (r + 1 : ℕ) + (r + 1 : ℕ) * (H + B (boundY r H))))))

/-- The bound for at most `n` terms (`n ≥ 2`), as a function of `H`. -/
private noncomputable def bnd (d : ℕ) (D s : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun H => 2 * H
  | 1 => fun H => 2 * H
  | 2 => fun H => 2 * H
  | r + 3 => fun H => max (bnd d D s (r + 2) H) (stepBound d D s (bnd d D s (r + 2)) (r + 2) H)

private lemma bound0_mono (d r : ℕ) {D₁ D₂ s₁ s₂ H₁ H₂ : ℝ} (hD : D₁ ≤ D₂) (hs : s₁ ≤ s₂)
    (hH : H₁ ≤ H₂) : bound0 d D₁ s₁ r H₁ ≤ bound0 d D₂ s₂ r H₂ := by
  unfold bound0
  gcongr

private lemma boundY_mono (r : ℕ) {H₁ H₂ : ℝ} (hH : H₁ ≤ H₂) : boundY r H₁ ≤ boundY r H₂ := by
  unfold boundY
  gcongr

private lemma boundA_mono (d r : ℕ) {D₁ D₂ s₁ s₂ H₁ H₂ : ℝ} (hD : D₁ ≤ D₂) (hs : s₁ ≤ s₂)
    (hH : H₁ ≤ H₂) : boundA d D₁ s₁ r H₁ ≤ boundA d D₂ s₂ r H₂ := by
  unfold boundA
  have h0 := bound0_mono d r hD hs hH
  gcongr

/-- Monotonicity of the bound in `(D, s, H)`. -/
private theorem bnd_mono (d : ℕ) : ∀ (n : ℕ) (D₁ D₂ s₁ s₂ H₁ H₂ : ℝ), D₁ ≤ D₂ → s₁ ≤ s₂ →
    H₁ ≤ H₂ → bnd d D₁ s₁ n H₁ ≤ bnd d D₂ s₂ n H₂
  | 0, _, _, _, _, _, _, _, _, hH => by simp only [bnd]; linarith
  | 1, _, _, _, _, _, _, _, _, hH => by simp only [bnd]; linarith
  | 2, _, _, _, _, _, _, _, _, hH => by simp only [bnd]; linarith
  | r + 3, D₁, D₂, s₁, s₂, H₁, H₂, hD, hs, hH => by
    have ih := bnd_mono d (r + 2) D₁ D₂ s₁ s₂
    have hY := ih _ _ hD hs (boundY_mono (r + 2) hH)
    simp only [bnd, stepBound]
    refine max_le_max (ih _ _ hD hs hH) (max_le_max (boundA_mono d _ hD hs hH) ?_)
    refine mul_le_mul_of_nonneg_left (max_le_max hY (ih _ _ hD hs (max_le_max hH ?_)))
      (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hH hY) (by positivity))

/-- Theorem 3.1 for every index type with between `2` and `n` elements, with the bound `bnd n`
(in unnormalized form `logHeight x ≤ d · bnd`). -/
private def Claim (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K)) (ι : Type) [Fintype ι]
    (a x : ι → K) (H : ℝ), 2 ≤ Fintype.card ι → Fintype.card ι ≤ n → IsNondegSol S a x →
    (∀ i, hgt₁ (a i) ≤ H) →
    logHeight x ≤ Module.finrank ℚ K *
      bnd (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) n H

section Induction

variable {K : Type} [Field K] [NumberField K]

/-- Two terms: `x_2 / x_1 = -a_1 / a_2`, so `h(x) ≤ h(a_1) + h(a_2) ≤ 2 H`. -/
private lemma base_fin {a x : Fin 2 → K} (ha : ∀ i, a i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hsum : ∑ i, a i * x i = 0) {H : ℝ}
    (hH : ∀ i, logHeight₁ (a i) ≤ Module.finrank ℚ K * H) :
    logHeight x ≤ Module.finrank ℚ K * (2 * H) := by
  rw [Fin.sum_univ_two] at hsum
  have h1 : x 1 / x 0 = -(a 0 / a 1) := by
    rw [div_eq_iff (hx 0)]
    field_simp [ha 1]
    linear_combination hsum
  calc logHeight x ≤ ∑ i, logHeight₁ (x i / x 0) := logHeight_le_sum_div x (hx 0)
    _ = logHeight₁ (x 0 / x 0) + logHeight₁ (x 1 / x 0) := Fin.sum_univ_two _
    _ ≤ 0 + (logHeight₁ (a 0) + logHeight₁ (a 1)) := by
      rw [div_self (hx 0), logHeight₁_one, h1, logHeight₁_neg]
      exact add_le_add le_rfl (logHeight₁_div_le_add _ _)
    _ ≤ Module.finrank ℚ K * (2 * H) := by linarith [hH 0, hH 1]

private lemma claim_two {S : Finset (FinitePlace K)} {ι : Type} [Fintype ι]
    (hcard : Fintype.card ι = 2) {a x : ι → K} {H : ℝ} (hsol : IsNondegSol S a x)
    (hH : ∀ i, hgt₁ (a i) ≤ H) : logHeight x ≤ Module.finrank ℚ K * (2 * H) := by
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨ha, hx, hsum, -⟩ := reindex e hsol
  rw [← logHeight_comp_equiv e x]
  exact base_fin ha (fun i => (hx i).1) hsum fun i => logHeight₁_le_of_hgt₁_le (hH (e i))

/-- First alternative of the Subspace step: from `h(x') ≤ B_0`, `x_m` is a linear combination
of `x'` with coefficients `-a_i / a_m`, so `h(x) ≤ 2 r (B_0 + H) + log r`. -/
private lemma caseA {R : ℕ} (hR : 2 ≤ R) {a x : Fin (R + 1) → K} (ha : ∀ i, a i ≠ 0)
    (hx : ∀ i, x i ≠ 0) (hsum : ∑ i, a i * x i = 0) {H B₀ : ℝ}
    (hH : ∀ i, logHeight₁ (a i) ≤ Module.finrank ℚ K * H)
    (hB : logHeight (Fin.init x) ≤ Module.finrank ℚ K * B₀) :
    logHeight x ≤ Module.finrank ℚ K * (2 * R * (B₀ + H) + Real.log R) := by
  obtain ⟨j₀, -⟩ : ∃ j : Fin R, True := ⟨⟨0, by omega⟩, trivial⟩
  have hx₀ := hx (Fin.castSucc j₀)
  have hal := ha (Fin.last R)
  -- the coordinates of `x'` relative to `x_{j₀}`
  have h1 : ∀ j : Fin R, logHeight₁ (x (Fin.castSucc j) / x (Fin.castSucc j₀)) ≤
      Module.finrank ℚ K * B₀ := fun j => (logHeight₁_div_le (Fin.init x) j j₀).trans hB
  have hs : ∑ j : Fin R, a (Fin.castSucc j) * x (Fin.castSucc j) =
      -(a (Fin.last R) * x (Fin.last R)) := by
    rw [Fin.sum_univ_castSucc] at hsum
    linear_combination hsum
  -- the last coordinate relative to `x_{j₀}`
  have h2 : x (Fin.last R) / x (Fin.castSucc j₀) = ∑ j : Fin R,
      -(a (Fin.castSucc j) / a (Fin.last R)) * (x (Fin.castSucc j) / x (Fin.castSucc j₀)) := by
    calc x (Fin.last R) / x (Fin.castSucc j₀)
        = -(a (Fin.last R) * x (Fin.castSucc j₀))⁻¹ * -(a (Fin.last R) * x (Fin.last R)) := by
          rw [neg_mul_neg, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hal, one_mul,
            div_eq_inv_mul]
      _ = -(a (Fin.last R) * x (Fin.castSucc j₀))⁻¹ *
          ∑ j : Fin R, a (Fin.castSucc j) * x (Fin.castSucc j) := by rw [hs]
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : logHeight₁ (x (Fin.last R) / x (Fin.castSucc j₀)) ≤
      Module.finrank ℚ K * Real.log R + R * (Module.finrank ℚ K * H + Module.finrank ℚ K * H +
        Module.finrank ℚ K * B₀) := by
    rw [h2]
    refine (logHeight₁_sum_le_finrank _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine add_le_add le_rfl ?_
    calc ∑ j : Fin R, logHeight₁
          (-(a (Fin.castSucc j) / a (Fin.last R)) * (x (Fin.castSucc j) / x (Fin.castSucc j₀)))
        ≤ ∑ _j : Fin R, (Module.finrank ℚ K * H + Module.finrank ℚ K * H +
            Module.finrank ℚ K * B₀) := Finset.sum_le_sum fun j _ => by
          refine (logHeight₁_mul_le _ _).trans ?_
          rw [logHeight₁_neg]
          linarith [logHeight₁_div_le_add (a (Fin.castSucc j)) (a (Fin.last R)),
            hH (Fin.castSucc j), hH (Fin.last R), h1 j]
      _ = R * (Module.finrank ℚ K * H + Module.finrank ℚ K * H + Module.finrank ℚ K * B₀) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc logHeight x ≤ ∑ i, logHeight₁ (x i / x (Fin.castSucc j₀)) := logHeight_le_sum_div x hx₀
    _ = ∑ j : Fin R, logHeight₁ (x (Fin.castSucc j) / x (Fin.castSucc j₀)) +
        logHeight₁ (x (Fin.last R) / x (Fin.castSucc j₀)) := Fin.sum_univ_castSucc _
    _ ≤ R * (Module.finrank ℚ K * B₀) + (Module.finrank ℚ K * Real.log R +
        R * (Module.finrank ℚ K * H + Module.finrank ℚ K * H + Module.finrank ℚ K * B₀)) := by
        refine add_le_add ?_ h3
        calc ∑ j : Fin R, logHeight₁ (x (Fin.castSucc j) / x (Fin.castSucc j₀))
            ≤ ∑ _j : Fin R, Module.finrank ℚ K * B₀ := Finset.sum_le_sum fun j _ => h1 j
          _ = R * (Module.finrank ℚ K * B₀) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Module.finrank ℚ K * (2 * R * (B₀ + H) + Real.log R) := by ring

/-- Second alternative, the collapse: if the ratios `x_i / x_{i₀}` (`i ∈ I`) have height at most
`C`, replace the terms over `I` by `a'_{i₀} x_{i₀}` with `a'_{i₀} = Σ_{i ∈ I} a_i x_i / x_{i₀}`;
the collapsed equation on `J = {i₀} ∪ Iᶜ` has fewer terms and bounds the remaining ratios. -/
private lemma collapse_bound {S : Finset (FinitePlace K)} {R : ℕ} (ih : Claim R) {ι : Type}
    [Fintype ι] (hcard : Fintype.card ι = R + 1) {a x : ι → K} {H : ℝ}
    (hsol : IsNondegSol S a x) (hH : ∀ i, hgt₁ (a i) ≤ H) {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hIu : I ≠ Finset.univ) (hI2 : 2 ≤ I.card) {C : ℝ}
    (hC : ∀ i ∈ I, logHeight₁ (x i / x i₀) ≤ Module.finrank ℚ K * C) :
    logHeight x ≤ Module.finrank ℚ K * ((R + 1 : ℕ) * max C
      (bnd (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) R
        (max H (Real.log (R + 1 : ℕ) + (R + 1 : ℕ) * (H + C))))) := by
  classical
  obtain ⟨ha, hx, hsum, hnd⟩ := hsol
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  have hx0 : ∀ i, x i ≠ 0 := fun i => (hx i).1
  have hH0 : 0 ≤ H := (hgt₁_nonneg _).trans (hH i₀)
  have hC0 : 0 ≤ C := by
    have h := (zero_le_logHeight₁ _).trans (hC i₀ hi₀)
    nlinarith
  have hIcard : I.card ≤ R := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hIu)
    rw [Finset.card_univ, hcard] at h
    omega
  -- the collapsed coefficient `α = Σ_{i ∈ I} a_i x_i / x_{i₀}`
  obtain ⟨α, hα⟩ : ∃ α : K, α = ∑ i ∈ I, a i * (x i / x i₀) := ⟨_, rfl⟩
  have hαx : α * x i₀ = ∑ i ∈ I, a i * x i := by
    rw [hα, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, div_mul_cancel₀ _ (hx0 i₀)]
  have hα0 : α ≠ 0 := by
    intro h
    exact hnd I ⟨i₀, hi₀⟩ hIu (by rw [← hαx, h, zero_mul])
  have hαH : hgt₁ α ≤ Real.log (R + 1 : ℕ) + (R + 1 : ℕ) * (H + C) := by
    apply hgt₁_le_of_logHeight₁_le
    rw [hα]
    calc logHeight₁ (∑ i ∈ I, a i * (x i / x i₀))
        ≤ Module.finrank ℚ K * Real.log I.card + ∑ i ∈ I, logHeight₁ (a i * (x i / x i₀)) :=
          logHeight₁_sum_le_finrank _ _
      _ ≤ Module.finrank ℚ K * Real.log I.card +
          ∑ _i ∈ I, (Module.finrank ℚ K * H + Module.finrank ℚ K * C) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
          exact (logHeight₁_mul_le _ _).trans
            (add_le_add (logHeight₁_le_of_hgt₁_le (hH i)) (hC i hi))
      _ = Module.finrank ℚ K * (Real.log I.card + I.card * (H + C)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ Module.finrank ℚ K * (Real.log (R + 1 : ℕ) + (R + 1 : ℕ) * (H + C)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hd.le
          · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < I.card))
              (by exact_mod_cast (by omega : I.card ≤ R + 1))
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : I.card ≤ R + 1))
              (by linarith)
  -- the collapsed system on `J = {i₀} ∪ Iᶜ`, with coefficients `a'`
  obtain ⟨a', ha'⟩ : ∃ a' : ι → K, a' = Function.update a i₀ α := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset ι, J = insert i₀ Iᶜ := ⟨_, rfl⟩
  have hi₀c : i₀ ∉ Iᶜ := by
    rw [Finset.mem_compl]
    exact not_not.mpr hi₀
  have hi₀J : i₀ ∈ J := by
    rw [hJ]
    exact Finset.mem_insert_self _ _
  have ha'_ne : ∀ i, i ≠ i₀ → a' i = a i := fun i hi => by rw [ha', Function.update_of_ne hi]
  have ha'_i₀ : a' i₀ = α := by rw [ha', Function.update_self]
  -- a subsum over `P ⊆ J` through `i₀` is the subsum of the original over `I ∪ (P \ {i₀})`
  have key : ∀ P ⊆ J, i₀ ∈ P → ∑ i ∈ P, a' i * x i = ∑ i ∈ I ∪ P.erase i₀, a i * x i := by
    intro P hPJ hi₀P
    have hdisj : Disjoint I (P.erase i₀) := by
      rw [Finset.disjoint_left]
      intro i hiI hiP
      have hne := (Finset.mem_erase.mp hiP).1
      have hiJ := hPJ (Finset.mem_of_mem_erase hiP)
      rw [hJ, Finset.mem_insert, Finset.mem_compl] at hiJ
      tauto
    rw [← Finset.add_sum_erase P _ hi₀P, Finset.sum_union hdisj, ← hαx, ha'_i₀]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [ha'_ne i (Finset.mem_erase.mp hi).1]
  have hsolJ : IsNondegSol S (fun j : J => a' j) (fun j : J => x j) := by
    refine isNondegSol_restrict S a' x J (fun j _ => ?_) hx ?_ fun Q hQJ hQne hQJ' => ?_
    · by_cases hj : j = i₀
      · rw [hj, ha'_i₀]
        exact hα0
      · rw [ha'_ne j hj]
        exact ha j
    · rw [key J subset_rfl hi₀J, hJ, Finset.erase_insert hi₀c, Finset.union_compl]
      exact hsum
    · by_cases hi₀Q : i₀ ∈ Q
      · rw [key Q hQJ hi₀Q]
        refine hnd _ ⟨i₀, Finset.mem_union_left _ hi₀⟩ fun hu => ?_
        obtain ⟨j, hjJ, hjQ⟩ :=
          Finset.not_subset.mp fun h => hQJ' (Finset.Subset.antisymm hQJ h)
        have hj₀ : j ≠ i₀ := fun h => hjQ (h ▸ hi₀Q)
        have hjI : j ∉ I := by
          rw [hJ, Finset.mem_insert, Finset.mem_compl] at hjJ
          tauto
        have hjU : j ∈ I ∪ Q.erase i₀ := by
          rw [hu]
          exact Finset.mem_univ j
        rw [Finset.mem_union, Finset.mem_erase] at hjU
        tauto
      · have hQ : ∑ i ∈ Q, a' i * x i = ∑ i ∈ Q, a i * x i :=
          Finset.sum_congr rfl fun i hi => by rw [ha'_ne i fun h => hi₀Q (h ▸ hi)]
        rw [hQ]
        refine hnd Q hQne fun hu => hi₀Q ?_
        rw [hu]
        exact Finset.mem_univ i₀
  have hJH : ∀ j : J, hgt₁ (a' j) ≤ max H (Real.log (R + 1 : ℕ) + (R + 1 : ℕ) * (H + C)) := by
    intro j
    by_cases hj : (j : ι) = i₀
    · rw [hj, ha'_i₀]
      exact le_max_of_le_right hαH
    · rw [ha'_ne j hj]
      exact le_max_of_le_left (hH j)
  have hJcard : J.card + I.card = R + 2 := by
    rw [hJ, Finset.card_insert_of_notMem hi₀c, Finset.card_compl, hcard]
    omega
  -- the induction hypothesis on the collapsed system
  have hJbound := ih K S J (fun j => a' j) (fun j => x j)
    (max H (Real.log (R + 1 : ℕ) + (R + 1 : ℕ) * (H + C)))
    (by rw [Fintype.card_coe]; omega) (by rw [Fintype.card_coe]; omega) hsolJ hJH
  have hJx : ∀ i ∈ J, logHeight₁ (x i / x i₀) ≤ _ := fun i hi =>
    (logHeight₁_div_le (fun j : J => x j) ⟨i, hi⟩ ⟨i₀, hi₀J⟩).trans hJbound
  -- every ratio `x_i / x_{i₀}` is bounded, and `h(x) ≤ Σ_i h(x_i / x_{i₀})`
  calc logHeight x ≤ ∑ i, logHeight₁ (x i / x i₀) := logHeight_le_sum_div x (hx0 i₀)
    _ ≤ ∑ _i : ι, Module.finrank ℚ K * max C
        (bnd (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) R
          (max H (Real.log (R + 1 : ℕ) + (R + 1 : ℕ) * (H + C)))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hiI : i ∈ I
        · exact (hC i hiI).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le)
        · have hiJ : i ∈ J := by
            rw [hJ]
            exact Finset.mem_insert_of_mem (Finset.mem_compl.mpr hiI)
          exact (hJx i hiJ).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        ring

/-- Second alternative of the Subspace step, for a relation `Σ c_i x_i = 0` with `c ≠ 0`,
`c_{i₁} = 0` for some `i₁`, and `h(c_i) ≤ H_c`: a minimal vanishing subsum `I` (`2 ≤ |I| ≤ r`)
is bounded by induction, then the collapse bounds the rest. -/
private lemma caseB {S : Finset (FinitePlace K)} {R : ℕ} (ih : Claim R) {ι : Type} [Fintype ι]
    (hcard : Fintype.card ι = R + 1) {a x : ι → K} {H : ℝ} (hsol : IsNondegSol S a x)
    (hH : ∀ i, hgt₁ (a i) ≤ H) {c : ι → K} {Hc : ℝ} (hc0 : c ≠ 0) (hc1 : ∃ i, c i = 0)
    (hcx : ∑ i, c i * x i = 0) (hcH : ∀ i, hgt₁ (c i) ≤ Hc) :
    logHeight x ≤ Module.finrank ℚ K * ((R + 1 : ℕ) *
      max (bnd (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) R Hc)
      (bnd (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) R
        (max H (Real.log (R + 1 : ℕ) + (R + 1 : ℕ) *
          (H + bnd (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) R Hc))))) := by
  classical
  have hx0 : ∀ i, x i ≠ 0 := fun i => (hsol.2.1 i).1
  obtain ⟨I, hIne, hIc, hIsum, hImin⟩ := exists_minimal_vanishing c x hc0 hcx
  obtain ⟨i₁, hi₁⟩ := hc1
  have hIu : I ≠ Finset.univ := fun h => hIc i₁ (by rw [h]; exact Finset.mem_univ i₁) hi₁
  have hI2 : 2 ≤ I.card := by
    by_contra hlt
    have hI1 : I.card = 1 := by
      have := hIne.card_pos
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI1
    rw [Finset.sum_singleton] at hIsum
    exact mul_ne_zero (hIc i (Finset.mem_singleton_self i)) (hx0 i) hIsum
  have hIcard : I.card ≤ R := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hIu)
    rw [Finset.card_univ, hcard] at h
    omega
  -- the induction hypothesis on the subsum over `I`
  have hIbound := ih K S I (fun i => c i) (fun i => x i) Hc (by rw [Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; omega) (isNondegSol_restrict S c x I hIc hsol.2.1 hIsum hImin)
    fun i => hcH i
  obtain ⟨i₀, hi₀⟩ := hIne
  exact collapse_bound ih hcard hsol hH hi₀ hIu hI2 fun i hi =>
    (logHeight₁_div_le (fun j : I => x j) ⟨i, hi⟩ ⟨i₀, hi₀⟩).trans hIbound

/-- The inductive step for `r + 1 ≥ 3` terms indexed by `Fin (r + 1)`: apply the Subspace step. -/
private lemma step_fin (hA : AlpogeSubspace) {S : Finset (FinitePlace K)} {R : ℕ} (hR : 2 ≤ R)
    (ih : Claim R) {a x : Fin (R + 1) → K} {H : ℝ} (hsol : IsNondegSol S a x)
    (hH : ∀ i, hgt₁ (a i) ≤ H) :
    logHeight x ≤ Module.finrank ℚ K * stepBound (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|)
      (logNormSum S) (bnd (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) R)
      R H := by
  obtain ⟨ha, hx, hsum, hnd⟩ := hsol
  have hd : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real
  rcases subspace_step hA S R hR a x H ha hH hx hsum with h0 | ⟨y, hy0, hyx, hyh⟩
  · -- first alternative: `h(x') ≤ B_0`
    have hB : logHeight (Fin.init x) ≤ Module.finrank ℚ K *
        bound0 (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) R H := by
      rw [hgt, div_le_iff₀ hd] at h0
      rw [mul_comm]
      exact h0
    exact (caseA hR ha (fun i => (hx i).1) hsum (fun i => logHeight₁_le_of_hgt₁_le (hH i)) hB).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le)
  · -- second alternative: `y · x' = 0`; normalize `y` and extend it by `0`
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy0
    let c : Fin (R + 1) → K := Fin.snoc (α := fun _ => K) (fun j => y j / y j₀) 0
    have hc_cs : ∀ j : Fin R, c (Fin.castSucc j) = y j / y j₀ := fun j => by simp [c]
    have hc_last : c (Fin.last R) = 0 := by simp [c]
    have hc0 : c ≠ 0 := Function.ne_iff.mpr ⟨Fin.castSucc j₀, by
      rw [hc_cs, div_self hj₀]
      exact one_ne_zero⟩
    have hcx : ∑ i, c i * x i = 0 := by
      rw [Fin.sum_univ_castSucc, hc_last, zero_mul, add_zero]
      have hyx' : ∑ j : Fin R, y j * x (Fin.castSucc j) = 0 := hyx
      calc ∑ j : Fin R, c (Fin.castSucc j) * x (Fin.castSucc j)
          = (y j₀)⁻¹ * ∑ j : Fin R, y j * x (Fin.castSucc j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [hc_cs]; ring
        _ = 0 := by rw [hyx', mul_zero]
    have hY : hgt y ≤ boundY R H := hyh
    have hY0 : 0 ≤ boundY R H := (div_nonneg (logHeight_nonneg y) hd.le).trans hY
    have hcH : ∀ i, hgt₁ (c i) ≤ boundY R H := by
      intro i
      cases i using Fin.lastCases with
      | last =>
        rw [hc_last, hgt₁_eq_logHeight₁, logHeight₁_zero, zero_div]
        exact hY0
      | cast j =>
        rw [hc_cs]
        apply hgt₁_le_of_logHeight₁_le
        rw [hgt, div_le_iff₀ hd] at hY
        calc logHeight₁ (y j / y j₀) ≤ logHeight y := logHeight₁_div_le y j j₀
          _ ≤ Module.finrank ℚ K * boundY R H := by linarith
    exact (caseB ih (Fintype.card_fin _) ⟨ha, hx, hsum, hnd⟩ hH hc0 ⟨Fin.last R, hc_last⟩ hcx
      hcH).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le)

/-- The inductive step for an arbitrary index type with `r + 1 ≥ 3` elements. -/
private lemma step (hA : AlpogeSubspace) {S : Finset (FinitePlace K)} {R : ℕ} (hR : 2 ≤ R)
    (ih : Claim R) {ι : Type} [Fintype ι] (hcard : Fintype.card ι = R + 1) {a x : ι → K}
    {H : ℝ} (hsol : IsNondegSol S a x) (hH : ∀ i, hgt₁ (a i) ≤ H) :
    logHeight x ≤ Module.finrank ℚ K * stepBound (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|)
      (logNormSum S) (bnd (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) R)
      R H := by
  let e : Fin (R + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  rw [← logHeight_comp_equiv e x]
  exact step_fin hA hR ih (reindex e hsol) fun i => hH (e i)

end Induction

/-- The claim for every `n`, by induction on `n`. -/
private theorem claim_all (hA : AlpogeSubspace) : ∀ n, Claim n
  | 0 => by
    intro K _ _ S ι _ a x H h2 hn _ _
    omega
  | 1 => by
    intro K _ _ S ι _ a x H h2 hn _ _
    omega
  | 2 => by
    intro K _ _ S ι _ a x H h2 hn hsol hH
    simp only [bnd]
    exact claim_two (by omega) hsol hH
  | r + 3 => by
    intro K _ _ S ι _ a x H h2 hn hsol hH
    have hd : (0 : ℝ) ≤ Module.finrank ℚ K := finrank_pos_real.le
    simp only [bnd]
    rcases Nat.lt_or_ge (Fintype.card ι) (r + 3) with hlt | hge
    · exact (claim_all hA (r + 2) K S ι a x H h2 (by omega) hsol hH).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hd)
    · exact (step hA (by omega) (claim_all hA (r + 2)) (by omega) hsol hH).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hd)

/-- **Theorem 3.1** (the paper's effective `S`-unit theorem; Lean states the existence of the
uniform bound), GIVEN Theorem 2.1 (`AlpogeSubspace`, UNREFEREED). There is a bound
`B_unit(m, d, log |disc K|, Σ_S, H_a)`, non-decreasing in each of its last three arguments,
such that for every number field `K` of degree `d`, finite set `S` of finite places,
`m ≥ 2` and `a_1, …, a_m ∈ K^×` with `max_i h(a_i) ≤ H_a`, every solution `x ∈ (𝒪_{K,S}^×)^m` of
`a_1 x_1 + ⋯ + a_m x_m = 0` without a proper non-empty vanishing subsum has
`h(x_1, …, x_m) ≤ B_unit(m, d, log |disc K|, Σ_S, H_a)`. -/
theorem theorem_3_1 (hA : AlpogeSubspace) :
    ∃ Bunit : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ,
      (∀ (m d : ℕ) (D₁ D₂ s₁ s₂ H₁ H₂ : ℝ), D₁ ≤ D₂ → s₁ ≤ s₂ → H₁ ≤ H₂ →
          Bunit m d D₁ s₁ H₁ ≤ Bunit m d D₂ s₂ H₂) ∧
        ∀ (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K)) (m : ℕ), 2 ≤ m →
          ∀ (a x : Fin m → K) (Ha : ℝ), (∀ i, a i ≠ 0) → (∀ i, hgt₁ (a i) ≤ Ha) →
          (∀ i, IsSUnit S (x i)) → ∑ i, a i * x i = 0 →
          (∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i * x i ≠ 0) →
          hgt x ≤ Bunit m (Module.finrank ℚ K) (Real.log |(discr K : ℝ)|) (logNormSum S) Ha := by
  refine ⟨fun m d D s H => bnd d D s m H, fun m d D₁ D₂ s₁ s₂ H₁ H₂ hD hs hH =>
    bnd_mono d m D₁ D₂ s₁ s₂ H₁ H₂ hD hs hH, ?_⟩
  intro K _ _ S m hm a x Ha ha hHa hx hsum hnd
  have h := claim_all hA m K S (Fin m) a x Ha (by rw [Fintype.card_fin]; exact hm)
    (Fintype.card_fin m).le ⟨ha, hx, hsum, hnd⟩ hHa
  rw [hgt, div_le_iff₀ finrank_pos_real, mul_comm]
  exact h

end MultipleReachability
