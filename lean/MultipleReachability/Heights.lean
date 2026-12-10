/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Defs.Heights

/-!
# Heights: Section 2.3 and Lemma 2.2

* `hgt_eq` — `h(x) = log H_K(x) / d` with `H_K(x) = ∏_w ‖x‖_w^{n_w} ∏_v ‖x‖_v` for `x ≠ 0`;
* `hgt_nonneg_smul` — `h(x) ≥ 0` and `h(λx) = h(x)` for `λ ∈ K^×`;
* `hgt_elementary` — the elementary inequalities of Section 2.3:
  `h(αβ) ≤ h(α) + h(β)`, `h(α⁻¹) = h(α)`, `h(α₁ + ⋯ + α_n) ≤ Σ h(α_i) + log n`,
  `h(x_1, …, x_r) ≤ Σ h(x_i)`;
* `liouville` — Liouville's inequality `exp(-d h(α)) ≤ |α|_{w₀} ≤ exp(d h(α))`;
* `lemma_2_2_a` — Lemma 2.2(a), finiteness of the projective points of bounded height (the words
  "explicitly enumerable, of cardinality explicitly bounded in terms of `r`, `d`, `B`" are not
  formalized);
* `lemma_2_2_b` — Lemma 2.2(b), the place-support bound `Σ_{v ∈ S(α)} log N(𝔭_v) ≤ 2 d h(α)`.
-/

@[expose] public section

namespace MultipleReachability

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The degree `d = [K : ℚ]` is positive. -/
private lemma finrank_pos_real : (0 : ℝ) < Module.finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos

/-- `d · h(x)` is Mathlib's (unnormalized) logarithmic height. -/
private lemma finrank_mul_hgt {n : ℕ} (x : Fin n → K) :
    (Module.finrank ℚ K : ℝ) * hgt x = Height.logHeight x := by
  unfold hgt
  field_simp [finrank_pos_real.ne']

/-- `h(α) = h(1, α)` is Mathlib's `logHeight₁ α` divided by `d`. -/
private lemma hgt₁_eq_logHeight₁ (α : K) :
    hgt₁ α = Height.logHeight₁ α / (Module.finrank ℚ K : ℝ) := by
  rw [hgt₁, hgt, Height.logHeight_swap, Height.logHeight₁_eq_logHeight]

/-- `d · h(α) = logHeight₁ α`. -/
private lemma finrank_mul_hgt₁ (α : K) :
    (Module.finrank ℚ K : ℝ) * hgt₁ α = Height.logHeight₁ α := by
  rw [hgt₁_eq_logHeight₁]
  field_simp [finrank_pos_real.ne']

/-- `log |β|_w ≤ logHeight₁ β` for every infinite place `w`: the term of `w` in the sum formula
for `logHeight₁ β` dominates `log |β|_w`, and all other terms are nonnegative. -/
private lemma log_le_logHeight₁ (β : K) (w : InfinitePlace K) :
    Real.log (w β) ≤ Height.logHeight₁ β := by
  rw [NumberField.logHeight₁_eq]
  have h1 : Real.log (w β) ≤ Real.posLog (w β) := by
    rw [Real.posLog_apply]; exact le_max_right _ _
  have h2 : Real.posLog (w β) ≤ (w.mult : ℝ) * Real.posLog (w β) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h3 : (w.mult : ℝ) * Real.posLog (w β) ≤
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v β) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v β))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h4 : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v β) :=
    finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

/-- `h(x_1, …, x_r) ≤ Σ h(1, x_i)` before normalization: `x` is obtained from the
"multiplication table" of the tuples `(x_i, 1)` by restricting to the indices that pick `x_i`
in exactly one factor. -/
private lemma logHeight_le_sum_logHeight₁ {r : ℕ} (x : Fin r → K) :
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i) := by
  let F : (Fin r → Fin 2) → K := fun I ↦ ∏ a, ![x a, 1] (I a)
  have hF : Height.logHeight F = ∑ a, Height.logHeight ![x a, 1] :=
    Height.logHeight_fun_prod_eq (x := fun a ↦ ![x a, 1]) fun a h ↦ by
      simpa using congrFun h 1
  let f : Fin r → (Fin r → Fin 2) := fun i a ↦ if a = i then 0 else 1
  have hxf : x = F ∘ f := by
    ext i
    simp only [F, f, Function.comp_apply]
    rw [Fintype.prod_eq_single i fun a ha ↦ by simp [ha]]
    simp
  calc Height.logHeight x = Height.logHeight (F ∘ f) := by rw [← hxf]
    _ ≤ Height.logHeight F := Height.logHeight_comp_le f F
    _ = ∑ i, Height.logHeight₁ (x i) := by
      rw [hF]; simp [Height.logHeight₁_eq_logHeight]

/-- If `|β|_v > 1` at a finite place `v`, then `|β|_v ≥ N(𝔭_v)`: the value `|β|_v` is an integer
power `N(𝔭_v)^k`, and `N(𝔭_v) > 1` forces `k ≥ 1`. -/
private lemma absNorm_le_of_one_lt (v : FinitePlace K) {β : K} (h : 1 < v β) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ v β := by
  have hβ : β ≠ 0 := by rintro rfl; simp at h; linarith
  have hN : (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v β = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((v.maximalIdeal.valuation K).ne_zero_iff.mpr hβ)]
    exact ⟨_, by push_cast; rfl⟩
  rw [hk] at h ⊢
  calc (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
      = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ _ := zpow_le_zpow_right₀ hN.le ((one_lt_zpow_iff_right₀ hN).mp h)

/-- For `α ≠ 0` and a finite place with `|α|_v ≠ 1`: `log N(𝔭_v) ≤ log⁺ |α|_v + log⁺ |α⁻¹|_v`. -/
private lemma log_absNorm_le (v : FinitePlace K) {α : K} (hα : α ≠ 0) (h : v α ≠ 1) :
    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      Real.posLog (v α) + Real.posLog (v α⁻¹) := by
  have hpos : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).trans' one_pos
  have key {β : K} (hβ : 1 < v β) :
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ Real.posLog (v β) := by
    rw [Real.posLog_apply]
    exact (Real.log_le_log hpos (absNorm_le_of_one_lt v hβ)).trans (le_max_right _ _)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · -- `|α|_v < 1`, so `|α⁻¹|_v > 1`
    have : 1 < v α⁻¹ := by
      rw [map_inv₀]; exact one_lt_inv₀ (FinitePlace.pos_iff.mpr hα) |>.mpr hlt
    linarith [key this, Real.posLog_nonneg (x := v α)]
  · linarith [key hgt, Real.posLog_nonneg (x := v α⁻¹)]

/-- A finite partial sum of the finite-place part of `logHeight₁ β` is at most `logHeight₁ β`. -/
private lemma sum_posLog_le_logHeight₁ {β : K} (hβ : β ≠ 0) (s : Finset (FinitePlace K)) :
    ∑ v ∈ s, Real.posLog (v β) ≤ Height.logHeight₁ β := by
  classical
  have hfin : (Function.support fun v : FinitePlace K ↦ Real.posLog (v β)).Finite :=
    (FinitePlace.hasFiniteMulSupport hβ).subset fun v hv h1 ↦ hv (by simp [h1])
  have hsum : ∑ v ∈ s, Real.posLog (v β) ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v β) := by
    rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hfin.toFinset) fun v hv ↦ by simp [hv]]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ ↦ Real.posLog_nonneg
  have hinf : 0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w β) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [NumberField.logHeight₁_eq]
  linarith

/-- **Section 2.3.** For `x ≠ 0`,
`h(x) = log ((∏_w ‖x‖_w^{n_w}) ∏_v ‖x‖_v) / d` with `‖x‖_u = max_i |x_i|_u`. -/
theorem hgt_eq {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    hgt x = Real.log ((∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) *
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) / (Module.finrank ℚ K : ℝ) := by
  unfold hgt
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]

/-- **Section 2.3.** `h(x) ≥ 0`, and `h` is invariant under `x ↦ λ x` for `λ ∈ K^×`. -/
theorem hgt_nonneg_smul {n : ℕ} (x : Fin n → K) (c : K) (hc : c ≠ 0) :
    0 ≤ hgt x ∧ hgt (c • x) = hgt x := by
  refine ⟨div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _), ?_⟩
  unfold hgt
  rw [Height.logHeight_smul_eq_logHeight x hc]

/-- **Section 2.3, the elementary inequalities.** -/
theorem hgt_elementary :
    (∀ α β : K, hgt₁ (α * β) ≤ hgt₁ α + hgt₁ β) ∧
      (∀ α : K, hgt₁ α⁻¹ = hgt₁ α) ∧
      (∀ (n : ℕ) (α : Fin n → K), hgt₁ (∑ i, α i) ≤ ∑ i, hgt₁ (α i) + Real.log n) ∧
      (∀ (r : ℕ) (x : Fin r → K), hgt x ≤ ∑ i, hgt₁ (x i)) := by
  have hd := finrank_pos_real (K := K)
  refine ⟨fun α β ↦ ?_, fun α ↦ ?_, fun n α ↦ ?_, fun r x ↦ ?_⟩
  · -- `h(αβ) ≤ h(α) + h(β)`
    simp only [hgt₁_eq_logHeight₁, ← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le α β) hd.le
  · -- `h(α⁻¹) = h(α)`
    simp only [hgt₁_eq_logHeight₁, Height.logHeight₁_inv]
  · -- `h(α₁ + ⋯ + α_n) ≤ Σ h(α_i) + log n`; Mathlib's extra term is `d log n`
    have h := Height.logHeight₁_sum_le Finset.univ α
    rw [NumberField.totalWeight_eq_finrank, Finset.card_univ, Fintype.card_fin] at h
    simp only [hgt₁_eq_logHeight₁, ← Finset.sum_div]
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  · -- `h(x) ≤ Σ h(x_i)`
    simp only [hgt₁_eq_logHeight₁, ← Finset.sum_div, hgt]
    exact div_le_div_of_nonneg_right (logHeight_le_sum_logHeight₁ x) hd.le

/-- **Liouville's inequality** (Section 2.3). For `α ∈ K^×` and every infinite place `w₀`,
`exp(-d h(α)) ≤ |α|_{w₀} ≤ exp(d h(α))`. -/
theorem liouville (α : K) (hα : α ≠ 0) (w₀ : InfinitePlace K) :
    Real.exp (-(Module.finrank ℚ K : ℝ) * hgt₁ α) ≤ w₀ α ∧
      w₀ α ≤ Real.exp ((Module.finrank ℚ K : ℝ) * hgt₁ α) := by
  have hpos : 0 < w₀ α := InfinitePlace.pos_iff.mpr hα
  have hup : Real.log (w₀ α) ≤ (Module.finrank ℚ K : ℝ) * hgt₁ α := by
    rw [finrank_mul_hgt₁]; exact log_le_logHeight₁ α w₀
  -- the same bound for `α⁻¹`, with `h(α⁻¹) = h(α)` and `|α⁻¹|_{w₀} = |α|_{w₀}⁻¹`
  have hlow : -Real.log (w₀ α) ≤ (Module.finrank ℚ K : ℝ) * hgt₁ α := by
    rw [finrank_mul_hgt₁, ← Height.logHeight₁_inv, ← Real.log_inv, ← map_inv₀]
    exact log_le_logHeight₁ α⁻¹ w₀
  rw [← Real.exp_log hpos]
  constructor
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr hup

/-- **Lemma 2.2(a)** (effective Northcott property, finiteness part). For `r ≥ 1` and `B ≥ 0`
the projective points `[y] ∈ ℙ^{r-1}(K)` with `h(y) ≤ B` are finitely many: every `y ≠ 0` has
exactly one normalized multiple `c y` (`c ≠ 0`, first nonzero coordinate `1`), and the normalized
`y` with `h(y) ≤ B` form a finite set. Not formalized: the enumeration and the explicit bound on
the number of points in terms of `r`, `d` and `B`. -/
theorem lemma_2_2_a (r : ℕ) (B : ℝ) :
    {y : Fin r → K | IsNormalizedTuple y ∧ hgt y ≤ B}.Finite ∧
      ∀ y : Fin r → K, y ≠ 0 → ∃! c : K, c ≠ 0 ∧ IsNormalizedTuple (c • y) := by
  have hd := finrank_pos_real (K := K)
  refine ⟨?_, fun y hy ↦ ?_⟩
  · -- every coordinate of a normalized `y` with `h(y) ≤ B` has `logHeight₁ ≤ d B` (Northcott)
    refine (Set.Finite.pi' fun _ ↦
      NumberField.finite_setOfPred_logHeight₁_le K ((Module.finrank ℚ K : ℝ) * B)).subset ?_
    rintro y ⟨⟨j, hj, -⟩, hB⟩ i
    have hyij : y ∘ ![i, j] = ![y i, 1] := by
      ext k; fin_cases k <;> simp [hj]
    calc Height.logHeight₁ (y i) = Height.logHeight (y ∘ ![i, j]) := by
          rw [hyij, Height.logHeight₁_eq_logHeight]
      _ ≤ Height.logHeight y := Height.logHeight_comp_le _ _
      _ = (Module.finrank ℚ K : ℝ) * hgt y := (finrank_mul_hgt y).symm
      _ ≤ (Module.finrank ℚ K : ℝ) * B := mul_le_mul_of_nonneg_left hB hd.le
  · -- the normalizing factor is the inverse of the first nonzero coordinate `y j₀`
    obtain ⟨j₀, hj₀, hmin⟩ :=
      wellFounded_lt.has_min {i | y i ≠ 0} (Function.ne_iff.mp hy)
    have hyj₀ : y j₀ ≠ 0 := hj₀
    have hbelow : ∀ i < j₀, y i = 0 := fun i hi ↦ by
      by_contra h; exact hmin i h hi
    refine ⟨(y j₀)⁻¹, ⟨inv_ne_zero hyj₀, j₀, by simp [hyj₀], fun i hi ↦ by simp [hbelow i hi]⟩, ?_⟩
    rintro c ⟨hc, j, hj, hlt⟩
    simp only [Pi.smul_apply, smul_eq_mul] at hj hlt
    have hyj : y j ≠ 0 := by rintro h; simp [h] at hj
    have hzero : ∀ i < j, y i = 0 := fun i hi ↦ by simpa [hc] using hlt i hi
    -- the index `j` of `c • y` is the first nonzero index `j₀` of `y`
    have hjj : j = j₀ := by
      rcases lt_trichotomy j j₀ with h | h | h
      · exact absurd (hbelow j h) hyj
      · exact h
      · exact absurd (hzero j₀ h) hyj₀
    subst hjj
    exact eq_inv_of_mul_eq_one_left hj

/-- **Lemma 2.2(b)** (place-support bound). For `α ∈ K^×` the set `S(α)` of finite places with
`|α|_v ≠ 1` is finite, and `Σ_{v ∈ S(α)} log N(𝔭_v) ≤ d h(α) + d h(α⁻¹) = 2 d h(α)` (stated for
every finite subset of `S(α)`, which is the same as for `S(α)` itself). -/
theorem lemma_2_2_b (α : K) (hα : α ≠ 0) :
    {v : FinitePlace K | v α ≠ 1}.Finite ∧
      (∀ s : Finset (FinitePlace K), (∀ v ∈ s, v α ≠ 1) →
        logNormSum s ≤ (Module.finrank ℚ K : ℝ) * hgt₁ α + (Module.finrank ℚ K : ℝ) * hgt₁ α⁻¹) ∧
      hgt₁ α⁻¹ = hgt₁ α := by
  have hinv : hgt₁ α⁻¹ = hgt₁ α := hgt_elementary.2.1 α
  refine ⟨(FinitePlace.hasFiniteMulSupport hα).subset fun v hv ↦ hv, fun s hs ↦ ?_, hinv⟩
  rw [finrank_mul_hgt₁, finrank_mul_hgt₁]
  calc logNormSum s ≤ ∑ v ∈ s, (Real.posLog (v α) + Real.posLog (v α⁻¹)) :=
        Finset.sum_le_sum fun v hv ↦ log_absNorm_le v hα (hs v hv)
    _ = ∑ v ∈ s, Real.posLog (v α) + ∑ v ∈ s, Real.posLog (v α⁻¹) := Finset.sum_add_distrib
    _ ≤ Height.logHeight₁ α + Height.logHeight₁ α⁻¹ :=
        add_le_add (sum_posLog_le_logHeight₁ hα s) (sum_posLog_le_logHeight₁ (inv_ne_zero hα) s)

end MultipleReachability
