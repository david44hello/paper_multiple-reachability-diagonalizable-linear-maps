/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Defs.Alpoge
public import MultipleReachability.Heights
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
# Appendix A.1: the application of Theorem 2.1 in the proof of Theorem 3.1

In the inductive step of the proof of Theorem 3.1 (`m = r + 1 ≥ 3` terms), put
`x' = (x_1, …, x_r)`, `S' = S ∪ ⋃_i S(a_i)`, and the `R = m` linear forms `L_i = X_i` (`i ≤ r`),
`L_m = -(1/a_m) Σ_{i ≤ r} a_i X_i`, so that `L_m(x') = x_m`. At every place `u` (infinite, or in
`S'`) the frame omits one index `j(u)` maximizing `|x_i|_u`. The product formula then gives
`Π(L, S', f_I, f_F; x') ≤ exp(-(r+1) d h(x'))`, and Theorem 2.1 with `t = 0` and `T = S'` yields:
either `h(x') ≤ B_0` or `x'` lies on a hyperplane `y · x' = 0` with `h(y) ≤ 4^r (r+1)² (1 + m H_a)`,
where `B_0 = SB(r, m, d, 0) (1 + m H_a + log |disc K| + Σ_S + 2 m d H_a)`.

In the Lean proof below Theorem 2.1 is applied with `T = S` itself: its Lean statement puts no
condition on the coefficients of the forms, the product formula only needs every `x_i` to be an
`S`-unit, and `Σ_S ≤ Σ_S + 2 m d H_a` because `H_a ≥ 0`.
-/

@[expose] public section

namespace MultipleReachability

open NumberField

variable {K : Type*} [Field K]

/-! ### Step 2: the linear forms `L_i = X_i` (`i ≤ r`) and `L_m = -(1/a_m) Σ_{i ≤ r} a_i X_i` -/

/-- The `r + 1` linear forms on `Kʳ` of the Subspace step. -/
private def stepForms {r : ℕ} (a : Fin (r + 1) → K) : Fin (r + 1) → Fin r → K :=
  Fin.snoc (α := fun _ => Fin r → K) (fun k => Pi.single k 1)
    (fun k => -(a k.castSucc / a (Fin.last r)))

private lemma stepForms_castSucc {r : ℕ} (a : Fin (r + 1) → K) (k : Fin r) :
    stepForms a k.castSucc = Pi.single k 1 := by
  simp [stepForms]

private lemma stepForms_last {r : ℕ} (a : Fin (r + 1) → K) :
    stepForms a (Fin.last r) = fun k => -(a k.castSucc / a (Fin.last r)) := by
  simp [stepForms]

/-- `L_k(z) = z_k` for `k ≤ r`. -/
private lemma stepForms_castSucc_dot {r : ℕ} (a : Fin (r + 1) → K) (k : Fin r) (z : Fin r → K) :
    stepForms a k.castSucc ⬝ᵥ z = z k := by
  rw [stepForms_castSucc, single_dotProduct, one_mul]

/-- The relation `Σ_l a_l L_l(z) = 0` for every `z`. -/
private lemma sum_mul_stepForms_dot {r : ℕ} (a : Fin (r + 1) → K) (ha : a (Fin.last r) ≠ 0)
    (z : Fin r → K) : ∑ l, a l * (stepForms a l ⬝ᵥ z) = 0 := by
  rw [Fin.sum_univ_castSucc, stepForms_last]
  simp only [stepForms_castSucc_dot]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  field_simp
  ring

/-- At the solution: `L_l(x') = x_l` for every `l` (the last one by `Σ_i a_i x_i = 0`). -/
private lemma stepForms_dot_init {r : ℕ} (a x : Fin (r + 1) → K) (ha : a (Fin.last r) ≠ 0)
    (hsum : ∑ i, a i * x i = 0) (l : Fin (r + 1)) : stepForms a l ⬝ᵥ Fin.init x = x l := by
  induction l using Fin.lastCases with
  | last =>
    have hrel := sum_mul_stepForms_dot a ha (Fin.init x)
    rw [Fin.sum_univ_castSucc] at hrel hsum
    simp only [stepForms_castSucc_dot, Fin.init] at hrel
    exact mul_left_cancel₀ ha (by linear_combination hrel - hsum)
  | cast k => exact stepForms_castSucc_dot a k _

/-! ### Step 3: any `r` of the `r + 1` forms are linearly independent -/

/-- If `L_l(z) = 0` for every `l ≠ j`, then `z = 0`: the relation gives `a_j L_j(z) = 0`. -/
private lemma eq_zero_of_stepForms_dot {r : ℕ} (a : Fin (r + 1) → K) (ha : ∀ i, a i ≠ 0)
    (j : Fin (r + 1)) (z : Fin r → K) (hz : ∀ i, stepForms a (j.succAbove i) ⬝ᵥ z = 0) :
    z = 0 := by
  have hoff : ∀ l, l ≠ j → stepForms a l ⬝ᵥ z = 0 := fun l hl => by
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
    exact hz i
  have hrel := sum_mul_stepForms_dot a (ha _) z
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [hoff l hl, mul_zero])
    (fun hj => absurd (Finset.mem_univ j) hj)] at hrel
  have hj : stepForms a j ⬝ᵥ z = 0 := (mul_eq_zero.1 hrel).resolve_left (ha j)
  funext k
  rw [Pi.zero_apply, ← stepForms_castSucc_dot a k z]
  by_cases hk : k.castSucc = j
  · rw [hk]
    exact hj
  · exact hoff _ hk

private lemma stepForms_linearIndependent {r : ℕ} (a : Fin (r + 1) → K) (ha : ∀ i, a i ≠ 0)
    (j : Fin (r + 1)) : LinearIndependent K fun i => stepForms a (j.succAbove i) := by
  let M : Matrix (Fin r) (Fin r) K := fun i => stepForms a (j.succAbove i)
  have hinj : Function.Injective M.mulVec := by
    intro z₁ z₂ h
    have h0 : M.mulVec (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_stepForms_dot a ha j _ fun i => congrFun h0 i)
  exact Matrix.linearIndependent_row_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj)

/-- `⨆_i f(y_i) = 1` if every `y_i` is `0` or `1` and `y_0 = 1`, for `f` with `f 0 = 0`,
`f 1 = 1`. -/
private lemma iSup_eq_one_of_zero_one {n : ℕ} (f : K → ℝ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (y : Fin (n + 1) → K) (hy0 : y 0 = 1) (hy : ∀ i, y i = 0 ∨ y i = 1) : ⨆ i, f (y i) = 1 := by
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · rcases hy i with h | h <;> simp [h, h0, h1]
  · exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (by rw [hy0, h1])

variable [NumberField K]

/-! ### Step 2 (heights): `h(L) ≤ (r + 1) H_a` -/

/-- `h` only depends on the absolute values of the coordinates. -/
private lemma hgt_congr {n : ℕ} (y z : Fin n → K) (hy : y ≠ 0) (hz : z ≠ 0)
    (hw : ∀ (w : InfinitePlace K) i, w (y i) = w (z i))
    (hv : ∀ (v : FinitePlace K) i, v (y i) = v (z i)) : hgt y = hgt z := by
  rw [hgt_eq y hy, hgt_eq z hz]
  simp only [hw, hv]

private lemma hgt₁_neg (α : K) : hgt₁ (-α) = hgt₁ α := by
  unfold hgt₁
  refine hgt_congr _ _ (fun h => by simpa using congrFun h 0) (fun h => by simpa using congrFun h 0)
    (fun w i => ?_) (fun v i => ?_)
  · fin_cases i <;> simp [InfinitePlace.coe_apply]
  · fin_cases i <;> simp

/-- A tuple of `0`s and `1`s with `y_0 = 1` has height `0`. -/
private lemma hgt_eq_zero_of_zero_one {n : ℕ} (y : Fin (n + 1) → K) (hy0 : y 0 = 1)
    (hy : ∀ i, y i = 0 ∨ y i = 1) : hgt y = 0 := by
  have hne : y ≠ 0 := fun h => one_ne_zero (hy0.symm.trans (congrFun h 0))
  have hw : ∀ w : InfinitePlace K, ⨆ i, w (y i) = 1 := fun w =>
    iSup_eq_one_of_zero_one w (map_zero w) (map_one w) y hy0 hy
  have hv : ∀ v : FinitePlace K, ⨆ i, v (y i) = 1 := fun v =>
    iSup_eq_one_of_zero_one v (map_zero v) (map_one v) y hy0 hy
  rw [hgt_eq y hne]
  simp only [hw, hv, one_pow, Finset.prod_const_one, finprod_one, mul_one, Real.log_one,
    zero_div]

/-- `h_form(X_k) = h(1, e_k) = 0`. -/
private lemma formHeight_single {r : ℕ} (k : Fin r) : formHeight (Pi.single k (1 : K)) = 0 := by
  refine hgt_eq_zero_of_zero_one _ (Fin.cons_zero _ _) fun i => ?_
  refine Fin.cases (Or.inr (Fin.cons_zero _ _)) (fun l => ?_) i
  rw [Fin.cons_succ]
  by_cases h : l = k
  · subst h
    exact Or.inr (Pi.single_eq_same _ _)
  · exact Or.inl (by simp [h])

/-- `h_form(L_m) = h(1, -a_1/a_m, …, -a_r/a_m) = h(-a_m, a_1, …, a_r) ≤ Σ_i h(a_i)`. -/
private lemma formHeight_last_le {r : ℕ} (a : Fin (r + 1) → K) (ha : a (Fin.last r) ≠ 0) :
    formHeight (fun k : Fin r => -(a k.castSucc / a (Fin.last r))) ≤ ∑ i, hgt₁ (a i) := by
  have hc : -a (Fin.last r) ≠ 0 := neg_ne_zero.2 ha
  -- `(1, -a_k/a_m) = (-a_m)⁻¹ • (-a_m, a_k)`
  have hvec : (Fin.cons 1 (fun k : Fin r => -(a k.castSucc / a (Fin.last r))) : Fin (r + 1) → K) =
      (-a (Fin.last r))⁻¹ •
        (Fin.cons (-a (Fin.last r)) (fun k : Fin r => a k.castSucc) : Fin (r + 1) → K) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      exact (inv_mul_cancel₀ hc).symm
    · simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      field_simp
  unfold formHeight
  rw [hvec, (hgt_nonneg_smul _ _ (inv_ne_zero hc)).2]
  calc hgt (Fin.cons (-a (Fin.last r)) (fun k : Fin r => a k.castSucc) : Fin (r + 1) → K)
      ≤ ∑ i, hgt₁ ((Fin.cons (-a (Fin.last r)) (fun k : Fin r => a k.castSucc) :
          Fin (r + 1) → K) i) := hgt_elementary.2.2.2 _ _
    _ = ∑ i, hgt₁ (a i) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, add_comm]
      simp [hgt₁_neg]

/-- `h(L) = max_l h_form(L_l) ≤ (r + 1) H_a`. -/
private lemma listHeight_stepForms_le {r : ℕ} (a : Fin (r + 1) → K) (ha : a (Fin.last r) ≠ 0)
    (Ha : ℝ) (hHa : ∀ i, hgt₁ (a i) ≤ Ha) (hHa0 : 0 ≤ Ha) :
    listHeight (stepForms a) ≤ (r + 1) * Ha := by
  unfold listHeight
  refine ciSup_le fun l => ?_
  induction l using Fin.lastCases with
  | last =>
    rw [stepForms_last]
    refine (formHeight_last_le a ha).trans ((Finset.sum_le_sum fun i _ => hHa i).trans ?_)
    simp
  | cast k =>
    rw [stepForms_castSucc, formHeight_single]
    positivity

/-! ### Step 4: the frame product -/

/-- An index `j` maximizing `p j`. -/
private noncomputable def argMaxIdx {n : ℕ} (p : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  Classical.choose (Finite.exists_max p)

private lemma le_argMaxIdx {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    p i ≤ p (argMaxIdx p) :=
  Classical.choose_spec (Finite.exists_max p) i

/-- One place, as real numbers: if `0 < N ≤ p_j` and all `p_i > 0`, then
`∏_{i ≠ j} p_i / N ≤ (∏_i p_i) / N^{r+1}`. -/
private lemma prod_succAbove_div_le {r : ℕ} (p : Fin (r + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (j : Fin (r + 1)) (N : ℝ) (hN : 0 < N) (hNj : N ≤ p j) :
    ∏ i : Fin r, p (j.succAbove i) / N ≤ (∏ i, p i) / N ^ (r + 1) := by
  have hQ : 0 ≤ ∏ i : Fin r, p (j.succAbove i) := Finset.prod_nonneg fun i _ => (hp _).le
  rw [Finset.prod_div_distrib, Fin.prod_univ_succAbove p j]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (∏ i : Fin r, p (j.succAbove i)) / N ^ r
      ≤ (∏ i : Fin r, p (j.succAbove i)) / N ^ r * (p j / N) :=
        le_mul_of_one_le_right (div_nonneg hQ (pow_nonneg hN.le r)) ((one_le_div hN).2 hNj)
    _ = p j * (∏ i : Fin r, p (j.succAbove i)) / N ^ (r + 1) := by
        rw [pow_succ]
        field_simp

omit [Field K] [NumberField K] in
/-- One place `u` (with `f = |·|_u`): omitting the index `j(u)` of a largest `|x_i|_u`,
`∏_{i ≠ j(u)} |x_i|_u / ‖x'‖_u ≤ (∏_i |x_i|_u) / ‖x'‖_u^{r+1}`. -/
private lemma place_factor_le {r : ℕ} (hr : 0 < r) (x : Fin (r + 1) → K) (f : K → ℝ)
    (hf : ∀ i, 0 < f (x i)) :
    ∏ i : Fin r, f (x ((argMaxIdx fun l => f (x l)).succAbove i)) / ⨆ k, f (Fin.init x k) ≤
      (∏ i, f (x i)) / (⨆ k, f (Fin.init x k)) ^ (r + 1) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  refine prod_succAbove_div_le (fun l => f (x l)) hf _ _ ?_ ?_
  · exact (hf (Fin.castSucc ⟨0, hr⟩)).trans_le
      (le_ciSup (f := fun k => f (Fin.init x k)) (Finite.bddAbove_range _) ⟨0, hr⟩)
  · exact ciSup_le fun k => le_argMaxIdx (fun l => f (x l)) k.castSucc

/-- Rearranging the bound: `(∏_w (P_w / N_w^n)^{m_w}) ∏_{v ∈ s} P_v / N_v^n
= ((∏_w P_w^{m_w}) ∏_{v ∈ s} P_v) / ((∏_w N_w^{m_w}) ∏_{v ∈ s} N_v)^n`. -/
private lemma prod_places_div {ι κ : Type*} [Fintype ι] (s : Finset κ) (m : ι → ℕ) (n : ℕ)
    (P N : ι → ℝ) (P' N' : κ → ℝ) :
    (∏ w, (P w / N w ^ n) ^ m w) * ∏ v ∈ s, P' v / N' v ^ n =
      ((∏ w, P w ^ m w) * ∏ v ∈ s, P' v) / ((∏ w, N w ^ m w) * ∏ v ∈ s, N' v) ^ n := by
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← div_mul_div_comm,
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm]

/-- The product formula, at the places `∞` and `S`, for `S`-units `x_i`:
`∏_i ((∏_w |x_i|_w^{n_w}) ∏_{v ∈ S} |x_i|_v) = 1`. -/
private lemma prod_places_eq_one {r : ℕ} (S : Finset (FinitePlace K)) (x : Fin (r + 1) → K)
    (hx : ∀ i, IsSUnit S (x i)) :
    (∏ w : InfinitePlace K, (∏ i, w (x i)) ^ w.mult) * ∏ v ∈ S, ∏ i, v (x i) = 1 := by
  simp only [← Finset.prod_pow]
  rw [Finset.prod_comm, Finset.prod_comm (s := S), ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have hsub : Function.mulSupport (fun v : FinitePlace K => v (x i)) ⊆ S := fun v hv => by
    by_contra hvS
    exact (Function.mem_mulSupport.1 hv) ((hx i).2 v hvS)
  have h := prod_abs_eq_one (hx i).1
  rwa [finprod_eq_prod_of_mulSupport_subset _ hsub] at h

/-- **Step 4.** `Π(L, S, f_I, f_F; x') ≤ exp(-(r + 1) d h(x'))`, where `f_I`, `f_F` omit at each
place an index of a largest `|x_i|_u`. -/
private lemma frameProduct_le {r : ℕ} (hr : 0 < r) (S : Finset (FinitePlace K))
    (a x : Fin (r + 1) → K) (ha : a (Fin.last r) ≠ 0) (hx : ∀ i, IsSUnit S (x i))
    (hsum : ∑ i, a i * x i = 0) (hx' : Fin.init x ≠ 0) :
    frameProduct (stepForms a) S (fun w => (argMaxIdx fun l => w (x l)).succAbove)
        (fun v => (argMaxIdx fun l => v (x l)).succAbove) (Fin.init x) ≤
      Real.exp (-((r : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1)) * Module.finrank ℚ K * hgt (Fin.init x)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hpw : ∀ (w : InfinitePlace K) i, 0 < w (x i) := fun w i => InfinitePlace.pos_iff.2 (hx i).1
  have hpv : ∀ (v : FinitePlace K) i, 0 < v (x i) := fun v i => FinitePlace.pos_iff.2 (hx i).1
  -- `‖x'‖_u > 0`, and `‖x'‖_v = 1` for `v ∉ S`
  have hNpos : ∀ f : K → ℝ, (∀ i, 0 < f (x i)) → 0 < ⨆ k, f (Fin.init x k) := fun f hf =>
    (hf (Fin.castSucc ⟨0, hr⟩)).trans_le
      (le_ciSup (f := fun k => f (Fin.init x k)) (Finite.bddAbove_range _) ⟨0, hr⟩)
  have hNv : ∀ v ∉ S, ⨆ k, v (Fin.init x k) = 1 := fun v hv => by
    have h1 : ∀ k, v (Fin.init x k) = 1 := fun k => (hx _).2 v hv
    simp only [h1, ciSup_const]
  -- `H_K(x') = (∏_w ‖x'‖_w^{n_w}) ∏_{v ∈ S} ‖x'‖_v`
  have hsub : Function.mulSupport (fun v : FinitePlace K => ⨆ k, v (Fin.init x k)) ⊆ S :=
    fun v hv => by
      by_contra hvS
      exact (Function.mem_mulSupport.1 hv) (hNv v hvS)
  have hH := hgt_eq (Fin.init x) hx'
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hH
  have hHpos : 0 < (∏ w : InfinitePlace K, (⨆ k, w (Fin.init x k)) ^ w.mult) *
      ∏ v ∈ S, ⨆ k, v (Fin.init x k) :=
    mul_pos (Finset.prod_pos fun w _ => pow_pos (hNpos w (hpw w)) _)
      (Finset.prod_pos fun v _ => hNpos v (hpv v))
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  -- the right-hand side is `H_K(x')^{-(r+1)}`
  have hexp : Real.exp (-((r : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1)) * Module.finrank ℚ K *
      hgt (Fin.init x)) = 1 / ((∏ w : InfinitePlace K, (⨆ k, w (Fin.init x k)) ^ w.mult) *
        ∏ v ∈ S, ⨆ k, v (Fin.init x k)) ^ (r + 1) := by
    rw [hH]
    have hlin : ∀ t : ℝ, -((r : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1)) * Module.finrank ℚ K *
        (t / Module.finrank ℚ K) = -(((r + 1 : ℕ) : ℝ) * t) := fun t => by
      push_cast
      field_simp
      ring
    rw [hlin, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hHpos, one_div]
  rw [hexp]
  simp only [frameProduct, stepForms_dot_init a x ha hsum, Finset.prod_pow]
  calc _ ≤ (∏ w : InfinitePlace K,
          ((∏ i, w (x i)) / (⨆ k, w (Fin.init x k)) ^ (r + 1)) ^ w.mult) *
        ∏ v ∈ S, (∏ i, v (x i)) / (⨆ k, v (Fin.init x k)) ^ (r + 1) := by
        have hnn : ∀ (f : K → ℝ) (j : Fin (r + 1)), (∀ i, 0 < f (x i)) →
            0 ≤ ∏ i : Fin r, f (x (j.succAbove i)) / ⨆ k, f (Fin.init x k) := fun f j hf =>
          Finset.prod_nonneg fun i _ => div_nonneg (hf _).le (hNpos f hf).le
        refine mul_le_mul
          (Finset.prod_le_prod₀ (fun (w : InfinitePlace K) _ => pow_nonneg (hnn w _ (hpw w)) _)
            fun (w : InfinitePlace K) _ =>
              pow_le_pow_left₀ (hnn w _ (hpw w)) (place_factor_le hr x w (hpw w)) _)
          (Finset.prod_le_prod₀ (fun (v : FinitePlace K) _ => hnn v _ (hpv v))
            fun (v : FinitePlace K) _ => place_factor_le hr x v (hpv v))
          (Finset.prod_nonneg fun (v : FinitePlace K) _ => hnn v _ (hpv v))
          (Finset.prod_nonneg fun (w : InfinitePlace K) _ => pow_nonneg (div_nonneg ?_ ?_) _)
        · exact Finset.prod_nonneg fun i _ => (hpw w i).le
        · exact pow_nonneg (hNpos w (hpw w)).le _
    _ = 1 / ((∏ w : InfinitePlace K, (⨆ k, w (Fin.init x k)) ^ w.mult) *
          ∏ v ∈ S, ⨆ k, v (Fin.init x k)) ^ (r + 1) := by
        rw [prod_places_div, prod_places_eq_one S x hx]

/-! ### Step 5: Theorem 2.1 with `t = 0` and `T = S` -/

/-- **Appendix A.1, the Subspace step.** Let `r ≥ 2`, `m = r + 1`, `a ∈ (K^×)^m` with
`h(a_i) ≤ H_a`, and `x ∈ (𝒪_{K,S}^×)^m` with `a_1 x_1 + ⋯ + a_m x_m = 0`. Then, GIVEN Theorem 2.1,
either `h(x') ≤ SB(r, m, d, 0) (1 + m H_a + log |disc K| + Σ_S + 2 m d H_a)` for
`x' = (x_1, …, x_r)`, or there is `y ∈ Kʳ \ {0}` with `y · x' = 0` and
`h(y) ≤ 4^r (r+1)² (1 + m H_a)`. -/
theorem subspace_step (hA : AlpogeSubspace) {K : Type} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (r : ℕ) (hr : 2 ≤ r) (a x : Fin (r + 1) → K) (Ha : ℝ)
    (ha : ∀ i, a i ≠ 0) (hHa : ∀ i, hgt₁ (a i) ≤ Ha) (hx : ∀ i, IsSUnit S (x i))
    (hsum : ∑ i, a i * x i = 0) :
    hgt (Fin.init x) ≤ (subspaceBound r (r + 1) (Module.finrank ℚ K) 0 : ℝ) *
        (1 + (r + 1) * Ha + Real.log |(discr K : ℝ)| + logNormSum S +
          2 * (r + 1) * (Module.finrank ℚ K) * Ha) ∨
      ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ Fin.init x = 0 ∧
        hgt y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + (r + 1) * Ha) := by
  have hr0 : 0 < r := by omega
  have hx' : Fin.init x ≠ 0 := fun h => (hx (Fin.castSucc ⟨0, hr0⟩)).1 (congrFun h ⟨0, hr0⟩)
  have hHa0 : 0 ≤ Ha := ((hgt_nonneg_smul ![1, a 0] 1 one_ne_zero).1).trans (hHa 0)
  have hL := listHeight_stepForms_le a (ha _) Ha hHa hHa0
  by_cases hB : hgt (Fin.init x) ≤ (subspaceBound r (r + 1) (Module.finrank ℚ K) 0 : ℝ) *
      (1 + (r + 1) * Ha + Real.log |(discr K : ℝ)| + logNormSum S +
        2 * (r + 1) * (Module.finrank ℚ K) * Ha)
  · exact Or.inl hB
  right
  -- the height bound of Theorem 2.1 is at most `B_0`
  have hSB : (subspaceBound r (r + 1) (Module.finrank ℚ K) 0 : ℝ) *
      (1 + listHeight (stepForms a) + Real.log |(discr K : ℝ)| + logNormSum S) <
      hgt (Fin.init x) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (not_le.1 hB)
    have : 0 ≤ 2 * ((r : ℝ) + 1) * (Module.finrank ℚ K) * Ha := by positivity
    linarith
  have hframe : IsFrame (stepForms a) S (fun w => (argMaxIdx fun l => w (x l)).succAbove)
      (fun v => (argMaxIdx fun l => v (x l)).succAbove) :=
    ⟨fun w => stepForms_linearIndependent a ha _,
      fun v _ => stepForms_linearIndependent a ha _⟩
  obtain ⟨y, hy0, hyx, hyh⟩ := hA r (r + 1) 0 K (stepForms a) S _ _ hr hframe (Fin.init x) hx'
    (frameProduct_le hr0 S a x (ha _) hx hsum hx') hSB
  refine ⟨y, hy0, hyx, hyh.trans ?_⟩
  gcongr

end MultipleReachability
