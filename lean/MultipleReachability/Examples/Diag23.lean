/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Defs.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Example 6.3: `M = diag(2, 3)`

Here `θ = log 3 / log 2`, `m = 3`, and the monomials are
`z₁ = 2^{-n₁} 3^{n₂}`, `z₂ = 2^{-(n₁+n₂+n₃)} 3^{-n₃}`, `z₃ = 2^{n₁} 3^{n₃}`.
Writing `z_j = 2^{w_j · n}` gives `V = A + θ B` with rows `w₁ = (-1, θ, 0)`,
`w₂ = (-1, -1, -1-θ)`, where `A = [[-1,0,0],[-1,-1,-1]]` and `B = [[0,1,0],[0,0,-1]]`.
The objects of Lemma 6.1 are those of `MultipleReachability.Defs.Slope`; this file computes them
for this `V` and checks the identities printed in the example.

The computations use only that `θ` is irrational (`irrational_theta23`), which is elementary
(`2^a ≠ 3^b`); the transcendence of `θ` (Gelfond–Schneider), which Lemma 6.1 assumes, is not needed
for these values and is not formalized.
-/

@[expose] public section

namespace MultipleReachability

open Matrix

/-- `θ = log 3 / log 2` for `M = diag(2, 3)`. -/
noncomputable def theta23 : ℝ := Real.log 3 / Real.log 2

/-- The integer matrix `A` of Example 6.3. -/
def A23 : Matrix (Fin 2) (Fin 3) ℤ := !![-1, 0, 0; -1, -1, -1]

/-- The integer matrix `B` of Example 6.3. -/
def B23 : Matrix (Fin 2) (Fin 3) ℤ := !![0, 1, 0; 0, 0, -1]

/-- The monomial `z₁ = 2^{-n₁} 3^{n₂}`. -/
noncomputable def z23₁ (n : Fin 3 → ℤ) : ℝ := (2 : ℝ) ^ (-n 0) * (3 : ℝ) ^ (n 1)

/-- The monomial `z₂ = 2^{-(n₁+n₂+n₃)} 3^{-n₃}`. -/
noncomputable def z23₂ (n : Fin 3 → ℤ) : ℝ := (2 : ℝ) ^ (-(n 0 + n 1 + n 2)) * (3 : ℝ) ^ (-n 2)

/-- The monomial `z₃ = 2^{n₁} 3^{n₃}`. -/
noncomputable def z23₃ (n : Fin 3 → ℤ) : ℝ := (2 : ℝ) ^ (n 0) * (3 : ℝ) ^ (n 2)

/-! ### Facts about `θ` and the monomials -/

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

private lemma theta23_pos : 0 < theta23 := div_pos log_three_pos log_two_pos

private lemma one_add_theta23_ne : 1 + theta23 ≠ 0 := by
  have := theta23_pos
  positivity

/-- `log 3 = θ log 2`. -/
private lemma log_three_eq : Real.log 3 = Real.log 2 * theta23 := by
  rw [theta23, mul_div_cancel₀ _ log_two_pos.ne']

/-- `log 6 = (1 + θ) log 2`. -/
private lemma log_six : Real.log 6 = Real.log 2 * (1 + theta23) := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), log_three_eq]
  ring

/-- `log (3/2) = (θ - 1) log 2`. -/
private lemma log_three_halves : Real.log (3 / 2) = Real.log 2 * (theta23 - 1) := by
  rw [Real.log_div (by norm_num) (by norm_num), log_three_eq]
  ring

/-- An integer power of a positive real as an exponential. -/
private lemma zpow_eq_exp {x : ℝ} (hx : 0 < x) (m : ℤ) : x ^ m = Real.exp (Real.log x * m) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hx]

/-- `2^a 3^b = exp (log 2 · (a + θ b))`. -/
private lemma two_three_eq_exp (a b : ℤ) :
    (2 : ℝ) ^ a * (3 : ℝ) ^ b = Real.exp (Real.log 2 * (a + theta23 * b)) := by
  rw [zpow_eq_exp (by norm_num), zpow_eq_exp (by norm_num), ← Real.exp_add, log_three_eq]
  congr 1
  ring

private lemma z23₁_eq (n : Fin 3 → ℤ) :
    z23₁ n = Real.exp (Real.log 2 * (-(n 0 : ℝ) + theta23 * n 1)) := by
  rw [z23₁, two_three_eq_exp]
  push_cast
  rfl

private lemma z23₂_eq (n : Fin 3 → ℤ) :
    z23₂ n = Real.exp (Real.log 2 * (-((n 0 : ℝ) + n 1 + n 2) - theta23 * n 2)) := by
  rw [z23₂, two_three_eq_exp]
  congr 1
  push_cast
  ring

private lemma z23₃_eq (n : Fin 3 → ℤ) :
    z23₃ n = Real.exp (Real.log 2 * ((n 0 : ℝ) + theta23 * n 2)) := by
  rw [z23₃, two_three_eq_exp]

/-- `θ = log 3 / log 2` is irrational. -/
theorem irrational_theta23 : Irrational theta23 := by
  rintro ⟨q, hq⟩
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  -- `θ = num / den` gives `den · log 3 = num · log 2`
  have key : (q.den : ℝ) * Real.log 3 = q.num * Real.log 2 := by
    rw [Rat.cast_def, theta23, div_eq_div_iff hden.ne' log_two_pos.ne'] at hq
    linarith
  have hnum : 0 < q.num := by
    have : (0 : ℝ) < q.num := by
      by_contra hneg
      rw [not_lt] at hneg
      nlinarith [mul_pos hden log_three_pos, log_two_pos]
    exact_mod_cast this
  -- so `3^den = 2^p` in `ℕ` with `p = num ≥ 1`
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = q.num := ⟨q.num.toNat, Int.toNat_of_nonneg hnum.le⟩
  have hpR : ((p : ℕ) : ℝ) = (q.num : ℝ) := by rw [← hp]; norm_cast
  have hpowR : (3 : ℝ) ^ q.den = 2 ^ p := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow, key, hpR]
  have hpow : (3 : ℕ) ^ q.den = 2 ^ p := by exact_mod_cast hpowR
  -- parity: `3^den` is odd, `2^p` is even
  have hodd : Odd ((3 : ℕ) ^ q.den) := Odd.pow (by decide)
  have heven : Even ((2 : ℕ) ^ p) := (Nat.even_pow).mpr ⟨even_two, by omega⟩
  rw [← hpow] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- **Example 6.3, the identity.** `z₁ z₂^θ z₃^{1+θ} = 1` for all integers `n₁, n₂, n₃`. -/
theorem example_6_3_identity (n : Fin 3 → ℤ) :
    z23₁ n * z23₂ n ^ theta23 * z23₃ n ^ (1 + theta23) = 1 := by
  -- the exponent of `exp` vanishes identically in `θ`
  rw [z23₁_eq, z23₂_eq, z23₃_eq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add,
    Real.exp_eq_one_iff]
  ring

/-! ### The matrix `V` and its row-vector products -/

private lemma slopeMatrix23 :
    slopeMatrix theta23 A23 B23 = !![-1, theta23, 0; -1, -1, -1 - theta23] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slopeMatrix, A23, B23, sub_eq_add_neg]

/-- `yᵀ V = (-y₀ - y₁, θ y₀ - y₁, -(1+θ) y₁)`. -/
private lemma vecMul23 (y : Fin 2 → ℝ) :
    y ᵥ* slopeMatrix theta23 A23 B23 =
      ![-y 0 - y 1, theta23 * y 0 - y 1, -(1 + theta23) * y 1] := by
  rw [slopeMatrix23]
  ext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- **Example 6.3, the matrix `V`.** `V = A + θ B` has rows `w₁ = (-1, θ, 0)` and
`w₂ = (-1, -1, -1-θ)`; `z_j = 2^{w_j · n}` for `j = 1, 2`, and `z₃ = 2^{w₃ · n}` with
`w₃ = (1, 0, θ) = (-1/(1+θ), -θ/(1+θ)) V`. -/
theorem example_6_3_matrix :
    slopeMatrix theta23 A23 B23 = !![-1, theta23, 0; -1, -1, -1 - theta23] ∧
      (∀ n : Fin 3 → ℤ,
        z23₁ n = (2 : ℝ) ^ (slopeMatrix theta23 A23 B23 0 ⬝ᵥ fun j => (n j : ℝ)) ∧
        z23₂ n = (2 : ℝ) ^ (slopeMatrix theta23 A23 B23 1 ⬝ᵥ fun j => (n j : ℝ)) ∧
        z23₃ n = (2 : ℝ) ^ ((![1, 0, theta23] : Fin 3 → ℝ) ⬝ᵥ fun j => (n j : ℝ))) ∧
      (![-1 / (1 + theta23), -theta23 / (1 + theta23)] : Fin 2 → ℝ) ᵥ* slopeMatrix theta23 A23 B23 =
        ![1, 0, theta23] := by
  have hθ := one_add_theta23_ne
  refine ⟨slopeMatrix23, fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  -- each `z_j` is `exp (log 2 · (w_j · n))`
  · rw [z23₁_eq, Real.rpow_def_of_pos (by norm_num), slopeMatrix23]
    congr 2
    simp [dotProduct, Fin.sum_univ_three]
  · rw [z23₂_eq, Real.rpow_def_of_pos (by norm_num), slopeMatrix23]
    congr 2
    simp [dotProduct, Fin.sum_univ_three]
    ring
  · rw [z23₃_eq, Real.rpow_def_of_pos (by norm_num)]
    congr 2
    simp [dotProduct, Fin.sum_univ_three]
  -- `w₃ = yᵀ V`
  · rw [vecMul23]
    ext j
    fin_cases j <;> simp <;> field_simp <;> ring

/-- **Example 6.3, the dual lattice.** `Λ* = ℤ · (1/(1+θ)) (1, -1)`. -/
theorem example_6_3_dualLattice :
    dualLattice (slopeMatrix theta23 A23 B23) =
      Set.range (fun c : ℤ => ((c : ℝ) / (1 + theta23)) • (![1, -1] : Fin 2 → ℝ)) := by
  have hθ := one_add_theta23_ne
  ext y
  simp only [dualLattice, intPoints, Set.mem_ofPred_eq, Set.mem_range, vecMul23]
  constructor
  · rintro ⟨κ, hκ⟩
    have h0 := congrFun hκ 0
    have h1 := congrFun hκ 1
    have h2 := congrFun hκ 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    -- `θ κ₀ = κ₂ - κ₁`, so `κ₀ = 0` by irrationality
    have hrel : theta23 * (κ 0 : ℝ) = κ 2 - κ 1 := by
      linear_combination theta23 * h0 - h2 + h1
    have hk0 : κ 0 = 0 := by
      by_contra hne
      exact (irrational_theta23.mul_intCast hne).ne_int (κ 2 - κ 1) (by push_cast; exact hrel)
    have hy1 : y 1 = -(κ 2 : ℝ) / (1 + theta23) := by
      field_simp
      linarith
    have hy0 : y 0 = (κ 2 : ℝ) / (1 + theta23) := by
      rw [hk0, Int.cast_zero] at h0
      rw [neg_div] at hy1
      linarith
    refine ⟨κ 2, ?_⟩
    ext j
    fin_cases j <;> simp [hy0, hy1, neg_div]
  · rintro ⟨c, rfl⟩
    refine ⟨![0, c, c], ?_⟩
    ext j
    fin_cases j <;> simp <;> field_simp <;> ring

/-! ### Membership in the spaces of `Defs.Slope` -/

private lemma mem_dotPerp {m : ℕ} (S : Submodule ℝ (Fin m → ℝ)) (w : Fin m → ℝ) :
    w ∈ dotPerp S ↔ ∀ u ∈ S, u ⬝ᵥ w = 0 := by
  simp only [dotPerp, LinearMap.BilinForm.mem_orthogonal_iff, dotProductBilin_apply_apply]

private lemma mem_dotPerp_span_singleton {m : ℕ} (v w : Fin m → ℝ) :
    w ∈ dotPerp (Submodule.span ℝ {v}) ↔ v ⬝ᵥ w = 0 := by
  rw [mem_dotPerp]
  refine ⟨fun h => h v (Submodule.mem_span_singleton_self v), fun h u hu => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [smul_dotProduct, h, smul_zero]

private lemma ratIncl_apply {m : ℕ} (q : Fin m → ℚ) (j : Fin m) : ratIncl m q j = (q j : ℝ) :=
  rfl

/-- The line `K (1, -1)` is `{x : x₀ + x₁ = 0}`. -/
private lemma mem_span_one_neg_one {K : Type*} [Field K] (x : Fin 2 → K) :
    x ∈ Submodule.span K {![1, -1]} ↔ x 0 + x 1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro hx
    refine ⟨x 0, ?_⟩
    ext j
    fin_cases j
    · simp
    · simp
      linear_combination -hx

/-- The line `K (1, 1)` is `{x : x₀ = x₁}`. -/
private lemma mem_span_one_one {K : Type*} [Field K] (x : Fin 2 → K) :
    x ∈ Submodule.span K {![1, 1]} ↔ x 0 = x 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro hx
    refine ⟨x 0, ?_⟩
    ext j
    fin_cases j <;> simp [hx]

/-- `U = span Λ* = ℝ (1, -1)`. -/
private lemma slopeU23 : slopeU theta23 A23 B23 = Submodule.span ℝ {![1, -1]} := by
  have hθ := one_add_theta23_ne
  rw [slopeU, example_6_3_dualLattice]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · -- `(1, -1) = (1 + θ) • (1/(1+θ)) (1, -1)` with `1/(1+θ) (1, -1) ∈ Λ*`
    rw [Submodule.span_singleton_le_iff_mem]
    have h : (![1, -1] : Fin 2 → ℝ) =
        (1 + theta23) • ((((1 : ℤ) : ℝ) / (1 + theta23)) • (![1, -1] : Fin 2 → ℝ)) := by
      rw [smul_smul, Int.cast_one, mul_one_div_cancel hθ, one_smul]
    have hmem : (((1 : ℤ) : ℝ) / (1 + theta23)) • (![1, -1] : Fin 2 → ℝ) ∈ Submodule.span ℝ
        (Set.range fun c : ℤ => ((c : ℝ) / (1 + theta23)) • (![1, -1] : Fin 2 → ℝ)) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h' := Submodule.smul_mem _ (1 + theta23) hmem
    rwa [← h] at h'

/-- `W_ℝ = U^⊥ = ℝ (1, 1)`. -/
private lemma slopeW23 : slopeW theta23 A23 B23 = Submodule.span ℝ {![1, 1]} := by
  ext w
  rw [slopeW, slopeU23, mem_dotPerp_span_singleton, mem_span_one_one]
  simp [dotProduct, Fin.sum_univ_two, add_neg_eq_zero]

private lemma slopeUq23 : slopeUq theta23 A23 B23 = Submodule.span ℚ {![1, -1]} := by
  ext q
  rw [slopeUq, ratPoints, Submodule.mem_comap, Submodule.restrictScalars_mem, slopeU23,
    mem_span_one_neg_one, mem_span_one_neg_one, ratIncl_apply, ratIncl_apply]
  norm_cast

private lemma slopeWq23 : slopeWq theta23 A23 B23 = Submodule.span ℚ {![1, 1]} := by
  ext q
  rw [slopeWq, ratPoints, Submodule.mem_comap, Submodule.restrictScalars_mem, slopeW23,
    mem_span_one_one, mem_span_one_one, ratIncl_apply, ratIncl_apply]
  norm_cast

/-- `F_U = Aᵀ U_ℚ + Bᵀ U_ℚ = span (0, 1, 1)`: both `(1, -1)ᵀ A` and `(1, -1)ᵀ B` are `(0, 1, 1)`. -/
private lemma slopeF23 : slopeF theta23 A23 B23 = Submodule.span ℚ {![0, 1, 1]} := by
  have hA : (![1, -1] : Fin 2 → ℚ) ᵥ* A23.map (Int.cast : ℤ → ℚ) = ![0, 1, 1] := by
    ext j
    fin_cases j <;> simp [A23, vecMul, dotProduct, Fin.sum_univ_two]
  have hB : (![1, -1] : Fin 2 → ℚ) ᵥ* B23.map (Int.cast : ℤ → ℚ) = ![0, 1, 1] := by
    ext j
    fin_cases j <;> simp [B23, vecMul, dotProduct, Fin.sum_univ_two]
  rw [slopeF, pencilImage, slopeUq23, Submodule.map_span, Submodule.map_span, Set.image_singleton,
    Set.image_singleton, vecMulLinear_apply, vecMulLinear_apply, hA, hB, sup_idem]

/-- **Example 6.3, the rational splitting.** `U = ℝ (1,-1)`, `W_ℝ = ℝ (1,1)`, `U_ℚ = span(1,-1)`,
`W_ℚ = span(1,1)` and `F_U = span(0,1,1)` (so that `λ = n₂ + n₃`). -/
theorem example_6_3_spaces :
    slopeU theta23 A23 B23 = Submodule.span ℝ {![1, -1]} ∧
      slopeW theta23 A23 B23 = Submodule.span ℝ {![1, 1]} ∧
      slopeUq theta23 A23 B23 = Submodule.span ℚ {![1, -1]} ∧
      slopeWq theta23 A23 B23 = Submodule.span ℚ {![1, 1]} ∧
      slopeF theta23 A23 B23 = Submodule.span ℚ {![0, 1, 1]} := by
  exact ⟨slopeU23, slopeW23, slopeUq23, slopeWq23, slopeF23⟩

/-- **Example 6.3, the `W`-component (Lemma 6.1(4) for `w = w₃`).** With `y = (-1/(1+θ), -θ/(1+θ))`
(so `yᵀ V = w₃`) and `r_W = (-1/2, -1/2) ∈ W_ℚ`: `y - r_W ∈ U` and
`w_U = w₃ - r_Wᵀ V = ((θ-1)/2) (0,1,1) = f + θ g` with `f = -(1/2)(0,1,1)`, `g = (1/2)(0,1,1)`
in `F_U`. -/
theorem example_6_3_W_component :
    (![-1 / 2, -1 / 2] : Fin 2 → ℚ) ∈ slopeWq theta23 A23 B23 ∧
      (![-1 / (1 + theta23), -theta23 / (1 + theta23)] - ![-1 / 2, -1 / 2] : Fin 2 → ℝ) ∈
        slopeU theta23 A23 B23 ∧
      (![1, 0, theta23] - (![-1 / 2, -1 / 2] : Fin 2 → ℝ) ᵥ* slopeMatrix theta23 A23 B23 :
          Fin 3 → ℝ) =
        ((theta23 - 1) / 2) • ![0, 1, 1] ∧
      (![0, -1 / 2, -1 / 2] : Fin 3 → ℚ) ∈ slopeF theta23 A23 B23 ∧
      (![0, 1 / 2, 1 / 2] : Fin 3 → ℚ) ∈ slopeF theta23 A23 B23 ∧
      ((theta23 - 1) / 2) • (![0, 1, 1] : Fin 3 → ℝ) =
        ratIncl 3 ![0, -1 / 2, -1 / 2] + theta23 • ratIncl 3 ![0, 1 / 2, 1 / 2] := by
  have hθ := one_add_theta23_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- `r_W = (-1/2, -1/2) ∈ W_ℚ = span (1, 1)`
  · rw [slopeWq23, mem_span_one_one]
    rfl
  -- `y - r_W = ((θ-1)/(2(1+θ))) (1, -1) ∈ U`
  · rw [slopeU23, mem_span_one_neg_one]
    simp
    field_simp
    ring
  -- `w₃ - r_Wᵀ V = ((θ-1)/2) (0, 1, 1)`
  · rw [vecMul23]
    ext j
    fin_cases j <;> simp <;> ring
  -- `f, g ∈ F_U = span (0, 1, 1)`
  · rw [slopeF23, Submodule.mem_span_singleton]
    exact ⟨-1 / 2, by ext j; fin_cases j <;> simp⟩
  · rw [slopeF23, Submodule.mem_span_singleton]
    exact ⟨1 / 2, by ext j; fin_cases j <;> simp⟩
  -- `w_U = f + θ g`
  · ext j
    fin_cases j <;> simp [ratIncl_apply] <;> ring

/-- **Example 6.3, the hyperbolas.** With `λ = n₂ + n₃`: `z₁/z₂ = 6^λ`, `z₁ z₂ z₃² = (3/2)^λ`, and,
with `v = 2^{(1/2)(w₁+w₂)·n} > 0`, `(z₁, z₂, z₃) = (v 6^{λ/2}, v 6^{-λ/2}, v⁻¹ (3/2)^{λ/2})`. -/
theorem example_6_3_hyperbolas (n : Fin 3 → ℤ) :
    z23₁ n / z23₂ n = (6 : ℝ) ^ (n 1 + n 2) ∧
      z23₁ n * z23₂ n * z23₃ n ^ 2 = (3 / 2 : ℝ) ^ (n 1 + n 2) ∧
      (let v : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) *
          ((slopeMatrix theta23 A23 B23 0 + slopeMatrix theta23 A23 B23 1) ⬝ᵥ fun j => (n j : ℝ)))
        let l : ℝ := ((n 1 + n 2 : ℤ) : ℝ)
        0 < v ∧ z23₁ n = v * (6 : ℝ) ^ (l / 2) ∧ z23₂ n = v * (6 : ℝ) ^ (-l / 2) ∧
          z23₃ n = v⁻¹ * (3 / 2 : ℝ) ^ (l / 2)) := by
  -- every quantity is `exp (log 2 · e)`; compare the exponents `e`
  have hw : (slopeMatrix theta23 A23 B23 0 + slopeMatrix theta23 A23 B23 1) ⬝ᵥ
      (fun j => (n j : ℝ)) = -2 * n 0 + (theta23 - 1) * n 1 - (1 + theta23) * n 2 := by
    rw [slopeMatrix23]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h6 : (0 : ℝ) < 6 := by norm_num
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [z23₁_eq, z23₂_eq, zpow_eq_exp h6, log_six, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  · rw [z23₁_eq, z23₂_eq, z23₃_eq, zpow_eq_exp h32, log_three_halves, sq]
    simp only [← Real.exp_add]
    congr 1
    push_cast
    ring
  · dsimp only
    rw [hw]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [z23₁_eq, Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h6, log_six, ← Real.exp_add]
      congr 1
      push_cast
      ring
    · rw [z23₂_eq, Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h6, log_six, ← Real.exp_add]
      congr 1
      push_cast
      ring
    · rw [z23₃_eq, Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h32, log_three_halves,
        ← Real.exp_neg, ← Real.exp_add]
      congr 1
      push_cast
      ring

end MultipleReachability
