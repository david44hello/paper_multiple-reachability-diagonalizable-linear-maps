/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Printed claims about exponent lattices: Section 1, Example 3.5, Example 5.3

* `modulus_rank_examples` — the examples of modulus rank in Section 1: `diag(2,4)` has rank `1`
  (`4 = 2²` and `2` has infinite order), `diag(2,3)` rank `2` and `diag(2,3,5)` rank `3` (the
  generators are multiplicatively independent).
* `example_3_5` — Example 3.5: `ψ(n) = (2ⁿ, (-1)ⁿ)` is injective on `ℤ`, the preimage of
  `{X₂ = 1}` is `2ℤ`, and the character `χ = (0, 1)` has `(χ ∘ ψ)² ≡ 1` but `χ ∘ ψ ≢ 1`, so the
  character relation lattice of `ψ` is not saturated. (The paper's description of the Zariski
  closure as `𝔾_m × {±1}` is not formalized.)
* `example_5_3_scale_separated`, `example_5_3_critical` — the claims of Example 5.3 (two thin
  horns).
-/

@[expose] public section

namespace MultipleReachability

/-- The `p`-adic valuation of `2ᵃ 3ᵇ 5ᶜ` in terms of the valuations of `2`, `3` and `5`. -/
private theorem padicValRat_two_three_five (p : ℕ) [Fact p.Prime] (a b c : ℤ) :
    padicValRat p ((2 : ℚ) ^ a * 3 ^ b * 5 ^ c) =
      a * padicValNat p 2 + b * padicValNat p 3 + c * padicValNat p 5 := by
  have e2 : padicValRat p (2 : ℚ) = padicValNat p 2 := by
    have := padicValRat.of_nat (p := p) (n := 2)
    rwa [Nat.cast_ofNat] at this
  have e3 : padicValRat p (3 : ℚ) = padicValNat p 3 := by
    have := padicValRat.of_nat (p := p) (n := 3)
    rwa [Nat.cast_ofNat] at this
  have e5 : padicValRat p (5 : ℚ) = padicValNat p 5 := by
    have := padicValRat.of_nat (p := p) (n := 5)
    rwa [Nat.cast_ofNat] at this
  have h2 : (2 : ℚ) ^ a ≠ 0 := zpow_ne_zero _ two_ne_zero
  have h3 : (3 : ℚ) ^ b ≠ 0 := zpow_ne_zero _ three_ne_zero
  have h5 : (5 : ℚ) ^ c ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [padicValRat.mul (mul_ne_zero h2 h3) h5, padicValRat.mul h2 h3, padicValRat.zpow,
    padicValRat.zpow, padicValRat.zpow, e2, e3, e5]

/-- `2`, `3`, `5` are multiplicatively independent in `ℝ`: compare the `2`-, `3`- and `5`-adic
valuations of the rational number `2ᵃ 3ᵇ 5ᶜ = 1`. -/
private theorem two_three_five_indep (a b c : ℤ) (h : (2 : ℝ) ^ a * 3 ^ b * 5 ^ c = 1) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hq : (2 : ℚ) ^ a * 3 ^ b * 5 ^ c = 1 := by
    have : (((2 : ℚ) ^ a * 3 ^ b * 5 ^ c : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
      push_cast
      exact h
    exact Rat.cast_injective this
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have v2 := congrArg (padicValRat 2) hq
  have v3 := congrArg (padicValRat 3) hq
  have v5 := congrArg (padicValRat 5) hq
  simp only [padicValRat_two_three_five, padicValRat.one] at v2 v3 v5
  simp [padicValNat_primes] at v2 v3 v5
  omega

/-- **Section 1, examples of modulus rank.** `diag(2,4)`: the moduli generate the group generated
by `2` (as `4 = 2²`), and `2` has infinite order, so the rank is `1`; `diag(2,3)` and
`diag(2,3,5)`: the moduli are multiplicatively independent, so the ranks are `2` and `3`. -/
theorem modulus_rank_examples :
    ((4 : ℝ) = 2 ^ 2 ∧ ∀ a : ℤ, (2 : ℝ) ^ a = 1 → a = 0) ∧
      (∀ a b : ℤ, (2 : ℝ) ^ a * 3 ^ b = 1 → a = 0 ∧ b = 0) ∧
      (∀ a b c : ℤ, (2 : ℝ) ^ a * 3 ^ b * 5 ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0) := by
  -- every claim reduces to the independence of `2`, `3`, `5`
  refine ⟨⟨by norm_num, fun a h => (two_three_five_indep a 0 0 (by simp [h])).1⟩,
    fun a b h => ?_, two_three_five_indep⟩
  obtain ⟨ha, hb, -⟩ := two_three_five_indep a b 0 (by simp [h])
  exact ⟨ha, hb⟩

/-- **Example 3.5.** Over `ℚ`, `ψ(n) = (2ⁿ, (-1)ⁿ)` is injective (its image is infinite cyclic);
the preimage of `V = {X₂ = 1}` is `2ℤ`, of full rank `1`; and for the character `χ = (0, 1)`,
`(χ ∘ ψ)² ≡ 1` while `χ ∘ ψ ≢ 1`. -/
theorem example_3_5 :
    Function.Injective (fun n : ℤ => ((2 : ℚ) ^ n, (-1 : ℚ) ^ n)) ∧
      {n : ℤ | (-1 : ℚ) ^ n = 1} = {n : ℤ | Even n} ∧
      (∀ n : ℤ, ((-1 : ℚ) ^ n) ^ 2 = 1) ∧ ¬ (∀ n : ℤ, (-1 : ℚ) ^ n = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- injectivity already holds on the first coordinate
    intro m n h
    exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) (congrArg Prod.fst h)
  · ext n
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    rcases Int.even_or_odd n with he | ho
    · simp [he.neg_one_zpow, he]
    · rw [ho.neg_one_zpow]
      constructor
      · intro h
        norm_num at h
      · intro he
        exact absurd ho (Int.not_odd_iff_even.mpr he)
  · intro n
    rcases Int.even_or_odd n with he | ho
    · rw [he.neg_one_zpow]
      norm_num
    · rw [ho.neg_one_zpow]
      norm_num
  · intro h
    have h1 := h 1
    norm_num at h1

/-- **Example 5.3(1)** (a scale-separated horn). The annihilator of `W_near = span{(1,0)}` in `ℤ²`
is `ℤ·(0,1)`, and the condition `Q₁ = 2^(-22 n₁) - (Im(u₂/u₁))² > 0` holds at `u₂ = u₁`. -/
theorem example_5_3_scale_separated :
    {e : Fin 2 → ℤ | e 0 = 0} = Set.range (fun c : ℤ => c • (![0, 1] : Fin 2 → ℤ)) ∧
      ∀ (n₁ : ℕ) (u : ℂ), u ≠ 0 → 0 < (2 : ℝ) ^ (-(22 * (n₁ : ℤ))) - ((u / u).im) ^ 2 := by
  refine ⟨?_, ?_⟩
  · ext e
    constructor
    · intro (he : e 0 = 0)
      refine ⟨e 1, ?_⟩
      funext i
      fin_cases i <;> simp [he]
    · rintro ⟨c, rfl⟩
      show (c • (![0, 1] : Fin 2 → ℤ)) 0 = 0
      simp
  · -- `u / u = 1` has imaginary part `0`
    intro n₁ u hu
    rw [div_self hu, Complex.one_im, zero_pow two_ne_zero, sub_zero]
    exact zpow_pos (by norm_num) _

/-- **Example 5.3(2)** (a horn of critical slope), with `t_j = 2^{n_j}` and `u_j = γ^{n_j}` for a
unit complex number `γ` that is not a root of unity.
(a) For `n₁ < n₂ ≤ 2 n₁`, `R₁ = (t₁²/t₂)² - (Im(u₂/u₁))² > 0`; the first term is at least `4` if
`n₂ < 2 n₁`, and `R₁ = (Re γ^{n₁})² (= cos²(n₁θ))` if `n₂ = 2 n₁`.
(b) The annihilator of `W_near = span{(2,-1)}` in `ℤ²` is `ℤ·(1,2)`; `(0,1), (1,2)` is a `ℤ`-basis
of `ℤ²` (determinant `-1`), and `(n₁, n₂) = a_near (0,1) + a_far (1,2)` exactly when `a_far = n₁`
and `a_near = n₂ - 2 n₁`; then `(t₁²/t₂)² = 2^(-2δ)` with `δ = n₂ - 2 n₁`. -/
theorem example_5_3_critical (γ : ℂ) (hγ : ‖γ‖ = 1) (hroot : ∀ n : ℕ, 0 < n → γ ^ n ≠ 1) :
    (∀ n₁ n₂ : ℕ, n₁ < n₂ → n₂ ≤ 2 * n₁ →
        0 < (((2 : ℝ) ^ n₁) ^ 2 / 2 ^ n₂) ^ 2 - ((γ ^ n₂ / γ ^ n₁).im) ^ 2 ∧
        (n₂ < 2 * n₁ → 4 ≤ (((2 : ℝ) ^ n₁) ^ 2 / 2 ^ n₂) ^ 2) ∧
        (n₂ = 2 * n₁ → (((2 : ℝ) ^ n₁) ^ 2 / 2 ^ n₂) ^ 2 - ((γ ^ n₂ / γ ^ n₁).im) ^ 2 =
          ((γ ^ n₁).re) ^ 2)) ∧
      {e : Fin 2 → ℤ | 2 * e 0 - e 1 = 0} = Set.range (fun c : ℤ => c • (![1, 2] : Fin 2 → ℤ)) ∧
      Matrix.det (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ) = -1 ∧
      (∀ n₁ n₂ a_near a_far : ℤ, (![n₁, n₂] : Fin 2 → ℤ) = a_near • ![0, 1] + a_far • ![1, 2] ↔
        a_far = n₁ ∧ a_near = n₂ - 2 * n₁) ∧
      (∀ n₁ n₂ : ℕ, (((2 : ℝ) ^ n₁) ^ 2 / 2 ^ n₂) ^ 2 = (2 : ℝ) ^ (-2 * ((n₂ : ℤ) - 2 * n₁))) := by
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    norm_num at hγ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n₁ n₂ h12 h2
    -- `t₁² / t₂ = 2 ^ k` with `k = 2 n₁ - n₂`
    obtain ⟨k, hk⟩ : ∃ k, 2 * n₁ = n₂ + k := ⟨2 * n₁ - n₂, by omega⟩
    have hq : ((2 : ℝ) ^ n₁) ^ 2 / 2 ^ n₂ = 2 ^ k := by
      rw [← pow_mul, mul_comm n₁ 2, hk, pow_add, mul_div_cancel_left₀ _ (by positivity)]
    -- `u₂ / u₁` has norm `1`, so its imaginary part has square at most `1`
    have him : ((γ ^ n₂ / γ ^ n₁).im) ^ 2 ≤ 1 := by
      have hn : ‖γ ^ n₂ / γ ^ n₁‖ = 1 := by
        rw [norm_div, norm_pow, norm_pow, hγ, one_pow, one_pow, div_one]
      have habs := Complex.abs_im_le_norm (γ ^ n₂ / γ ^ n₁)
      rw [hn] at habs
      exact (sq_le_one_iff_abs_le_one _).mpr habs
    have h4 : n₂ < 2 * n₁ → 4 ≤ (((2 : ℝ) ^ n₁) ^ 2 / 2 ^ n₂) ^ 2 := by
      intro hlt
      have h2k : (2 : ℝ) ≤ 2 ^ k :=
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hq]
      nlinarith
    have hcrit : n₂ = 2 * n₁ → (((2 : ℝ) ^ n₁) ^ 2 / 2 ^ n₂) ^ 2 - ((γ ^ n₂ / γ ^ n₁).im) ^ 2 =
        ((γ ^ n₁).re) ^ 2 := by
      rintro rfl
      have hk0 : k = 0 := by omega
      rw [hq, hk0, pow_zero, one_pow, two_mul, pow_add,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hγ0), ← Complex.sq_norm_sub_sq_im, norm_pow, hγ,
        one_pow, one_pow]
    refine ⟨?_, h4, hcrit⟩
    rcases lt_or_eq_of_le h2 with hlt | heq
    · linarith [h4 hlt]
    · rw [hcrit heq]
      -- `Re γ^{n₁} = 0` would give `γ^{n₁} = ±i`, hence `γ^{4 n₁} = 1`
      have hre : (γ ^ n₁).re ≠ 0 := by
        intro hre
        have him1 : ((γ ^ n₁).im) ^ 2 = 1 := by
          have := Complex.sq_norm_sub_sq_re (γ ^ n₁)
          rw [norm_pow, hγ, one_pow, hre] at this
          linarith
        have hsq : (γ ^ n₁) ^ 2 = -1 := by
          apply Complex.ext <;> simp [pow_two, hre]
          nlinarith [him1]
        apply hroot (4 * n₁) (by omega)
        rw [show 4 * n₁ = n₁ * 2 * 2 by ring, pow_mul, pow_mul, hsq]
        norm_num
      positivity
  · ext e
    constructor
    · intro (he : 2 * e 0 - e 1 = 0)
      refine ⟨e 0, ?_⟩
      funext i
      fin_cases i
      · simp
      · simp
        omega
    · rintro ⟨c, rfl⟩
      show 2 * (c • (![1, 2] : Fin 2 → ℤ)) 0 - (c • (![1, 2] : Fin 2 → ℤ)) 1 = 0
      simp
      ring
  · rw [Matrix.det_fin_two_of]
    norm_num
  · -- compare the two coordinates
    intro n₁ n₂ a_near a_far
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      omega
    · rintro ⟨rfl, rfl⟩
      funext i
      fin_cases i
      · simp
      · simp
        ring
  · -- both sides are `2 ^ (4 n₁ - 2 n₂)`
    intro n₁ n₂
    have hexp : -2 * ((n₂ : ℤ) - 2 * n₁) = ((4 * n₁ : ℕ) : ℤ) - ((2 * n₂ : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    ring

end MultipleReachability
