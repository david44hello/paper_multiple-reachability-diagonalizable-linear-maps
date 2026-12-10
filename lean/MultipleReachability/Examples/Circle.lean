/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Examples.Rotation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Steps on the circle: Proposition 7.3, Subcase 2(i), and Remark 7.4

* `homogeneous_eq_zero_of_vanishes_on_circle` — a homogeneous polynomial in two variables that
  vanishes on the whole unit circle is zero (last step of Subcase 2(i) of Proposition 7.3).
* `dense_directions` — if `e^{iθ}` is not a root of unity and `L ≥ 1`, the directions
  `φ₀ + (L m + s₀) θ`, `m ∈ ℕ`, are dense in the circle (Subcase 2(i) of Proposition 7.3).
* `remark_7_4` — Remark 7.4: for `M = diag(2 R_{θ₁}, 2 R_{θ₂})` on `ℝ⁴`, a start
  `x = (cos φ₁, sin φ₁, cos φ₂, sin φ₂)` and `T = {X₁ > 0, Y₁² < X₁, X₂ > 0, Y₂² < X₂}`, a visit
  `Mⁿ x ∈ T` forces `‖φ_j + nθ_j‖_{ℝ/2πℤ} < (π/2) 2^{-n/2}` for `j = 1, 2`, and hence
  `‖(φ₁ - φ₂) + n(θ₁ - θ₂)‖_{ℝ/2πℤ} < π 2^{-n/2}` (for `S_diag`, `φ₁ = φ₂`).
The uses of Skolem–Mahler–Lech, Puiseux expansions and Baker's theorem in these places are not
formalized.
-/

@[expose] public section

namespace MultipleReachability

open Matrix

/-- A homogeneous polynomial of degree `D` scales by `t ^ D`: `P(t y) = t ^ D P(y)`. -/
private lemma eval_smul_of_isHomogeneous {σ : Type*} [Fintype σ] {D : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous D) (t : ℝ) (y : σ → ℝ) :
    MvPolynomial.eval (t • y) P = t ^ D * MvPolynomial.eval y P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  -- every monomial in the support has degree `D`
  have hdeg : ∑ i, d i = D := by
    rw [← Finsupp.degree_eq_sum]
    exact (hP.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Polar form: every `x ∈ ℝ²` is `‖z‖ (cos (arg z), sin (arg z))` for `z = x₀ + x₁ i`. -/
private lemma eq_smul_cos_sin (x : Fin 2 → ℝ) :
    x = ‖(⟨x 0, x 1⟩ : ℂ)‖ • ![Real.cos (Complex.arg ⟨x 0, x 1⟩),
      Real.sin (Complex.arg ⟨x 0, x 1⟩)] := by
  funext i
  fin_cases i
  · simp [Complex.norm_mul_cos_arg]
  · simp [Complex.norm_mul_sin_arg]

/-- **Proposition 7.3, Subcase 2(i), last step.** A homogeneous polynomial `P ∈ ℝ[X, Y]` that
vanishes at every point `(cos φ, sin φ)` of the unit circle is zero. -/
theorem homogeneous_eq_zero_of_vanishes_on_circle {D : ℕ} (P : MvPolynomial (Fin 2) ℝ)
    (hP : P.IsHomogeneous D)
    (h : ∀ φ : ℝ, MvPolynomial.eval ![Real.cos φ, Real.sin φ] P = 0) : P = 0 := by
  -- `P` vanishes everywhere: write `x = t (cos φ, sin φ)` and scale by `t ^ D`
  refine hP.eq_zero_of_forall_eval_eq_zero fun x => ?_
  rw [eq_smul_cos_sin x, eval_smul_of_isHomogeneous hP, h, mul_zero]

/-- **Proposition 7.3, Subcase 2(i), density of directions.** If `e^{iθ}` is not a root of unity
and `L ≥ 1`, then for all `s₀ ∈ ℕ` and `φ₀ ∈ ℝ` the points `e^{i(φ₀ + (L m + s₀) θ)}`, `m ∈ ℕ`, are
dense in the unit circle. -/
theorem dense_directions (θ : ℝ) (hθ : ∀ n : ℕ, 0 < n → Complex.exp (θ * Complex.I) ^ n ≠ 1)
    (L : ℕ) (hL : 0 < L) (s₀ : ℕ) (φ₀ : ℝ) :
    Dense (Set.range fun m : ℕ => Circle.exp (φ₀ + ((L * m + s₀ : ℕ) : ℝ) * θ)) := by
  -- `Lθ / 2π` is irrational, else `(e^{iθ})^(L q) = 1` for the denominator `q` of `Lθ / 2π`
  have hirr : Irrational ((L : ℝ) * θ / (2 * Real.pi)) := by
    rintro ⟨q, hq⟩
    apply hθ (L * q.den) (Nat.mul_pos hL q.den_pos)
    have h1 : (L : ℝ) * θ = q * (2 * Real.pi) := by
      rw [hq]
      field_simp
    have h2 : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    have h3 : ((L * q.den : ℕ) : ℝ) * θ = (q.num : ℝ) * (2 * Real.pi) := by
      push_cast
      linear_combination (q.den : ℝ) * h1 + 2 * Real.pi * h2
    rw [← Complex.exp_nat_mul,
      show ((L * q.den : ℕ) : ℂ) * (θ * Complex.I) = (((L * q.den : ℕ) : ℝ) * θ : ℝ) * Complex.I by
        push_cast; ring,
      h3]
    push_cast
    rw [show (q.num : ℂ) * (2 * Real.pi) * Complex.I = q.num * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  -- so the multiples `m (Lθ)`, `m ∈ ℕ`, are dense in `ℝ / 2πℤ`
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hdense : DenseRange fun m : ℕ => m • (((L : ℝ) * θ : ℝ) : AddCircle (2 * Real.pi)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr hirr)
  -- translate by `φ₀ + s₀ θ` and carry to the unit circle (both homeomorphisms)
  let H : AddCircle (2 * Real.pi) ≃ₜ Circle :=
    (Homeomorph.addLeft (((φ₀ + s₀ * θ : ℝ)) : AddCircle (2 * Real.pi))).trans
      AddCircle.homeomorphCircle'
  have key := H.surjective.denseRange.comp hdense H.continuous
  show DenseRange _
  convert key using 1
  funext m
  simp only [Function.comp_apply, H, Homeomorph.trans_apply, Homeomorph.coe_addLeft,
    ← AddCircle.coe_nsmul, ← AddCircle.coe_add, AddCircle.homeomorphCircle'_apply_mk]
  congr 1
  push_cast
  rw [nsmul_eq_mul]
  ring

/-- The block `(2 R_θ)ⁿ (cos φ, sin φ) = 2ⁿ (cos (φ + nθ), sin (φ + nθ))`. -/
private lemma block_eq (φ θ : ℝ) (n : ℕ) :
    (((2 : ℝ) • rotation θ) ^ n *ᵥ ![Real.cos φ, Real.sin φ]) 0 =
        2 ^ n * Real.cos (φ + n * θ) ∧
      (((2 : ℝ) • rotation θ) ^ n *ᵥ ![Real.cos φ, Real.sin φ]) 1 =
        2 ^ n * Real.sin (φ + n * θ) := by
  rw [smul_pow, rotation_pow, Real.cos_add, Real.sin_add]
  constructor <;>
  · simp [rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- If `2ⁿ cos α > 0` and `(2ⁿ sin α)² < 2ⁿ cos α`, then `α` is within `(π/2) 2^{-n/2}` of
`2πℤ`. -/
private lemma angle_near_two_pi_int {α : ℝ} {n : ℕ} (h0 : 0 < (2 : ℝ) ^ n * Real.cos α)
    (h1 : ((2 : ℝ) ^ n * Real.sin α) ^ 2 < 2 ^ n * Real.cos α) :
    ∃ k : ℤ, |α - 2 * Real.pi * k| < Real.pi / 2 * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  set r : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 2) with hr_def
  have hpi := Real.pi_pos
  have hc : (0 : ℝ) < 2 ^ n := by positivity
  have hr : 0 < r := by positivity
  have hr2 : r ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show -(n : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  -- reduce `α` modulo `2π`: `β = α - 2πk` with `|β| ≤ π`
  set k : ℤ := round (α / (2 * Real.pi))
  set β := α - 2 * Real.pi * k with hβ
  have hβπ : |β| ≤ Real.pi := by
    have hround := abs_sub_round (α / (2 * Real.pi))
    have hβ' : β = 2 * Real.pi * (α / (2 * Real.pi) - k) := by
      rw [hβ]
      field_simp
    rw [hβ', abs_mul, abs_of_pos (by positivity)]
    calc 2 * Real.pi * |α / (2 * Real.pi) - k| ≤ 2 * Real.pi * (1 / 2) := by gcongr
      _ = Real.pi := by ring
  have hcos : Real.cos β = Real.cos α := by
    rw [hβ, show 2 * Real.pi * k = k * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
  have hsin : Real.sin β = Real.sin α := by
    rw [hβ, show 2 * Real.pi * k = k * (2 * Real.pi) by ring, Real.sin_sub_int_mul_two_pi]
  -- `cos β > 0` forces `|β| < π/2`
  have hcpos : 0 < Real.cos β := hcos ▸ pos_of_mul_pos_right h0 hc.le
  have hβ2 : |β| < Real.pi / 2 := by
    by_contra hge
    rw [not_lt] at hge
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
    rw [Real.cos_abs] at this
    linarith
  -- `sin² β < 2^{-n} = r²`, so `|sin β| < r`
  have hsin2 : Real.sin β ^ 2 < r ^ 2 := by
    have h2 : (2 : ℝ) ^ n * ((2 : ℝ) ^ n * Real.sin α ^ 2) < 2 ^ n * 1 := by
      have := Real.cos_le_one α
      nlinarith
    rw [hr2, hsin, ← one_div, lt_div_iff₀ hc, mul_comm]
    exact lt_of_mul_lt_mul_left h2 hc.le
  have hs_abs : |Real.sin β| < r := abs_lt_of_sq_lt_sq hsin2 hr.le
  -- Jordan's inequality `(2/π) |β| ≤ |sin β|` for `|β| ≤ π/2`
  have hjordan : 2 / Real.pi * |β| ≤ |Real.sin β| := by
    calc 2 / Real.pi * |β| ≤ Real.sin |β| := Real.mul_le_sin (abs_nonneg β) hβ2.le
      _ ≤ |Real.sin β| := by
        rcases abs_cases β with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · exact le_abs_self _
        · rw [Real.sin_neg]
          exact neg_le_abs _
  refine ⟨k, ?_⟩
  calc |α - 2 * Real.pi * k| = |β| := rfl
    _ ≤ Real.pi / 2 * |Real.sin β| := by
      have := mul_le_mul_of_nonneg_left hjordan (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_mul] at this
    _ < Real.pi / 2 * r := mul_lt_mul_of_pos_left hs_abs (by positivity)

/-- **Remark 7.4.** Let `y_j = (2 R_{θ_j})ⁿ (cos φ_j, sin φ_j)` be the two blocks of `Mⁿ x`. If
`Mⁿ x ∈ T = {X₁ > 0, Y₁² < X₁, X₂ > 0, Y₂² < X₂}`, then `φ_j + nθ_j` is within
`(π/2) 2^{-n/2}` of `2πℤ` for `j = 1, 2`, and `(φ₁ - φ₂) + n(θ₁ - θ₂)` is within `π 2^{-n/2}`
of `2πℤ`. -/
theorem remark_7_4 (φ₁ φ₂ θ₁ θ₂ : ℝ) (n : ℕ)
    (hvisit :
      0 < (((2 : ℝ) • rotation θ₁) ^ n *ᵥ ![Real.cos φ₁, Real.sin φ₁]) 0 ∧
      ((((2 : ℝ) • rotation θ₁) ^ n *ᵥ ![Real.cos φ₁, Real.sin φ₁]) 1) ^ 2 <
        (((2 : ℝ) • rotation θ₁) ^ n *ᵥ ![Real.cos φ₁, Real.sin φ₁]) 0 ∧
      0 < (((2 : ℝ) • rotation θ₂) ^ n *ᵥ ![Real.cos φ₂, Real.sin φ₂]) 0 ∧
      ((((2 : ℝ) • rotation θ₂) ^ n *ᵥ ![Real.cos φ₂, Real.sin φ₂]) 1) ^ 2 <
        (((2 : ℝ) • rotation θ₂) ^ n *ᵥ ![Real.cos φ₂, Real.sin φ₂]) 0) :
    (∃ k : ℤ, |φ₁ + n * θ₁ - 2 * Real.pi * k| < Real.pi / 2 * (2 : ℝ) ^ (-(n : ℝ) / 2)) ∧
      (∃ k : ℤ, |φ₂ + n * θ₂ - 2 * Real.pi * k| < Real.pi / 2 * (2 : ℝ) ^ (-(n : ℝ) / 2)) ∧
      (∃ k : ℤ, |(φ₁ - φ₂) + n * (θ₁ - θ₂) - 2 * Real.pi * k| <
        Real.pi * (2 : ℝ) ^ (-(n : ℝ) / 2)) := by
  obtain ⟨h0₁, h1₁, h0₂, h1₂⟩ := hvisit
  obtain ⟨hx₁, hy₁⟩ := block_eq φ₁ θ₁ n
  obtain ⟨hx₂, hy₂⟩ := block_eq φ₂ θ₂ n
  rw [hx₁] at h0₁
  rw [hx₁, hy₁] at h1₁
  rw [hx₂] at h0₂
  rw [hx₂, hy₂] at h1₂
  obtain ⟨k₁, hk₁⟩ := angle_near_two_pi_int h0₁ h1₁
  obtain ⟨k₂, hk₂⟩ := angle_near_two_pi_int h0₂ h1₂
  refine ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₁ - k₂, ?_⟩⟩
  -- the difference: triangle inequality with `k = k₁ - k₂`
  have hsplit : (φ₁ - φ₂) + n * (θ₁ - θ₂) - 2 * Real.pi * ((k₁ - k₂ : ℤ) : ℝ) =
      (φ₁ + n * θ₁ - 2 * Real.pi * k₁) - (φ₂ + n * θ₂ - 2 * Real.pi * k₂) := by
    push_cast
    ring
  rw [hsplit]
  calc _ ≤ |φ₁ + n * θ₁ - 2 * Real.pi * k₁| + |φ₂ + n * θ₂ - 2 * Real.pi * k₂| := abs_sub _ _
    _ < Real.pi / 2 * (2 : ℝ) ^ (-(n : ℝ) / 2) + Real.pi / 2 * (2 : ℝ) ^ (-(n : ℝ) / 2) :=
      add_lt_add hk₁ hk₂
    _ = Real.pi * (2 : ℝ) ^ (-(n : ℝ) / 2) := by ring

end MultipleReachability
