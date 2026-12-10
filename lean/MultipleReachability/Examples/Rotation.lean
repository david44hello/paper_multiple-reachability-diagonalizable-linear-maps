/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Printed claims about rotations: Section 1, the proof of Theorem 1.3, Question 8.1

* `rotation θ` is the matrix `R_θ` of Section 4, and `rotation_pow`: `R_θ^q = R_{qθ}`.
* `scaled_rotation_pow_of_root_of_unity`, `theorem_1_3_example` — the last planar case in the proof
  of Theorem 1.3: if `e^{iθ}` is a root of unity of order `q`, then `(r R_θ)^q = r^q I`; for the
  printed `M = [[0,-2],[2,0]]` (eigenvalues `±2i`, `q = 4`), `M⁴ = 16 I`.
* `eigenvalue_norm_of_orthogonal` — Section 1: every eigenvalue of `r U` (`U` orthogonal, `r > 0`)
  has modulus `r`, so rotations have modulus rank `0` and scaled rotations (`r ≠ 1`) rank `1`.
* `question_8_1` — Question 8.1: `R_φ` with `cos φ = 3/5`, `sin φ = 4/5` has rational entries and
  `e^{iφ} = (3+4i)/5` is not a root of unity.
-/

@[expose] public section

namespace MultipleReachability

open Matrix Complex

/-- The rotation matrix `R_θ = [[cos θ, -sin θ], [sin θ, cos θ]]` (Section 4). -/
noncomputable def rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- `R_a R_b = R_{a+b}` (addition formulas for `cos` and `sin`). -/
private lemma rotation_mul (a b : ℝ) : rotation a * rotation b = rotation (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- `R_0 = I`. -/
private lemma rotation_zero : rotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

/-- `R_θ = I` as soon as `cos θ = 1` and `sin θ = 0`. -/
private lemma rotation_eq_one {θ : ℝ} (hc : Real.cos θ = 1) (hs : Real.sin θ = 0) :
    rotation θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, hc, hs]

/-- `R_θ^q = R_{qθ}`. -/
theorem rotation_pow (θ : ℝ) (q : ℕ) : rotation θ ^ q = rotation (q * θ) := by
  induction q with
  | zero => simp [rotation_zero]
  | succ n ih =>
    rw [pow_succ, ih, rotation_mul]
    congr 1
    push_cast
    ring

/-- **Proof of Theorem 1.3, the last planar case.** If `e^{iθ}` is a root of unity with
`(e^{iθ})^q = 1`, then `(r R_θ)^q = r^q R_{qθ} = r^q I`. -/
theorem scaled_rotation_pow_of_root_of_unity (r θ : ℝ) (q : ℕ)
    (h : Complex.exp (θ * Complex.I) ^ q = 1) :
    (r • rotation θ) ^ q = r ^ q • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [smul_pow, rotation_pow]
  -- `e^{i q θ} = 1`, so `cos (q θ) = 1` and `sin (q θ) = 0`
  have hq : Complex.exp (((q * θ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← h, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hc : Real.cos (q * θ) = 1 := by
    have hre := congrArg Complex.re hq
    rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hs : Real.sin (q * θ) = 0 := by
    have him := congrArg Complex.im hq
    rwa [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  rw [rotation_eq_one hc hs]

/-- **The example in the proof of Theorem 1.3.** `M = [[0,-2],[2,0]] = 2 R_{π/2}` has
characteristic polynomial `X² + 4` (eigenvalues `±2i`); `e^{iπ/2} = i` has order `4`; and
`M⁴ = 16 I`, which has real spectrum. -/
theorem theorem_1_3_example :
    (!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • rotation (Real.pi / 2) ∧
      (!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly = Polynomial.X ^ 2 + 4 ∧
      Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I ∧
      (Complex.I ^ 4 = 1 ∧ ∀ j : ℕ, 0 < j → j < 4 → Complex.I ^ j ≠ 1) ∧
      (!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 4 =
        (16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  -- `M = 2 R_{π/2}`
  have hM : (!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • rotation (Real.pi / 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation]
  refine ⟨hM, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- `X² - (trace M) X + det M` with `trace M = 0`, `det M = 4`
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp
    rw [← Polynomial.C_mul]
    norm_num
    exact map_ofNat Polynomial.C 4
  · push_cast
    exact Complex.exp_pi_div_two_mul_I
  · exact Complex.I_pow_four
  · intro j hj0 hj4
    interval_cases j <;> norm_num [Complex.ext_iff, pow_succ]
  · -- `M⁴ = 2⁴ R_{2π} = 16 I`
    rw [hM, smul_pow, rotation_pow, rotation_eq_one] <;> norm_num
    · rw [show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi]
    · rw [show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]

/-- The complexification `Ū` of a real matrix with `Uᵀ U = I` satisfies `Ūᴴ Ū = I`. -/
private lemma conjTranspose_mul_self_map {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (hU : Uᵀ * U = 1) :
    (U.map (algebraMap ℝ ℂ))ᴴ * U.map (algebraMap ℝ ℂ) = 1 := by
  have hT : (U.map (algebraMap ℝ ℂ))ᴴ = Uᵀ.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [hT, ← Matrix.map_mul, hU]
  simp

/-- **Section 1, rotations and scaled rotations.** If `U` is a real orthogonal matrix (`Uᵀ U = I`)
and `r > 0`, every complex eigenvalue `μ` of `r U` has `|μ| = r`. So the moduli of a rotation
generate the trivial group (modulus rank `0`), and those of `r U` with `r ≠ 1` generate `⟨r⟩`, of
rank `1`. -/
theorem eigenvalue_norm_of_orthogonal {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hU : Uᵀ * U = 1)
    {r : ℝ} (hr : 0 < r) (μ : ℂ) (v : Fin d → ℂ) (hv : v ≠ 0)
    (h : (r • U).map (algebraMap ℝ ℂ) *ᵥ v = μ • v) : ‖μ‖ = r := by
  set Uc : Matrix (Fin d) (Fin d) ℂ := U.map (algebraMap ℝ ℂ) with hUc
  -- the complexification of `r U` is `r Ū`
  have hW : (r • U).map (algebraMap ℝ ℂ) = (r : ℂ) • Uc := by
    ext i j
    simp [hUc]
  rw [hW, Matrix.smul_mulVec] at h
  -- `Ū` preserves the Hermitian square `v* v`, since `Ūᴴ Ū = I`
  have hiso : star (Uc *ᵥ v) ⬝ᵥ (Uc *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      conjTranspose_mul_self_map U hU, Matrix.one_mulVec]
  have hv0 : star v ⬝ᵥ v ≠ 0 := by
    open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.not.mpr hv
  -- compare the Hermitian squares of both sides of `r Ū v = μ v`
  have hsq := congrArg (fun w => star w ⬝ᵥ w) h
  simp only [star_smul, smul_dotProduct, dotProduct_smul, hiso, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal] at hsq
  have hnorm : ((r ^ 2 : ℝ) : ℂ) = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hv0
    push_cast
    rw [← Complex.conj_mul']
    linear_combination hsq
  have hnorm' : ‖μ‖ ^ 2 = r ^ 2 := (Complex.ofReal_inj.mp hnorm).symm
  exact (pow_left_inj₀ (norm_nonneg μ) hr.le two_ne_zero).mp hnorm'

/-- Integer coordinates `(a n, b n)` of `(3 + 4i)^n = a n + b n i`. -/
private def gaussPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (gaussPow n).1 - 4 * (gaussPow n).2, 4 * (gaussPow n).1 + 3 * (gaussPow n).2)

private lemma gaussPow_spec (n : ℕ) :
    (3 + 4 * Complex.I) ^ n = ((gaussPow n).1 : ℂ) + ((gaussPow n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [gaussPow]
  | succ n ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;> simp [gaussPow] <;> ring

/-- For `n ≥ 1`: `a n ≡ 3` and `b n ≡ 4 (mod 5)`, since `(3 - i)^2 ≡ 3 - i (mod 5)`. -/
private lemma gaussPow_mod (n : ℕ) :
    (gaussPow (n + 1)).1 % 5 = 3 ∧ (gaussPow (n + 1)).2 % 5 = 4 := by
  induction n with
  | zero => norm_num [gaussPow]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    show (3 * (gaussPow (n + 1)).1 - 4 * (gaussPow (n + 1)).2) % 5 = 3 ∧
      (4 * (gaussPow (n + 1)).1 + 3 * (gaussPow (n + 1)).2) % 5 = 4
    omega

/-- **Question 8.1.** There is `φ` with `cos φ = 3/5` and `sin φ = 4/5`; then `R_φ` has rational
entries, `e^{iφ} = (3+4i)/5`, and `e^{iφ}` is not a root of unity. -/
theorem question_8_1 :
    ∃ φ : ℝ, Real.cos φ = 3 / 5 ∧ Real.sin φ = 4 / 5 ∧
      rotation φ = !![3 / 5, -4 / 5; 4 / 5, 3 / 5] ∧
      Complex.exp (φ * Complex.I) = (3 + 4 * Complex.I) / 5 ∧
      ∀ n : ℕ, 0 < n → ((3 + 4 * Complex.I) / 5) ^ n ≠ 1 := by
  set φ := Real.arccos (3 / 5) with hφ
  have hc : Real.cos φ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  -- `sin φ = √(1 - 9/25) = 4/5`
  have hs : Real.sin φ = 4 / 5 := by
    rw [hφ, Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨φ, hc, hs, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation, hc, hs, neg_div]
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    push_cast
    ring
  · -- `((3+4i)/5)^n = 1` would give `(3+4i)^n = 5^n`, whose imaginary part `b n ≡ 4 (mod 5)`
    intro n hn hpow
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (by norm_num)), gaussPow_spec] at hpow
    have him := congrArg Complex.im hpow
    have h5 : ((5 : ℂ) ^ (0 + m + 1)).im = 0 := by
      rw [show (5 : ℂ) ^ (0 + m + 1) = ((5 ^ (0 + m + 1) : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_im _
    rw [h5] at him
    simp at him
    have h2 := (gaussPow_mod m).2
    simp_all

end MultipleReachability
