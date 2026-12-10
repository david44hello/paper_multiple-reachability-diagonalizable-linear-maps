/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Defs.Semialgebraic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Cofinite

/-!
# Proposition 7.2: infinitely many visits under a real-spectrum diagonalizable map

For a matrix `M` that is diagonalizable over `ℝ` and a quantifier-free semialgebraic target `T`,
the set of starting points `x` whose orbit `Mⁿ x` visits `T` infinitely often is itself given by a
quantifier-free semialgebraic formula `Φ_∞` (`prop_7_2`). The proof follows the paper: for positive
diagonal entries, `P(Mⁿ x) = Σ_j Q_j(x) ρ_jⁿ` with `ρ₁ > ρ₂ > ⋯ > 0`, whose sign is eventually that
of the first non-vanishing `Q_j(x)` (`eventually_sign_sum_pow`), so each visit set is finite or
cofinite (`visits_finite_or_cofinite`).

Not formalized: that `Φ_∞` is computable with coefficients in `ℝ_alg` (the Lean formula has real
coefficients), and the last step of the paper's proof, deciding `∃ x ∈ S, Φ_∞(x)` by the
Tarski–Seidenberg theorem.
-/

@[expose] public section

namespace MultipleReachability

open Matrix Filter

/-! ### Finite conjunctions and disjunctions, linear substitution -/

/-- The conjunction of the formulas `f a` over the list `l` (true for the empty list). -/
private noncomputable def allOf {d : ℕ} {α : Type*} (f : α → SemialgFormula d) :
    List α → SemialgFormula d
  | [] => .eqZero 0
  | a :: l => .and (f a) (allOf f l)

private lemma holds_allOf {d : ℕ} {α : Type*} (f : α → SemialgFormula d) (l : List α)
    (x : Fin d → ℝ) : (allOf f l).Holds x ↔ ∀ a ∈ l, (f a).Holds x := by
  induction l with
  | nil => simp [allOf, SemialgFormula.Holds]
  | cons a l ih => simp [allOf, SemialgFormula.Holds, ih]

/-- The disjunction of the formulas `f a` over the list `l` (false for the empty list). -/
private noncomputable def anyOf {d : ℕ} {α : Type*} (f : α → SemialgFormula d) :
    List α → SemialgFormula d
  | [] => .pos 0
  | a :: l => .or (f a) (anyOf f l)

private lemma holds_anyOf {d : ℕ} {α : Type*} (f : α → SemialgFormula d) (l : List α)
    (x : Fin d → ℝ) : (anyOf f l).Holds x ↔ ∃ a ∈ l, (f a).Holds x := by
  induction l with
  | nil => simp [anyOf, SemialgFormula.Holds]
  | cons a l ih => simp [anyOf, SemialgFormula.Holds, ih]

/-- The polynomial `z ↦ Q(A z)`. -/
private noncomputable def substPoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (Q : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.bind₁ (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) Q

private lemma eval_substPoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (Q : MvPolynomial (Fin d) ℝ)
    (z : Fin d → ℝ) : MvPolynomial.eval z (substPoly A Q) = MvPolynomial.eval (A *ᵥ z) Q := by
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) z (MvPolynomial.bind₁ _ Q) =
    MvPolynomial.eval₂Hom (RingHom.id ℝ) (A *ᵥ z) Q
  rw [MvPolynomial.eval₂Hom_bind₁]
  congr 2
  funext i
  simp [mulVec, dotProduct]

/-- The formula `z ↦ T(A z)`. -/
private noncomputable def substF {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    SemialgFormula d → SemialgFormula d
  | .pos Q => .pos (substPoly A Q)
  | .eqZero Q => .eqZero (substPoly A Q)
  | .not φ => .not (substF A φ)
  | .and φ ψ => .and (substF A φ) (substF A ψ)
  | .or φ ψ => .or (substF A φ) (substF A ψ)

private lemma holds_substF {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (T : SemialgFormula d)
    (z : Fin d → ℝ) : (substF A T).Holds z ↔ T.Holds (A *ᵥ z) := by
  induction T with
  | pos Q => simp [substF, SemialgFormula.Holds, eval_substPoly]
  | eqZero Q => simp [substF, SemialgFormula.Holds, eval_substPoly]
  | not φ ih => simp [substF, SemialgFormula.Holds, ih]
  | and φ ψ ih₁ ih₂ => simp [substF, SemialgFormula.Holds, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [substF, SemialgFormula.Holds, ih₁, ih₂]

/-! ### Eventual sign of a sum of exponentials -/

/-- The dominant-term rule: if `c j₀ ≠ 0` and every other term with a nonzero coefficient has a
smaller positive base, the sign of `Σ_j c_j ρ_jⁿ` is eventually the sign of `c j₀`. -/
private lemma eventually_sign_of_dominant {ι : Type*} (s : Finset ι) (ρ c : ι → ℝ) {j₀ : ι}
    (hj₀ : j₀ ∈ s) (hpos : ∀ j ∈ s, 0 < ρ j) (hc : c j₀ ≠ 0)
    (hdom : ∀ j ∈ s, j ≠ j₀ → c j ≠ 0 → ρ j < ρ j₀) :
    ∀ᶠ n in atTop, SignType.sign (∑ j ∈ s, c j * ρ j ^ n) = SignType.sign (c j₀) := by
  classical
  have hρ₀ : 0 < ρ j₀ := hpos j₀ hj₀
  -- the other terms, divided by `ρ j₀ ^ n`, tend to `0`
  have hterm : ∀ j ∈ s.erase j₀,
      Tendsto (fun n : ℕ => c j * (ρ j / ρ j₀) ^ n) atTop (nhds 0) := by
    intro j hj
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    by_cases hcj : c j = 0
    · simp [hcj]
    · have h0 : 0 ≤ ρ j / ρ j₀ := div_nonneg (hpos j hjs).le hρ₀.le
      have h1 : ρ j / ρ j₀ < 1 := (div_lt_one hρ₀).mpr (hdom j hjs hne hcj)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (c j)
  have hlim : Tendsto (fun n : ℕ => c j₀ + ∑ j ∈ s.erase j₀, c j * (ρ j / ρ j₀) ^ n) atTop
      (nhds (c j₀)) := by
    simpa using (tendsto_finsetSum (s.erase j₀) hterm).const_add (c j₀)
  -- factor out the dominant power `ρ j₀ ^ n > 0`
  have hsign : ∀ n : ℕ, SignType.sign (∑ j ∈ s, c j * ρ j ^ n) =
      SignType.sign (c j₀ + ∑ j ∈ s.erase j₀, c j * (ρ j / ρ j₀) ^ n) := by
    intro n
    have hfac : ∑ j ∈ s, c j * ρ j ^ n =
        ρ j₀ ^ n * (c j₀ + ∑ j ∈ s.erase j₀, c j * (ρ j / ρ j₀) ^ n) := by
      rw [← Finset.add_sum_erase s _ hj₀, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hne : ρ j₀ ^ n ≠ 0 := pow_ne_zero n hρ₀.ne'
        rw [div_pow]
        field_simp
    rw [hfac, sign_mul, sign_pos (pow_pos hρ₀ n), one_mul]
  rcases hc.lt_or_gt with hneg | hpos'
  · filter_upwards [hlim.eventually_lt_const hneg] with n hn
    rw [hsign, sign_neg hn, sign_neg hneg]
  · filter_upwards [hlim.eventually_const_lt hpos'] with n hn
    rw [hsign, sign_pos hn, sign_pos hpos']

/-- The eventual sign rule in the proof of Proposition 7.2: if `ρ₁ > ρ₂ > ⋯ > ρ_N > 0` and `j₀` is
the first index with `c j₀ ≠ 0`, then the sign of `Σ_j c_j ρ_jⁿ` is eventually the sign of
`c j₀`. -/
theorem eventually_sign_sum_pow {N : ℕ} (ρ : Fin N → ℝ) (hρ : StrictAnti ρ) (hpos : ∀ j, 0 < ρ j)
    (c : Fin N → ℝ) (j₀ : Fin N) (hzero : ∀ j < j₀, c j = 0) (hj₀ : c j₀ ≠ 0) :
    ∀ᶠ n in atTop, SignType.sign (∑ j, c j * ρ j ^ n) = SignType.sign (c j₀) := by
  refine eventually_sign_of_dominant Finset.univ ρ c (Finset.mem_univ j₀) (fun j _ => hpos j) hj₀
    fun j _ hne hcj => hρ ?_
  -- a later index has a smaller base
  exact lt_of_le_of_ne (not_lt.mp fun hlt => hcj (hzero j hlt)) (Ne.symm hne)

/-- If some `q r ≠ 0` (`r ∈ R`, all `r > 0`), the largest such `r` dominates `Σ_r q r rⁿ`. -/
private lemma exists_dominant (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (q : ℝ → ℝ)
    (h : ∃ r ∈ R, q r ≠ 0) :
    ∃ r₀ ∈ R, q r₀ ≠ 0 ∧ (∀ r ∈ R, q r ≠ 0 → r ≤ r₀) ∧
      ∀ᶠ n in atTop, SignType.sign (∑ r ∈ R, q r * r ^ n) = SignType.sign (q r₀) := by
  classical
  have hne : (R.filter fun r => q r ≠ 0).Nonempty := by
    obtain ⟨r, hr, hq⟩ := h
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hq⟩⟩
  obtain ⟨hr₀, hq₀⟩ := Finset.mem_filter.mp ((R.filter fun r => q r ≠ 0).max'_mem hne)
  have hle : ∀ r ∈ R, q r ≠ 0 → r ≤ (R.filter fun r => q r ≠ 0).max' hne := fun r hr hq =>
    Finset.le_max' _ r (Finset.mem_filter.mpr ⟨hr, hq⟩)
  exact ⟨_, hr₀, hq₀, hle, eventually_sign_of_dominant R (fun r => r) q hr₀ hR hq₀
    fun r hr hne' hq => lt_of_le_of_ne (hle r hr hq) hne'⟩

/-- Eventually, `Σ_r q r rⁿ = 0` exactly when every `q r` vanishes. -/
private lemma eventually_sum_eq_zero_iff (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (q : ℝ → ℝ) :
    ∀ᶠ n in atTop, (∑ r ∈ R, q r * r ^ n = 0 ↔ ∀ r ∈ R, q r = 0) := by
  by_cases h : ∃ r ∈ R, q r ≠ 0
  · obtain ⟨r₀, hr₀, hq₀, -, hev⟩ := exists_dominant R hR q h
    filter_upwards [hev] with n hn
    refine iff_of_false (fun h0 => hq₀ ?_) (fun hall => hq₀ (hall r₀ hr₀))
    rw [← sign_eq_zero_iff, ← hn, h0, sign_zero]
  · push Not at h
    exact Filter.Eventually.of_forall fun n =>
      iff_of_true (Finset.sum_eq_zero fun r hr => by rw [h r hr, zero_mul]) h

/-- Eventually, `Σ_r q r rⁿ > 0` exactly when some `q r > 0` while `q r' = 0` for all `r' > r`. -/
private lemma eventually_sum_pos_iff (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (q : ℝ → ℝ) :
    ∀ᶠ n in atTop, (0 < ∑ r ∈ R, q r * r ^ n ↔
      ∃ r ∈ R, 0 < q r ∧ ∀ r' ∈ R, r < r' → q r' = 0) := by
  by_cases h : ∃ r ∈ R, q r ≠ 0
  · obtain ⟨r₀, hr₀, hq₀, hle, hev⟩ := exists_dominant R hR q h
    -- the right-hand side says exactly `0 < q r₀`
    have hrhs : (∃ r ∈ R, 0 < q r ∧ ∀ r' ∈ R, r < r' → q r' = 0) ↔ 0 < q r₀ := by
      constructor
      · rintro ⟨r, hr, hqr, hbig⟩
        rcases (hle r hr hqr.ne').lt_or_eq with hlt | heq
        · exact absurd (hbig r₀ hr₀ hlt) hq₀
        · rwa [← heq]
      · intro hq
        refine ⟨r₀, hr₀, hq, fun r' hr' hlt => ?_⟩
        by_contra hq'
        exact absurd (hle r' hr' hq') (not_le.mpr hlt)
    filter_upwards [hev] with n hn
    rw [hrhs, ← sign_eq_one_iff, hn, sign_eq_one_iff]
  · push Not at h
    refine Filter.Eventually.of_forall fun n => iff_of_false ?_ ?_
    · rw [Finset.sum_eq_zero fun r hr => by rw [h r hr, zero_mul]]
      exact lt_irrefl 0
    · rintro ⟨r, hr, hqr, -⟩
      exact hqr.ne' (h r hr)

/-! ### Polynomials along a positive diagonal orbit `k ↦ μᵏ ⊙ y` -/

/-- The base `∏_i μ_i^{α_i}` of the monomial `X^α` along the orbit `k ↦ μᵏ ⊙ y`. -/
private noncomputable def baseVal {d : ℕ} (μ : Fin d → ℝ) (α : Fin d →₀ ℕ) : ℝ :=
  ∏ i, μ i ^ α i

/-- The bases of the monomials of `P`. -/
private noncomputable def baseVals {d : ℕ} (μ : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    Finset ℝ :=
  P.support.image (baseVal μ)

/-- The part of `P` made of its monomials with base `r`. -/
private noncomputable def part {d : ℕ} (μ : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) (r : ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ α ∈ P.support with baseVal μ α = r, MvPolynomial.monomial α (P.coeff α)

private lemma baseVals_pos {d : ℕ} {μ : Fin d → ℝ} (hμ : ∀ i, 0 < μ i)
    (P : MvPolynomial (Fin d) ℝ) : ∀ r ∈ baseVals μ P, 0 < r := by
  intro r hr
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hr
  exact Finset.prod_pos fun i _ => pow_pos (hμ i) _

/-- `P(μᵏ ⊙ y) = Σ_r (part r)(y) · rᵏ`, summed over the bases `r` of `P`. -/
private lemma eval_orbit {d : ℕ} (μ y : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) (k : ℕ) :
    MvPolynomial.eval (fun i => μ i ^ k * y i) P =
      ∑ r ∈ baseVals μ P, MvPolynomial.eval y (part μ P r) * r ^ k := by
  -- one monomial along the orbit
  have hmono : ∀ α : Fin d →₀ ℕ,
      ∏ i, (μ i ^ k * y i) ^ α i = (∏ i, y i ^ α i) * baseVal μ α ^ k := by
    intro α
    rw [baseVal, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  -- one part at the point `y`
  have hpart : ∀ r, MvPolynomial.eval y (part μ P r) =
      ∑ α ∈ P.support with baseVal μ α = r, P.coeff α * ∏ i, y i ^ α i := by
    intro r
    simp only [part, map_sum, MvPolynomial.eval_monomial]
    exact Finset.sum_congr rfl fun α _ => by rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]
  rw [MvPolynomial.eval_eq' (fun i => μ i ^ k * y i)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := P.support) (t := baseVals μ P) (g := baseVal μ)
    fun α hα => Finset.mem_image_of_mem _ hα]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hpart, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hmono, (Finset.mem_filter.mp hα).2]
  ring

/-- The limit formula of the atom `P = 0`: every part of `P` vanishes. -/
private noncomputable def zeroLim {d : ℕ} (μ : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    SemialgFormula d :=
  allOf (fun r => .eqZero (part μ P r)) (baseVals μ P).toList

/-- The limit formula of the atom `P > 0`: some part of `P` is positive and every part with a
larger base vanishes. -/
private noncomputable def posLim {d : ℕ} (μ : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    SemialgFormula d :=
  anyOf (fun r => .and (.pos (part μ P r))
      (allOf (fun r' => .eqZero (part μ P r')) ((baseVals μ P).filter (r < ·)).toList))
    (baseVals μ P).toList

private lemma holds_zeroLim {d : ℕ} (μ : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) (y : Fin d → ℝ) :
    (zeroLim μ P).Holds y ↔ ∀ r ∈ baseVals μ P, MvPolynomial.eval y (part μ P r) = 0 := by
  simp [zeroLim, holds_allOf, SemialgFormula.Holds]

private lemma holds_posLim {d : ℕ} (μ : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) (y : Fin d → ℝ) :
    (posLim μ P).Holds y ↔ ∃ r ∈ baseVals μ P, 0 < MvPolynomial.eval y (part μ P r) ∧
      ∀ r' ∈ baseVals μ P, r < r' → MvPolynomial.eval y (part μ P r') = 0 := by
  simp [posLim, holds_anyOf, holds_allOf, SemialgFormula.Holds]

/-- The limit formula of `T` along `k ↦ μᵏ ⊙ y`, built atom by atom. -/
private noncomputable def limF {d : ℕ} (μ : Fin d → ℝ) : SemialgFormula d → SemialgFormula d
  | .pos P => posLim μ P
  | .eqZero P => zeroLim μ P
  | .not φ => .not (limF μ φ)
  | .and φ ψ => .and (limF μ φ) (limF μ ψ)
  | .or φ ψ => .or (limF μ φ) (limF μ ψ)

/-- Along a positive diagonal orbit, `T` eventually holds at time `k` exactly when its limit
formula holds at the starting point. -/
private lemma eventually_holds_iff_limF {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i)
    (T : SemialgFormula d) (y : Fin d → ℝ) :
    ∀ᶠ k in atTop, (T.Holds (fun i => μ i ^ k * y i) ↔ (limF μ T).Holds y) := by
  induction T with
  | pos P =>
    filter_upwards [eventually_sum_pos_iff _ (baseVals_pos hμ P)
      fun r => MvPolynomial.eval y (part μ P r)] with k hk
    rw [limF, holds_posLim, SemialgFormula.Holds, eval_orbit]
    exact hk
  | eqZero P =>
    filter_upwards [eventually_sum_eq_zero_iff _ (baseVals_pos hμ P)
      fun r => MvPolynomial.eval y (part μ P r)] with k hk
    rw [limF, holds_zeroLim, SemialgFormula.Holds, eval_orbit]
    exact hk
  | not φ ih =>
    filter_upwards [ih] with k hk
    simp only [SemialgFormula.Holds, limF]
    exact hk.not
  | and φ ψ ih₁ ih₂ =>
    filter_upwards [ih₁, ih₂] with k h₁ h₂
    simp only [SemialgFormula.Holds, limF]
    exact and_congr h₁ h₂
  | or φ ψ ih₁ ih₂ =>
    filter_upwards [ih₁, ih₂] with k h₁ h₂
    simp only [SemialgFormula.Holds, limF]
    exact or_congr h₁ h₂

/-- A step of the proof of Proposition 7.2 (positive diagonal case): for `M = diag(λ₁, …, λ_d)`
with all `λ_i > 0`, every
starting point visits a quantifier-free semialgebraic set `T` at finitely many times or misses it
at finitely many times. -/
theorem visits_finite_or_cofinite {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    (T : SemialgFormula d) (x : Fin d → ℝ) :
    {n : ℕ | T.Holds (fun i => lam i ^ n * x i)}.Finite ∨
      {n : ℕ | ¬ T.Holds (fun i => lam i ^ n * x i)}.Finite := by
  have h := eventually_holds_iff_limF lam hlam T x
  rw [← Nat.cofinite_eq_atTop] at h
  by_cases hb : (limF lam T).Holds x
  · -- eventually inside `T`
    exact Or.inr (Filter.eventually_cofinite.mp (h.mono fun n hn => hn.mpr hb))
  · -- eventually outside `T`
    have hout : ∀ᶠ n in cofinite, ¬ T.Holds (fun i => lam i ^ n * x i) :=
      h.mono fun n hn hT => hb (hn.mp hT)
    exact Or.inl (by simpa only [not_not] using Filter.eventually_cofinite.mp hout)

/-! ### Infinitely many times, split by parity -/

/-- A property eventually equivalent to `b` holds for infinitely many times exactly when `b`. -/
private lemma frequently_iff_of_eventually {p : ℕ → Prop} {b : Prop}
    (h : ∀ᶠ n in atTop, (p n ↔ b)) : (∃ᶠ n in atTop, p n) ↔ b := by
  refine ⟨fun hf => ?_, fun hb => (h.mono fun n hn => hn.mpr hb).frequently⟩
  obtain ⟨n, hp, hn⟩ := (hf.and_eventually h).exists
  exact hn.mp hp

/-- A property holds for infinitely many `n` iff it does for infinitely many even `n = 2m + 2` or
for infinitely many odd `n = 2m + 1`. -/
private lemma frequently_iff_even_or_odd (p : ℕ → Prop) :
    (∃ᶠ n in atTop, p n) ↔ (∃ᶠ m in atTop, p (2 * m + 2)) ∨ ∃ᶠ m in atTop, p (2 * m + 1) := by
  constructor
  · intro hf
    by_contra hno
    rw [not_or, Filter.not_frequently, Filter.not_frequently] at hno
    obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp hno.1
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hno.2
    refine hf (Filter.eventually_atTop.mpr ⟨2 * A + 2 * B + 2, fun n hn => ?_⟩)
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hk := hA (k - 1) (by omega)
      rwa [show 2 * (k - 1) + 2 = 2 * k by omega] at hk
    · exact hB k (by omega)
  · rintro (h | h)
    · have ht : Tendsto (fun m : ℕ => 2 * m + 2) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => show b ≤ 2 * m + 2 by omega⟩
      exact ht.frequently h
    · have ht : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => show b ≤ 2 * m + 1 by omega⟩
      exact ht.frequently h

/-- **Proposition 7.2, the characterization step.** Let `M` be a real `d × d` matrix that is
diagonalizable over `ℝ` (for a rational matrix: diagonalizable over `ℂ` with real eigenvalues),
and let `T` be a quantifier-free semialgebraic set. Then the starting points `x` with
`Mⁿ x ∈ T` for infinitely many `n` form a quantifier-free semialgebraic set `Φ_∞`.
Not formalized: that `Φ_∞` is computable with coefficients in `ℝ_alg`, and the decision of
`∃ x ∈ S, Φ_∞(x)` by Tarski–Seidenberg. -/
theorem prop_7_2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∃ P : Matrix (Fin d) (Fin d) ℝ, IsUnit P ∧ Matrix.IsDiag (P⁻¹ * M * P))
    (T : SemialgFormula d) :
    ∃ Φ : SemialgFormula d, ∀ x : Fin d → ℝ,
      Φ.Holds x ↔ {n : ℕ | T.Holds ((M ^ n) *ᵥ x)}.Infinite := by
  obtain ⟨P, hP, hD⟩ := hM
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin d → ℝ, P⁻¹ * M * P = diagonal lam :=
    ⟨_, hD.diagonal_diag.symm⟩
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  -- `M = P diag(λ) P⁻¹`, hence `Mⁿ x = P (λⁿ ⊙ P⁻¹ x)`
  have hM' : M = P * diagonal lam * P⁻¹ := by
    rw [← hlam]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet, Matrix.mul_one]
  have hpow : ∀ n : ℕ, M ^ n = P * diagonal (fun i => lam i ^ n) * P⁻¹ := by
    intro n
    induction n with
    | zero => simp [Matrix.mul_nonsing_inv P hdet]
    | succ n ih =>
      rw [pow_succ, ih, hM']
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
      rw [← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
      simp only [pow_succ]
  have horbit : ∀ (n : ℕ) (x : Fin d → ℝ),
      (M ^ n) *ᵥ x = P *ᵥ fun i => lam i ^ n * (P⁻¹ *ᵥ x) i := by
    intro n x
    rw [hpow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    exact Matrix.mulVec_diagonal _ _ i
  -- even times `2m + 2` and odd times `2m + 1`: positive diagonal orbits with base `μ`
  obtain ⟨μ, hμdef⟩ : ∃ μ : Fin d → ℝ, μ = fun i => if lam i = 0 then 1 else lam i ^ 2 :=
    ⟨_, rfl⟩
  have hμ : ∀ i, 0 < μ i := by
    intro i
    by_cases h : lam i = 0
    · simp [hμdef, h]
    · have h2 : μ i = lam i ^ 2 := by simp [hμdef, h]
      rw [h2]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h).symm
  have heven : ∀ (m : ℕ) (i : Fin d) (w : ℝ),
      lam i ^ (2 * m + 2) * w = μ i ^ m * (lam i ^ 2 * w) := by
    intro m i w
    by_cases h : lam i = 0
    · simp [hμdef, h]
    · have h2 : μ i = lam i ^ 2 := by simp [hμdef, h]
      rw [h2]
      ring
  have hodd : ∀ (m : ℕ) (i : Fin d) (w : ℝ),
      lam i ^ (2 * m + 1) * w = μ i ^ m * (lam i * w) := by
    intro m i w
    by_cases h : lam i = 0
    · simp [hμdef, h]
    · have h2 : μ i = lam i ^ 2 := by simp [hμdef, h]
      rw [h2]
      ring
  refine ⟨.or (substF (diagonal (fun i => lam i ^ 2) * P⁻¹) (limF μ (substF P T)))
      (substF (diagonal lam * P⁻¹) (limF μ (substF P T))), fun x => ?_⟩
  have hE : ∀ᶠ m in atTop, (T.Holds ((M ^ (2 * m + 2)) *ᵥ x) ↔
      (limF μ (substF P T)).Holds ((diagonal (fun i => lam i ^ 2) * P⁻¹) *ᵥ x)) := by
    filter_upwards [eventually_holds_iff_limF μ hμ (substF P T)
      ((diagonal (fun i => lam i ^ 2) * P⁻¹) *ᵥ x)] with m hm
    rw [← hm, holds_substF, horbit]
    have hpt : (fun i => μ i ^ m * ((diagonal (fun i => lam i ^ 2) * P⁻¹) *ᵥ x) i) =
        fun i => lam i ^ (2 * m + 2) * (P⁻¹ *ᵥ x) i := by
      funext i
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, heven]
    rw [hpt]
  have hO : ∀ᶠ m in atTop, (T.Holds ((M ^ (2 * m + 1)) *ᵥ x) ↔
      (limF μ (substF P T)).Holds ((diagonal lam * P⁻¹) *ᵥ x)) := by
    filter_upwards [eventually_holds_iff_limF μ hμ (substF P T)
      ((diagonal lam * P⁻¹) *ᵥ x)] with m hm
    rw [← hm, holds_substF, horbit]
    have hpt : (fun i => μ i ^ m * ((diagonal lam * P⁻¹) *ᵥ x) i) =
        fun i => lam i ^ (2 * m + 1) * (P⁻¹ *ᵥ x) i := by
      funext i
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, hodd]
    rw [hpt]
  rw [← Nat.frequently_atTop_iff_infinite]
  refine Iff.trans ?_ (frequently_iff_even_or_odd _).symm
  rw [frequently_iff_of_eventually hE, frequently_iff_of_eventually hO]
  simp only [SemialgFormula.Holds, holds_substF]

/-- The example in the proof of Proposition 7.2: for `M = diag(2, 1)`, `x = (0, 1)` and
`P = X + Y`, the coefficient `Q₁(x) = x₀` of the largest base value `2` vanishes, yet
`P(Mⁿ x) = 1` for every `n`. -/
theorem prop_7_2_example :
    (![0, 1] : Fin 2 → ℝ) 0 = 0 ∧
      ∀ n : ℕ, MvPolynomial.eval ((diagonal (![2, 1] : Fin 2 → ℝ) ^ n) *ᵥ ![0, 1])
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = 1 := by
  refine ⟨by simp, fun n => ?_⟩
  rw [diagonal_pow]
  simp [mulVec_diagonal]

end MultipleReachability
