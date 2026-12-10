/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The clustering of exponents (Proposition 5.2, Step 7; Proposition 6.2, Step 2)

Let `D ⊂ ℝ^k` be a finite set of nonzero vectors with `N` elements, let `η₀ > 0` and `A > 1`, and
for `a ∈ ℝ^k` put `τ_t(a) = (η₀ / A^t) ‖a‖_∞`. Step 7 of Proposition 5.2 (for `D ⊂ ℤ^k`) and Step 2
Proposition 6.2 (for `D ⊂ (ℤ + θℤ)^k`) use three facts, proved here for any finite `D ⊂ ℝ^k`:

* `clustering_level` — the pigeonhole principle: for `a ≠ 0` some level `t ∈ {1, …, N+1}` has no
  value `|v · a|`, `v ∈ D`, in the interval `(τ_t(a), τ_{t-1}(a)]`;
* `clustering_span_ne_top` — the dimension bound: if `η₀ ‖X⁻¹‖_∞ ≤ 1/4` for every invertible matrix
  `X` with rows in `D` (true for the paper's `η₀`), the vectors `v ∈ D` with `|v · a| ≤ η₀ ‖a‖_∞`
  span a proper subspace, so `d_near ≤ k - 1`;
* `clustering_gap` — the gap separation: at such a level, every `v ∈ D` in the span `W_near` of the
  near vectors has `|v · a| ≤ (A/4) τ_t(a)`, and every other `v ∈ D` has `|v · a| > τ_{t-1}(a)`,
  provided `A` bounds four times the `ℓ¹`-norm of coordinates as in the paper's definition.

`clustering_constants_exist` shows that admissible `η₀` and `A` exist for every finite `D`.
For `D ⊂ ℤ^k` the paper's `W_near` is a `ℚ`-span; for rational vectors it has the same members of
`D` and the same dimension as the `ℝ`-span used here.
-/

@[expose] public section

namespace MultipleReachability

open Matrix

/-- The thresholds `τ_t(a) = (η₀ / A^t) ‖a‖_∞` of Step 7 of Proposition 5.2. -/
noncomputable def clusterThreshold {k : ℕ} (η₀ A : ℝ) (t : ℕ) (a : Fin k → ℝ) : ℝ :=
  η₀ / A ^ t * ‖a‖

/-- `X` is an invertible `k × k` matrix whose rows lie in `D` (the set `𝒳_inv` of the paper). -/
def IsInvRowMatrix {k : ℕ} (D : Finset (Fin k → ℝ)) (X : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ i, X i ∈ D) ∧ IsUnit X

/-- The property of `η₀` used for the dimension bound: `η₀ ‖X⁻¹ y‖_∞ ≤ ‖y‖_∞ / 4` for every
invertible matrix `X` with rows in `D` and every `y`. The paper's
`η₀ = 1 / (4 max_X ‖X⁻¹‖_∞ + 4)` has it. -/
def EtaAdmissible {k : ℕ} (D : Finset (Fin k → ℝ)) (η₀ : ℝ) : Prop :=
  ∀ X, IsInvRowMatrix D X → ∀ y : Fin k → ℝ, η₀ * ‖X⁻¹ *ᵥ y‖ ≤ ‖y‖ / 4

/-- The property of `A` used for the gap separation: for every linearly independent family of
`s < k` vectors of `D` and every `v ∈ D` in their span, the coordinates `c` of `v` satisfy
`4 ‖c‖₁ ≤ A`. The paper's `A = ⌈4 max ‖V_basis⁻¹ v‖₁⌉ + 10` has it. -/
def AAdmissible {k : ℕ} (D : Finset (Fin k → ℝ)) (A : ℝ) : Prop :=
  ∀ (s : ℕ), s < k → ∀ V : Fin s → Fin k → ℝ, (∀ i, V i ∈ D) → LinearIndependent ℝ V →
    ∀ v ∈ D, ∀ c : Fin s → ℝ, v = ∑ i, c i • V i → 4 * ∑ i, |c i| ≤ A

/-- The thresholds decrease in `t` when `η₀ ≥ 0` and `A ≥ 1`. -/
private lemma clusterThreshold_antitone {k : ℕ} {η₀ A : ℝ} (hη₀ : 0 ≤ η₀) (hA : 1 ≤ A)
    (a : Fin k → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    clusterThreshold η₀ A n a ≤ clusterThreshold η₀ A m a :=
  mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hη₀ (pow_pos (by linarith) m) (pow_le_pow_right₀ hA hmn))
    (norm_nonneg a)

/-- A finite set of vectors contains a linearly independent family `Fin s → ℝ^k` with the same
span. -/
private lemma exists_fin_linearIndependent {k : ℕ} (S : Set (Fin k → ℝ)) (hS : S.Finite) :
    ∃ (s : ℕ) (V : Fin s → Fin k → ℝ), (∀ i, V i ∈ S) ∧ LinearIndependent ℝ V ∧
      Submodule.span ℝ (Set.range V) = Submodule.span ℝ S := by
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ S
  have : Fintype b := (hS.subset hbS).fintype
  let e := (Fintype.equivFin b).symm
  refine ⟨Fintype.card b, fun i => (e i : Fin k → ℝ), fun i => hbS (e i).2,
    hbli.comp e e.injective, ?_⟩
  rw [← hbspan]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).2
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, by simp⟩

/-- **Step 7, the pigeonhole level.** For `a ≠ 0` there is a level `t ∈ {1, …, N+1}`, `N = |D|`,
such that no `v ∈ D` has `τ_t(a) < |v · a| ≤ τ_{t-1}(a)`. -/
theorem clustering_level {k : ℕ} (D : Finset (Fin k → ℝ)) {η₀ A : ℝ} (hη₀ : 0 < η₀)
    (hA : 1 < A) {a : Fin k → ℝ} (ha : a ≠ 0) :
    ∃ t ∈ Finset.Icc 1 (D.card + 1), ∀ v ∈ D,
      ¬ (clusterThreshold η₀ A t a < |v ⬝ᵥ a| ∧ |v ⬝ᵥ a| ≤ clusterThreshold η₀ A (t - 1) a) := by
  -- the hypothesis `a ≠ 0` is not needed for the pigeonhole step
  have _ := ha
  by_contra hcon
  push Not at hcon
  -- otherwise every level `t` gets a value `g t ∈ D` inside its interval
  choose! g hgD hg using hcon
  -- two different levels cannot share a value, since their intervals are disjoint
  have hdisj : ∀ t ∈ Finset.Icc 1 (D.card + 1), ∀ t' ∈ Finset.Icc 1 (D.card + 1),
      t < t' → g t ≠ g t' := by
    intro t ht t' ht' hlt heq
    have h1 := (hg t ht).1
    have h2 := (hg t' ht').2
    rw [← heq] at h2
    have h3 := clusterThreshold_antitone hη₀.le hA.le a (show t ≤ t' - 1 by omega)
    linarith
  -- the `N + 1` levels map into the `N` elements of `D`: pigeonhole
  have hcard : D.card < (Finset.Icc 1 (D.card + 1)).card := by simp
  obtain ⟨t, ht, t', ht', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hgD
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hdisj t ht t' ht' hlt heq
  · exact hdisj t' ht' t ht hlt heq.symm

/-- **Step 7, the dimension bound `d_near ≤ k - 1`.** If `η₀` is admissible, `a ≠ 0` and
`τ ≤ η₀ ‖a‖_∞` (as for every `τ_t(a)`, `t ≥ 0`, when `A ≥ 1`), the vectors `v ∈ D` with
`|v · a| ≤ τ` do not span `ℝ^k`. -/
theorem clustering_span_ne_top {k : ℕ} (D : Finset (Fin k → ℝ)) {η₀ : ℝ}
    (hη : EtaAdmissible D η₀) {a : Fin k → ℝ} (ha : a ≠ 0) {τ : ℝ} (hτ : τ ≤ η₀ * ‖a‖) :
    Submodule.span ℝ {v | v ∈ D ∧ |v ⬝ᵥ a| ≤ τ} ≠ ⊤ := by
  intro htop
  rcases le_or_gt (η₀ * ‖a‖) 0 with hle | hpos
  · -- `τ ≤ 0`: every near vector is orthogonal to `a`, so `a ⬝ᵥ a = 0`
    have horth : ∀ x ∈ Submodule.span ℝ {v | v ∈ D ∧ |v ⬝ᵥ a| ≤ τ}, x ⬝ᵥ a = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact abs_nonpos_iff.1 (hx.2.trans (hτ.trans hle))
      | zero => exact zero_dotProduct a
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul r x _ hx => rw [smul_dotProduct, hx, smul_zero]
    exact ha (dotProduct_self_eq_zero.1 (horth a (htop ▸ Submodule.mem_top)))
  · -- `η₀ ‖a‖ > 0`: `k` independent near vectors are the rows of an invertible `X`
    obtain ⟨s, V, hVS, hVli, hVspan⟩ := exists_fin_linearIndependent
      {v | v ∈ D ∧ |v ⬝ᵥ a| ≤ τ} (D.finite_toSet.subset fun v hv => hv.1)
    have hs : s = k := by
      have h := finrank_span_eq_card hVli
      rw [hVspan, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h
      exact h.symm
    subst hs
    let X : Matrix (Fin s) (Fin s) ℝ := Matrix.of V
    have hX : IsInvRowMatrix D X :=
      ⟨fun i => (hVS i).1, (Matrix.linearIndependent_row_iff_isUnit (A := X)).1 hVli⟩
    -- `y = X a` has all entries `|v ⬝ᵥ a| ≤ τ ≤ η₀ ‖a‖`
    have hy : ‖X *ᵥ a‖ ≤ η₀ * ‖a‖ := by
      refine (pi_norm_le_iff_of_nonneg hpos.le).2 fun i => ?_
      rw [Real.norm_eq_abs]
      exact (hVS i).2.trans hτ
    have hinv : X⁻¹ *ᵥ (X *ᵥ a) = a := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hX.2),
        Matrix.one_mulVec]
    -- admissibility gives `η₀ ‖a‖ ≤ ‖y‖ / 4 ≤ η₀ ‖a‖ / 4`, impossible for `η₀ ‖a‖ > 0`
    have h := hη X hX (X *ᵥ a)
    rw [hinv] at h
    linarith

/-- **Step 7, the gap separation.** Let `η₀ > 0` and `A ≥ 1` be admissible, `a ≠ 0`, and let `t`
be a level as in `clustering_level`. With `W_near` the span of the vectors
`v ∈ D` with `|v · a| ≤ τ_t(a)`: every `v ∈ D ∩ W_near` has `|v · a| ≤ (A/4) τ_t(a)`, and every
`v ∈ D \ W_near` has `|v · a| > τ_{t-1}(a)`. -/
theorem clustering_gap {k : ℕ} (D : Finset (Fin k → ℝ)) {η₀ A : ℝ} (hη₀ : 0 < η₀)
    (hη : EtaAdmissible D η₀) (hA1 : 1 ≤ A) (hA : AAdmissible D A) {a : Fin k → ℝ} (ha : a ≠ 0)
    {t : ℕ}
    (hlevel : ∀ v ∈ D,
      ¬ (clusterThreshold η₀ A t a < |v ⬝ᵥ a| ∧ |v ⬝ᵥ a| ≤ clusterThreshold η₀ A (t - 1) a)) :
    (∀ v ∈ D, v ∈ Submodule.span ℝ {w | w ∈ D ∧ |w ⬝ᵥ a| ≤ clusterThreshold η₀ A t a} →
        |v ⬝ᵥ a| ≤ A / 4 * clusterThreshold η₀ A t a) ∧
      (∀ v ∈ D, v ∉ Submodule.span ℝ {w | w ∈ D ∧ |w ⬝ᵥ a| ≤ clusterThreshold η₀ A t a} →
        clusterThreshold η₀ A (t - 1) a < |v ⬝ᵥ a|) := by
  have hτ0 : 0 ≤ clusterThreshold η₀ A t a :=
    mul_nonneg (div_nonneg hη₀.le (pow_nonneg (by linarith) t)) (norm_nonneg a)
  have hτle : clusterThreshold η₀ A t a ≤ η₀ * ‖a‖ := by
    have h0 : clusterThreshold η₀ A 0 a = η₀ * ‖a‖ := by simp [clusterThreshold]
    exact h0 ▸ clusterThreshold_antitone hη₀.le hA1 a (Nat.zero_le t)
  refine ⟨fun v hv hvW => ?_, fun v hv hvW => ?_⟩
  · -- a basis `V` of `W_near` made of near vectors has `s = dim W_near < k` elements
    obtain ⟨s, V, hVS, hVli, hVspan⟩ := exists_fin_linearIndependent
      {w | w ∈ D ∧ |w ⬝ᵥ a| ≤ clusterThreshold η₀ A t a} (D.finite_toSet.subset fun w hw => hw.1)
    have hW := clustering_span_ne_top D hη ha hτle
    have hs : s < k := by
      have h := Submodule.finrank_lt (show Submodule.span ℝ (Set.range V) ≠ ⊤ by rwa [hVspan])
      rwa [finrank_span_eq_card hVli, Fintype.card_fin, Module.finrank_fin_fun] at h
    -- write `v = ∑ c i • V i`; admissibility of `A` bounds `4 ∑ |c i|`
    rw [← hVspan] at hvW
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvW
    have hcA := hA s hs V (fun i => (hVS i).1) hVli v hv c hc.symm
    have hVa : ∀ i, |V i ⬝ᵥ a| ≤ clusterThreshold η₀ A t a := fun i => (hVS i).2
    rw [← hc, sum_dotProduct]
    calc |∑ i, (c i • V i) ⬝ᵥ a| = |∑ i, c i * (V i ⬝ᵥ a)| := by
          simp only [smul_dotProduct, smul_eq_mul]
      _ ≤ ∑ i, |c i * (V i ⬝ᵥ a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |c i| * clusterThreshold η₀ A t a := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hVa i) (abs_nonneg _)
      _ = (∑ i, |c i|) * clusterThreshold η₀ A t a := (Finset.sum_mul _ _ _).symm
      _ ≤ A / 4 * clusterThreshold η₀ A t a := mul_le_mul_of_nonneg_right (by linarith) hτ0
  · -- `v` is not near (else it lies in `W_near`), so the level condition puts it above `τ_{t-1}`
    have hfar : clusterThreshold η₀ A t a < |v ⬝ᵥ a| := by
      by_contra hle
      exact hvW (Submodule.subset_span ⟨hv, not_lt.1 hle⟩)
    by_contra hle
    exact hlevel v hv ⟨hfar, not_lt.1 hle⟩

/-- The entrywise bound `‖M y‖_∞ ≤ (∑ᵢ ∑ⱼ |M i j|) ‖y‖_∞`. -/
private lemma norm_mulVec_le_sum_abs {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) :
    ‖M *ᵥ y‖ ≤ (∑ i, ∑ j, |M i j|) * ‖y‖ := by
  have hrows : ∀ i, 0 ≤ ∑ j, |M i j| := fun i => Finset.sum_nonneg fun j _ => abs_nonneg (M i j)
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (Finset.sum_nonneg fun i _ => hrows i) (norm_nonneg y))).2 fun i => ?_
  have hrow : ∑ j, |M i j| ≤ ∑ i, ∑ j, |M i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, |M i j|) (fun i _ => hrows i) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  calc |(M *ᵥ y) i| = |∑ j, M i j * y j| := rfl
    _ ≤ ∑ j, |M i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * ‖y‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm y j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * ‖y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i, ∑ j, |M i j|) * ‖y‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg y)

/-- The entrywise `ℓ¹`-norm of `X⁻¹`, a bound for `‖X⁻¹ y‖_∞ / ‖y‖_∞`. -/
private noncomputable def invBound {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ i, ∑ j, |X⁻¹ i j|

private lemma invBound_nonneg {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ invBound X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Four times the `ℓ¹`-norm of one choice of coordinates of `v` in the family `V` (arbitrary when
`v` is not a combination of `V`). -/
private noncomputable def coordBound {k s : ℕ} (V : Fin s → Fin k → ℝ) (v : Fin k → ℝ) : ℝ :=
  4 * ∑ i, |Classical.epsilon (fun c : Fin s → ℝ => v = ∑ i, c i • V i) i|

private lemma coordBound_nonneg {k s : ℕ} (V : Fin s → Fin k → ℝ) (v : Fin k → ℝ) :
    0 ≤ coordBound V v :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- For a linearly independent family the coordinates are unique, so `coordBound` is exact. -/
private lemma coordBound_eq {k s : ℕ} {V : Fin s → Fin k → ℝ} (hV : LinearIndependent ℝ V)
    {v : Fin k → ℝ} {c : Fin s → ℝ} (hc : v = ∑ i, c i • V i) :
    4 * ∑ i, |c i| = coordBound V v := by
  have hspec : v = ∑ i, Classical.epsilon (fun c : Fin s → ℝ => v = ∑ i, c i • V i) i • V i :=
    Classical.epsilon_spec (p := fun c' : Fin s → ℝ => v = ∑ i, c' i • V i) ⟨c, hc⟩
  have hsame : c = Classical.epsilon (fun c : Fin s → ℝ => v = ∑ i, c i • V i) := by
    funext i
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hV
      (c - Classical.epsilon (fun c' : Fin s → ℝ => v = ∑ i, c' i • V i)) ?_ i)
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← hc, ← hspec, sub_self]
  rw [hsame]
  rfl

/-- The constants of Step 7 exist for every finite `D`: some `η₀ > 0` is admissible and some
`A > 1` is admissible. -/
theorem clustering_constants_exist {k : ℕ} (D : Finset (Fin k → ℝ)) :
    (∃ η₀ : ℝ, 0 < η₀ ∧ EtaAdmissible D η₀) ∧ (∃ A : ℝ, 1 < A ∧ AAdmissible D A) := by
  refine ⟨?_, ?_⟩
  · -- `η₀ = 1 / (4 C + 4)`, with `C` bounding the inverses of all matrices with rows in `D`
    obtain ⟨C, hCdef⟩ : ∃ C : ℝ,
        C = ∑ f : Fin k → D, invBound (Matrix.of fun i => (f i : Fin k → ℝ)) := ⟨_, rfl⟩
    have hC : 0 ≤ C := hCdef ▸ Finset.sum_nonneg fun _ _ => invBound_nonneg _
    have hpos : 0 < 4 * C + 4 := by linarith
    refine ⟨1 / (4 * C + 4), div_pos one_pos hpos, fun X hX y => ?_⟩
    -- the term of `C` for the rows of `X`
    have hle := Finset.single_le_sum
      (f := fun f : Fin k → D => invBound (Matrix.of fun i => (f i : Fin k → ℝ)))
      (fun _ _ => invBound_nonneg _) (Finset.mem_univ (fun i => ⟨X i, hX.1 i⟩ : Fin k → D))
    have hXC : invBound X ≤ C := by
      rw [hCdef]
      exact hle
    have hηC : 1 / (4 * C + 4) * C ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
      linarith
    have hnorm : ‖X⁻¹ *ᵥ y‖ ≤ C * ‖y‖ :=
      (norm_mulVec_le_sum_abs X⁻¹ y).trans (mul_le_mul_of_nonneg_right hXC (norm_nonneg y))
    calc 1 / (4 * C + 4) * ‖X⁻¹ *ᵥ y‖ ≤ 1 / (4 * C + 4) * (C * ‖y‖) :=
          mul_le_mul_of_nonneg_left hnorm (div_pos one_pos hpos).le
      _ = 1 / (4 * C + 4) * C * ‖y‖ := by ring
      _ ≤ 1 / 4 * ‖y‖ := mul_le_mul_of_nonneg_right hηC (norm_nonneg y)
      _ = ‖y‖ / 4 := by ring
  · -- `A = 2 +` the sum of `coordBound` over all `s < k`, families `V` in `D` and `v ∈ D`
    have hnn : ∀ s, 0 ≤ ∑ f : Fin s → D, ∑ w ∈ D, coordBound (fun i => (f i : Fin k → ℝ)) w :=
      fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => coordBound_nonneg _ _
    refine ⟨2 + ∑ s ∈ Finset.range k, ∑ f : Fin s → D, ∑ w ∈ D,
        coordBound (fun i => (f i : Fin k → ℝ)) w, ?_, ?_⟩
    · have := Finset.sum_nonneg fun s (_ : s ∈ Finset.range k) => hnn s
      linarith
    · intro s hs V hVD hli v hv c hc
      rw [coordBound_eq hli hc]
      have h1 : coordBound V v ≤ ∑ w ∈ D, coordBound V w :=
        Finset.single_le_sum (fun w _ => coordBound_nonneg V w) hv
      -- the term for the family `V` (with rows in `D`) inside the sum over `f : Fin s → D`
      have h2' := Finset.single_le_sum
        (f := fun f : Fin s → D => ∑ w ∈ D, coordBound (fun i => (f i : Fin k → ℝ)) w)
        (fun _ _ => Finset.sum_nonneg fun _ _ => coordBound_nonneg _ _)
        (Finset.mem_univ (fun i => ⟨V i, hVD i⟩ : Fin s → D))
      have h2 : ∑ w ∈ D, coordBound V w ≤
          ∑ f : Fin s → D, ∑ w ∈ D, coordBound (fun i => (f i : Fin k → ℝ)) w := h2'
      have h3 := Finset.single_le_sum (f := fun s => ∑ f : Fin s → D, ∑ w ∈ D,
            coordBound (fun i => (f i : Fin k → ℝ)) w)
          (fun s _ => hnn s) (Finset.mem_range.2 hs)
      linarith

end MultipleReachability
