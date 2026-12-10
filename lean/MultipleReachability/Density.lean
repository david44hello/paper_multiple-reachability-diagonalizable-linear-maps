/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lemma 5.1: dense images of the integer points of a polyhedron

Let `H` be a compact abelian group and `φ : ℤ^p → H` a homomorphism with dense image. Let
`C = {x ∈ ℝ^p : f_j · x ≥ b_j for all j}` be a non-empty polyhedron whose recession cone
`rec(C) = {x : f_j · x ≥ 0 for all j}` has non-empty interior. Then `φ(C ∩ ℤ^p)` is dense in `H`.

The polyhedron is given by finitely many real inequalities (the paper's rational polyhedra are a
special case); `H` is written multiplicatively, as in the paper, and `φ` is a map with
`φ (a + b) = φ a * φ b`.
-/

@[expose] public section

namespace MultipleReachability

open Matrix

/-- Compactness: for a non-empty open set `O` of a compact group and a map `φ` with dense range,
finitely many right translates `h ↦ h * φ z` already send every `h` into `O`. -/
private lemma exists_finset_mul_mem_open {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] {ι : Type*} (φ : ι → H) (hdense : DenseRange φ)
    {O : Set H} (hO : IsOpen O) (hne : O.Nonempty) : ∃ F : Finset ι, ∀ h, ∃ z ∈ F, h * φ z ∈ O := by
  -- every `h` has some `z` with `h * φ z ∈ O`, since `h⁻¹ * O` is open and non-empty
  have hcover : (Set.univ : Set H) ⊆ ⋃ z, (fun h => h * φ z) ⁻¹' O := by
    intro h _
    obtain ⟨g, hg⟩ := hne
    obtain ⟨z, hz⟩ := hdense.exists_mem_open (hO.preimage (continuous_const_mul h))
      ⟨h⁻¹ * g, show h * (h⁻¹ * g) ∈ O by rwa [mul_inv_cancel_left]⟩
    exact Set.mem_iUnion.2 ⟨z, hz⟩
  -- a finite subcover of the compact space
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _
    (fun z => hO.preimage (continuous_mul_const (φ z))) hcover
  exact ⟨F, fun h => by simpa using hF (Set.mem_univ h)⟩

/-- A point deep inside the polyhedron: there is `c'` such that the whole sup-norm ball of radius
`R` around `c'` lies in `C = {x : ∀ j, b j ≤ f j ⬝ᵥ x}`. It is `c + t • y`, with `c ∈ C`, `y` an
interior point of the recession cone and `t` large. -/
private lemma exists_ball_subset_polyhedron {p : ℕ} {J : Type*} (f : J → Fin p → ℝ) (b : J → ℝ)
    (hC : ∃ x : Fin p → ℝ, ∀ j, b j ≤ f j ⬝ᵥ x)
    (hrec : (interior {x : Fin p → ℝ | ∀ j, 0 ≤ f j ⬝ᵥ x}).Nonempty) {R : ℝ} (hR : 0 ≤ R) :
    ∃ c' : Fin p → ℝ, ∀ w : Fin p → ℝ, ‖w‖ ≤ R → ∀ j, b j ≤ f j ⬝ᵥ (c' + w) := by
  obtain ⟨c, hc⟩ := hC
  obtain ⟨y, hy⟩ := hrec
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  -- the scaling factor `t = (R + 1) / ε`
  set t : ℝ := (R + 1) / ε with ht_def
  have ht : 0 < t := div_pos (by linarith) hε
  refine ⟨c + t • y, fun w hw j => ?_⟩
  -- `y + t⁻¹ • w` lies in the ball around `y`, hence in the recession cone
  have hsmall : t⁻¹ * ‖w‖ < ε := by
    calc t⁻¹ * ‖w‖ ≤ t⁻¹ * R := by gcongr
      _ < ε := by
        rw [ht_def, inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
  have hmem : y + t⁻¹ • w ∈ Metric.ball y ε := by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos ht]
  have hcone : 0 ≤ f j ⬝ᵥ (y + t⁻¹ • w) := hball hmem j
  -- `c + t • y + w = c + t • (y + t⁻¹ • w)`
  have hsplit : c + t • y + w = c + t • (y + t⁻¹ • w) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_assoc]
  rw [hsplit, dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith [hc j, mul_nonneg ht.le hcone]

/-- **Lemma 5.1.** For a compact abelian group `H`, a homomorphism `φ : ℤ^p → H` with dense image
and a non-empty polyhedron `C = {x : ∀ j, b j ≤ f j ⬝ᵥ x}` whose recession cone
`{x : ∀ j, 0 ≤ f j ⬝ᵥ x}` has non-empty interior, the image `φ(C ∩ ℤ^p)` is dense in `H`. -/
theorem lemma_5_1 {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] {p : ℕ} (φ : (Fin p → ℤ) → H) (hφ : ∀ a b, φ (a + b) = φ a * φ b)
    (hdense : DenseRange φ) {J : Type*} [Fintype J] (f : J → Fin p → ℝ) (b : J → ℝ)
    (hC : ∃ x : Fin p → ℝ, ∀ j, b j ≤ f j ⬝ᵥ x)
    (hrec : (interior {x : Fin p → ℝ | ∀ j, 0 ≤ f j ⬝ᵥ x}).Nonempty) :
    Dense (φ '' {a : Fin p → ℤ | ∀ j, b j ≤ f j ⬝ᵥ (fun i => (a i : ℝ))}) := by
  rw [dense_iff_inter_open]
  intro O hO hne
  -- finitely many `z ∈ F` suffice to translate any point into `O`
  obtain ⟨F, hF⟩ := exists_finset_mul_mem_open φ hdense hO hne
  -- `R` bounds the sup norms of the `z ∈ F`, plus one for rounding
  set R : ℝ := ∑ z ∈ F, ‖(fun i => (z i : ℝ))‖ + 1 with hR_def
  have hR : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
  -- a ball of radius `R` inside `C`, and the integer point `x0` below its centre
  obtain ⟨c', hc'⟩ := exists_ball_subset_polyhedron f b hC hrec hR
  obtain ⟨z, hzF, hz⟩ := hF (φ (fun i => ⌊c' i⌋))
  refine ⟨φ ((fun i => ⌊c' i⌋) + z), by rwa [hφ], (fun i => ⌊c' i⌋) + z, fun j => ?_, rfl⟩
  -- the point `x0 + z` is within `R` of `c'`
  have hw : ‖(fun i => (((fun i => ⌊c' i⌋) + z) i : ℝ)) - c'‖ ≤ R := by
    rw [pi_norm_le_iff_of_nonneg hR]
    intro i
    have hfloor : |(⌊c' i⌋ : ℝ) - c' i| ≤ 1 :=
      abs_le.2 ⟨by linarith [Int.lt_floor_add_one (c' i)], by linarith [Int.floor_le (c' i)]⟩
    have hzi : |(z i : ℝ)| ≤ ∑ z ∈ F, ‖(fun i => (z i : ℝ))‖ :=
      (norm_le_pi_norm (fun i => (z i : ℝ)) i).trans
        (Finset.single_le_sum (f := fun z => ‖(fun i => (z i : ℝ))‖)
          (fun _ _ => norm_nonneg _) hzF)
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_add, Real.norm_eq_abs]
    calc |(⌊c' i⌋ : ℝ) + z i - c' i| = |((⌊c' i⌋ : ℝ) - c' i) + z i| := by ring_nf
      _ ≤ |(⌊c' i⌋ : ℝ) - c' i| + |(z i : ℝ)| := abs_add_le _ _
      _ ≤ R := by linarith
  simpa using hc' _ hw j

end MultipleReachability
