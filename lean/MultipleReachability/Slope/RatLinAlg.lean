/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Defs.Slope
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Rational subspaces of `ℝⁿ`

Linear algebra used in the proof of Lemma 6.1: a `ℚ`-linearly independent family of rational
vectors stays independent over `ℝ` and over every subfield of `ℝ`; the real span of a rational
subspace `E ⊆ ℚⁿ` has `E` as its rational points; the dot-product orthogonal complement of a rational
subspace is rational; and `c + θ d ∈ span_ℝ F` with `c, d ∈ ℚⁿ`, `θ` irrational, forces `c, d ∈ F`.
-/

@[expose] public section

namespace MultipleReachability

open Matrix Module

variable {n : ℕ}

@[simp] theorem ratIncl_apply (q : Fin n → ℚ) (j : Fin n) : ratIncl n q j = (q j : ℝ) := by
  rfl

theorem ratIncl_injective : Function.Injective (ratIncl n) := by
  intro p q h
  funext j
  have hj := congrFun h j
  simpa using hj

theorem dotProduct_ratIncl (p q : Fin n → ℚ) :
    ratIncl n p ⬝ᵥ ratIncl n q = ((p ⬝ᵥ q : ℚ) : ℝ) := by
  simp [dotProduct]

theorem mem_dotPerp_iff {S : Submodule ℝ (Fin n → ℝ)} {w : Fin n → ℝ} :
    w ∈ dotPerp S ↔ ∀ u ∈ S, u ⬝ᵥ w = 0 := by
  simp only [dotPerp, LinearMap.BilinForm.mem_orthogonal_iff, dotProductBilin_apply_apply]

theorem mem_ratAnnihilator_iff {F : Submodule ℚ (Fin n → ℚ)} {x : Fin n → ℝ} :
    x ∈ ratAnnihilator F ↔ ∀ f ∈ F, ratIncl n f ⬝ᵥ x = 0 := by
  simp only [ratAnnihilator, Submodule.mem_iInf, LinearMap.mem_ker, dotProductBilin_apply_apply]

private lemma mem_ratPoints_iff {S : Submodule ℝ (Fin n → ℝ)} {q : Fin n → ℚ} :
    q ∈ ratPoints S ↔ ratIncl n q ∈ S :=
  Iff.rfl

/-- A vector is dot-orthogonal to a real span iff it is dot-orthogonal to the spanning set. -/
private lemma forall_mem_span_dotProduct_eq_zero {s : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    (∀ u ∈ Submodule.span ℝ s, u ⬝ᵥ x = 0) ↔ ∀ u ∈ s, u ⬝ᵥ x = 0 := by
  let B : LinearMap.BilinForm ℝ (Fin n → ℝ) := dotProductBilin ℝ ℝ
  have hker : ∀ u, u ∈ LinearMap.ker (LinearMap.flip B x) ↔ u ⬝ᵥ x = 0 := by
    intro u
    rw [LinearMap.mem_ker, LinearMap.flip_apply, dotProductBilin_apply_apply]
  refine ⟨fun h u hu => h u (Submodule.subset_span hu), fun h u hu => ?_⟩
  have hle : Submodule.span ℝ s ≤ LinearMap.ker (LinearMap.flip B x) :=
    Submodule.span_le.mpr fun v hv => (hker v).mpr (h v hv)
  exact (hker u).mp (hle hu)

/-- A `ℚ`-independent family of rational vectors is `ℝ`-independent in `ℝⁿ`. -/
theorem linearIndependent_ratIncl {ι : Type*} {v : ι → Fin n → ℚ} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (ratIncl n ∘ v) := by
  have hcomp : ratIncl n ∘ v = fun i => ⇑(algebraMap ℚ ℝ) ∘ v i := rfl
  rw [hcomp]
  exact linearIndependent_algebraMap_comp_iff.mpr hv

/-- Over any scalar ring `R` acting compatibly with `ℚ`, the `R`-span of `E ⊆ ℚⁿ` (seen in `ℝⁿ`)
is the `R`-span of the image of a `ℚ`-basis of `E`. -/
private lemma span_ratIncl_image_eq_span_range (R : Type*) [Semiring R] [Module R (Fin n → ℝ)]
    [SMul ℚ R] [IsScalarTower ℚ R (Fin n → ℝ)] (E : Submodule ℚ (Fin n → ℚ)) {ι : Type*}
    (b : Basis ι ℚ E) :
    Submodule.span R (ratIncl n '' (E : Set (Fin n → ℚ))) =
      Submodule.span R (Set.range (ratIncl n ∘ E.subtype ∘ b)) := by
  have hE : Submodule.span ℚ (Set.range (E.subtype ∘ b)) = E := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  calc Submodule.span R (ratIncl n '' (E : Set (Fin n → ℚ)))
      = Submodule.span R (ratIncl n '' (Submodule.span ℚ (Set.range (E.subtype ∘ b)) :
          Set (Fin n → ℚ))) := by rw [hE]
    _ = Submodule.span R (Submodule.span ℚ (ratIncl n '' Set.range (E.subtype ∘ b)) :
          Set (Fin n → ℝ)) := by rw [← Submodule.map_coe, Submodule.map_span]
    _ = Submodule.span R (Set.range (ratIncl n ∘ E.subtype ∘ b)) := by
          rw [Submodule.span_span_of_tower, ← Set.range_comp]

theorem finrank_span_ratIncl (E : Submodule ℚ (Fin n → ℚ)) :
    finrank ℝ (Submodule.span ℝ (ratIncl n '' (E : Set (Fin n → ℚ)))) = finrank ℚ E := by
  let b := Module.finBasis ℚ E
  have hli : LinearIndependent ℝ (ratIncl n ∘ E.subtype ∘ b) :=
    linearIndependent_ratIncl (b.linearIndependent.map' E.subtype E.ker_subtype)
  rw [span_ratIncl_image_eq_span_range ℝ E b, finrank_span_eq_card hli, Fintype.card_fin]

/-- The same over a subfield `K` of `ℝ`: `dim_K (K ⊗ E) = dim_ℚ E`. -/
theorem finrank_span_ratIncl_of_intermediateField (K : IntermediateField ℚ ℝ)
    (E : Submodule ℚ (Fin n → ℚ)) :
    finrank K (Submodule.span K (ratIncl n '' (E : Set (Fin n → ℚ)))) = finrank ℚ E := by
  let b := Module.finBasis ℚ E
  have hli : LinearIndependent K (ratIncl n ∘ E.subtype ∘ b) :=
    (linearIndependent_ratIncl (b.linearIndependent.map' E.subtype E.ker_subtype)).restrict_scalars' K
  rw [span_ratIncl_image_eq_span_range K E b, finrank_span_eq_card hli, Fintype.card_fin]

private lemma ratLinear_mul_ratCast (φ : ℝ →ₗ[ℚ] ℚ) (x : ℝ) (r : ℚ) : φ (x * r) = r * φ x := by
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul]

private lemma ratLinear_ratCast (φ : ℝ →ₗ[ℚ] ℚ) (r : ℚ) : φ (r : ℝ) = r * φ 1 := by
  rw [← ratLinear_mul_ratCast, one_mul]

/-- Applying any `ℚ`-linear `φ : ℝ → ℚ` coordinatewise maps `span_ℝ E` into `E`. -/
private lemma ratLinear_comp_mem_of_mem_span (E : Submodule ℚ (Fin n → ℚ)) {x : Fin n → ℝ}
    (hx : x ∈ Submodule.span ℝ (ratIncl n '' (E : Set (Fin n → ℚ)))) (φ : ℝ →ₗ[ℚ] ℚ) :
    (fun j => φ (x j)) ∈ E := by
  induction hx using Submodule.span_induction generalizing φ with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    have hfun : (fun j => φ (ratIncl n e j)) = φ 1 • e := by
      funext j
      rw [ratIncl_apply, ratLinear_ratCast, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfun]
    exact E.smul_mem _ he
  | zero =>
    have hfun : (fun j => φ ((0 : Fin n → ℝ) j)) = 0 := by
      funext j
      simp
    rw [hfun]
    exact E.zero_mem
  | add x y _ _ hx hy =>
    have hfun : (fun j => φ ((x + y) j)) = (fun j => φ (x j)) + (fun j => φ (y j)) := by
      funext j
      simp
    rw [hfun]
    exact E.add_mem (hx φ) (hy φ)
  | smul a x _ hx =>
    have hfun : (fun j => φ ((a • x) j)) = (fun j => (φ ∘ₗ LinearMap.mulLeft ℚ a) (x j)) := by
      funext j
      simp
    rw [hfun]
    exact hx _

/-- A `ℚ`-linear functional on `ℝ` vanishing on `p` and equal to `1` at a given `x ∉ p`. -/
private lemma exists_ratLinear_eq_one {p : Submodule ℚ ℝ} {x : ℝ} (hx : x ∉ p) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, φ x = 1 ∧ ∀ y ∈ p, φ y = 0 := by
  have hq : p.mkQ x ≠ 0 := by
    rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, hg⟩ : ∃ g : Dual ℚ (ℝ ⧸ p), g (p.mkQ x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hq ((forall_dual_apply_eq_zero_iff ℚ _).mp hcon)
  refine ⟨(g (p.mkQ x))⁻¹ • (g ∘ₗ p.mkQ), ?_, fun y hy => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, inv_mul_cancel₀ hg]
  · have hy0 : p.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero p).mpr hy
    rw [LinearMap.smul_apply, LinearMap.comp_apply, hy0, map_zero, smul_zero]

/-- The rational points of `span_ℝ E` are exactly `E`. -/
theorem ratPoints_span_ratIncl (E : Submodule ℚ (Fin n → ℚ)) :
    ratPoints (Submodule.span ℝ (ratIncl n '' (E : Set (Fin n → ℚ)))) = E := by
  obtain ⟨φ, hφ1, -⟩ := exists_ratLinear_eq_one (p := ⊥) (x := 1) (by simp)
  ext q
  rw [mem_ratPoints_iff]
  constructor
  · intro hq
    have hmem := ratLinear_comp_mem_of_mem_span E hq φ
    have hfun : (fun j => φ (ratIncl n q j)) = q := by
      funext j
      rw [ratIncl_apply, ratLinear_ratCast, hφ1, mul_one]
    rwa [hfun] at hmem
  · intro hq
    exact Submodule.subset_span ⟨q, hq, rfl⟩

theorem isRationalSubspace_span_ratIncl (E : Submodule ℚ (Fin n → ℚ)) :
    IsRationalSubspace (Submodule.span ℝ (ratIncl n '' (E : Set (Fin n → ℚ)))) := by
  unfold IsRationalSubspace
  rw [ratPoints_span_ratIncl]

/-- For a rational subspace, `dim_ℚ (S ∩ ℚⁿ) = dim_ℝ S`. -/
theorem finrank_ratPoints_of_isRationalSubspace {S : Submodule ℝ (Fin n → ℝ)}
    (hS : IsRationalSubspace S) : finrank ℚ (ratPoints S) = finrank ℝ S := by
  unfold IsRationalSubspace at hS
  have h := finrank_span_ratIncl (ratPoints S)
  rw [hS] at h
  exact h.symm

private lemma dotProductBilin_isRefl (K : Type*) [CommRing K] :
    (dotProductBilin K K : LinearMap.BilinForm K (Fin n → K)).IsRefl := by
  intro x y h
  rw [dotProductBilin_apply_apply] at h ⊢
  rw [dotProduct_comm]
  exact h

private lemma dotProductBilin_nondegenerate (K : Type*) [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    (dotProductBilin K K : LinearMap.BilinForm K (Fin n → K)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hxx := hx x
    rw [dotProductBilin_apply_apply] at hxx
    exact dotProduct_self_eq_zero.mp hxx
  · have hyy := hy y
    rw [dotProductBilin_apply_apply] at hyy
    exact dotProduct_self_eq_zero.mp hyy

private lemma finrank_orthogonal_dotProductBilin_add (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (S : Submodule K (Fin n → K)) :
    finrank K (LinearMap.BilinForm.orthogonal (dotProductBilin K K) S) + finrank K S = n := by
  have h := LinearMap.BilinForm.finrank_orthogonal (dotProductBilin_nondegenerate K) S
  have hle := Submodule.finrank_le S
  rw [finrank_fin_fun] at h hle
  omega

theorem finrank_dotPerp_add (S : Submodule ℝ (Fin n → ℝ)) :
    finrank ℝ (dotPerp S) + finrank ℝ S = n := by
  exact finrank_orthogonal_dotProductBilin_add ℝ S

theorem dotPerp_dotPerp (S : Submodule ℝ (Fin n → ℝ)) : dotPerp (dotPerp S) = S := by
  exact LinearMap.BilinForm.orthogonal_orthogonal (dotProductBilin_nondegenerate ℝ)
    (dotProductBilin_isRefl ℝ) S

theorem isRationalSubspace_dotPerp {S : Submodule ℝ (Fin n → ℝ)} (hS : IsRationalSubspace S) :
    IsRationalSubspace (dotPerp S) := by
  let E' := LinearMap.BilinForm.orthogonal (dotProductBilin ℚ ℚ) (ratPoints S)
  have hle : Submodule.span ℝ (ratIncl n '' (E' : Set (Fin n → ℚ))) ≤ dotPerp S := by
    rw [Submodule.span_le]
    rintro _ ⟨e', he', rfl⟩
    have horth := LinearMap.BilinForm.mem_orthogonal_iff.mp he'
    rw [SetLike.mem_coe, mem_dotPerp_iff]
    unfold IsRationalSubspace at hS
    rw [← hS, forall_mem_span_dotProduct_eq_zero]
    rintro _ ⟨e, he, rfl⟩
    have he0 := horth e he
    rw [dotProductBilin_apply_apply] at he0
    rw [dotProduct_ratIncl, he0, Rat.cast_zero]
  have hrank : finrank ℝ (Submodule.span ℝ (ratIncl n '' (E' : Set (Fin n → ℚ)))) =
      finrank ℝ (dotPerp S) := by
    have h1 : finrank ℚ E' + finrank ℚ (ratPoints S) = n :=
      finrank_orthogonal_dotProductBilin_add ℚ (ratPoints S)
    have h2 := finrank_dotPerp_add S
    have h3 := finrank_ratPoints_of_isRationalSubspace hS
    rw [finrank_span_ratIncl]
    omega
  have hspan := Submodule.eq_of_le_of_finrank_eq hle hrank
  rw [← hspan]
  exact isRationalSubspace_span_ratIncl E'

theorem ratAnnihilator_eq_dotPerp (F : Submodule ℚ (Fin n → ℚ)) :
    ratAnnihilator F = dotPerp (Submodule.span ℝ (ratIncl n '' (F : Set (Fin n → ℚ)))) := by
  ext x
  rw [mem_ratAnnihilator_iff, mem_dotPerp_iff, forall_mem_span_dotProduct_eq_zero]
  constructor
  · rintro h _ ⟨f, hf, rfl⟩
    exact h f hf
  · intro h f hf
    exact h _ ⟨f, hf, rfl⟩

/-- If `c + θ d ∈ span_ℝ F` with `c, d ∈ ℚⁿ` and `θ` irrational, then `c ∈ F` and `d ∈ F`. -/
theorem mem_of_add_smul_mem_span {θ : ℝ} (hθ : Irrational θ) {F : Submodule ℚ (Fin n → ℚ)}
    {c d : Fin n → ℚ}
    (h : ratIncl n c + θ • ratIncl n d ∈ Submodule.span ℝ (ratIncl n '' (F : Set (Fin n → ℚ)))) :
    c ∈ F ∧ d ∈ F := by
  -- every `ℚ`-linear `φ : ℝ → ℚ` gives `φ 1 • c + φ θ • d ∈ F`
  have hgen : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ 1 • c + φ θ • d ∈ F := by
    intro φ
    have hmem := ratLinear_comp_mem_of_mem_span F h φ
    have hfun : (fun j => φ ((ratIncl n c + θ • ratIncl n d) j)) = φ 1 • c + φ θ • d := by
      funext j
      rw [Pi.add_apply, Pi.smul_apply, ratIncl_apply, ratIncl_apply, smul_eq_mul, map_add,
        ratLinear_ratCast, ratLinear_mul_ratCast, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm (c j), mul_comm (d j)]
    rwa [hfun] at hmem
  have h1 : (1 : ℝ) ∉ Submodule.span ℚ {θ} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    rw [Rat.smul_def] at ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at ha
    exact (hθ.ratCast_mul ha0) ⟨1, by rw [ha, Rat.cast_one]⟩
  have hθ1 : θ ∉ Submodule.span ℚ {(1 : ℝ)} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    rw [Rat.smul_def, mul_one] at ha
    exact hθ ⟨a, ha⟩
  obtain ⟨φ, hφ1, hφθ⟩ := exists_ratLinear_eq_one h1
  obtain ⟨ψ, hψθ, hψ1⟩ := exists_ratLinear_eq_one hθ1
  have hc := hgen φ
  have hd := hgen ψ
  rw [hφ1, hφθ θ (Submodule.mem_span_singleton_self θ), one_smul, zero_smul, add_zero] at hc
  rw [hψθ, hψ1 1 (Submodule.mem_span_singleton_self 1), one_smul, zero_smul, zero_add] at hd
  exact ⟨hc, hd⟩

end MultipleReachability
