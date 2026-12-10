/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Slope.RatLinAlg
public import MultipleReachability.Slope.PolyRep
public import MultipleReachability.Slope.Coeff

/-!
# Lemma 6.1 (1) and (2)

The map `Φ : z ↦ zᵀ V` with `V = A + θ B`. For a subspace `E ⊆ ℚˢ` with `dim_ℚ F_E ≤ dim_ℚ E`
(`F_E = Aᵀ E + Bᵀ E`), `Φ` maps `span_ℝ E` bijectively onto `span_ℝ F_E`, and `span_ℝ E ⊆ U`.
Every `y ∈ Λ*` lies in `span_ℝ E` for such an `E` (comparing coefficients, `θ` transcendental).
Hence `U = span_ℝ U_ℚ`, `Φ (U) = span_ℝ F_U`, and parts (1) and (2) of Lemma 6.1 follow.
-/

@[expose] public section

namespace MultipleReachability

open Matrix Module Polynomial
open scoped IntermediateField

variable {s k : ℕ} {θ : ℝ} {A B : Matrix (Fin s) (Fin k) ℤ}

/-- Clearing denominators: a positive integer multiple of a rational vector is an integer vector. -/
theorem exists_nat_smul_ratIncl_mem_intPoints {n : ℕ} (q : Fin n → ℚ) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) • ratIncl n q ∈ intPoints n := by
  have hdvd : ∀ j, (q j).den ∣ ∏ i, (q i).den := fun j =>
    Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ j)
  choose m hm using hdvd
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  refine Set.mem_range.mpr ⟨fun j => (m j : ℤ) * (q j).num, ?_⟩
  funext j
  have h' : (q j : ℝ) * ((q j).den : ℝ) = ((q j).num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num (q j)
  simp only [Pi.smul_apply, smul_eq_mul, ratIncl_apply]
  rw [hm j]
  push_cast
  linear_combination (-(m j : ℝ)) * h'

theorem ratIncl_vecMul_map (e : Fin s → ℚ) (M : Matrix (Fin s) (Fin k) ℤ) :
    ratIncl s e ᵥ* M.map (Int.cast : ℤ → ℝ) = ratIncl k (e ᵥ* M.map (Int.cast : ℤ → ℚ)) := by
  funext j
  simp only [vecMul, dotProduct, ratIncl_apply, Matrix.map_apply]
  push_cast
  rfl

theorem ratIncl_vecMul_slopeMatrix (e : Fin s → ℚ) :
    ratIncl s e ᵥ* slopeMatrix θ A B =
      ratIncl k (e ᵥ* A.map (Int.cast : ℤ → ℚ)) + θ • ratIncl k (e ᵥ* B.map (Int.cast : ℤ → ℚ)) := by
  rw [slopeMatrix, Matrix.vecMul_add, Matrix.vecMul_smul, ratIncl_vecMul_map, ratIncl_vecMul_map]

/-- `Φ (span_ℝ E) ⊆ span_ℝ F_E`. -/
theorem vecMul_mem_span_pencilImage (E : Submodule ℚ (Fin s → ℚ)) {z : Fin s → ℝ}
    (hz : z ∈ Submodule.span ℝ (ratIncl s '' (E : Set (Fin s → ℚ)))) :
    z ᵥ* slopeMatrix θ A B ∈
      Submodule.span ℝ (ratIncl k '' (pencilImage A B E : Set (Fin k → ℚ))) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    rw [ratIncl_vecMul_slopeMatrix]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_map_of_mem he)
    · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem he)
  | zero => rw [Matrix.zero_vecMul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.smul_vecMul]; exact Submodule.smul_mem _ a hx

theorem vecMul_slopeMatrix_injective (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    Function.Injective fun z : Fin s → ℝ => z ᵥ* slopeMatrix θ A B := by
  exact Matrix.vecMul_injective_iff.mpr hV

/-- If `zᵀ V` is rational then `z ∈ U` (a multiple of `z` lies in `Λ*`). -/
theorem mem_slopeU_of_vecMul_eq_ratIncl {z : Fin s → ℝ} {c : Fin k → ℚ}
    (hz : z ᵥ* slopeMatrix θ A B = ratIncl k c) : z ∈ slopeU θ A B := by
  obtain ⟨d, hd, hmem⟩ := exists_nat_smul_ratIncl_mem_intPoints c
  have hdz : (d : ℝ) • z ∈ dualLattice (slopeMatrix θ A B) := by
    show ((d : ℝ) • z) ᵥ* slopeMatrix θ A B ∈ intPoints k
    rw [Matrix.smul_vecMul, hz]
    exact hmem
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 : (d : ℝ) • z ∈ slopeU θ A B := Submodule.subset_span hdz
  have h2 := Submodule.smul_mem (slopeU θ A B) (d : ℝ)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hd0, one_smul] at h2

/-- For `dim F_E ≤ dim E`, `Φ` maps `span_ℝ E` bijectively onto `span_ℝ F_E`. -/
theorem bijOn_span_of_finrank_le (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i)
    {E : Submodule ℚ (Fin s → ℚ)} (hE : finrank ℚ (pencilImage A B E) ≤ finrank ℚ E) :
    Set.BijOn (fun z : Fin s → ℝ => z ᵥ* slopeMatrix θ A B)
      (Submodule.span ℝ (ratIncl s '' (E : Set (Fin s → ℚ))) : Set (Fin s → ℝ))
      (Submodule.span ℝ (ratIncl k '' (pencilImage A B E : Set (Fin k → ℚ))) :
        Set (Fin k → ℝ)) := by
  have hinj := vecMul_slopeMatrix_injective hV
  have hmaps : ∀ z ∈ Submodule.span ℝ (ratIncl s '' (E : Set (Fin s → ℚ))),
      vecMulLinear (slopeMatrix θ A B) z ∈
        Submodule.span ℝ (ratIncl k '' (pencilImage A B E : Set (Fin k → ℚ))) :=
    fun z hz => vecMul_mem_span_pencilImage E hz
  let g := (vecMulLinear (slopeMatrix θ A B)).restrict hmaps
  have hginj : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (hinj (congrArg Subtype.val hxy))
  have hdim : finrank ℝ (Submodule.span ℝ (ratIncl s '' (E : Set (Fin s → ℚ)))) =
      finrank ℝ (Submodule.span ℝ (ratIncl k '' (pencilImage A B E : Set (Fin k → ℚ)))) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hginj) ?_
    rw [finrank_span_ratIncl, finrank_span_ratIncl]
    exact hE
  have hgsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hginj
  refine ⟨fun z hz => vecMul_mem_span_pencilImage E hz, hinj.injOn, ?_⟩
  intro w hw
  obtain ⟨z, hz⟩ := hgsurj ⟨w, hw⟩
  exact ⟨z.1, z.2, congrArg Subtype.val hz⟩

/-- For `dim F_E ≤ dim E`, `span_ℝ E ⊆ U`. -/
theorem span_le_slopeU_of_finrank_le (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i)
    {E : Submodule ℚ (Fin s → ℚ)} (hE : finrank ℚ (pencilImage A B E) ≤ finrank ℚ E) :
    Submodule.span ℝ (ratIncl s '' (E : Set (Fin s → ℚ))) ≤ slopeU θ A B := by
  have hbij := bijOn_span_of_finrank_le hV hE
  have hinj := vecMul_slopeMatrix_injective hV
  set T := Submodule.span ℝ (ratIncl s '' (E : Set (Fin s → ℚ))) ⊓ slopeU θ A B with hT
  have hgen : ratIncl k '' (pencilImage A B E : Set (Fin k → ℚ)) ⊆
      T.map (vecMulLinear (slopeMatrix θ A B)) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨z, hzE, hz⟩ := hbij.surjOn (Submodule.subset_span ⟨f, hf, rfl⟩)
    exact Submodule.mem_map.mpr ⟨z, ⟨hzE, mem_slopeU_of_vecMul_eq_ratIncl hz⟩, hz⟩
  have hspan := Submodule.span_le.mpr hgen
  intro x hx
  obtain ⟨t, ht, hteq⟩ := Submodule.mem_map.mp (hspan (hbij.mapsTo hx))
  have htx : t = x := hinj hteq
  exact htx ▸ ht.2

/-- Every `y ∈ Λ*` lies in `span_ℝ E` for some `E ⊆ ℚˢ` with `dim F_E ≤ dim E`. -/
theorem exists_good_of_mem_dualLattice (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) {y : Fin s → ℝ}
    (hy : y ∈ dualLattice (slopeMatrix θ A B)) :
    ∃ E : Submodule ℚ (Fin s → ℚ), finrank ℚ (pencilImage A B E) ≤ finrank ℚ E ∧
      y ∈ Submodule.span ℝ (ratIncl s '' (E : Set (Fin s → ℚ))) := by
  obtain ⟨κ, hκ⟩ := hy
  obtain ⟨P, q, hqm, hPq, hid⟩ := exists_poly_rep hθ hV (fun j => (κ j : ℚ)) 0 y
    (by rw [← hκ]; funext j; simp)
  refine ⟨coeffSpan P, finrank_pencilImage_coeffSpan_le A B P q hqm.ne_zero
    (fun j => (κ j : ℚ)) fun j => ?_, mem_span_coeffSpan P q θ y ?_ hPq⟩
  · rw [hid j]; simp
  · exact fun h0 => hqm.ne_zero (transcendental_iff.mp hθ q h0)

/-- `U = span_ℝ U_ℚ`. -/
theorem slopeU_eq_span (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    slopeU θ A B = Submodule.span ℝ (ratIncl s '' (slopeUq θ A B : Set (Fin s → ℚ))) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr fun y hy => ?_
    obtain ⟨E, hE, hyE⟩ := exists_good_of_mem_dualLattice hθ hV hy
    have hle := span_le_slopeU_of_finrank_le hV hE
    have hEU : E ≤ slopeUq θ A B := fun e he =>
      (show ratIncl s e ∈ slopeU θ A B from hle (Submodule.subset_span ⟨e, he, rfl⟩))
    exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hEU)) hyE
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hu

/-- The rational vectors `u` with `ratIncl (uᵀ A)` and `ratIncl (uᵀ B)` both in `Φ (U)`. -/
private noncomputable def pencilPreimage (θ : ℝ) (A B : Matrix (Fin s) (Fin k) ℤ) :
    Submodule ℚ (Fin s → ℚ) :=
  (((slopeU θ A B).map (vecMulLinear (slopeMatrix θ A B))).restrictScalars ℚ).comap
      (ratIncl k ∘ₗ (A.map (Int.cast : ℤ → ℚ)).vecMulLinear) ⊓
    (((slopeU θ A B).map (vecMulLinear (slopeMatrix θ A B))).restrictScalars ℚ).comap
      (ratIncl k ∘ₗ (B.map (Int.cast : ℤ → ℚ)).vecMulLinear)

private lemma mem_pencilPreimage_iff {u : Fin s → ℚ} :
    u ∈ pencilPreimage θ A B ↔
      ratIncl k (u ᵥ* A.map (Int.cast : ℤ → ℚ)) ∈
          (slopeU θ A B).map (vecMulLinear (slopeMatrix θ A B)) ∧
        ratIncl k (u ᵥ* B.map (Int.cast : ℤ → ℚ)) ∈
          (slopeU θ A B).map (vecMulLinear (slopeMatrix θ A B)) :=
  Iff.rfl

/-- A subspace `E` with `dim F_E ≤ dim E` lies in `pencilPreimage`. -/
private lemma le_pencilPreimage_of_finrank_le
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i)
    {E : Submodule ℚ (Fin s → ℚ)} (hE : finrank ℚ (pencilImage A B E) ≤ finrank ℚ E) :
    E ≤ pencilPreimage θ A B := by
  intro e he
  have hbij := bijOn_span_of_finrank_le hV hE
  have hle := span_le_slopeU_of_finrank_le hV hE
  have hmem : ∀ f ∈ pencilImage A B E,
      ratIncl k f ∈ (slopeU θ A B).map (vecMulLinear (slopeMatrix θ A B)) := by
    intro f hf
    obtain ⟨z, hzE, hz⟩ := hbij.surjOn (Submodule.subset_span ⟨f, hf, rfl⟩)
    exact Submodule.mem_map.mpr ⟨z, hle hzE, hz⟩
  exact mem_pencilPreimage_iff.mpr
    ⟨hmem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem he)),
      hmem _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem he))⟩

private lemma slopeUq_le_pencilPreimage (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    slopeUq θ A B ≤ pencilPreimage θ A B := by
  have hspan : slopeU θ A B ≤
      Submodule.span ℝ (ratIncl s '' (pencilPreimage θ A B : Set (Fin s → ℚ))) := by
    refine Submodule.span_le.mpr fun y hy => ?_
    obtain ⟨E, hE, hyE⟩ := exists_good_of_mem_dualLattice hθ hV hy
    exact Submodule.span_mono
      (Set.image_mono (SetLike.coe_subset_coe.mpr (le_pencilPreimage_of_finrank_le hV hE))) hyE
  intro u hu
  have h : u ∈ ratPoints
      (Submodule.span ℝ (ratIncl s '' (pencilPreimage θ A B : Set (Fin s → ℚ)))) :=
    hspan (show ratIncl s u ∈ slopeU θ A B from hu)
  rwa [ratPoints_span_ratIncl] at h

/-- `Φ (U) = span_ℝ F_U`. -/
theorem slopeU_map_eq (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    (slopeU θ A B).map (vecMulLinear (slopeMatrix θ A B)) =
      Submodule.span ℝ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, slopeU_eq_span hθ hV] at hz
    exact vecMul_mem_span_pencilImage (slopeUq θ A B) hz
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf' : f ∈ pencilImage A B (slopeUq θ A B) := hf
    rw [pencilImage, Submodule.mem_sup] at hf'
    obtain ⟨fa, hfa, fb, hfb, rfl⟩ := hf'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hfa
    obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hfb
    rw [map_add]
    exact Submodule.add_mem _
      (mem_pencilPreimage_iff.mp (slopeUq_le_pencilPreimage hθ hV hu)).1
      (mem_pencilPreimage_iff.mp (slopeUq_le_pencilPreimage hθ hV hu')).2

/-- Lemma 6.1 (1). -/
theorem slope_rationality_aux (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    IsRationalSubspace (slopeU θ A B) ∧ IsRationalSubspace (slopeW θ A B) ∧
      Module.finrank ℚ (slopeWq θ A B) + Module.finrank ℚ (slopeUq θ A B) = s := by
  have hU : IsRationalSubspace (slopeU θ A B) := (slopeU_eq_span hθ hV).symm
  have hW : IsRationalSubspace (slopeW θ A B) := isRationalSubspace_dotPerp hU
  refine ⟨hU, hW, ?_⟩
  show finrank ℚ (ratPoints (slopeW θ A B)) + finrank ℚ (ratPoints (slopeU θ A B)) = s
  rw [finrank_ratPoints_of_isRationalSubspace hW, finrank_ratPoints_of_isRationalSubspace hU]
  exact finrank_dotPerp_add _

/-- Lemma 6.1 (2). -/
theorem slope_dimension_iso_aux (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    Module.finrank ℚ (slopeF θ A B) = Module.finrank ℚ (slopeUq θ A B) ∧
      Set.BijOn (fun z : Fin s → ℝ => z ᵥ* slopeMatrix θ A B)
        (Submodule.span ℚ⟮θ⟯ (ratIncl s '' (slopeUq θ A B : Set (Fin s → ℚ))) :
          Set (Fin s → ℝ))
        (Submodule.span ℚ⟮θ⟯ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ))) :
          Set (Fin k → ℝ)) := by
  have hinj := vecMul_slopeMatrix_injective hV
  have hfin : finrank ℚ (slopeF θ A B) = finrank ℚ (slopeUq θ A B) := by
    have h1 := (Submodule.equivMapOfInjective (vecMulLinear (slopeMatrix θ A B)) hinj
      (slopeU θ A B)).finrank_eq
    rw [slopeU_map_eq hθ hV, finrank_span_ratIncl, slopeU_eq_span hθ hV,
      finrank_span_ratIncl] at h1
    exact h1.symm
  have hθK : θ ∈ ℚ⟮θ⟯ := IntermediateField.mem_adjoin_simple_self ℚ θ
  have hmaps : ∀ z ∈ Submodule.span ℚ⟮θ⟯ (ratIncl s '' (slopeUq θ A B : Set (Fin s → ℚ))),
      z ᵥ* slopeMatrix θ A B ∈
        Submodule.span ℚ⟮θ⟯ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ))) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [ratIncl_vecMul_slopeMatrix]
      have hθs : θ • ratIncl k (u ᵥ* B.map (Int.cast : ℤ → ℚ)) =
          (⟨θ, hθK⟩ : ℚ⟮θ⟯) • ratIncl k (u ᵥ* B.map (Int.cast : ℤ → ℚ)) := rfl
      rw [hθs]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
      · exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hu)
      · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hu)
    | zero => rw [Matrix.zero_vecMul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [Matrix.smul_vecMul]; exact Submodule.smul_mem _ a hx
  refine ⟨hfin, hmaps, hinj.injOn, ?_⟩
  intro w hw
  by_cases h0 : finrank ℚ (slopeUq θ A B) = 0
  · have hF0 : slopeF θ A B = ⊥ := Submodule.finrank_eq_zero.mp (hfin.trans h0)
    rw [hF0] at hw
    simp at hw
    subst hw
    exact ⟨0, Submodule.zero_mem _, Matrix.zero_vecMul _⟩
  · let ΦK : (Fin s → ℝ) →ₗ[ℚ⟮θ⟯] (Fin k → ℝ) :=
      (vecMulLinear (slopeMatrix θ A B)).restrictScalars ℚ⟮θ⟯
    let g := ΦK.restrict hmaps
    have hginj : Function.Injective g := by
      intro x y hxy
      exact Subtype.ext (hinj (congrArg Subtype.val hxy))
    have hd1 := finrank_span_ratIncl_of_intermediateField ℚ⟮θ⟯ (slopeUq θ A B)
    have hd2 := finrank_span_ratIncl_of_intermediateField ℚ⟮θ⟯ (slopeF θ A B)
    have : Module.Finite ℚ⟮θ⟯
        (Submodule.span ℚ⟮θ⟯ (ratIncl s '' (slopeUq θ A B : Set (Fin s → ℚ)))) :=
      Module.finite_of_finrank_pos (by omega)
    have : Module.Finite ℚ⟮θ⟯
        (Submodule.span ℚ⟮θ⟯ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ)))) :=
      Module.finite_of_finrank_pos (by omega)
    have hgsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hd1, hd2, hfin])).mp hginj
    obtain ⟨z, hz⟩ := hgsurj ⟨w, hw⟩
    exact ⟨z.1, z.2, congrArg Subtype.val hz⟩

end MultipleReachability
