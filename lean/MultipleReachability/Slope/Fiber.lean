/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Slope.Good
public import MultipleReachability.Slope.Saturation
public import MultipleReachability.Kronecker

/-!
# Lemma 6.1 (3), fiber density

`V (K_U ∩ ℤᵏ) ⊆ W_ℝ` because `uᵀ A, uᵀ B ∈ F_U` for `u ∈ U_ℚ`. If a functional `x ↦ y · x` is
integer-valued on `V (K_U ∩ ℤᵏ)`, then `g = yᵀ V` agrees with some `κ ∈ ℤᵏ` on the saturated lattice
`K_U ∩ ℤᵏ`, so `g - κ ∈ K_U^⊥ = span_ℝ F_U = Φ (U)`; this gives `u ∈ U` with `(y - u)ᵀ V = κ`, so
`y - u ∈ Λ* ⊆ U` and `y ∈ U = W_ℝ^⊥`. The Kronecker lemma then gives `closure (V (K_U ∩ ℤᵏ)) = W_ℝ`.
-/

@[expose] public section

namespace MultipleReachability

open Matrix Module

variable {s k : ℕ} {θ : ℝ} {A B : Matrix (Fin s) (Fin k) ℤ}

/-- `K_U = (span_ℝ F_U)^⊥`. -/
private lemma slopeK_eq_dotPerp :
    slopeK θ A B =
      dotPerp (Submodule.span ℝ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ)))) :=
  ratAnnihilator_eq_dotPerp _

/-- `Φ (U) ⊆ span_ℝ F_U`. -/
private lemma vecMul_mem_span_slopeF (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) {u : Fin s → ℝ}
    (hu : u ∈ slopeU θ A B) :
    u ᵥ* slopeMatrix θ A B ∈
      Submodule.span ℝ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ))) := by
  rw [← slopeU_map_eq hθ hV]
  exact Submodule.mem_map.mpr ⟨u, hu, by simp⟩

/-- `span_ℝ F_U ⊆ Φ (U)`. -/
private lemma exists_vecMul_eq_of_mem_span_slopeF (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) {z : Fin k → ℝ}
    (hz : z ∈ Submodule.span ℝ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ)))) :
    ∃ u ∈ slopeU θ A B, u ᵥ* slopeMatrix θ A B = z := by
  rw [← slopeU_map_eq hθ hV] at hz
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
  exact ⟨u, hu, by simp⟩

/-- Part (i): `ker V ⊆ K_U`. -/
private lemma mem_slopeK_of_mulVec_eq_zero (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) {x : Fin k → ℝ}
    (hx : slopeMatrix θ A B *ᵥ x = 0) : x ∈ slopeK θ A B := by
  rw [slopeK_eq_dotPerp, mem_dotPerp_iff]
  intro z hz
  obtain ⟨u, -, rfl⟩ := exists_vecMul_eq_of_mem_span_slopeF hθ hV hz
  rw [← dotProduct_mulVec, hx, dotProduct_zero]

/-- Part (ii): `K_U` is rational. -/
private lemma isRationalSubspace_slopeK : IsRationalSubspace (slopeK θ A B) := by
  rw [slopeK_eq_dotPerp]
  exact isRationalSubspace_dotPerp (isRationalSubspace_span_ratIncl _)

/-- `V K_U ⊆ W_ℝ`. -/
private lemma mulVec_mem_slopeW (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) {x : Fin k → ℝ}
    (hx : x ∈ slopeK θ A B) : slopeMatrix θ A B *ᵥ x ∈ slopeW θ A B := by
  rw [slopeK_eq_dotPerp, mem_dotPerp_iff] at hx
  rw [slopeW, mem_dotPerp_iff]
  intro u hu
  rw [dotProduct_mulVec]
  exact hx _ (vecMul_mem_span_slopeF hθ hV hu)

/-- A linear functional on `ℝⁿ` is a dot product. -/
private lemma dual_apply_eq_dotProduct {n : ℕ} (f : Module.Dual ℝ (Fin n → ℝ)) (w : Fin n → ℝ) :
    f w = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ w := by
  rw [LinearMap.pi_apply_eq_sum_univ f w, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]

/-- If `g · x = c · x` on `S ∩ ℤᵏ` for a rational subspace `S`, then `g - c ∈ S^⊥`. -/
private lemma sub_mem_dotPerp_of_eq_on_intPoints {S : Submodule ℝ (Fin k → ℝ)}
    (hS : IsRationalSubspace S) {g c : Fin k → ℝ}
    (h : ∀ x ∈ (S : Set (Fin k → ℝ)) ∩ intPoints k, g ⬝ᵥ x = c ⬝ᵥ x) :
    g - c ∈ dotPerp S := by
  rw [mem_dotPerp_iff]
  intro x hx
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨d, hd, hdint⟩ := exists_nat_smul_ratIncl_mem_intPoints q
    have hqS : ratIncl k q ∈ S := hq
    have h1 := h _ ⟨S.smul_mem (d : ℝ) hqS, hdint⟩
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 := mul_left_cancel₀ hd' h1
    rw [dotProduct_sub, dotProduct_comm (ratIncl k q) g, h2, dotProduct_comm c, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- If `f ∘ V` is integer-valued on `K_U ∩ ℤᵏ`, then the vector `y` of `f` lies in `U`. -/
private lemma mem_slopeU_of_intValued (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) (f : Module.Dual ℝ (Fin s → ℝ))
    (hf : ∀ x ∈ (slopeK θ A B : Set (Fin k → ℝ)) ∩ intPoints k,
      ∃ z : ℤ, f (slopeMatrix θ A B *ᵥ x) = z) :
    (fun i => f fun j => if i = j then 1 else 0) ∈ slopeU θ A B := by
  set y : Fin s → ℝ := fun i => f fun j => if i = j then 1 else 0 with hy
  have hg : ∀ x ∈ (slopeK θ A B : Set (Fin k → ℝ)) ∩ intPoints k,
      ∃ z : ℤ, (y ᵥ* slopeMatrix θ A B) ⬝ᵥ x = z := by
    intro x hx
    obtain ⟨z, hz⟩ := hf x hx
    exact ⟨z, by rw [← dotProduct_mulVec, ← hz]; exact (dual_apply_eq_dotProduct f _).symm⟩
  obtain ⟨κ, hκ⟩ := exists_int_extend _ _ hg
  have hmem := sub_mem_dotPerp_of_eq_on_intPoints isRationalSubspace_slopeK hκ
  rw [slopeK_eq_dotPerp, dotPerp_dotPerp] at hmem
  obtain ⟨u, hu, hu'⟩ := exists_vecMul_eq_of_mem_span_slopeF hθ hV hmem
  have hyu : y - u ∈ slopeU θ A B := by
    apply Submodule.subset_span
    show (y - u) ᵥ* slopeMatrix θ A B ∈ intPoints k
    rw [sub_vecMul, hu', sub_sub_cancel]
    exact ⟨κ, rfl⟩
  have hsum := (slopeU θ A B).add_mem hyu hu
  rwa [sub_add_cancel] at hsum

/-- Lemma 6.1 (3). -/
theorem slope_fiber_density_aux (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    (∀ x : Fin k → ℝ, slopeMatrix θ A B *ᵥ x = 0 → x ∈ slopeK θ A B) ∧
      IsRationalSubspace (slopeK θ A B) ∧
      closure ((fun x : Fin k → ℝ => slopeMatrix θ A B *ᵥ x) ''
          ((slopeK θ A B : Set (Fin k → ℝ)) ∩ intPoints k)) =
        (slopeW θ A B : Set (Fin s → ℝ)) := by
  refine ⟨fun x hx => mem_slopeK_of_mulVec_eq_zero hθ hV hx, isRationalSubspace_slopeK, ?_⟩
  let ι : (Fin k → ℤ) →+ (Fin k → ℝ) := AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin k)
  let G : AddSubgroup (Fin s → ℝ) :=
    ((slopeK θ A B).toAddSubgroup ⊓ ι.range).map
      (slopeMatrix θ A B).mulVecLin.toAddMonoidHom
  have hG : (G : Set (Fin s → ℝ)) = (fun x : Fin k → ℝ => slopeMatrix θ A B *ᵥ x) ''
      ((slopeK θ A B : Set (Fin k → ℝ)) ∩ intPoints k) := by
    simp only [G, AddSubgroup.coe_map, AddSubgroup.coe_inf, AddMonoidHom.coe_range,
      Submodule.coe_toAddSubgroup]
    rfl
  rw [← hG]
  refine closure_eq_of_forall_dual_intValued _ G ?_ ?_
  · intro x hx
    rw [← SetLike.mem_coe, hG] at hx
    obtain ⟨n, ⟨hn, -⟩, rfl⟩ := hx
    exact mulVec_mem_slopeW hθ hV hn
  · intro f hf w hw
    have hy := mem_slopeU_of_intValued hθ hV f fun n hn =>
      hf _ (by rw [← SetLike.mem_coe, hG]; exact ⟨n, hn, rfl⟩)
    rw [slopeW, mem_dotPerp_iff] at hw
    rw [dual_apply_eq_dotProduct f]
    exact hw _ hy

end MultipleReachability
