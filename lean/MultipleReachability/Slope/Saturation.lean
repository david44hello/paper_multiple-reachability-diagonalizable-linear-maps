/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Defs.Slope
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective

/-!
# Integer functionals on a saturated sublattice extend to `ℤᵏ`

Used in the proof of Lemma 6.1 (3): for a real subspace `S ⊆ ℝᵏ`, the lattice `S ∩ ℤᵏ` is saturated
in `ℤᵏ`, so a functional `x ↦ g · x` that is integer-valued on `S ∩ ℤᵏ` agrees there with `x ↦ κ · x`
for some `κ ∈ ℤᵏ`.
-/

@[expose] public section

namespace MultipleReachability

open Matrix

variable {k : ℕ}

/-- The coordinatewise cast `ℤᵏ → ℝᵏ`, a `ℤ`-linear map. -/
private noncomputable def intIncl (k : ℕ) : (Fin k → ℤ) →ₗ[ℤ] Fin k → ℝ where
  toFun m j := (m j : ℝ)
  map_add' a b := by ext j; simp
  map_smul' c a := by ext j; simp

private lemma intIncl_apply (m : Fin k → ℤ) : intIncl k m = fun j => (m j : ℝ) := rfl

/-- The lattice `L = {m ∈ ℤᵏ : m ∈ S}` of integer points of a real subspace `S`. -/
private noncomputable def intLattice (S : Submodule ℝ (Fin k → ℝ)) : Submodule ℤ (Fin k → ℤ) :=
  (S.restrictScalars ℤ).comap (intIncl k)

private lemma mem_intLattice {S : Submodule ℝ (Fin k → ℝ)} {m : Fin k → ℤ} :
    m ∈ intLattice S ↔ (fun j => (m j : ℝ)) ∈ S := Iff.rfl

/-- `ℤᵏ ⧸ (S ∩ ℤᵏ)` is torsion-free: `S ∩ ℤᵏ` is saturated. -/
private instance intLattice_quotient_isTorsionFree (S : Submodule ℝ (Fin k → ℝ)) :
    Module.IsTorsionFree ℤ ((Fin k → ℤ) ⧸ intLattice S) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun c q hcq => ?_
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    rcases eq_or_ne c 0 with hc | hc
    · exact Or.inl hc
    right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_intLattice] at hcq
    rw [Submodule.Quotient.mk_eq_zero, mem_intLattice]
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have h := S.smul_mem (c : ℝ)⁻¹ hcq
    convert h using 1
    ext j
    simp [inv_mul_cancel_left₀ hc']

/-- A `ℤ`-linear projection `ρ : ℤᵏ → ℤᵏ` onto `S ∩ ℤᵏ`. -/
private lemma exists_proj_intLattice (S : Submodule ℝ (Fin k → ℝ)) :
    ∃ ρ : (Fin k → ℤ) →ₗ[ℤ] (Fin k → ℤ), (∀ m, ρ m ∈ intLattice S) ∧
      ∀ m ∈ intLattice S, ρ m = m := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (intLattice S).mkQ LinearMap.id
    (intLattice S).mkQ_surjective
  refine ⟨LinearMap.id - σ ∘ₗ (intLattice S).mkQ, fun m => ?_, fun m hm => ?_⟩
  · have h := congrArg (fun f => f ((intLattice S).mkQ m)) hσ
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.sub_apply, map_sub,
      LinearMap.comp_apply, LinearMap.id_apply, h, sub_self]
  · have h0 : (intLattice S).mkQ m = 0 := by simpa using hm
    simp [h0]

theorem exists_int_extend (S : Submodule ℝ (Fin k → ℝ)) (g : Fin k → ℝ)
    (hg : ∀ x ∈ (S : Set (Fin k → ℝ)) ∩ intPoints k, ∃ z : ℤ, g ⬝ᵥ x = z) :
    ∃ κ : Fin k → ℤ, ∀ x ∈ (S : Set (Fin k → ℝ)) ∩ intPoints k,
      g ⬝ᵥ x = (fun j => (κ j : ℝ)) ⬝ᵥ x := by
  classical
  obtain ⟨ρ, hρL, hρid⟩ := exists_proj_intLattice S
  have hz : ∀ i : Fin k, ∃ z : ℤ,
      g ⬝ᵥ intIncl k (ρ fun j => if i = j then 1 else 0) = z := fun i =>
    hg _ ⟨hρL _, ⟨_, rfl⟩⟩
  choose κ hκ using hz
  refine ⟨κ, ?_⟩
  rintro x ⟨hxS, m, rfl⟩
  have hmL : m ∈ intLattice S := hxS
  have hsum := LinearMap.pi_apply_eq_sum_univ (intIncl k ∘ₗ ρ) m
  simp only [LinearMap.comp_apply, hρid m hmL] at hsum
  show g ⬝ᵥ intIncl k m = (fun j => (κ j : ℝ)) ⬝ᵥ intIncl k m
  calc g ⬝ᵥ intIncl k m
      = ∑ i, (m i : ℝ) * g ⬝ᵥ intIncl k (ρ fun j => if i = j then 1 else 0) := by
        rw [hsum, dotProduct_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℝ, dotProduct_smul, smul_eq_mul]
    _ = ∑ i, (m i : ℝ) * κ i := by simp only [hκ]
    _ = (fun j => (κ j : ℝ)) ⬝ᵥ intIncl k m := by
        simp only [dotProduct, intIncl_apply, mul_comm]

end MultipleReachability
