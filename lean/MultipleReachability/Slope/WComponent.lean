/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Slope.Good
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Lemma 6.1 (4), rationality of the `W`-component

Write `y = P(θ)/q(θ)` with `q` monic and divide: `P = q p + u`, `deg u < deg q`. Comparing degrees in
`q (pᵀ (A + Y B) - (a + Y b)) = -uᵀ (A + Y B)` shows `h = pᵀ (A + Y B) - (a + Y b)` is a constant `h₀`.
Then `u(θ)/q(θ) ∈ U` and `p(θ) - p(0) ∈ U` (their images under `Φ` are rational, after dividing by `θ`
for the second), so `y - p(0) ∈ U`. Split `p(0) = r_W + r_U` along `ℚˢ = W_ℚ ⊕ U_ℚ`. Finally
`w - r_Wᵀ V ∈ Φ (U) = span_ℝ F_U` has the form `c + θ d` with `c, d` rational, so `c, d ∈ F_U`.
-/

@[expose] public section

namespace MultipleReachability

open Matrix Module Polynomial

variable {s k : ℕ} {θ : ℝ} {A B : Matrix (Fin s) (Fin k) ℤ}

/-- An entry of `V = A + θ B`. -/
private lemma wc_slopeMatrix_apply (i : Fin s) (j : Fin k) :
    slopeMatrix θ A B i j = (A i j : ℝ) + θ * (B i j : ℝ) := by
  simp [slopeMatrix]

/-- `deg u < deg q` gives `natDegree (u (α + X β)) ≤ natDegree q`. -/
private lemma natDegree_mul_linear_le {q u : ℚ[X]} (hu : u.degree < q.degree) (α β : ℚ) :
    (u * (C α + X * C β)).natDegree ≤ q.natDegree := by
  by_cases hu0 : u = 0
  · simp [hu0]
  have h1 : u.natDegree < q.natDegree := natDegree_lt_natDegree hu0 hu
  have h2 : (C α + X * C β).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have h3 := natDegree_mul_le (p := u) (q := C α + X * C β)
  omega

/-- If `q` is monic and `q h = -∑ uᵢ (αᵢ + X βᵢ)` with `deg uᵢ < deg q`, then `h` is a constant. -/
private lemma eq_C_of_monic_mul_eq {q h : ℚ[X]} (hq : q.Monic) (u : Fin s → ℚ[X])
    (α β : Fin s → ℚ) (hu : ∀ i, (u i).degree < q.degree)
    (hqh : q * h = -∑ i, u i * (C (α i) + X * C (β i))) :
    h = C (h.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  by_cases hh : h = 0
  · simp [hh]
  have hle : (q * h).natDegree ≤ q.natDegree := by
    rw [hqh, natDegree_neg]
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_linear_le (hu i) _ _
  rw [hq.natDegree_mul' hh] at hle
  omega

/-- `ℚˢ = W_ℚ + U_ℚ`: the two are orthogonal (so meet in `0`) and their dimensions add up to `s`. -/
private lemma slopeWq_sup_slopeUq (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i) :
    slopeWq θ A B ⊔ slopeUq θ A B = ⊤ := by
  have hinf : slopeWq θ A B ⊓ slopeUq θ A B = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨hxW, hxU⟩ := hx
    have hW : ratIncl s x ∈ slopeW θ A B := hxW
    have hU : ratIncl s x ∈ slopeU θ A B := hxU
    have h0 := (mem_dotPerp_iff.mp hW) _ hU
    rw [dotProduct_ratIncl] at h0
    have hxx : x ⬝ᵥ x = 0 := by exact_mod_cast h0
    rw [Submodule.mem_bot]
    exact dotProduct_self_eq_zero.mp hxx
  have hrank := Submodule.finrank_sup_add_finrank_inf_eq (slopeWq θ A B) (slopeUq θ A B)
  rw [hinf, finrank_bot, add_zero, (slope_rationality_aux hθ hV).2.2] at hrank
  apply Submodule.eq_top_of_finrank_eq
  rw [hrank, Module.finrank_fin_fun]

/-- Lemma 6.1 (4). -/
theorem slope_W_component_aux (hθ : Transcendental ℚ θ)
    (hV : LinearIndependent ℝ fun i => slopeMatrix θ A B i)
    (a b : Fin k → ℤ) (y : Fin s → ℝ)
    (hy : y ᵥ* slopeMatrix θ A B = fun j => (a j : ℝ) + θ * b j) :
    ∃ r ∈ slopeWq θ A B, y - ratIncl s r ∈ slopeU θ A B ∧
      ∃ f ∈ slopeF θ A B, ∃ g ∈ slopeF θ A B,
        (fun j => (a j : ℝ) + θ * b j) - ratIncl s r ᵥ* slopeMatrix θ A B =
          ratIncl k f + θ • ratIncl k g := by
  classical
  -- Step 1: `y = P(θ)/q(θ)` and `Pᵀ (A + Y B) = q (a + Y b)`.
  have hy' : y ᵥ* slopeMatrix θ A B =
      fun j => (((a j : ℚ)) : ℝ) + θ * (((b j : ℚ)) : ℝ) := by
    simpa only [Rat.cast_intCast] using hy
  obtain ⟨P, q, hq, hPq, hPoly⟩ :=
    exists_poly_rep hθ hV (fun j => (a j : ℚ)) (fun j => (b j : ℚ)) y hy'
  -- Step 2: divide `P = u + q p` and show `pᵀ (A + Y B) - (a + Y b)` is a constant `h₀`.
  obtain ⟨p, u, hdiv, hu⟩ : ∃ p u : Fin s → ℚ[X],
      (∀ i, P i = u i + q * p i) ∧ ∀ i, (u i).degree < q.degree :=
    ⟨fun i => P i /ₘ q, fun i => P i %ₘ q, fun i => (modByMonic_add_div _ _).symm,
      fun i => degree_modByMonic_lt _ hq⟩
  have hkey : ∀ j, ∃ h0 : ℚ,
      ∑ i, p i * (C (A i j : ℚ) + X * C (B i j : ℚ)) = C (a j : ℚ) + X * C (b j : ℚ) + C h0 ∧
      q * C h0 = -∑ i, u i * (C (A i j : ℚ) + X * C (B i j : ℚ)) := by
    intro j
    obtain ⟨hj, hhj⟩ : ∃ hj : ℚ[X],
        hj = ∑ i, p i * (C (A i j : ℚ) + X * C (B i j : ℚ)) - (C (a j : ℚ) + X * C (b j : ℚ)) :=
      ⟨_, rfl⟩
    have hsplit : ∑ i, P i * (C (A i j : ℚ) + X * C (B i j : ℚ)) =
        ∑ i, u i * (C (A i j : ℚ) + X * C (B i j : ℚ)) +
          q * ∑ i, p i * (C (A i j : ℚ) + X * C (B i j : ℚ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdiv i]
      ring
    have hqh : q * hj = -∑ i, u i * (C (A i j : ℚ) + X * C (B i j : ℚ)) := by
      have h1 := hPoly j
      beta_reduce at h1
      rw [hsplit] at h1
      rw [hhj]
      linear_combination h1
    have hconst := eq_C_of_monic_mul_eq hq u (fun i => (A i j : ℚ)) (fun i => (B i j : ℚ)) hu hqh
    refine ⟨hj.coeff 0, ?_, ?_⟩
    · rw [← hconst, hhj]
      ring
    · rw [← hconst]
      exact hqh
  choose h0 hh0p hh0u using hkey
  -- Evaluation facts.
  have hqθ : aeval θ q ≠ 0 := fun h => hq.ne_zero (transcendental_iff.mp hθ q h)
  have hθ0 : θ ≠ 0 := hθ.irrational.ne_zero
  have hevalcc : ∀ i j, aeval θ (C (A i j : ℚ) + X * C (B i j : ℚ)) = slopeMatrix θ A B i j := by
    intro i j
    simp [wc_slopeMatrix_apply]
  -- Step 3: `z₁ = u(θ)/q(θ) ∈ U`.
  have hz1 : (fun i => aeval θ (u i) / aeval θ q) ᵥ* slopeMatrix θ A B =
      ratIncl k (fun j => -h0 j) := by
    funext j
    have h1 := congrArg (aeval θ) (hh0u j)
    simp only [map_mul, map_neg, map_sum, aeval_C, hevalcc, eq_ratCast] at h1
    rw [ratIncl_apply]
    simp only [vecMul, dotProduct]
    have e : ∑ i, aeval θ (u i) / aeval θ q * slopeMatrix θ A B i j =
        (∑ i, aeval θ (u i) * slopeMatrix θ A B i j) / aeval θ q := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, div_eq_iff hqθ]
    push_cast
    linear_combination h1
  have hz1U := mem_slopeU_of_vecMul_eq_ratIncl hz1
  -- Step 4: `z₂ = p(θ) - p(0) ∈ U`.
  have hp0A : ∀ j, ∑ i, ((p i).coeff 0 : ℝ) * (A i j : ℝ) = (a j : ℝ) + (h0 j : ℝ) := by
    intro j
    have h1 := congrArg (fun f => coeff f 0) (hh0p j)
    simp only [finsetSum_coeff, mul_coeff_zero, coeff_add, coeff_C_zero, coeff_X_zero,
      zero_mul, add_zero] at h1
    exact_mod_cast h1
  have hpθ : ∀ j, ∑ i, aeval θ (p i) * slopeMatrix θ A B i j =
      (a j : ℝ) + θ * (b j : ℝ) + (h0 j : ℝ) := by
    intro j
    have h1 := congrArg (aeval θ) (hh0p j)
    simp only [map_mul, map_add, map_sum, aeval_C, aeval_X, hevalcc, eq_ratCast,
      Rat.cast_intCast] at h1
    exact h1
  have hz2 : (θ⁻¹ • fun i => aeval θ (p i) - ((p i).coeff 0 : ℝ)) ᵥ* slopeMatrix θ A B =
      ratIncl k (fun j => (b j : ℚ) - ∑ i, (p i).coeff 0 * (B i j : ℚ)) := by
    funext j
    rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, ratIncl_apply]
    simp only [vecMul, dotProduct]
    have e2 : ∑ i, ((p i).coeff 0 : ℝ) * slopeMatrix θ A B i j =
        ∑ i, ((p i).coeff 0 : ℝ) * (A i j : ℝ) + θ * ∑ i, ((p i).coeff 0 : ℝ) * (B i j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [wc_slopeMatrix_apply]; ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hpθ j, e2, hp0A j]
    push_cast
    field_simp
    ring
  have hz2U : (fun i => aeval θ (p i) - ((p i).coeff 0 : ℝ)) ∈ slopeU θ A B := by
    have h := Submodule.smul_mem (slopeU θ A B) θ (mem_slopeU_of_vecMul_eq_ratIncl hz2)
    rwa [smul_smul, mul_inv_cancel₀ hθ0, one_smul] at h
  -- Step 5: `y - p(0) = z₂ + z₁ ∈ U`.
  have hydec : y - ratIncl s (fun i => (p i).coeff 0) =
      (fun i => aeval θ (p i) - ((p i).coeff 0 : ℝ)) + fun i => aeval θ (u i) / aeval θ q := by
    funext i
    have h1 := hPq i
    rw [hdiv i, map_add, map_mul] at h1
    have e : y i = (aeval θ (u i) + aeval θ q * aeval θ (p i)) / aeval θ q := by
      rw [eq_div_iff hqθ]
      exact h1
    simp only [Pi.sub_apply, Pi.add_apply, ratIncl_apply]
    rw [e]
    field_simp
    ring
  -- Step 6: split `p(0) = r + r_U` along `ℚˢ = W_ℚ ⊕ U_ℚ`.
  have hp0mem : (fun i => (p i).coeff 0) ∈ slopeWq θ A B ⊔ slopeUq θ A B := by
    rw [slopeWq_sup_slopeUq hθ hV]
    exact Submodule.mem_top
  obtain ⟨r, hr, rU, hrU, hrr⟩ := Submodule.mem_sup.mp hp0mem
  have hrU' : ratIncl s rU ∈ slopeU θ A B := hrU
  have hyr : y - ratIncl s r ∈ slopeU θ A B := by
    have e : y - ratIncl s r = (y - ratIncl s (fun i => (p i).coeff 0)) + ratIncl s rU := by
      rw [← hrr, map_add]
      abel
    rw [e, hydec]
    exact add_mem (add_mem hz2U hz1U) hrU'
  -- Step 7: `w - rᵀ V = c + θ d ∈ Φ (U) = span_ℝ F_U`, so `c, d ∈ F_U`.
  have hw : (fun j => (a j : ℝ) + θ * b j) - ratIncl s r ᵥ* slopeMatrix θ A B =
      ratIncl k ((fun j => (a j : ℚ)) - r ᵥ* A.map (Int.cast : ℤ → ℚ)) +
        θ • ratIncl k ((fun j => (b j : ℚ)) - r ᵥ* B.map (Int.cast : ℤ → ℚ)) := by
    rw [ratIncl_vecMul_slopeMatrix, map_sub, map_sub]
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ratIncl_apply,
      Rat.cast_intCast]
    ring
  have hmem : ratIncl k ((fun j => (a j : ℚ)) - r ᵥ* A.map (Int.cast : ℤ → ℚ)) +
        θ • ratIncl k ((fun j => (b j : ℚ)) - r ᵥ* B.map (Int.cast : ℤ → ℚ)) ∈
      Submodule.span ℝ (ratIncl k '' (slopeF θ A B : Set (Fin k → ℚ))) := by
    rw [← hw, ← slopeU_map_eq hθ hV, ← hy, ← sub_vecMul]
    exact Submodule.mem_map.mpr ⟨_, hyr, rfl⟩
  obtain ⟨hc, hd⟩ := mem_of_add_smul_mem_span hθ.irrational hmem
  exact ⟨r, hr, hyr, _, hc, _, hd, hw⟩

end MultipleReachability
