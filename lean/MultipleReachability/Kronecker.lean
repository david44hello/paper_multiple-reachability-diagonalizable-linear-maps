/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kronecker's criterion for subgroups of a finite-dimensional real space

A subgroup of a finite-dimensional real normed space that is not dense is sent into `ℤ` by a
nonzero linear functional. This is the duality fact (Pontryagin duality for `ℝⁿ`) that the proof of
Lemma 6.1(3) of the paper uses in its last sentence; Mathlib has it only in dimension one.

* `exists_dual_ne_zero_intValued_of_not_dense` — the statement in any finite-dimensional space;
* `kronecker` — the same statement for `ℝⁿ = Fin n → ℝ`;
* `closure_eq_of_forall_dual_intValued` — the form used for Lemma 6.1(3): a subgroup `G` of a
  subspace `W` of `ℝⁿ` is dense in `W` if every functional taking integer values on `G` vanishes
  on `W`.
-/

@[expose] public section

namespace MultipleReachability

open Filter Topology Module Submodule

/-- If a closed subgroup `K` contains no line inside the subspace `V'`, then `0` is isolated in
`K ∩ V'`. Proof: normalized small nonzero points of `K ∩ V'` accumulate on a unit vector `u ∈ V'`,
and integer multiples of those points approximate every `t • u`, so the line through `u` lies
in `K`. -/
private lemma exists_ball_inter_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : AddSubgroup E) (hK : IsClosed (K : Set E)) (V' : Submodule ℝ E)
    (hV' : ∀ u ∈ V', (∀ t : ℝ, t • u ∈ K) → u = 0) :
    ∃ ε > 0, ∀ d ∈ K, d ∈ V' → ‖d‖ < ε → d = 0 := by
  by_contra hcon
  push Not at hcon
  -- a sequence of nonzero points `d k ∈ K ∩ V'` with `‖d k‖ < 1 / (k + 1)`
  choose d hdK hdV hdlt hd0 using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  -- their normalizations lie on the compact unit sphere; extract a convergent subsequence
  let u : ℕ → E := fun k => ‖d k‖⁻¹ • d k
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k => by
    simp [u, norm_smul, hd0 k]
  obtain ⟨u₀, hu₀, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu_mem
  have hnorm : Tendsto (fun k => ‖d (φ k)‖) atTop (𝓝 0) :=
    (squeeze_zero (fun k => norm_nonneg _) (fun k => (hdlt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have hu₀V : u₀ ∈ V' := V'.closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall fun k => V'.smul_mem _ (hdV (φ k)))
  -- the whole line through `u₀` lies in `K`
  have hline : ∀ t : ℝ, t • u₀ ∈ K := by
    intro t
    have hsmall : Tendsto (fun k => (⌊t / ‖d (φ k)‖⌋ : ℝ) • d (φ k) - t • u (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) hnorm
      have e : (⌊t / ‖d (φ k)‖⌋ : ℝ) • d (φ k) - t • u (φ k)
          = (-Int.fract (t / ‖d (φ k)‖)) • d (φ k) := by
        simp only [u, smul_smul, ← sub_smul, Int.fract]
        congr 1
        ring
      rw [e, norm_smul, norm_neg, Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
    have hconv := hsmall.add (hlim.const_smul t)
    simp only [Function.comp_apply, sub_add_cancel, zero_add] at hconv
    refine hK.mem_of_tendsto hconv (Eventually.of_forall fun k => ?_)
    rw [Int.cast_smul_eq_zsmul]
    exact K.zsmul_mem (hdK _) _
  have h0 := hV' u₀ hu₀V hline
  simp [h0] at hu₀

/-- A subgroup in which `0` is isolated carries the discrete topology. -/
private lemma discreteTopology_of_ball {E : Type*} [NormedAddCommGroup E] (D : Submodule ℤ E)
    (h : ∃ ε > 0, ∀ d ∈ D, ‖d‖ < ε → d = 0) : DiscreteTopology D := by
  obtain ⟨ε, hε, hball⟩ := h
  refine discreteTopology_of_isOpen_singleton_zero (Metric.isOpen_singleton_iff.mpr ⟨ε, hε, ?_⟩)
  intro y hy
  rw [dist_zero_right] at hy
  exact Subtype.ext (hball y y.2 hy)

/-- A subgroup `G` of a finite-dimensional real normed space `E` that is not dense admits a nonzero
linear functional taking integer values on `G`. -/
theorem exists_dual_ne_zero_intValued_of_not_dense {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : AddSubgroup E) (hG : ¬ Dense (G : Set E)) :
    ∃ f : Module.Dual ℝ E, f ≠ 0 ∧ ∀ x ∈ G, ∃ z : ℤ, f x = z := by
  classical
  -- `K`: the closure of `G`, a closed subgroup
  set K := G.topologicalClosure with hKdef
  have hK : IsClosed (K : Set E) := G.isClosed_topologicalClosure
  have hGK : ∀ x ∈ G, x ∈ K := fun x hx => G.le_topologicalClosure hx
  -- `V`: the vectors whose whole line lies in `K`; a proper subspace since `G` is not dense
  obtain ⟨V, hmemV⟩ : ∃ V : Submodule ℝ E, ∀ v, v ∈ V ↔ ∀ t : ℝ, t • v ∈ K :=
    ⟨{ carrier := {v | ∀ t : ℝ, t • v ∈ K}
       add_mem' := fun hv hw t => by simpa [smul_add] using K.add_mem (hv t) (hw t)
       zero_mem' := fun t => by simp
       smul_mem' := fun c v hv t => by simpa [smul_smul] using hv (t * c) }, fun _ => Iff.rfl⟩
  have hVK : ∀ v ∈ V, v ∈ K := fun v hv => by simpa using (hmemV v).mp hv 1
  have hVtop : V ≠ ⊤ := by
    intro htop
    exact hG fun x => hVK x (htop ▸ Submodule.mem_top)
  -- a complement `V'`; every point of `K` is `a + c` with `a ∈ V` and `c ∈ K ∩ V'`
  obtain ⟨V', hVV'⟩ := V.exists_isCompl
  have hsplit : ∀ x ∈ K, ∃ a ∈ V, ∃ c ∈ V', c ∈ K ∧ a + c = x := by
    intro x hx
    have hx' : x ∈ V ⊔ V' := by rw [hVV'.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx'
    refine ⟨a, ha, c, hc, ?_, rfl⟩
    simpa using K.sub_mem hx (hVK a ha)
  have hnoline : ∀ u ∈ V', (∀ t : ℝ, t • u ∈ K) → u = 0 := fun u hu ht =>
    Submodule.disjoint_def.mp hVV'.disjoint u ((hmemV u).mpr ht) hu
  -- `D := K ∩ V'` is a discrete subgroup, hence a free `ℤ`-module with a finite basis `b`
  obtain ⟨D, hmemD⟩ : ∃ D : Submodule ℤ E, ∀ x, x ∈ D ↔ x ∈ K ∧ x ∈ V' :=
    ⟨(K ⊓ V'.toAddSubgroup).toIntSubmodule, fun _ => Iff.rfl⟩
  have : DiscreteTopology D := discreteTopology_of_ball D <| by
    obtain ⟨ε, hε, hball⟩ := exists_ball_inter_eq_zero K hK V' hnoline
    exact ⟨ε, hε, fun d hd => hball d ((hmemD d).mp hd).1 ((hmemD d).mp hd).2⟩
  let b := Module.Free.chooseBasis ℤ D
  let v : Module.Free.ChooseBasisIndex ℤ D → E := fun i => (b i : E)
  have hspan : span ℤ (Set.range v) = D := by
    have hrange : Set.range v = D.subtype '' Set.range b := Set.range_comp D.subtype b
    rw [hrange, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- the `ℤ`-basis is `ℝ`-linearly independent (its `ℝ`-rank equals its `ℤ`-rank)
  have hv : LinearIndependent ℝ v := by
    have hdisc : DiscreteTopology (span ℤ (Set.range v)) := by rw [hspan]; infer_instance
    rw [linearIndependent_iff_card_eq_finrank_span, Real.finrank_eq_int_finrank_of_discrete hdisc,
      Set.finrank, hspan, Module.finrank_eq_card_chooseBasisIndex]
  have hvV' : ∀ i, v i ∈ V' := fun i => ((hmemD _).mp (b i).2).2
  -- a functional vanishing on `V` and integral on the basis `v` is integral on `G`
  have hint : ∀ f : Module.Dual ℝ E, (∀ a ∈ V, f a = 0) → (∀ i, ∃ z : ℤ, f (v i) = z) →
      ∀ x ∈ G, ∃ z : ℤ, f x = z := by
    intro f hfV hfv x hx
    -- `f` is integral on the `ℤ`-span of `v`, which is `D`
    have hspanint : ∀ y ∈ span ℤ (Set.range v), ∃ z : ℤ, f y = z := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hfv i
      | zero => exact ⟨0, by simp⟩
      | add y w _ _ hy hw =>
        obtain ⟨z₁, h₁⟩ := hy
        obtain ⟨z₂, h₂⟩ := hw
        exact ⟨z₁ + z₂, by simp [h₁, h₂]⟩
      | smul m y _ hy =>
        obtain ⟨z, h⟩ := hy
        exact ⟨m * z, by simp [h, zsmul_eq_mul]⟩
    obtain ⟨a, ha, c, hc, hcK, rfl⟩ := hsplit x (hGK x hx)
    rw [map_add, hfV a ha, zero_add]
    exact hspanint c (by rw [hspan]; exact (hmemD c).mpr ⟨hcK, hc⟩)
  rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex ℤ D) with hι | ⟨⟨i₀⟩⟩
  · -- `D = 0`: any nonzero functional vanishing on `V` works
    obtain ⟨f, hf0, hfV⟩ := V.exists_dual_map_eq_bot_of_lt_top hVtop.lt_top inferInstance
    refine ⟨f, hf0, hint f (fun a ha => ?_) (fun i => hι.elim i)⟩
    have : f a ∈ V.map f := Submodule.mem_map_of_mem ha
    rwa [hfV, Submodule.mem_bot] at this
  · -- otherwise take the coordinate of `v i₀`, extended by `0` on `V`
    have hnot : v i₀ ∉ V ⊔ span ℝ (v '' {i₀}ᶜ) := by
      intro hmem
      obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hmem
      have hcV' : c ∈ V' := by
        refine span_le.mpr ?_ hc
        rintro _ ⟨i, -, rfl⟩
        exact hvV' i
      have haV' : a ∈ V' := by
        have := V'.sub_mem (hvV' i₀) hcV'
        rwa [← hac, add_sub_cancel_right] at this
      have ha0 : a = 0 := Submodule.disjoint_def.mp hVV'.disjoint a ha haV'
      rw [ha0, zero_add] at hac
      exact hv.notMem_span_image (s := {i₀}ᶜ) (by simp) (hac ▸ hc)
    obtain ⟨f, hfx, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hfp' : ∀ y ∈ V ⊔ span ℝ (v '' {i₀}ᶜ), f y = 0 := fun y hy => by
      have : f y ∈ (V ⊔ span ℝ (v '' {i₀}ᶜ)).map f := Submodule.mem_map_of_mem hy
      rwa [hfp, Submodule.mem_bot] at this
    refine ⟨(f (v i₀))⁻¹ • f, ?_, hint _ ?_ ?_⟩
    · intro h0
      have := LinearMap.congr_fun h0 (v i₀)
      simp [hfx] at this
    · intro a ha
      simp [hfp' a (Submodule.mem_sup_left ha)]
    · intro i
      by_cases hi : i = i₀
      · subst hi
        exact ⟨1, by simp [hfx]⟩
      · exact ⟨0, by simp [hfp' _ (Submodule.mem_sup_right (subset_span ⟨i, hi, rfl⟩))]⟩

/-- Kronecker's criterion in `ℝⁿ`: a subgroup `G` of `ℝⁿ` that is not dense is sent into `ℤ` by a
nonzero linear functional. -/
theorem kronecker {n : ℕ} (G : AddSubgroup (Fin n → ℝ)) (hG : ¬ Dense (G : Set (Fin n → ℝ))) :
    ∃ f : Module.Dual ℝ (Fin n → ℝ), f ≠ 0 ∧ ∀ x ∈ G, ∃ z : ℤ, f x = z :=
  exists_dual_ne_zero_intValued_of_not_dense G hG

/-- The form used in Lemma 6.1(3): let `G` be a subgroup of `ℝⁿ` contained in a subspace `W`. If
every linear functional on `ℝⁿ` that takes integer values on `G` vanishes on `W`, then the closure
of `G` is `W`. -/
theorem closure_eq_of_forall_dual_intValued {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (G : AddSubgroup (Fin n → ℝ)) (hGW : ∀ x ∈ G, x ∈ W)
    (h : ∀ f : Module.Dual ℝ (Fin n → ℝ), (∀ x ∈ G, ∃ z : ℤ, f x = z) → ∀ w ∈ W, f w = 0) :
    closure (G : Set (Fin n → ℝ)) = W := by
  -- `closure G ⊆ W` since `W` is closed
  refine (closure_minimal (fun x hx => hGW x hx) W.closed_of_finiteDimensional).antisymm ?_
  -- the trace `G'` of `G` on `W` is dense in `W`, by the previous theorem applied inside `W`
  let G' : AddSubgroup W := G.comap W.subtype.toAddMonoidHom
  have hdense : Dense (G' : Set W) := by
    by_contra hnd
    obtain ⟨f', hf'0, hf'G⟩ := exists_dual_ne_zero_intValued_of_not_dense G' hnd
    -- extend `f'` to `ℝⁿ`; the extension is integral on `G`, so it vanishes on `W`
    obtain ⟨f, hf⟩ := LinearMap.exists_extend f'
    have hfG : ∀ x ∈ G, ∃ z : ℤ, f x = z := fun x hx => by
      obtain ⟨z, hz⟩ := hf'G ⟨x, hGW x hx⟩ hx
      exact ⟨z, by rw [← hz, ← hf]; rfl⟩
    apply hf'0
    ext w
    rw [← hf]
    simpa using h f hfG w w.2
  intro w hw
  exact map_mem_closure continuous_subtype_val (hdense ⟨w, hw⟩) (fun x hx => hx)

end MultipleReachability
