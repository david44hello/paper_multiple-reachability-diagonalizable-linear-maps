/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import MultipleReachability.Defs.Heights

/-!
# The effective Subspace theorem (Theorem 2.1) as a named statement

Theorem 2.1 of the paper is the statement of the file `EffectiveSubspace.lean` of Alpöge (2026):
statement only, UNREFEREED. It is restated here on Mathlib's heights, not copied; it enters Lean
only as the named proposition `AlpogeSubspace`, an explicit hypothesis of the results that use it,
and never as a custom Lean postulate.

Notation of Section 2.3: for linear forms `L = (L_1, …, L_R)`, `L_j ∈ Kʳ`, and a finite set `T` of
finite places,
* `formHeight ℓ = h(1, ℓ_1, …, ℓ_r)` and `listHeight L = max_j formHeight L_j` (the paper's `h(L)`);
* `IsFrame L T fI fF`: at every infinite place `w` the forms `L_{fI w i}`, and at every `v ∈ T` the
  forms `L_{fF v i}`, `i = 1, …, r`, are linearly independent (a *frame* for `(L, T)`);
* `frameProduct L T fI fF x` is the product `Π(L, T, f_I, f_F; x)`;
* `subspaceBound r R d t` is the constant `SB(r, R, d, t)`.
-/

@[expose] public section

namespace MultipleReachability

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The height `h_form(ℓ) = h(1, ℓ_1, …, ℓ_r)` of a linear form `ℓ ∈ Kʳ`. -/
noncomputable def formHeight {r : ℕ} (ℓ : Fin r → K) : ℝ :=
  hgt (Fin.cons 1 ℓ : Fin (r + 1) → K)

/-- The height `h(L) = max_j h_form(L_j)` of a tuple of linear forms. -/
noncomputable def listHeight {R r : ℕ} (L : Fin R → Fin r → K) : ℝ :=
  ⨆ j : Fin R, formHeight (L j)

/-- `(f_I, f_F)` is a frame for `(L, T)`: the selected forms are linearly independent at every
infinite place and at every place of `T`. -/
def IsFrame {R r : ℕ} (L : Fin R → Fin r → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin r → Fin R) (fF : FinitePlace K → Fin r → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

/-- The product `Π(L, T, f_I, f_F; x) =
(∏_w ∏_i (|L_{f_I(w,i)} · x|_w / ‖x‖_w)^{n_w}) · ∏_{v ∈ T} ∏_i |L_{f_F(v,i)} · x|_v / ‖x‖_v`. -/
noncomputable def frameProduct {R r : ℕ} (L : Fin R → Fin r → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin r → Fin R) (fF : FinitePlace K → Fin r → Fin R)
    (x : Fin r → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin r, (w (L (fI w i) ⬝ᵥ x) / ⨆ k, w (x k)) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ x) / ⨆ k, v (x k)

/-- The constant
`SB(r, R, d, t) = 2^{(16(r+R+1))^{3r+70} (d+1)^7 (t+1)^6 (⌊log₂((d+1)(t+1))⌋+1)^7}`. -/
def subspaceBound (r R d t : ℕ) : ℕ :=
  2 ^ ((16 * (r + R + 1)) ^ (3 * r + 70) *
    ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

/-- **Theorem 2.1** (Alpöge 2026, `EffectiveSubspace.lean`): statement only, UNREFEREED; restated
here on Mathlib heights, not copied. Let `r ≥ 2`, `R, t ∈ ℕ`, `K` a number field of degree `d`,
`L = (L_1, …, L_R)` linear forms on `Kʳ`, `T` a finite set of finite places and `(f_I, f_F)` a frame
for `(L, T)`. Every `x ∈ Kʳ \ {0}` with `Π(L, T, f_I, f_F; x) ≤ exp(-(r + 1/(t+1)) d h(x))` and
`h(x) > SB(r, R, d, t) (1 + h(L) + log |disc K| + Σ_{v ∈ T} log N(𝔭_v))` lies on a hyperplane
`y · x = 0` with `y ≠ 0` and `h(y) ≤ 4^r (r+1)² (1 + h(L))`. -/
def AlpogeSubspace : Prop :=
  ∀ (r R t : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin r → K)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R), 2 ≤ r → IsFrame L T fI fF →
    ∀ x : Fin r → K, x ≠ 0 →
    frameProduct L T fI fF x ≤
      Real.exp (-(r + 1 / ((t : ℝ) + 1)) * Module.finrank ℚ K * hgt x) →
    (subspaceBound r R (Module.finrank ℚ K) t : ℝ) *
        (1 + listHeight L + Real.log |(discr K : ℝ)| + logNormSum T) < hgt x →
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ hgt y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)

end MultipleReachability
