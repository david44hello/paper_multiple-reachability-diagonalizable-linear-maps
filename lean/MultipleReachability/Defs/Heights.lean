/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Heights, `S`-units and sums over places (Section 2.3)

For a number field `K` of degree `d`:
* `hgt x` is the absolute logarithmic projective Weil height `h(x) = log H_K(x) / d` of a tuple
  `x ∈ Kʳ`, where `H_K(x) = ∏_w ‖x‖_w^{n_w} ∏_v ‖x‖_v` (Mathlib's `Height.logHeight`, which for
  number fields is this product; `h(0) = 0`);
* `hgt₁ α = h(1, α)` is the height of a scalar;
* `IsSUnit S α` says `α ∈ 𝒪_{K,S}^×`, i.e. `α ≠ 0` and `|α|_v = 1` for every finite place `v ∉ S`;
* `logNormSum T = Σ_{v ∈ T} log N(𝔭_v)` (the paper's `Σ_T`);
* `IsNormalizedTuple y`: the first nonzero coordinate of `y` is `1` (one representative for each
  point of `ℙ^{r-1}(K)`).
-/

@[expose] public section

namespace MultipleReachability

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute logarithmic projective Weil height `h(x) = log H_K(x) / [K : ℚ]` of a tuple. -/
noncomputable def hgt {n : ℕ} (x : Fin n → K) : ℝ :=
  Height.logHeight x / (Module.finrank ℚ K : ℝ)

/-- The height `h(α) = h(1, α)` of a scalar. -/
noncomputable def hgt₁ (α : K) : ℝ :=
  hgt ![1, α]

/-- `α` is an `S`-unit: `α ≠ 0` and `|α|_v = 1` for every finite place `v ∉ S`. -/
def IsSUnit (S : Finset (FinitePlace K)) (α : K) : Prop :=
  α ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ S → v α = 1

/-- `Σ_T = Σ_{v ∈ T} log N(𝔭_v)` for a finite set `T` of finite places. -/
noncomputable def logNormSum (T : Finset (FinitePlace K)) : ℝ :=
  ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

/-- The first nonzero coordinate of `y` equals `1`. -/
def IsNormalizedTuple {r : ℕ} (y : Fin r → K) : Prop :=
  ∃ j, y j = 1 ∧ ∀ i < j, y i = 0

end MultipleReachability
