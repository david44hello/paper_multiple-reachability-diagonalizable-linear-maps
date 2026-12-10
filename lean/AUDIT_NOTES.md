# Audit Notes (Paper v1.05)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.05`
LaTeX source of *Multiple reachability is decidable for diagonalizable linear maps of the plane
and for rotations in every dimension* (Dave Goel, December 9, 2026; Zenodo
`10.5281/zenodo.25021379`, Concept DOI `10.5281/zenodo.25021378`, Hexagon `2612.00955`):

| File | MD5 |
| --- | --- |
| `A_main.tex` | `868b7564df2a9d7d7df9a131feaf56e9` |
| `body_A.tex` | `34623445d4782839af17bdd826500859` |
| `appendix_A.tex` | `bdb80f2e2fca7e65deb449cbc183adf5` |
| `appendix_lean.tex` | `5826019916d8e97d2ae22612087d9271` |
| `fig2_orbit.tex` | `7680d8ed62c0a1d671cb76def6baf2ce` |
| `preamble_A.tex` | `63fa6c126c2b6b8c886daa1d9ba84d38` |

## External Inputs & Scope Caveats

1. **Theorem 2.1 (`AlpogeSubspace`, UNREFEREED — companion library only, NEVER in Comparator):**
   Restated on Mathlib heights in `MultipleReachability/Defs/Alpoge.lean` from Alpöge (2026),
   `EffectiveSubspace.lean` (statement only, unrefereed, proofs not public; restated rather than
   copied because the original archive carries no license). Enters only as an explicit `Prop`
   hypothesis of `MultipleReachability.subspace_step` and `MultipleReachability.theorem_3_1`.
2. **Theorem 3.1 wording (`W3`):** `MultipleReachability.theorem_3_1` proves the *existence* of
   a uniform height bound `B_unit(m, d, log |disc K|, Σ_S, H_a)`, monotone in its last three
   arguments, given `AlpogeSubspace`. Explicit computability (*"effective"*) is not formalized.
3. **Proposition 7.2 wording (`W1`/`W2`):** `MultipleReachability.prop_7_2` and
   `MultipleReachabilityRegistry.prop_7_2_real_spectrum_inf` prove the semialgebraic
   characterization step over `ℝ` (existence of a quantifier-free semialgebraic formula `Φ` over
   `ℝ`). Computability of `Φ` with coefficients in `ℝ_alg` and the Tarski–Seidenberg decision
   of `∃ x ∈ S, Φ(x)` are not formalized.
4. **Lemma 6.1 wording:** `MultipleReachability.slope_*` and
   `MultipleReachabilityRegistry.lemma_6_1_slope_structure` prove existence of the rational
   subspaces `U`, `W_ℝ` and rational `W`-component `r ∈ W_ℚ` (effective computability in Parts
   (1) and (4) is not formalized). The paper's side condition `1 ≤ s ≤ k - 1` is unnecessary and
   dropped. In Part (2), `E ⊗ ℚ(θ)` is realized as the `ℚ(θ)`-span of `E` inside `ℝ^n`.
5. **Lemma 2.2(a) split:** `MultipleReachability.lemma_2_2_a` proves finiteness of bounded-height
   normalized tuples in `ℙ^{r-1}(K)`; explicit enumerability and explicit cardinality bounds are
   not formalized.

## Route Differences

- **Appendix A.1 (`MultipleReachability/SUnit/SubspaceStep.lean`):** `subspace_step` applies
  `AlpogeSubspace` with `T = S` directly rather than the paper's `S' = S ∪ ⋃_i S(a_i)`. Because
  every `x_i` is already an `S`-unit, the product formula over `S` already gives the required
  bound on `frameProduct`, and Theorem 2.1 imposes no integrality condition on the linear-form
  coefficients. The extra `2 m d H_a` term from `Σ_{S'}` is unused slack in the bound `B_0`.
