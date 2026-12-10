# What to Read — Proof Guide

This guide explains what `lean/` proves, how its statements relate to the frozen `v1.05`
manuscript (*Multiple reachability is decidable for diagonalizable linear maps of the plane and
for rotations in every dimension*, Dave Goel), where Lean takes a concrete representation or
alternate route, and how the release is checked.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

Both declarations in `comparator.json` are **unconditional** and depend strictly on Mathlib and
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`MultipleReachabilityRegistry.lemma_6_1_slope_structure`** (**Lemma 6.1, Parts (1)–(4)**,
   `body_A.tex:431–443`, proved via `MultipleReachability/Slope.lean`,
   `MultipleReachability/Slope/*.lean`, and `MultipleReachability/Kronecker.lean`):
   - For transcendental `θ ∈ ℝ` over `ℚ` and `A, B ∈ ℤ^{s × k}` such that `V = A + θ B` has
     linearly independent rows over `ℝ`, proves simultaneously:
     (1) `U = span_ℝ Λ*` and `W_ℝ = U^⊥` are rational subspaces of `ℝ^s` with
     `dim_ℚ W_ℚ + dim_ℚ U_ℚ = s`;
     (2) `dim_ℚ F_U = dim_ℚ U_ℚ` and `z ↦ zᵀ V` is a bijection from `span_{ℚ(θ)}(U_ℚ)` onto
     `span_{ℚ(θ)}(F_U)`;
     (3) `ker V ⊆ K_U`, `K_U` is rational, and `closure (V (K_U ∩ ℤ^k)) = W_ℝ`;
     (4) for every `a, b ∈ ℤ^k` and `y ∈ ℝ^s` with `yᵀ V = a + θ b`, there exist `r ∈ W_ℚ` and
     `f, g ∈ F_U` with `y - r ∈ U` and `(a + θ b) - rᵀ V = f + θ g`.
   - **Tensor-product reading in Part (2):** The paper writes `U_ℚ ⊗ ℚ(θ) → F_U ⊗ ℚ(θ)`. Lean
     realizes `E ⊗ ℚ(θ)` concretely as the `ℚ(θ)`-span of `E` inside `ℝ^n`. Because `θ` is
     transcendental over `ℚ`, `ℚ`-linearly independent vectors in `ℚ^n ⊂ ℝ^n` remain
     `ℚ(θ)`-linearly independent over `ℚ(θ)` (`finrank_span_ratIncl_of_intermediateField` in
     `Slope/RatLinAlg.lean`), so this concrete `ℚ(θ)`-span is canonically isomorphic to the
     abstract tensor product `E ⊗_ℚ ℚ(θ)`.
   - **Scope notes:** The paper's side condition `1 ≤ s ≤ k - 1` is not needed and is omitted.
     The words *"effectively computable"* in Parts (1) and (4) are not formalized: Lean states
     existence.

2. **`MultipleReachabilityRegistry.prop_7_2_real_spectrum_inf`** (**Proposition 7.2,
   characterization step over `ℝ`**, `body_A.tex:651–653`, proved via
   `MultipleReachability/RealSpectrum.lean` and `MultipleReachability/Defs/Semialgebraic.lean`):
   - For any real `d × d` matrix `M` diagonalizable over `ℝ` (`∃ P, IsUnit P ∧ IsDiag (P⁻¹ M P)`)
     and any quantifier-free semialgebraic formula `T` over `ℝ`, constructs a quantifier-free
     semialgebraic formula `Φ` over `ℝ` such that
     `∀ x ∈ ℝ^d, Φ.Holds x ↔ {n : ℕ | T.Holds ((M ^ n) *ᵥ x)}.Infinite`.
   - **Scope notes:** Lean proves the real semialgebraic characterization step only. Computability
     of `Φ` with coefficients in `ℝ_alg` and the final decision of `∃ x ∈ S, Φ(x)` by the
     Tarski–Seidenberg theorem are not formalized.
   - **Comparator bridge:** Because `RegistryChallenge.lean` is Mathlib-only, it defines its own
     standalone copy of the inductive type `SemialgFormula` and recursive predicate
     `SemialgFormula.Holds`. `RegistrySolution.lean` includes tiny private conversion functions
     (`toLibFormula`, `fromLibFormula`) and private holds-equivalence lemmas bridging the
     challenge type to `MultipleReachability.SemialgFormula`.

## 2. Companion Library Modules (`MultipleReachability/`)

All 23 modules in `MultipleReachability/` (79 public theorems) compile with zero `sorry` and
strictly Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional companion results:**
  - `Density.lean`: **Lemma 5.1** (`lemma_5_1`) — dense integer-point images of a non-empty
    polyhedron (with recession cone having non-empty interior) under a dense homomorphism
    `ℤ^p → H` into a compact abelian group `H` (proved for real inequalities, containing rational
    polyhedra as a special case).
  - `Kronecker.lean`: Pontryagin/Kronecker duality in finite-dimensional real normed spaces and
    `ℝ^n` (`exists_dual_ne_zero_intValued_of_not_dense`, `kronecker`,
    `closure_eq_of_forall_dual_intValued`), using Mathlib's `Real.finrank_eq_int_finrank_of_discrete`
    and supporting Lemma 6.1(3).
  - `Clustering.lean`: Exponent clustering step (**Proposition 5.2 Step 7 / Proposition 6.2 Step 2**,
    Eq. (7)): existence of admissible constants `η₀ > 0, A > 1` (`clustering_constants_exist`),
    pigeonhole level (`clustering_level`), dimension bound (`clustering_span_ne_top`), and
    near/far gap separation (`clustering_gap`).
  - `Defs/Heights.lean` & `Heights.lean`: Section 2.3 normalized Weil height `h(x)` (built directly
    on Mathlib's `NumberField.Height.logHeight`), elementary height inequalities (`hgt_eq`,
    `hgt_nonneg_smul`, `hgt_elementary`), Liouville's inequality (Eq. (1), `liouville`),
    **Lemma 2.2(a)** finiteness (`lemma_2_2_a`, via Mathlib's `finite_of_logHeight_le`; explicit
    enumerability and explicit size bound are not formalized), and **Lemma 2.2(b)** place-support
    bound (Eq. (2), `lemma_2_2_b`).
  - `Examples/{Lattice,Rotation,Circle,Diag23}.lean`: Worked examples and supporting geometric
    steps — Section 1 modulus rank examples, orthogonal eigenvalue norms, Example 3.5, Example
    5.3(1)–(2), Example 6.3 (`M = diag(2, 3)`), Proposition 7.3 Subcase 2(i) circle steps
    (`homogeneous_eq_zero_of_vanishes_on_circle`, `dense_directions`), Remark 7.4 quantitative
    angle-proximity bound (`remark_7_4`), Theorem 1.3 planar root-of-unity power reduction and
    worked example `[[0, -2], [2, 0]]`, and Question 8.1's rational rotation witness
    `(cos φ = 3/5, sin φ = 4/5)`.

- **Conditional companion result (NEVER in Comparator):**
  - `Defs/Alpoge.lean`: Restates **Theorem 2.1** (Alpöge 2026, `EffectiveSubspace.lean`,
    statement only, **UNREFEREED**) on Mathlib heights as the named `Prop` `AlpogeSubspace`
    (restated rather than copied; enters only as an explicit hypothesis, never as a custom Lean
    postulate).
  - `SUnit/SubspaceStep.lean` & `SUnit.lean`: Proves **Theorem 3.1** (`theorem_3_1`, existence of
    a uniform bound `B_unit(m, d, log |disc K|, Σ_S, H_a)` monotone in its last three arguments;
    explicit computability *"effective"* is not formalized) **GIVEN `AlpogeSubspace`**.
  - **Route difference (Appendix A.1):** `subspace_step` applies `AlpogeSubspace` directly with
    `T = S` rather than the paper's enlarged set `S' = S ∪ ⋃_i S(a_i)` (`appendix_A.tex:19`).
    This is mathematically valid because the solution coordinates `x_i` are already `S`-units, so
    the product formula over `S` suffices and Theorem 2.1 places no integrality condition on the
    coefficients of the linear forms. The paper's extra `2 m d H_a` term from `Σ_{S'}` is
    harmless slack; `lemma_2_2_b` is proved in `Heights.lean` for completeness even though
    `subspace_step` does not need it.

## 3. Not Formalized

The following paper claims are **not formalized** in Lean (recorded honestly in `CLAIM_MAP.tsv`):
- **Theorems 1.1, 1.2, and 1.3** (all decidability theorems);
- **Theorems 3.2 and 3.4** (effective Evertse lower bound and effective Laurent theorem);
- **Lemmas 4.1 and 4.2** (algorithmic normal-form reduction and effective quantifier-elimination
  projection);
- **Propositions 5.2, 6.2, 7.1, and 7.3** (full decidability procedures);
- All *"decidable"*, *"effectively computable"*, and *"explicitly enumerable"* assertions across
  the paper.

## 4. Verification and Kernel Checking

The release was verified cold on Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) at
commit `a143de314a9fb5fa6e89f44e012fa69d9f979671` (tree `cf5f92b8e616ed2c004432cfd2f62a68c4c4369a`;
all Lean sources, comparator inputs, claim maps, scripts, and build manifests carry over
byte-identically to the final commit):

1. `bash scripts/check.sh` — **PASS** (`FROZEN_STATEMENTS_SHA256SUMS` 10/10 OK; source hygiene scan
   clean; `3,545` + `3,541` build jobs; `44` distinct mapped declarations across `22` mapped rows,
   `25` unmapped; `AUDIT.md` matches; clean `git status`).
2. `lake env lean PrintAxioms.lean` & full-library axiom scan — **PASS**: both Comparator targets
   and all `81/81` public theorems (`79` library + `2` `RegistrySolution`) depend strictly on
   `[propext, Classical.choice, Quot.sound]`.
3. `bash scripts/kernel_replay.sh` + standalone `nanoda 0.4.32` — **PASS (7/7 kernels)**:
   - `leanchecker` olean replay: `23` modules + `1` declaration-free root parent = `24` inventoried
     (`267 s`, peak RSS `3.1 GB`).
   - `leanexport`: `255/255` safe names covered (`missing=0`), `63,339` declaration records
     (`475,719,931` bytes, SHA-256 `79df29311e63e7e5c592f9508fdaa71024e4613365fde799e3ea137fb3655a0a`).
   - Accepted by all 6 export checkers (`leanchecker --from-export`,
     `leanchecker-paranoid --from-export`, `lean4lean --import` `63,336` decls, bundled `nanoda`
     `65,556` decls, `con-leche --verified` `63,339` decls, `con-ron --verified` `63,339` decls)
     plus standalone `nanoda 0.4.32` (`65,556` declarations, `0` errors).
4. Sandboxed `lake comparator --config=comparator.json` — **PASS (4/4 runs)**: standard mode
   (`Lean default`), external `nanoda 0.4.32` mode, `--paranoid` mode (all 6 kernels: `Lean
   paranoid`, `lean4lean` `29,848` decls, `nanoda`, `con-leche --verified` `29,851` decls,
   `con-ron --verified` `29,851` decls, `Lean default`), plus a mutated-definition negative control
   (`slopeMatrix` `+` changed to `-`) rejected with exit code `1`.
