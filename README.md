# Multiple reachability is decidable for diagonalizable linear maps of the plane and for rotations in every dimension — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.05 (December 9, 2026)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25021378 (v1.05: https://doi.org/10.5281/zenodo.25021379)  
**Hexagon:** https://hexagonmath.org/2612.00955

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of two unconditional core
mathematical engines from the paper, together with a 23-module companion proof library
(`lean/MultipleReachability/`, 79 public theorems):

1. **Lemma 6.1, Parts (1)–(4)** (`MultipleReachabilityRegistry.lemma_6_1_slope_structure`,
   unconditional, Mathlib-only): transcendental-slope rationality of `U` and `W_ℝ` with
   `dim_ℚ W_ℚ + dim_ℚ U_ℚ = s`, dimension and `ℚ(θ)`-span isomorphism `U_ℚ ⊗ ℚ(θ) ≃ F_U ⊗ ℚ(θ)`,
   fiber density `closure(V(K_U ∩ ℤ^k)) = W_ℝ` via Pontryagin/Kronecker duality, and rationality
   of the `W`-component (existence only; effective computability in (1) and (4) is not formalized).
2. **Proposition 7.2, characterization step over `ℝ`**
   (`MultipleReachabilityRegistry.prop_7_2_real_spectrum_inf`, unconditional, Mathlib-only):
   for any real `d × d` matrix `M` diagonalizable over `ℝ` and any quantifier-free semialgebraic
   formula `T` over `ℝ`, existence of a quantifier-free semialgebraic formula `Φ` over `ℝ`
   characterizing `{x ∈ ℝ^d : M^n x ∈ T infinitely often}` (computability over `ℝ_alg` and the
   Tarski–Seidenberg decision procedure are not formalized).

The companion library `lean/MultipleReachability/` also proves unconditionally Lemma 5.1 (dense
integer-point images of polyhedra in compact abelian groups), Kronecker's duality criterion in
`ℝ^n`, the exponent clustering step of Propositions 5.2 and 6.2, Section 2.3 Weil height
properties, Liouville's inequality, Lemma 2.2(a) finiteness (explicit enumeration and count not
formalized) and Lemma 2.2(b) place-support bound, Proposition 7.3 Subcase 2(i) circle steps,
Remark 7.4 angle-proximity bounds, Question 8.1's rational rotation witness, and Examples 3.5,
5.3, and 6.3; and proves conditionally (`theorem_3_1`, existence of a monotone uniform `S`-unit
height bound; explicit computability not formalized) given the explicit named `Prop` hypothesis
`AlpogeSubspace` (a Mathlib-heights restatement of Alpöge 2026 `EffectiveSubspace.lean`, statement
only, UNREFEREED; never a custom Lean postulate, never in the Comparator).

All 23 library modules in `lean/MultipleReachability/` and `lean/RegistrySolution.lean` build
with zero `sorry`, zero custom Lean axioms, and zero `native_decide`, depending strictly on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
`lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing two deliberate
`sorry` placeholders.

**Not formalized in Lean:** Theorems 1.1–1.3 (all decidability theorems), Theorems 3.2 and 3.4,
Lemmas 4.1–4.2, Propositions 5.2, 6.2, 7.1, and 7.3 (decidability), and every `"decidable"`,
`"effectively computable"`, or `"explicitly enumerable"` claim in the paper.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`MultipleReachability/`), standalone Palomar challenge and
  solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`,
  `formalization.yaml`, `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`),
  audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`), and verification
  scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE`
and `NOTICE`.
