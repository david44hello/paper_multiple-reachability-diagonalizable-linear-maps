# Multiple Reachability — Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_multiple-reachability-diagonalizable-linear-maps).

This folder proves two unconditional core mathematical engines from the paper in standalone form
(`RegistryChallenge.lean` and `RegistrySolution.lean`, built over Lean's three standard axioms
alone): **Lemma 6.1, Parts (1)–(4)** (transcendental-slope rationality, dimension and
`ℚ(θ)`-span isomorphism, fiber density, and rationality of the `W`-component; existence only,
without effective computability) and the **Proposition 7.2 characterization step over `ℝ`**
(existence of a quantifier-free semialgebraic formula over `ℝ` describing the starting points
with infinitely many visits under a real-diagonalizable matrix, without computability over
`ℝ_alg` or Tarski–Seidenberg decidability).

The companion library `MultipleReachability/` (23 modules, 79 public theorems; zero `sorry` and
strictly Lean's three standard axioms in `MultipleReachability/` and `RegistrySolution.lean`,
while `RegistryChallenge.lean` carries two deliberate statement-side `sorry` placeholders) also
proves unconditionally Lemma 5.1, Kronecker's duality criterion, the exponent clustering step of
Propositions 5.2 and 6.2, Section 2.3 Weil heights, Liouville's inequality, Lemma 2.2(a)
finiteness and Lemma 2.2(b), Proposition 7.3 Subcase 2(i) circle steps, Remark 7.4's
angle-proximity bound, Question 8.1's rotation witness, and Examples 3.5, 5.3, and 6.3, and
proves conditionally (`theorem_3_1`, existence of a monotone uniform `S`-unit height bound
without explicit computability) taking the named proposition `AlpogeSubspace` (a restatement of
Alpöge 2026, unrefereed, never compared) as an explicit hypothesis. Theorems 1.1–1.3 and all
decidability, effective-computability, and explicit-enumeration claims are not formalized.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof guide, claim mapping, and representation notes.

## How to verify

Install [elan](https://github.com/leanprover/elan), then from this `lean/` directory run:

```bash
bash scripts/check.sh
```

On a clean build it prints:

```text
PASS Source scan and claim-map format.
Audited 44 distinct declarations across 22 mapped rows (25 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

You can also inspect the headline compared theorems and their kernel dependencies directly with:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See
`../LICENSE` and `../NOTICE`.
