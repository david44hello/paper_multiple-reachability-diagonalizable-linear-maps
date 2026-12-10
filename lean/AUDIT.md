# Kernel axiom audit

Lean reported dependencies for 44 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 25.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MultipleReachability.closure_eq_of_forall_dual_intValued` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.clustering_constants_exist` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.clustering_gap` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.clustering_level` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.clustering_span_ne_top` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.dense_directions` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.eigenvalue_norm_of_orthogonal` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.eventually_sign_sum_pow` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.example_3_5` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.example_5_3_critical` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.example_5_3_scale_separated` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.example_6_3_W_component` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.example_6_3_dualLattice` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.example_6_3_hyperbolas` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.example_6_3_identity` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.example_6_3_matrix` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.example_6_3_spaces` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.hgt_elementary` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.hgt_eq` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.hgt_nonneg_smul` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.homogeneous_eq_zero_of_vanishes_on_circle` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.irrational_theta23` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.kronecker` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.lemma_2_2_a` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.lemma_2_2_b` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.lemma_5_1` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.liouville` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.modulus_rank_examples` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.prop_7_2` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.prop_7_2_example` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.question_8_1` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.remark_7_4` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.rotation_pow` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.scaled_rotation_pow_of_root_of_unity` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.slope_W_component` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.slope_dimension_iso` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.slope_fiber_density` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.slope_rationality` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.subspace_step` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.theorem_1_3_example` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.theorem_3_1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachability.visits_finite_or_cofinite` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachabilityRegistry.lemma_6_1_slope_structure` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MultipleReachabilityRegistry.prop_7_2_real_spectrum_inf` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
