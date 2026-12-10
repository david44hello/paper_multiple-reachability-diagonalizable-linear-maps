/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

import RegistrySolution

/-!
# Headline theorem checks and kernel dependency printout

Run `lake env lean PrintAxioms.lean` from `lean/` to inspect the exact types and kernel
dependencies of the two compared theorems in `RegistrySolution.lean`.
-/

#check @MultipleReachabilityRegistry.lemma_6_1_slope_structure
#print axioms MultipleReachabilityRegistry.lemma_6_1_slope_structure

#check @MultipleReachabilityRegistry.prop_7_2_real_spectrum_inf
#print axioms MultipleReachabilityRegistry.prop_7_2_real_spectrum_inf
