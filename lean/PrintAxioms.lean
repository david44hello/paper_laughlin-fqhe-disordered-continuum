/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE

/-!
# Axiom Verification for `LaughlinFQHE`

Prints the Lean kernel axioms for all ten headline declarations exported in
`comparator/comparator.json`.
-/

#print axioms LaughlinFQHE.sec2_lll_geometry_and_v1_resolution
#print axioms LaughlinFQHE.sec2_spherical_curvature_bounds
#print axioms LaughlinFQHE.sec3_gaussian_filter_and_clustering_engine
#print axioms LaughlinFQHE.sec4_bergman_chern_commutator_and_geometry
#print axioms LaughlinFQHE.sec5_shift_dilation_and_isometry_algebra
#print axioms LaughlinFQHE.sec5_gamma_cutoff_and_charge_integrals
#print axioms LaughlinFQHE.thm1_planar_limit_gap_purity_clustering
#print axioms LaughlinFQHE.thm2_hall_conductance_plateau
#print axioms LaughlinFQHE.thm3_quasihole_screening_and_fractional_charge
#print axioms LaughlinFQHE.thm4_grand_canonical_incompressibility
