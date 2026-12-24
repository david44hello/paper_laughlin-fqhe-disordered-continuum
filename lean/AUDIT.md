# Kernel axiom audit

Lean reported dependencies for 21 distinct declarations in 21 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `LaughlinFQHE.Plane.SlotFermions.field_car` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.Plane.SlotFermions.hall_plateau` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.Plane.SlotFermions.isDynamics` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.Plane.SlotFermions.isDynamics_unique` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.Plane.SlotFermions.isGroundLimit_unique` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.Plane.exists_gnsData` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.Plane.sphereFlow_unique` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.Plane.trace_commOp` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.exists_cutoff` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.exists_fermions` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.sec2_lll_geometry_and_v1_resolution` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.sec2_spherical_curvature_bounds` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.sec3_gaussian_filter_and_clustering_engine` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.sec4_bergman_chern_commutator_and_geometry` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.sec5_gamma_cutoff_and_charge_integrals` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.sec5_shift_dilation_and_isometry_algebra` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.theorem_1_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.theorem_1_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.theorem_1_3` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.theorem_1_4_plane` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinFQHE.theorem_1_4_spheres` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
