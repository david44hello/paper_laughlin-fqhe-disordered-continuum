# Comparator Verification — `LaughlinFQHE`

This directory contains the frozen theorem-statement challenge file (`Challenge.lean`), comparator specification (`comparator.json`), and comparator Lakefile (`lakefile.toml`) for `LaughlinFQHE`.

## Contents

- `Challenge.lean` — Exact frozen statements of all 10 headline declarations (`LaughlinFQHE.*`), importing `LaughlinFQHE.Core`.
- `comparator.json` — Lists all 10 verified theorem names and restricts permitted axioms to `["propext", "Classical.choice", "Quot.sound"]`.
- `lakefile.toml` — Builds both `LaughlinFQHE` and `Challenge` under package name `laughlin_fqhe_disordered_continuum`.

## Intentional `Challenge.lean` Placeholders

`Challenge.lean` contains exactly **10 intentional `sorry` placeholders** — one for each frozen theorem statement checked by `comparator.json`:

1. `LaughlinFQHE.sec2_lll_geometry_and_v1_resolution`
2. `LaughlinFQHE.sec2_spherical_curvature_bounds`
3. `LaughlinFQHE.sec3_gaussian_filter_and_clustering_engine`
4. `LaughlinFQHE.sec4_bergman_chern_commutator_and_geometry`
5. `LaughlinFQHE.sec5_shift_dilation_and_isometry_algebra`
6. `LaughlinFQHE.sec5_gamma_cutoff_and_charge_integrals`
7. `LaughlinFQHE.thm1_planar_limit_gap_purity_clustering`
8. `LaughlinFQHE.thm2_hall_conductance_plateau`
9. `LaughlinFQHE.thm3_quasihole_screening_and_fractional_charge`
10. `LaughlinFQHE.thm4_grand_canonical_incompressibility`

These placeholders exist solely in `Challenge.lean` as frozen statement templates. The solution library (`lean/LaughlinFQHE/**`) contains no placeholders. Lake Comparator checks that each solution proves the corresponding Challenge statement with a definitionally equal type and only the permitted axioms.

## Running Comparator (Clean Staged Workspace)

Run the following commands from the repository root to stage a clean combined workspace in a temporary directory (copying only the `lean/` sources without `.lake`, then overlaying `comparator/`), leaving the repository checkout untouched:

```bash
STAGE="$(mktemp -d)"
cp -a lean/LaughlinFQHE lean/LaughlinFQHE.lean lean/lean-toolchain lean/lake-manifest.json "$STAGE/"
cp -a comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$STAGE/"
(
  cd "$STAGE"
  lake build Challenge LaughlinFQHE
  lake --no-cache comparator --config=comparator.json
)
```

All 10 headline theorems must pass with zero custom axioms.
