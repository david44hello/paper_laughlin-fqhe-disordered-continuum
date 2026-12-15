# `LaughlinFQHE` — Lean 4 Formalization

Lean 4 (`v4.35.0`) formalization of *Laughlin's (1983) One-Third Fractional Quantum Hall Phase Holds in Disordered Continua* (`v1.00`), built in pure-Mathlib `module` mode with zero custom axioms, zero `sorry`, and zero compiler warnings.

## How to Verify

### One-Command Clean Check (from the repository root)

The following command verifies the frozen statement manifest, builds the full library, checks axioms for all 10 headline declarations, and replays the kernel, leaving the clean checkout unchanged (`lean/.lake/` is gitignored):

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS && (cd lean && lake build LaughlinFQHE && lake env lean PrintAxioms.lean && lake env leanchecker --verbose LaughlinFQHE)
```

### Step-by-Step (from `lean/`, with Lean `v4.35.0` installed via `elan`)

```bash
# 1. Verify frozen statement hashes (from repository root)
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)

# 2. Build the full library
lake build LaughlinFQHE

# 3. Check axioms for all 10 headline declarations (only propext, Classical.choice, Quot.sound)
lake env lean PrintAxioms.lean

# 4. Kernel replay via leanchecker
lake env leanchecker --verbose LaughlinFQHE
```

To verify exact statement-to-proof matching against the frozen challenge statements in a clean staged copy (leaving the checkout unchanged), see `../comparator/README.md`.

## Summary of Results

The formalization exports **10 headline declarations** (`comparator/comparator.json`):
- **6 unconditional analytic/algebraic/geometric engines (`PROVED` from Lean's 3 standard axioms alone):**
  1. `LaughlinFQHE.sec2_lll_geometry_and_v1_resolution` (Section 2.1, Lemma 2.1, Eqs. (2.1)–(2.6))
  2. `LaughlinFQHE.sec2_spherical_curvature_bounds` (Section 2.2, Lemma 2.2(1)–(3), Eqs. (2.8), (2.11)–(2.13))
  3. `LaughlinFQHE.sec3_gaussian_filter_and_clustering_engine` (Section 3, Propositions 3.4(3) & 3.5)
  4. `LaughlinFQHE.sec4_bergman_chern_commutator_and_geometry` (Section 4, Proposition 4.2; support, distance, and ramp estimates from Lemmas 4.1, 4.6, and 4.8; uniform corner sum)
  5. `LaughlinFQHE.sec5_shift_dilation_and_isometry_algebra` (Section 5.1–5.2, Lemmas 5.1, 5.2(1)–(2))
  6. `LaughlinFQHE.sec5_gamma_cutoff_and_charge_integrals` (Section 5.3, Propositions 5.4 & 5.5)
- **4 macroscopic theorem packages (`PROVED GIVEN` explicit typed interfaces + abstract `Nonempty` consistency witnesses):**
  7. `LaughlinFQHE.thm1_planar_limit_gap_purity_clustering` (Theorem 1.1(1)–(3))
  8. `LaughlinFQHE.thm2_hall_conductance_plateau` (Theorem 1.2(1)–(2))
  9. `LaughlinFQHE.thm3_quasihole_screening_and_fractional_charge` (Theorem 1.3(1)–(2), Remark 1.5)
  10. `LaughlinFQHE.thm4_grand_canonical_incompressibility` (Theorem 1.4(1)–(3))

See `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, and `AUDIT_NOTES.md` for detailed scope and assumption documentation.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
