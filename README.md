# Laughlin's (1983) One-Third Fractional Quantum Hall Phase Holds in Disordered Continua

Preprint manuscript (`v2`) and companion Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) formalization for:

> **Dave Goel** (ORCID [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)), *Laughlin's (1983) One-Third Fractional Quantum Hall Phase Holds in Disordered Continua*.

**Version:** v2  
**Permanent record:** https://mathpreprints.org/DHGDF.IUGPZ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25550903  

---

## Preprint (`paper/`)

- [`paper/laughlin_fqhe_disordered_continuum_v2.pdf`](paper/laughlin_fqhe_disordered_continuum_v2.pdf) — Preprint PDF (`v2`, `46` pages: `20`-page main body + Appendices A–D).
- [`paper/laughlin_fqhe_disordered_continuum_v2.tex`](paper/laughlin_fqhe_disordered_continuum_v2.tex) — Clean single-file public LaTeX source (self-contained with inline TikZ figures).

---

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/tree/v1.16/lean (checked with `lake comparator` using `nanoda` 0.4.32). 6 of 10 checked statements are proved unconditionally (identities and estimates of Sections 2–5, including the integral-kernel identity in Lemma 2.1, the bounds in Lemma 2.2 and the convergence of single matrix elements there, and the Gaussian integral of Proposition 4.2), and 4 (selected conclusions of abstract versions of Theorems 1.1, 1.2, 1.3, and 1.4) are proved from cited finite-sphere gap and comparison estimates and from estimates, limits, a gap transfer, and exact identities that this paper proves by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Lemma 2.1, Lemma 2.2, Theorem 1.1, Theorem 1.2, Theorem 1.3, and Theorem 1.4 are not formalized as stated.

Module by module:

- **`6` Unconditional Pure-Mathlib Modules (Sections 2–5):**
  - `lean/LaughlinFQHE/LLLGeometry.lean` — Unconditional planar LLL Bargmann–Fock geometry, magnetic translations, and Lemma 2.1 (`V₁` coherent-orbit resolution).
  - `lean/LaughlinFQHE/Curvature.lean` — Unconditional spherical-to-planar curvature bounds (Lemma 2.2(1)–(3) and Lambert area identity).
  - `lean/LaughlinFQHE/GaussianFilter.lean` — Unconditional upper-half-plane Schwarz reflection + Liouville lemma and Cauchy–Gaussian clustering filter bounds (Section 3).
  - `lean/LaughlinFQHE/BergmanChern.lean` — Unconditional 4D Gaussian evaluation of the LLL Bergman Chern commutator (`+2π i Tr(C_{(0,0)}) = +1`, Proposition 4.2), support, distance, and ramp estimates from Lemmas 4.1, 4.6, and 4.8, and uniform 2D corner lattice sum.
  - `lean/LaughlinFQHE/ShiftDilation.lean` — Unconditional Lemma 5.1 binomial ratio and maximal `L_z` arithmetic formula, Lemma 5.2(1) `O(R^{-2})` shift-to-magnetic-translation bound, and Lemma 5.2(2) finite-dimensional isometric dilation and block matrix exponential.
  - `lean/LaughlinFQHE/QuasiholeIntegrals.lean` — Unconditional Proposition 5.4 cutoff integration-by-parts identity, azimuthal coherent-state average, radial weight bound `≤ 12/R^{3/2}`, and Proposition 5.5 polar integral bound `≤ 8π/(11 R)`.
- **`4` Conditional Main-Theorem Deduction Modules (Theorems 1.1–1.4, each paired with an abstract consistency witness):**
  - `lean/LaughlinFQHE/PlanarLimit.lean` — Theorem 1.1 deductions from `SphericalPlanarLimitSystem` and abstract GNS purity criterion.
  - `lean/LaughlinFQHE/HallPlateau.lean` — Theorem 1.2 deductions from `ContinuumKuboSystem`, algebraic GNS filter identities, ramp cancellation from the input ramp-averaging identity, and assembly with unconditional Proposition 4.2 (`σ_H = 1/3`).
  - `lean/LaughlinFQHE/QuasiholeCharge.lean` — Theorem 1.3 deductions from `QuasiholeSystem`, inductive `O(R^{-2})` screening, exact `-k/3` excess charge, and Remark 1.5 check.
  - `lean/LaughlinFQHE/Incompressibility.lean` — Theorem 1.4 deductions from `GrandCanonicalFockSystem`, exact affine pressure increments, uniform convergence, `HasDerivAt` density `1/(6π)`, and compressibility `κ = 0`.

The physical state and operator-algebraic constructions remain in the paper. For full scope details, see [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).

---

## How to Verify

From the repository root (leaves the clean checkout unchanged; `lean/.lake/` is gitignored):

```bash
sha256sum -c SHA256SUMS && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS && (cd lean && lake build LaughlinFQHE && lake env lean PrintAxioms.lean && lake env leanchecker --verbose LaughlinFQHE)
```

For step-by-step instructions and staged comparator verification (`lake --no-cache comparator --config=comparator.json`), see [lean/README.md](lean/README.md) and [comparator/README.md](comparator/README.md).

---

## Repository Layout

| Path | Role |
|---|---|
| `paper/` | Preprint PDF (`v2`, `46` pages) and clean single-file public LaTeX source |
| `lean/` | Pure-Mathlib Lean 4.35.0 formalization (`LaughlinFQHE`), `CLAIM_MAP.tsv`, `FROZEN_STATEMENTS_SHA256SUMS`, `PrintAxioms.lean`, `WHAT_TO_READ.md`, `AUDIT.md`, `AUDIT_NOTES.md`, `LICENSE` |
| `comparator/` | Lake Comparator challenge (`Challenge.lean`, `comparator.json`, `lakefile.toml`, `README.md`) |
| `SHA256SUMS` | Root SHA-256 manifest for preprint files, metadata, and `lean/FROZEN_STATEMENTS_SHA256SUMS` |
| `CITATION.cff` | Citation metadata |
| `LICENSE` | Dual-scope license (`All rights reserved` for `paper/`; Apache License 2.0 for `lean/` and `comparator/`, full text in `lean/LICENSE`) |

---

## License

- **Preprint manuscript (`paper/`):** All rights reserved. Copyright © 2026 Dave Goel.
- **Lean 4 formalization and Lake Comparator files (`lean/`, `comparator/`):** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [lean/LICENSE](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:43:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
