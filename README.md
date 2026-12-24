# Laughlin's (1983) One-Third Fractional Quantum Hall Phase Holds in Disordered Continua

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/DHGDF.IUGPZ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25581557  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25250138  
**Hexagon Math:** https://hexagonmath.org/2612.02446

## Abstract

We study Haldane's short-range V_1 pair interaction in the lowest Landau level on R^2 with weak bounded scalar disorder, and prove that the nu = 1/3 Laughlin phase holds in the continuum thermodynamic limit. We work directly on the plane without discretizing space or assuming topological order. As round spheres expand to R^2, the finite-volume ground states converge weak-* as a full sequence to a pure planar ground state omega_{lambda,phi} with neutral bulk spectral gap at least 1/50 and super-polynomial decay of correlations. For this state, we show that the continuum many-body Kubo Hall conductance equals sigma_H = 1/3 (e^2/h) across the disordered plateau. Inserting k flux quanta at the origin, we construct disorder-transported quasihole states with O(R^-2) local screening and excess charge -k/3 (-e/3 per flux quantum). On an open chemical-potential interval (mu_-, mu_+), we obtain constant bulk density rho_bar = 1/(6 pi) and zero isothermal compressibility (kappa = 0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/tree/main/lean (Theorems 1.1, 1.2, 1.3, and 1.4, stated as five theorems, and two theorems which say that the slot fermions of Section 2.3 and a cutoff as in (B.1) exist, checked with lake comparator using nanoda 0.4.32). The proofs use only Lean's three standard axioms and results on finite spheres from the literature, which the Lean files take as three hypotheses and do not prove: the gap of the clean spheres with the control of the particle number and the path of unitaries ([OAI26a, Corollary 1.2] and [OAI26b, Lemma 2.1, Proposition 7.4, and Section 8.2]), the comparison of two consecutive Laughlin states near the pole, together with (B.4) ([OAI26b, Lemmas 3.2, 5.1, and 5.4]), and, for Theorem 1.3 only, the gap along the pinning path ([OAI26b, Lemma 4.1]). No step that this paper itself proves is taken as a hypothesis. The library also proves the sentence after Theorem 1.2 on the plateau in λ and μ′. Propositions 3.3, 3.4, 3.5, and 5.3 are contained in Theorems 1.1 and 1.3. The other lemmas, propositions, and theorems of Sections 2 to 5 and of the appendices are not stated there as they are printed. Not formalized are Remark 1.5, the figures, and Section 7. In several places the Lean proof takes another way than the text. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions. Names and numbers in square brackets are those of the paper's reference list.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000092&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_laughlin-fqhe-disordered-continuum/

## Contents

- `paper/laughlin_fqhe_disordered_continuum_v3.pdf`: the paper (v3, 46 pages).
- `paper/laughlin_fqhe_disordered_continuum_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:43:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:32:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
