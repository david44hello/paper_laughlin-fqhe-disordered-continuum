<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000092](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000092&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_laughlin-fqhe-disordered-continuum/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Laughlin's (1983) One-Third Fractional Quantum Hall Phase Holds in Disordered Continua

This folder proves Theorems 1.1 to 1.4 of the paper: the limit of the Laughlin states on the disordered plane with its gap and its clustering, the Hall conductance $1/3$, quasiholes of charge $-k/3$, and incompressibility.

- **About the infinite plane.** The states live on the C\*-algebra over the lowest Landau level of $\mathbb R^2$. The limits from finite spheres, the dynamics and the gaps in the GNS representation are part of the statements.
- **Three hypotheses from the literature,** all about finite spheres: `StabilityInput`, `NorthernInput` and, for Theorem 1.3 only, `PinningInput`. They state results of two public preprints of OpenAI, [OAI26a] and [OAI26b]. No step of our own argument is a hypothesis.
- **Not covered:** the lemmas, propositions and theorems of Sections 2 to 5 are not compared as printed, except Propositions 3.3 to 3.5 and 5.3, which Theorems 1.1 and 1.3 contain. Remark 1.5 is not formalized. See [WHAT_TO_READ.md](WHAT_TO_READ.md).

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the seven compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
