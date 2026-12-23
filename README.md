# Laughlin's (1983) One-Third Fractional Quantum Hall Phase Holds in Disordered Continua

Lean 4 formalization of Theorems 1.1 to 1.4 of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25250138](https://doi.org/10.5281/zenodo.25250138)).

Electrons in the plane, in a strong magnetic field, fill one third of the lowest Landau level. They repel each other through Haldane's $`V_1`$ interaction, and a weak disorder potential acts on them. The paper proves that the infinite system has a spectral gap, the Hall conductance $`1/3`$, quasiholes of charge $`-1/3`$, and compressibility zero.

**All theorems except Theorem 1.4 (1), (2) are about the infinite plane itself.** The lowest Landau level consists of the functions $`f(z)e^{-|z|^2/4}`$ in $`L^2(\mathbb R^2)`$ with $`f`$ entire. The observables form the C\*-algebra that the operators $`c(\psi)`$ generate, and the disorder is any Borel function with values in $`[-1,1]`$. States, dynamics, spectral gaps and the limits from finite spheres are defined for these objects.

**Three results from two public preprints of OpenAI are hypotheses.** They speak about finite spheres, and `NorthernInput` tests the states of the spheres with observables on the slots of the plane. They stand by name in front of each theorem that uses them:

| Hypothesis | What it says | Source | Used in |
| --- | --- | --- | --- |
| `StabilityInput` | the gap $`1/25`$ of the clean spheres above the Laughlin vector, the control of the particle number on Fock space, and the bound (8.10) along a path of unitaries | [OAI26a, Corollary 1.2], [OAI26b, Lemma 2.1, Proposition 7.4, Section 8.2] | 1.1 to 1.4 |
| `NorthernInput` | on a fixed disk around the north pole two consecutive Laughlin states differ by $`O(q^{-2})`$ | [OAI26b, Lemmas 5.1 and 5.4], with (B.4) from [OAI26b, Lemma 3.2] | 1.1, 1.2, 1.3, 1.4 (3) |
| `PinningInput` | the gap along the path that pins one quasihole | [OAI26b, Lemma 4.1] for $`d=1`$ | 1.3 |

[OAI26a] is OpenAI, *A Fock-Space Inequality and the Laughlin Spectral Gap*, and [OAI26b] is OpenAI, *Uniform Stability of the Spherical Laughlin Gap*. The numbers $`\lambda_*`$, $`N_*`$, $`\mu_0`$ and $`a`$ below are the constants of `StabilityInput`. No step of our own argument is a hypothesis. Everything else that the proofs use is proved, with Lean's three standard axioms. The Laughlin vector with $`N`$ particles is here the unit vector with energy 0 at flux $`3(N-1)`$.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and seven theorems. It imports Mathlib only. The library in `lean/LaughlinFQHE/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

In all statements $`|\lambda|\le\lambda_*`$, and $`\varphi`$ is a Borel function with values in $`[-1,1]`$. The hypotheses are those of the table. A spectral filter is a smooth odd real function $`F`$ with $`F(\omega)=-1/\omega`$ for $`|\omega|\ge1/50`$ and $`F(\omega)=0`$ for $`|\omega|\le1/100`$, together with its time kernel, as in (3.5) and (3.6).

- **Theorem 1.1** (`theorem_1_1`).
  1. The Laughlin states of the spheres converge on the whole algebra, as a full sequence, to a state $`\omega_0`$. For $`N\ge N_*`$ and rapidly local $`A`$ the error is at most $`C\|A\|_{0,D_0}/N`$. The state $`\omega_0`$ is invariant under gauge transformations, rotations and magnetic translations, and its one-particle density matrix is $`\Pi/3`$. For every spectral filter the spectral flows of the spheres converge in norm on each observable to an automorphism $`\alpha`$, which commutes with the gauge action and keeps rapidly local observables. The ground states of the disordered spheres converge to $`\omega_{\lambda,\varphi}=\omega_0\circ\alpha`$.
  2. $`\omega_{\lambda,\varphi}`$ is pure on the whole algebra and on the neutral one. On the neutral algebra it is a ground state with gap at least $`1/50`$, and at least $`1/25`$ for $`\lambda=0`$. On the whole algebra it is a ground state of the grand-canonical dynamics at $`\mu_0`$ with gap at least $`\min(1/50,3a/4)\ge3g/4>0`$, $`g=a/25`$.
  3. Correlations of rapidly local observables decay faster than every power of the distance, uniformly in $`\lambda`$ and $`\varphi`$.
- **Theorem 1.2** (`theorem_1_2`). For every spectral filter the double integral that stands for $`[K_1,K_2]`$ converges absolutely, in norm and in every seminorm $`\|\cdot\|_{0,D}`$, $`D>0`$. The observable $`\Sigma(\lambda,\varphi)`$ is neutral, Hermitian and rapidly local, and its expectation in $`\omega_{\lambda,\varphi}`$ is $`1/3`$. This number is also the linear response (4.11) to a step potential on a box, in the limit of a large box first and a long segment second.
- **Theorem 1.3** (`theorem_1_3`). For every $`k\ge1`$ the $`k`$-quasihole states of the spheres converge to a pure state $`\omega_0^{(k)}`$, a ground state of the clean dynamics with energy zero.
  1. At distance $`R=|x|\ge4r`$ from the quasihole it differs from $`\omega_0`$ by at most $`C(1+r)^8/R^2`$ on the compression of a neutral slot observable of norm at most one in a disk of radius $`r\ge2`$ around $`x`$. For neutral rapidly local $`O`$ and $`x\ne0`$ the bound is $`C\|O\|_{x,12}/R^2`$.
  2. For every $`R>0`$ the particle number of the disk $`B_R`$ differs from that of $`\omega_0`$ by $`-k/3`$ up to $`C/\sqrt R`$, so the excess charge is $`-k/3`$.

  For every spectral filter the same holds for $`\omega_0^{(k)}\circ\alpha`$ against $`\omega_{\lambda,\varphi}`$, with constants that depend neither on $`\lambda`$ nor on $`\varphi`$.
- **Theorem 1.4 (1), (2)** (`theorem_1_4_spheres`). Let $`\mu_\pm=\mu_0\pm\frac34a`$, $`N\ge N_*`$ and $`q=3(N-1)`$. For every $`\mu\in(\mu_-,\mu_+)`$ the ground state with $`N`$ particles is the unique ground state of $`H_q(\lambda,\varphi)-\mu\mathcal N`$ on the whole Fock space, with gap at least $`\min(1/50,\frac34a-|\mu-\mu_0|)>0`$. The sector energies obey the linear penalty, and the charge gap is at least $`\frac32a`$. The pressure increments are affine on $`(\mu_-,\mu_+)`$ and converge there uniformly. In the limit the bulk density is $`1/(6\pi)`$ and the compressibility is $`0`$ on this interval.
- **Theorem 1.4 (3)** (`theorem_1_4_plane`). For every $`\mu\in(\mu_-,\mu_+)`$ the same state $`\omega_{\lambda,\varphi}`$ is a pure ground state of the grand-canonical dynamics on the whole algebra, with the same lower bound for the gap.
- The theorems on the plane speak about every C\*-algebra with fermion modes on the slots of the Parseval frame, a vacuum state and gauge automorphisms, and about every cutoff $`\eta`$ of (B.1), smooth, nonnegative, with support in $`(-2,2)`$ and positive on $`[-1,1]`$. Both exist (`exists_fermions`, `exists_cutoff`).

**Not covered:** Propositions 3.3 to 3.5 and 5.3 are contained in Theorems 1.1 and 1.3. The other lemmas, propositions and theorems of Sections 2 to 5 and of the appendices are not compared. Estimates and identities from several of them are proved in the library, and [WHAT_TO_READ.md](lean/WHAT_TO_READ.md) says which. The sentence after Theorem 1.2 on the plateau in $`(\lambda,\mu)`$ is proved in the library and not compared. Remark 1.5 and the discussion in Section 7 are not formalized.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
