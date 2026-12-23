# Notes on scope

## Assumptions

No file declares an axiom. Three hypotheses are results from two public preprints of others, and each of them speaks about finite spheres: `StabilityInput`, `NorthernInput` and `PinningInput`. [WHAT_TO_READ.md](WHAT_TO_READ.md) says for every field where it is printed.

| Theorem of the paper | What is given |
| --- | --- |
| Theorem 1.1 | slot fermions `F` and a cutoff `η` (both exist), `StabilityInput`, `NorthernInput`. Then for every $\lambda$ with $\lvert\lambda\rvert\le\lambda_*$ and every Borel $\varphi$ with values in $[-1,1]$ |
| Theorem 1.2 | the same, and then for every spectral filter as in (3.5) and (3.6) with $\Delta_*=1/50$. Filters exist, and this is part of the statement |
| Theorem 1.3 | the same, `PinningInput`, and $k\ge1$ |
| Theorem 1.4 (1), (2) | `StabilityInput`, $\lvert\lambda\rvert\le\lambda_*$ and $\varphi$ as above. For the statements on finite spheres $N\ge N_*$ |
| Theorem 1.4 (3) | slot fermions `F`, a cutoff `η`, `StabilityInput`, `NorthernInput` |

**Can the hypotheses hold together?** The paper cites them as theorems for all large spheres, with one set of constants. Lean does not check this.

## Conventions

- **Constants.** `StabilityInput` has $\lambda_*\le1$, $N_*\ge2$, $\mu_0>0$, $C_{\rm num}\ge0$, $C_1\ge0$ and $C_1\lambda_*\le1/4$. The number $a$ is `coercivity mu0 Cnum`, that is $\min(\mu_0,[2(1+C_{\rm num})]^{-1})$. The printed $g$ is $a/25$.
- **Constants of `NorthernInput`.** The source has $b_0\ge1$. Here $b_0\ge2$ and $C\ge3$, so that the disk lies in the part where the slots of the sphere and of the plane are the same. This is a choice of larger constants.
- **Vectors and phases.** Ground vectors are unit vectors. A limit is stated for every choice of ground vectors, and the existence of the vectors is a separate field.
- **Disorder.** The function $\varphi$ is Borel and bounded by 1 at every point.
- **Density matrix.** $\omega_0(c^*(f)c(g))=\frac13\langle g,f\rangle$ for all $f,g$ in the lowest Landau level.
- **Symmetries.** Invariance under rotations and magnetic translations is stated for all products $c^*(f_1)\cdots c^*(f_m)c(g_1)\cdots c(g_n)$. Their linear combinations are dense.
- **Seminorms.** `locNorm` has values in $[0,\infty]$, so an unbounded supremum is $\infty$ and not 0.
- **Default values.** Lean gives a value to every expression, for example 0 to $1/0$ and to an integral or sum that does not converge. Where a statement about the plane uses an integral or an infinite sum, its convergence is part of the statement or is proved in the library: the commutator integrals of the derivation in `IsDynamics`, the line integrals, the double integral (4.7) and the trace-class sums in `HasHallObservable` and `HasLinearResponse`, the disk number in `Theorem13`, and the sums $c(\psi)$ in `Plane/Field.lean`. The two derivatives of the pressure increment exist by `theorem_1_4_spheres`. Sector energies are used for $0\le n\le q+1$, where the sector is not zero, and spheres for $q\ge3$.
