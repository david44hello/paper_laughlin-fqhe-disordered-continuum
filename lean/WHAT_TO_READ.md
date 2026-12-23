# What to read

This guide explains what the Lean files prove about *Laughlin's (1983) One-Third Fractional Quantum Hall Phase Holds in Disordered Continua* and where to look.

## The short version

1. The seven compared theorems are in `LaughlinFQHE/Paper/Theorems.lean`. Five of them are Theorems 1.1 to 1.4, and two say that the choices in front of the theorems on the plane exist.
2. All their definitions are in `LaughlinFQHE/Defs/Model.lean`. Theorems 1.1, 1.2, 1.3 and 1.4 (3) are written out there as `Theorem11`, `Theorem12`, `Theorem13` and `Theorem14Plateau`.
3. `RegistryChallenge.lean` repeats the definitions and the seven theorems with open proofs in one file, for the comparator.

To trust the result, read the first two files, and the three hypotheses below with special care. Lean checks the rest.

## The three hypotheses

They are statements about finite spheres: `StabilityInput` for $N\ge N_*$, `NorthernInput` for $N\ge N_0$ and $N\ge2$, and `PinningInput` for $q\ge q_{\rm pin}$. Each one is a result of one of the two public preprints of OpenAI, [OAI26a] and [OAI26b].

| Lean | Content | Source |
| --- | --- | --- |
| `StabilityInput`, field `clean_gap` | at $q=3(N-1)$ a unit vector with $N$ particles and energy 0, and $H_q\ge1/25$ on its orthogonal complement in the $N$-particle sector | [OAI26a, Corollary 1.2], [OAI26b, Lemma 2.1 and (2.10)] |
| `StabilityInput`, field `number_control` | $H_q+\mu_0(N-\mathcal N)\ge a(H_q+\|N-\mathcal N\|)$ on the whole Fock space, $a=\min(\mu_0,[2(1+C_{\rm num})]^{-1})$ | [OAI26b, Proposition 7.4], the first inequality of (7.21) |
| `StabilityInput`, field `transport` | for every disorder $\varphi$ a path $U(s)$, $\lvert s\rvert\le\lambda_*$, of number-preserving unitaries with $U(0)=1$ and $-C_1G_q\le\frac{d}{ds}(U^*H_sU-E_0)\le C_1G_q$, where $G_q=H_q+\mu_0(N-\mathcal N)$ and $C_1\lambda_*\le1/4$ | [OAI26b, Section 8.2], (8.10) |
| `NorthernInput` | an isometry $J$ from the zero-energy space with $N$ particles at $q'-3$ into the one with $N+1$ particles at $q'=3N$. It changes the expectation of a neutral self-adjoint slot observable of norm at most one in the disk $B_r(0)$, $r\ge2$ and $q'>Cr^{b_0}$, by at most $Cr^c/q'^2+C_Dq'^{-D}$ for every $D$ | [OAI26b, Lemma 5.4] for $h=0$, with the isometry of Lemma 5.1 there. That the sphere and the plane have the same slots in the northern third is (B.4), from [OAI26b, Lemma 3.2] |
| `PinningInput` | the gap $\gamma_{\rm pin}$ of the weighted Hamiltonians $H_{q,1}(s)$, $0\le s\le1$, on the whole Fock space | [OAI26b, Lemma 4.1] for $d=1$ |

`NorthernInput` is stated with the slot fermions `F` and the cutoff `η`, because it speaks about slot observables. Whether it holds does not depend on `F`: the anticommutation relations and the vacuum condition fix the vacuum state on the algebra of the slots.

The coercivity (6.2) of the disordered Hamiltonian, the transport of the quasiholes and the exchange of the poles in Lemma A.2 are not hypotheses. Lean proves what it needs of them.

## The definitions

- **The sphere.** `FockVec q` are the vectors of the Fock space over the $q+1$ orbitals, by their coordinates in the occupation basis, and `FockOp q` are the matrices. `hamiltonian q` is Haldane's $H_q$, a sum over normalized pair vectors. `orbitalFn` are the orbitals in the Lambert chart, `toeplitz q φ` is the matrix of $\langle e_i,\varphi e_j\rangle$, and `perturbed q lam φ` is $H_q(\lambda,\varphi)$.
- **Ground states of the sphere.** `IsSectorGround A n Δ Ω` says that the unit vector $\Omega$ spans the eigenspace of the lowest eigenvalue with $n$ particles and that every other eigenvalue there is at least $\Delta$ higher. `IsFockGround` says the same on the whole Fock space.
- **The lowest Landau level.** `IsLLL ψ` says $\psi=fe^{-|z|^2/4}\in L^2$ with $f$ entire. `fockBargmann j` is $\phi_j$, `coherentState w` is $k_w$, and `magTrans a` is $W_a$.
- **The algebra.** `Slot` are the slots $\Lambda_\infty$ of the Parseval frame of Appendix B. `IsCutoff η` says that its cutoff is smooth, nonnegative, supported in $(-2,2)$ and positive on $[-1,1]$. `SlotFermions 𝔅` is a C\*-algebra with one fermion mode for each slot, a vacuum state and gauge automorphisms. `field η ψ` is $c(\psi)$, and `lllAlgebra η` is $\mathcal A_{\rm LLL}$, the C\*-algebra that the $c(\psi)$ generate. The paper reaches the same algebra through the embedding $\iota_\infty$.
- **Local observables.** `locNorm x l A` is the seminorm (2.14) with values in $[0,\infty]$. `IsRapid A` says that $A$ lies in $\mathcal A_{\rm LLL}$ and that all these seminorms are finite.
- **Dynamics.** `density` is $h_z(\lambda,\varphi)$, `grandDerivation` is $\delta^{(\mu)}$ of (3.1), and `IsDynamics … τ` says that $\tau$ is the group of automorphisms that it generates. For $\lvert\lambda\rvert\le1$ and a disorder $\varphi$ there is exactly one.
- **Ground states of the plane.** `IsGappedGround ω τ Δ` speaks about every GNS representation of $\omega$: the generator of the unitary group is at least $\Delta(1-|\Omega\rangle\langle\Omega|)$ on its domain. `IsPure` says that $\omega$ is no proper mixture of two states.
- **Limits from spheres.** `sphereState η Ω` is the state of a unit vector $\Omega$ of the sphere on the algebra of the plane, with $e_j\mapsto\phi_j$ and all other orbitals empty. `IsFilter Δ` is (3.5) and (3.6) with the threshold $\Delta$, in all theorems $1/50$, `IsSphereFlow` is the spectral flow (3.8), and `IsFlowLimit` says that an automorphism is the limit of these flows.
- **Hall conductance.** `current` is the boundary current density (4.6), `dress` is $I(A)=\int W(t)\tau_t(A)\,dt$, `dressComm` is the integrand of (4.7), `cornerOp` is $C_{(0,0)}$, and `hallObservable` is $\Sigma(\lambda,\varphi)$. Neither $K_1$ nor $K_2$ is defined, since neither converges alone.
- **Quasiholes.** `IsQuasihole N k Ψ` is the $k$-quasihole vector, `IsVacCompression A O` says $O=C_{\rm phys}(A)$, and `diskNumber R` is $N_{B_R}$. `IsScreened` and `HasExcessCharge` are parts (1) and (2) of Theorem 1.3 for a pair of states.

## The theorems

| Paper | Lean, in `Paper/Theorems.lean` | Assembled in | Main steps |
| --- | --- | --- | --- |
| Theorem 1.1 (1) | `theorem_1_1` | `Plane/Main11` | `Plane/CleanLimit`, `Plane/Invariance`, `Plane/FlowPlane`, `Plane/GroundLimit` |
| Theorem 1.1 (2) | `theorem_1_1` | `Plane/BulkGap` | `Plane/GapTransfer`, `Plane/GapCore`, `Plane/Purity` |
| Theorem 1.1 (3) | `theorem_1_1` | `Plane/Clustering` | `Sphere/SignIdentity`, `Plane/SignTransfer`, `Plane/SignLocal` |
| Theorem 1.2 (1) | `theorem_1_2` | `Plane/Main12` | `Plane/HallClauses`, `Plane/Response`, `Plane/ResponseLimit` |
| Theorem 1.2 (2) | `theorem_1_2` | `Plane/HallValue` | `Plane/CornerTrace`, `Plane/Corner`, `Plane/HallShift`, `Plane/HallAverage`, `Plane/TotalDerivative` |
| Theorem 1.3 | `theorem_1_3` | `Plane/Main13` | `Sphere/ZeroModes`, `Sphere/PinTransport`, `Sphere/PinPole`, `Plane/PathFlow`, `Plane/ShiftClose`, `Plane/ScreenStep`, `Plane/ShiftCharge`, `Plane/HoleLimit` |
| Theorem 1.4 (1), (2) | `theorem_1_4_spheres` | `Sphere/Incompressible` | the same file |
| Theorem 1.4 (3) | `theorem_1_4_plane` | `Plane/Theorem14` | `Plane/BulkGap` |
| Choices | `exists_fermions`, `exists_cutoff` | `Plane/FockModel`, `Plane/CutoffExists` | the same files |

## How the proofs go

1. **From spheres to the plane.** Near the north pole the commutators with the Hamiltonian of the sphere agree up to every power of $1/q$ with those of a northern system on the slots, and for $q\to\infty$ this system converges to the one of the plane. An abstract theorem (`Abstract/Approximant`) turns this into convergence of the dynamics and of the spectral flows.
2. **The clean limit state.** By `NorthernInput` two consecutive Laughlin states differ by $O(N^{-2})$, and the sum of these differences gives the rate $O(1/N)$. The rotations of the spheres become rotations and magnetic translations of the plane.
3. **The gap.** For a finite sphere the gap is an inequality for commutators. It passes to the limit, and on the plane it gives the lower bound for the generator in the GNS representation. A gapped ground state is pure by the argument with bounded holomorphic functions of Proposition 3.4.
4. **Clustering.** For a gapped ground state a filtered observable $Q$ satisfies $\langle AQ\rangle=2\langle AB\rangle-\langle A\rangle\langle B\rangle$ and $\langle QA\rangle=\langle A\rangle\langle B\rangle$. So the correlation is an expectation of commutators, for odd observables of anticommutators, and these are small for distant observables. The flow $\alpha$ carries the clustering from the clean state to the disordered ones.
5. **The Hall conductance.** By (4.10), $\omega(d\Gamma(C))-\omega([K_1,K_2])$ does not change if the horizontal cut moves to another height $b\ge0$. For a disorder with bounded support move it to infinity, where the state is the clean one, and average over $b$. The average of the commutators over $0\le b\le L$ is $O(1/L)$, because the current of the linear function $x_2$ is a total derivative. What remains is $\frac13\operatorname{Tr}C=\frac13\cdot\frac{-i}{2\pi}$. A general disorder is a limit of such ones.
6. **Quasiholes.** The state with $k+1$ quasiholes is the state with $k$ quasiholes after the flow of a pinning path and a shift $\phi_j\mapsto\phi_{j+1}$ of the orbitals. The flow moves an observable at distance $R$ by $O(R^{-2})$, and there the shift is a magnetic translation by about $1/R$ up to $O(R^{-2})$. The shift moves one third of a particle out of a large disk, and the flow moves only $O(1/R)$.
7. **Incompressibility.** Integrating (8.10) of [OAI26b] gives the coercivity (6.2), and the rest is arithmetic with sector energies.

## Where the Lean proof differs from the paper

- **Convergence of dynamics and flows.** The paper repeats the locality estimates of [OAI26b] on the slots, uniformly in the flux. Lean proves such bounds once, for one lattice system that dominates the plane and the northern parts of all spheres, and shows that the rest of each sphere does not matter near the pole.
- **Clustering.** The paper uses a Cauchy-Gaussian filter and commutators. Lean uses a filter with a rapidly decaying kernel, and commutators for even and anticommutators for odd observables.
- **Theorem 1.2 (2).** The paper first removes the disorder with staggered boxes (Theorem 4.7) and then averages over both cuts in the clean state (Theorem 4.10). Lean moves one cut and averages over its height once.
- **Theorem 1.3.** The paper cites Propositions 4.2 and 4.4 of [OAI26b] for the transport along the pinning path and for the change of diagonal symbols. Lean uses only the gap in Lemma 4.1 there and proves the transport and the exchange of the poles. The disk number is treated without smoothing, and the block matrices of Lemma 5.2 are replaced by compressions of slot observables.

## Choices of the formalization

- **Linear response.** In Lean the state in (4.11) is the ground state of $\hat H+\varepsilon\,\pi(Q_{1,M})$ in the GNS representation of $\omega_{\lambda,\varphi}$ on the neutral algebra, for $R_2\ge1$, $M>2R_2$ and small $\varepsilon$. Its existence, its uniqueness up to a phase and the derivative at $\varepsilon=0$ are part of `theorem_1_2`.
- **Constants.** The numbers $\lambda_*,N_*,\mu_0,C_{\rm num},C_1$ are parameters, and the hypotheses say what they satisfy. All of them are fixed before $\lambda$, $\varphi$ and $N$.
- **The grand-canonical gap.** The paper writes $\Delta_{\rm GC}(\mu')$ for the gap and also for its lower bound. Lean has the bound $\min(1/50,\frac34a-|\mu'-\mu_0|)$, and says that it is positive on $(\mu_-,\mu_+)$. That this interval is not empty is the first clause of `theorem_1_4_spheres`.
- **The filter.** The automorphisms $\alpha_{\lambda,\varphi}$ belong to a filter, and the theorems hold for each one with the threshold $1/50$. The states $\omega_{\lambda,\varphi}$ and the number $1/3$ do not depend on it.
- **Disk number.** The bound $C/\sqrt R$ in Theorem 1.3 (2) holds for every $R>0$, and the screening bound for rapidly local observables for every $x\ne0$.

Footnote 2 in version 2 of the paper describes the first release of the Lean files, where these theorems were stated for abstract systems. This release replaces it.

## What is only in the library

These results are proved and not compared. The first eight are about the objects of the main theorems, the last six are estimates and identities of the lemmas in between, stated for kernels, functions and matrices.

- `hall_plateau` in `Plane/Plateau.lean`: the sentence after Theorem 1.2. For every $\mu\in(\mu_-,\mu_+)$ one and the same state is the gapped ground state, and its Hall conductance is $1/3$. It rests on `StabilityInput` and `NorthernInput`.
- `isGroundLimit_unique` in the same file: the ground states of the disordered spheres have only one limit. So Theorems 1.1, 1.2, 1.3 and 1.4 (3) speak about the same states.
- `exists_gnsData` in `Plane/FockModel.lean`: every state of a unital C\*-algebra has a GNS representation. So a statement about every such representation is never empty.
- `field_car` in `Plane/Field.lean`: $\{c(\psi),c^*(\chi)\}=\langle\psi,\chi\rangle$ for $\psi,\chi$ in the lowest Landau level, with the $c(\psi)$ of `Model.lean`.
- `isDynamics` in `Plane/Dynamics.lean` and `isDynamics_unique` in `Plane/DynamicsUnique.lean`: Theorem 3.1 (1), the dynamics exists for $|\lambda|\le1$ and every disorder $\varphi$, and it is unique.
- `sphereFlow_unique` in `Plane/SpectralFlow.lean`: the flow equation (3.8) has only one solution.
- `trace_commOp` in `Plane/CornerTrace.lean`: the integral over coherent states that gives $\operatorname{Tr}C=-i/(2\pi)$ in Proposition 4.2, for every height of the horizontal cut.
- `sec2_lll_geometry_and_v1_resolution`: the identities (2.1) to (2.4) for the kernels and functions, and Lemma 2.1 as an identity of integral kernels.
- `sec2_spherical_curvature_bounds`: the bounds (2.11) and (2.12) and the limit (2.13), for the explicit coefficients.
- `sec3_gaussian_filter_and_clustering_engine`: the holomorphic argument for Proposition 3.4 (3), and integrals of the Cauchy-Gaussian filter of Proposition 3.5.
- `sec4_bergman_chern_commutator_and_geometry`: the Gaussian integral of Proposition 4.2, and geometric estimates of Lemmas 4.1, 4.6 and 4.8.
- `sec5_shift_dilation_and_isometry_algebra`: the arithmetic of Lemma 5.1, and Lemma 5.2 for coherent states and for matrices.
- `sec5_gamma_cutoff_and_charge_integrals`: integrals of Propositions 5.4 and 5.5.

## What is not covered

- The lemmas, propositions and theorems of Sections 2 to 5 and of Appendices A to D as they are printed, except Propositions 3.3 to 3.5, which are the three parts of Theorem 1.1, and Proposition 5.3, which is part (1) of Theorem 1.3. The list above names what Lean proves of them, and the proofs of the main theorems contain further parts in the form that they need.
- Remark 1.5, the check with $k=3$ on finite spheres.
- Section 1.1 on earlier work and Section 7, the discussion.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
