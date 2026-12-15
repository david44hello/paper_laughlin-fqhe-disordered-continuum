# What to Read — `LaughlinFQHE` (`v1.00`)

This guide explains what is proved unconditionally in Lean 4, what enters through explicit typed interfaces (never custom axioms), and what falls outside the formalization scope.

## 1. Unconditional Theorems (`PROVED` from Lean's 3 Standard Axioms Alone)

Six headline declarations require zero non-Mathlib hypotheses and use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`sec2_lll_geometry_and_v1_resolution`** (`LLLGeometry.lean`):
   Planar Fock-Bargmann basis `ϕ_j`, Bergman kernel `Π(z, w)` phase-modulus factorization, Hermitian symmetry, diagonal density `1/(2π)`, `HasSum` Fock-Bargmann and coherent-state expansions, magnetic translation cocycle and coherent-shift laws, and Lemma 2.1 (`V₁` pair wedge expansion, unit norm, exact 2D Gaussian coherent-orbit resolution integral, translation invariance, and center-of-mass coordinate factorization).
2. **`sec2_spherical_curvature_bounds`** (`Curvature.lean`):
   Lemma 2.2(1) Le Cam binomial-to-Poisson coherent-state bound (`|z|^2 / √(2q)`), Lemma 2.2(2) spherical-to-planar `V₁` pair-vector bound (`2 b^2 / q`), Lemma 2.2(3) `SU(2)`-to-magnetic-translation matrix-element convergence, and the Lambert azimuthal area derivative identity.
3. **`sec3_gaussian_filter_and_clustering_engine`** (`GaussianFilter.lean`):
   Upper-half-plane Schwarz reflection and Liouville constancy (via Morera's theorem and Liouville's theorem), Cauchy-Gaussian filter Fubini integral bounds for both negative and positive spectral branches, inner logarithmic bound `2 log(2 S / b + 2)`, outer Gaussian tail bound `(α S^2)^{-1} exp(-α S^2)`, and exact clustering parameter optimization.
4. **`sec4_bergman_chern_commutator_and_geometry`** (`BergmanChern.lean`):
   Exact 3-point Bergman phase identity, step-shift integral, exact 4D Gaussian generating integral `I(λ) = 2 / (π (3 + 4 λ^2))`, derivative `I'(1/2) = -1/(2π)`, exact trace integral `bergmanChernTrace = -i/(2π)` and `+2π i * bergmanChernTrace = +1` (Proposition 4.2), support, distance, and ramp estimates from Lemmas 4.1, 4.6, and 4.8, and the uniform 2D corner lattice sum bound.
5. **`sec5_shift_dilation_and_isometry_algebra`** (`ShiftDilation.lean`):
   Lemma 5.1 binomial ratio and maximal `L_z` arithmetic formula, Lemma 5.2(1) `O(R^{-2})` shift-to-magnetic-translation coherent-state approximation bound (proved via exact second and fourth centered Poisson moments and a fourth-moment tail bound outside the half-mean window with explicit witness `C = 400`, yielding the same `O(R^{-2})` statement as the paper's logarithmic-window Chernoff route), and Lemma 5.2(2) exact finite-dimensional isometric dilation, auxiliary cancellation, and skew-adjoint block matrix exponential `exp(G)(0 ⊕ f) = J f ⊕ 0`.
6. **`sec5_gamma_cutoff_and_charge_integrals`** (`QuasiholeIntegrals.lean`):
   Proposition 5.4 smooth cutoff integration-by-parts identity and density normalization `∫ g_R = 1`, azimuthal coherent-state projector average, radial weight integral bound `≤ 12/R^{3/2}`, and Proposition 5.5 polar integral bound `≤ 8π/(11 R)`.

## 2. Conditional Macroscopic Deductions (`PROVED GIVEN` Explicit Typed Interfaces)

The paper builds the infinite-volume planar phase from finite-sphere spectral-gap and coercivity theorems of OpenAI (2026a, 2026b) together with infinite-dimensional CAR-algebra, Lieb-Robinson, and unbounded GNS operator-theory constructions that are not currently in Mathlib. Each macroscopic theorem is therefore stated as a deduction from an explicit, transparent Lean `structure` in `Core.lean` (zero custom axioms), paired directly with an abstract `Nonempty` consistency witness (e.g., zero-variance or singleton test data proving logical consistency of the interface types, not a physical Laughlin-state construction):

- **`thm1_planar_limit_gap_purity_clustering`** (`PlanarLimit.lean`, given `SphericalPlanarLimitSystem`):
  Takes the shell-summed northern comparison step (internal reduction of OpenAI (2026b, Lemma 5.4)), finite-sphere `SU(2)` filling `N/(3N-2)`, spectral-flow norm convergence, integrated finite-sphere neutral/Fock GNS gaps (internal reductions of OpenAI (2026a, 2026b)), and the Hastings-Koma spectral/Lieb-Robinson decomposition. Proves full-sequence convergence on rapidly local observables with `O(1/N)` rate, exact diagonal `ϕ_0` filling `1/3`, perturbed full-sequence convergence, uniform neutral (`≥ 1/50`, clean `≥ 1/25`) and Fock (`≥ 3g/4`) GNS gaps, an abstract GNS cyclicity purity criterion on a self-adjoint test family (via unconditional Schwarz reflection + Liouville), and uniform super-polynomial bulk clustering (via unconditional `GaussianFilter`).
- **`thm2_hall_conductance_plateau`** (`HallPlateau.lean`, given `ContinuumKuboSystem`):
  Takes finite-box cancellation, staggered-box two-corner decomposition, compact-disorder remote-corner localization, origin cutoff convergence, clean 1-RDM Bergman Chern evaluation `(1/3) * bergmanChernTrace`, and the double-cutoff `4L^2` ramp-averaging identity with uniform 4-corner lattice bounds as inputs. Proves algebraic GNS filter identities (Proposition 4.5(1)–(2)), exact disorder plateau constancy `σ_H(ω_{λ,φ}) = σ_H(ω_0)`, exact ramp cancellation `ω_0([K_1, K_2]) = 0` derived from the input ramp-averaging identity, and `σ_H(ω_{λ,φ}) = 1/3` (using unconditional Proposition 4.2).
- **`thm3_quasihole_screening_and_fractional_charge`** (`QuasiholeCharge.lean`, given `QuasiholeSystem`):
  Takes single-flux pinning recursion, north-flipped pinning transport (Appendix A, Lemma A.2(1)), shift-to-magnetic-translation comparison, dyadic core-and-shell decompositions, annulus comparison, single-flux smoothed number decomposition (with `termII` leading `-1/3` and `termI` bounded by the radial weight integral from Lemma A.2(2) / OpenAI (2026b, Prop. 4.4)), and the disorder-flow polar integral bound. Proves inductive `O(R^{-2})` clean and disordered screening (slot and rapidly local), `O(R^{-1/2})` clean excess charge, explicit `O(R^{-1})` disorder invariance, exact quantized limit `ΔQ^{(k)} = -k/3` (`-1/3` for `k = 1`), and the Remark 1.5 `k = 3` check.
- **`thm4_grand_canonical_incompressibility`** (`Incompressibility.lean`, given `GrandCanonicalFockSystem`):
  Takes the integrated full-Fock-space coercive sector lower bound (paper Eq. (6.2), from OpenAI (2026b, Props. 7.4, 8.1 and Eq. (8.10))), uniform `N`-sector gap `≥ 1/50` (OpenAI (2026b, Theorem 1.1)), and GNS gap transfer. Proves the open plateau `0 < (1/4)μ_0 ≤ μ_- < μ_+`, uniform sector energy separation `≥ (3/4)a|n-N|`, bulk charge gap `Δ_c ≥ (3/2)a > 0`, unique `N`-sector grand-canonical ground state with gap `Δ_GC(μ') > 0`, exact affine finite-volume pressure increments, explicit uniform convergence error `(3a/4)/(6π(N-1))` to `(1/(6π))(μ' - μ_0)`, exact `HasDerivAt` bulk density `1/(6π)` and compressibility `κ = 0`, and the infinite-volume GNS plateau.

## 3. Scope Boundaries: Interface Inputs vs. Omitted Results

### Inputs Carried in the Typed Interfaces (`Core.lean`)
- Finite-sphere spectral-gap, coercivity, and shell-summed comparison estimates imported from OpenAI (2026a, 2026b) and their internal paper reductions (e.g., Eq. (6.2), Lemma A.2 bounds, single-flux `termII` leading `-1/3`, and the double-cutoff `4L^2` ramp-averaging identity);
- Abstract infinite-dimensional CAR/GNS/Kubo/Lieb-Robinson operator-algebraic fields packaged in `SphericalPlanarLimitSystem`, `ContinuumKuboSystem`, `QuasiholeSystem`, and `GrandCanonicalFockSystem`.

### Results Outside the Formal Types (Omitted)
- Ordered static adiabatic linear-response limit equivalence of Proposition 4.5(3);
- Operator trace identification of `Tr_{H_LLL}(C_{(0,0)})` with the 4D trace integral `bergmanChernTrace` (beyond the exact 4D Gaussian integral evaluation in `BergmanChern.lean`);
- `L_z` maximality on antisymmetric polynomial spaces (beyond the arithmetic formula in `ShiftDilation.lean`);
- Weak-* density extension from rapidly local observables to all of `A_LLL` and full 1-RDM irreducibility beyond the diagonal `ϕ_0` occupancy `1/3`;
- Explicit construction of the finite-sphere Hamiltonians, CAR C*-algebras, and spectral-flow unitaries of OpenAI (2026a, 2026b).
