/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Plane.CutoffExists
public import LaughlinFQHE.Plane.FockModel
public import LaughlinFQHE.Plane.Main12
public import LaughlinFQHE.Plane.Main13
public import LaughlinFQHE.Plane.Theorem14

/-!
# Theorems 1.1 to 1.4

The main theorems of the paper with their printed numbers. Hypotheses that come from other papers are named:
`StabilityInput`, `NorthernInput` and, for Theorem 1.3 only, `PinningInput`. They speak about finite spheres.
-/

@[expose] public section

namespace LaughlinFQHE

open Filter Matrix Sphere Plane

/-! ## 1. The choices in front of the theorems exist -/

/-- There is a cutoff `η` as in (B.1): smooth, nonnegative, supported in `(-2, 2)`, positive on `[-1, 1]`. -/
theorem exists_cutoff : ∃ η : ℝ → ℝ, IsCutoff η :=
  Plane.exists_isCutoff

/-- There is a C*-algebra with fermion modes on the slots `Λ_∞`, a vacuum state and gauge automorphisms. -/
theorem exists_fermions : ∃ (𝔅 : Type) (_ : CStarAlgebra 𝔅), Nonempty (SlotFermions 𝔅) :=
  Plane.exists_slotFermions

/-! ## 2. The main theorems -/

/-- **Theorem 1.1.** The clean limit state, the disordered limit states and the spectral flow, purity, gaps on the
neutral and on the whole algebra, and clustering of rapidly local observables faster than every power, uniform in
`|λ| ≤ λ_*` and in the disorder.
For every realization `F` of the slot fermions and every cutoff `η`, given `StabilityInput` and `NorthernInput`. The
constants `λ_*`, `N_*`, `μ₀` are those of the input, fixed before `λ`, `φ` and `N`, and `a = min(μ₀, [2(1 + C_num)]⁻¹)`. -/
theorem theorem_1_1 {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)
    {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem) :
    F.Theorem11 η lamStar NStar mu0 (coercivity mu0 Cnum) :=
  F.theorem11 hη hS hN

/-- **Theorem 1.2.** The Hall observable is well defined, neutral, Hermitian and rapidly local. Its expectation is the linear
response (4.11) and equals `1/3`, for `|λ| ≤ λ_*`, every disorder and every filter with `Δ = 1/50`. Given `StabilityInput` and
`NorthernInput`, for every realization `F` of the slot fermions and every cutoff `η`. -/
theorem theorem_1_2 {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)
    {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem) :
    F.Theorem12 η lamStar NStar :=
  F.theorem12 hη hS hN

/-- **Theorem 1.3.** For every `k ≥ 1` the `k`-quasihole states of the spheres converge to a pure ground state of energy zero
with excess charge `-k/3`. It is screened at the rate `R⁻²`, and so are its images under the spectral flows, for `|λ| ≤ λ_*`,
with constants that depend neither on `λ` nor on the disorder. Given `StabilityInput`, `NorthernInput` and `PinningInput`, for
every realization `F` of the slot fermions and every cutoff `η`. -/
theorem theorem_1_3 {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)
    {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem)
    {qPin : ℕ} {gammaPin : ℝ} (hP : PinningInput qPin gammaPin) :
    F.Theorem13 η lamStar NStar :=
  F.theorem13 hη hS hN hP

/-- **Theorem 1.4 (1) and (2)**, for finite spheres and their limit, given `StabilityInput`, for every disorder and
`|λ| ≤ λ_*`. With `a = min(μ₀, [2(1 + C_num)]⁻¹)`, `μ_± = μ₀ ± (3/4) a` and `q = 3(N - 1)`:

* `0 < μ₀/4 ≤ μ_- < μ_+`;
* for `N ≥ N_*`: the linear sector penalty for `0 ≤ n ≤ q + 1`, the charge gap `Δ_c ≥ (3/2) a > 0`, and one unit vector `Ω`,
  the ground state of `H_q(λ, φ)` with `N` particles, which for every `μ ∈ (μ_-, μ_+)` is the unique ground state of
  `H_q(λ, φ) - μ 𝒩` on all of `F_q`, with gap at least `min(1/50, (3/4) a - |μ - μ₀|) > 0`. At `λ = 0` it has the
  energy 0, so it is the Laughlin vector;
* for `N ≥ N_*` and `μ ∈ (μ_-, μ_+)` the pressure increment is `N / (6π(N-1)) (μ - μ₀)`. It converges uniformly on
  `(μ_-, μ_+)` to `Δp(μ) = (μ - μ₀) / (6π)`. There the bulk density `∂Δp/∂μ` is `1/(6π)` and the compressibility `∂ρ̄/∂μ` is
  `0`, both as existing derivatives. -/
theorem theorem_1_4_spheres {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)
    {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) :
    let a := coercivity mu0 Cnum
    let muMinus := mu0 - 3 / 4 * a
    let muPlus := mu0 + 3 / 4 * a
    (0 < 1 / 4 * mu0 ∧ 1 / 4 * mu0 ≤ muMinus ∧ muMinus < muPlus) ∧
    (∀ N, NStar ≤ N →
      (∀ n : ℕ, n ≤ laughlinFlux N + 1 →
        3 / 4 * a * |(n : ℝ) - N| ≤ sectorEnergy (perturbed (laughlinFlux N) lam φ) n -
            sectorEnergy (perturbed (laughlinFlux N) lam φ) N - mu0 * ((n : ℝ) - N)) ∧
      (3 / 2 * a ≤ chargeGap N lam φ ∧ 0 < 3 / 2 * a) ∧
      ∃ Ω : FockVec (laughlinFlux N),
        IsSectorGround (perturbed (laughlinFlux N) lam φ) N (1 / 50) Ω ∧
        (lam = 0 → hamiltonian (laughlinFlux N) *ᵥ Ω = 0) ∧
        ∀ mu ∈ Set.Ioo muMinus muPlus,
          0 < min (1 / 50) (3 / 4 * a - |mu - mu0|) ∧
          IsFockGround (grandCanonical (laughlinFlux N) lam φ mu) (min (1 / 50) (3 / 4 * a - |mu - mu0|)) Ω) ∧
    (∀ N, NStar ≤ N → ∀ mu ∈ Set.Ioo muMinus muPlus,
      pressure N mu lam φ - pressure N mu0 lam φ = (N : ℝ) / (6 * Real.pi * ((N : ℝ) - 1)) * (mu - mu0)) ∧
    TendstoUniformlyOn (fun (N : ℕ) (mu : ℝ) => pressure N mu lam φ - pressure N mu0 lam φ)
      (pressureIncrement mu0 lam φ) atTop (Set.Ioo muMinus muPlus) ∧
    ∀ mu ∈ Set.Ioo muMinus muPlus,
      pressureIncrement mu0 lam φ mu = 1 / (6 * Real.pi) * (mu - mu0) ∧
      DifferentiableAt ℝ (pressureIncrement mu0 lam φ) mu ∧ bulkDensity mu0 lam φ mu = 1 / (6 * Real.pi) ∧
      DifferentiableAt ℝ (bulkDensity mu0 lam φ) mu ∧ compressibility mu0 lam φ mu = 0 :=
  Sphere.thm1_4_finite_volume hS hφ hlam

/-- **Theorem 1.4 (3)**, for the infinite plane: for every `μ'` with `|μ' - μ₀| < (3/4) a` the limit states of
Theorem 1.1 are pure gapped ground states of the grand-canonical dynamics on the whole algebra `A_LLL`, with gap at least
`min(1/50, (3/4) a - |μ' - μ₀|) > 0`. The states do not depend on `μ'`. Given `StabilityInput` and `NorthernInput`, for
every realization `F` of the slot fermions and every cutoff `η`. -/
theorem theorem_1_4_plane {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)
    {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem) :
    F.Theorem14Plateau η lamStar NStar mu0 (coercivity mu0 Cnum) :=
  F.theorem14_plateau hη hS hN

end LaughlinFQHE
