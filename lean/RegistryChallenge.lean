/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# The one-third Laughlin phase in disordered continua: Theorems 1.1 to 1.4

Finite spheres, the infinite plane, and the main theorems of the paper. Three results of others about finite spheres are
hypotheses with names: `StabilityInput`, `NorthernInput` and `PinningInput`. Everything else is proved in the library.

Definitions: `LaughlinFQHE/Defs/Model.lean`, word for word. Theorems: `LaughlinFQHE/Paper/Theorems.lean` with open proofs.
`RegistrySolution.lean` imports the library, which proves them under the same names.
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators
open MeasureTheory

/-! ## 1. Functions of the planar lowest Landau level -/
/-- Orthonormal planar Fock-Bargmann basis function `ϕ_j(z)` in symmetric gauge (`ℓ_B = 1`, `B = 1`, Eq. (2.1)). -/
noncomputable def fockBargmann (j : ℕ) (z : ℂ) : ℂ :=
  (z ^ j) / (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ) *
    Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ))

/-- Orthogonal planar LLL Bergman projector kernel `Π(z, w)` (Eq. (2.2)). -/
noncomputable def bergmanKernel (z w : ℂ) : ℂ := (1 / (2 * Real.pi : ℂ)) *
    Complex.exp (-((((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) - 2 * z * starRingEnd ℂ w) / 4))

/-- Normalized planar LLL coherent state `k_w^{(∞)}(z) = √(2π) Π(z, w)` (Eq. (2.2)). -/
noncomputable def coherentState (w z : ℂ) : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) * bergmanKernel z w

/-- Magnetic translation unitary `(W_a ψ)(z) = exp((z ā - z̄ a)/4) ψ(z - a)` (Eq. (2.3)). -/
noncomputable def magTrans (a : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((z * starRingEnd ℂ a - starRingEnd ℂ z * a) / 4) * ψ (z - a)

end LaughlinFQHE

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate ComplexOrder Topology
open MeasureTheory Filter

/-! ## 2. Fock space and the `V₁` Hamiltonian -/
/-- The one-particle orbitals `e_0, ..., e_q` of the lowest Landau level `U_q = Sym^q(ℂ²)`. -/
abbrev Orbital (q : ℕ) := Fin (q + 1)

/-- The occupation basis of the Fock space `F_q = ⨁ ⋀ⁿ U_q`: the set `{i₁ < ... < iₙ}` stands for `e_{i₁} ∧ ... ∧ e_{iₙ}`. -/
abbrev Occ (q : ℕ) := Finset (Orbital q)

/-- Vectors of the Fock space `F_q`, by their coordinates in the occupation basis. -/
abbrev FockVec (q : ℕ) := Occ q → ℂ

/-- Operators on the Fock space `F_q`, by their matrices in the occupation basis. -/
abbrev FockOp (q : ℕ) := Matrix (Occ q) (Occ q) ℂ

/-- The annihilation operator `c_j`: it removes `e_j`, with the sign `(-1)^(number of occupied orbitals below j)`. -/
def annihilate (q : ℕ) (j : Orbital q) : FockOp q := fun S T =>
  if j ∈ T ∧ S = T.erase j then (-1 : ℂ) ^ (T.filter (fun i => i < j)).card else 0

/-- The number operator `𝒩`. -/
def number (q : ℕ) : FockOp q := Matrix.diagonal fun S => (S.card : ℂ)

/-- The coefficient of `e_i ∧ e_j` (`i < j`) in the normalized `V₁` pair vector `v_p`, where `i + j = p + 1 = b`:
`(j - i) (binom(q,i) binom(q,j) / Z)^{1/2}` with `Z = b (2q - b) binom(2q,b) / (2 (2q - 1))`, for `1 ≤ b ≤ 2q - 1`
([OAI26b, (2.5)]). -/
noncomputable def pairCoeff (q p : ℕ) (i j : Orbital q) : ℝ := if i.val + j.val = p + 1 then
    ((j.val : ℝ) - (i.val : ℝ)) * Real.sqrt ((q.choose i.val : ℝ) * (q.choose j.val : ℝ) /
        (((p : ℝ) + 1) * (2 * (q : ℝ) - ((p : ℝ) + 1)) / (2 * (2 * (q : ℝ) - 1)) *
          ((2 * q).choose (p + 1) : ℝ)))
  else 0

/-- The pair annihilator `B(v_p) = ∑_{i<j} v_p(i,j) c_j c_i`. -/
noncomputable def pairAnnihilate (q p : ℕ) : FockOp q := ∑ i : Orbital q, ∑ j : Orbital q,
    if i < j then (pairCoeff q p i j : ℂ) • (annihilate q j * annihilate q i) else 0

/-- Haldane's `V₁` pair Hamiltonian `H_q = ∑_{p=0}^{2q-2} B(v_p)* B(v_p)` on all of `F_q`, with coefficient one for each
unordered pair of particles ([OAI26b, (2.6)]). -/
noncomputable def hamiltonian (q : ℕ) : FockOp q :=
  ∑ p ∈ Finset.range (2 * q - 1), (pairAnnihilate q p)ᴴ * pairAnnihilate q p

/-! ## 3. Disorder, projected to the lowest Landau level -/
/-- The normalized orbital `e_j` of the sphere `S_q`, `q ≥ 1`, on the Lambert chart, the open disk of radius `√(2q)` with the
Lebesgue measure (`d²z = dA`, equation (2.8)). With `m = |z|²/2` its absolute square is `(q+1)/(2πq)` times the binomial
weight `binom(q,j) (m/q)^j (1-m/q)^(q-j)`. -/
noncomputable def orbitalFn (q : ℕ) (j : Orbital q) (z : ℂ) : ℂ :=
  ((Real.sqrt (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) * (q.choose j.val : ℝ)) *
      Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (q - j.val) : ℝ) : ℂ) *
    (z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ j.val

/-- The Toeplitz operator `T_q(φ) = Π_q M_φ Π_q` on `U_q`: its matrix in the orbital basis, `⟨e_i, φ e_j⟩`, as an integral
over the Lambert chart, for `q ≥ 1` and a bounded Borel function `φ`. -/
noncomputable def toeplitz (q : ℕ) (φ : ℂ → ℝ) : Matrix (Orbital q) (Orbital q) ℂ := fun i j =>
  ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))), conj (orbitalFn q i z) * (φ z : ℂ) * orbitalFn q j z

/-- The second quantization `dΓ(T) = ∑_{i,j} T_{ij} c_i* c_j` of a one-particle operator. -/
def secondQuant (q : ℕ) (T : Matrix (Orbital q) (Orbital q) ℂ) : FockOp q :=
  ∑ i : Orbital q, ∑ j : Orbital q, T i j • ((annihilate q i)ᴴ * annihilate q j)

/-- The perturbed Hamiltonian `H_q(λ, φ) = H_q + λ dΓ(T_q(φ))` on `F_q`. -/
noncomputable def perturbed (q : ℕ) (lam : ℝ) (φ : ℂ → ℝ) : FockOp q :=
  hamiltonian q + (lam : ℂ) • secondQuant q (toeplitz q φ)

/-- The disorder potentials of the paper: Borel functions with values in `[-1, 1]`. -/
def IsDisorder (φ : ℂ → ℝ) : Prop := Measurable φ ∧ ∀ z, |φ z| ≤ 1

/-! ## 4. Spectra, sector energies, ground states -/
/-- `ψ` lies in the `n`-particle sector `⋀ⁿ U_q`. -/
def InSector {q : ℕ} (n : ℕ) (ψ : FockVec q) : Prop := ∀ S : Occ q, S.card ≠ n → ψ S = 0

/-- The real eigenvalues of `A` on the Fock space. For the self-adjoint operators of this file this is the spectrum. -/
def spec {q : ℕ} (A : FockOp q) : Set ℝ := {e : ℝ | ∃ ψ : FockVec q, ψ ≠ 0 ∧ A *ᵥ ψ = (e : ℂ) • ψ}

/-- The real eigenvalues of `A` with an eigenvector in the `n`-particle sector. -/
def sectorSpec {q : ℕ} (A : FockOp q) (n : ℕ) : Set ℝ :=
  {e : ℝ | ∃ ψ : FockVec q, ψ ≠ 0 ∧ InSector n ψ ∧ A *ᵥ ψ = (e : ℂ) • ψ}

/-- The ground-state energy `E₀⁽ⁿ⁾ = inf Spec(A|_{⋀ⁿ U_q})` of the `n`-particle sector. It is used only for `0 ≤ n ≤ q + 1`,
where the sector is not zero. -/
noncomputable def sectorEnergy {q : ℕ} (A : FockOp q) (n : ℕ) : ℝ := sInf (sectorSpec A n)

/-- On the `n`-particle sector, the unit vector `Ω` spans the eigenspace of the lowest eigenvalue `E₀⁽ⁿ⁾` of `A`, and every
other eigenvalue there is at least `E₀⁽ⁿ⁾ + Δ`. For `Δ > 0` this says that the two lowest eigenvalues, counted with
multiplicity, satisfy `E₁ - E₀ ≥ Δ`. -/
def IsSectorGround {q : ℕ} (A : FockOp q) (n : ℕ) (Δ : ℝ) (Ω : FockVec q) : Prop :=
  star Ω ⬝ᵥ Ω = 1 ∧ InSector n Ω ∧ A *ᵥ Ω = (sectorEnergy A n : ℂ) • Ω ∧
    (∀ ψ : FockVec q, InSector n ψ → A *ᵥ ψ = (sectorEnergy A n : ℂ) • ψ → ∃ c : ℂ, ψ = c • Ω) ∧
    ∀ e ∈ sectorSpec A n, e ≠ sectorEnergy A n → sectorEnergy A n + Δ ≤ e

/-- `Ω` is the unique ground state of `A` on all of `F_q`, up to a factor, with energy `inf Spec(A)`, and every other
eigenvalue is at least `inf Spec(A) + Δ`. -/
def IsFockGround {q : ℕ} (A : FockOp q) (Δ : ℝ) (Ω : FockVec q) : Prop :=
  star Ω ⬝ᵥ Ω = 1 ∧ A *ᵥ Ω = ((sInf (spec A) : ℝ) : ℂ) • Ω ∧
    (∀ ψ : FockVec q, A *ᵥ ψ = ((sInf (spec A) : ℝ) : ℂ) • ψ → ∃ c : ℂ, ψ = c • Ω) ∧
    ∀ e ∈ spec A, e ≠ sInf (spec A) → sInf (spec A) + Δ ≤ e

/-! ## 5. Grand-canonical quantities at the Laughlin flux -/
/-- The flux `q = 3(N - 1)` of the Laughlin state with `N` particles. -/
def laughlinFlux (N : ℕ) : ℕ := 3 * (N - 1)

/-- The grand-canonical Hamiltonian `K_q(λ, φ, μ) = H_q(λ, φ) - μ 𝒩`. -/
noncomputable def grandCanonical (q : ℕ) (lam : ℝ) (φ : ℂ → ℝ) (mu : ℝ) : FockOp q :=
  perturbed q lam φ - (mu : ℂ) • number q

/-- The bulk charge gap `Δ_c = E₀⁽ᴺ⁺¹⁾ + E₀⁽ᴺ⁻¹⁾ - 2 E₀⁽ᴺ⁾` at flux `q = 3(N - 1)`, for `N ≥ 2`. -/
noncomputable def chargeGap (N : ℕ) (lam : ℝ) (φ : ℂ → ℝ) : ℝ :=
  sectorEnergy (perturbed (laughlinFlux N) lam φ) (N + 1) +
    sectorEnergy (perturbed (laughlinFlux N) lam φ) (N - 1) -
    2 * sectorEnergy (perturbed (laughlinFlux N) lam φ) N

/-- The finite-volume pressure `p_N(μ, λ, φ) = -(1/(2πq)) inf Spec(H_q(λ, φ) - μ 𝒩)`, `q = 3(N - 1)`, `N ≥ 2`. -/
noncomputable def pressure (N : ℕ) (mu lam : ℝ) (φ : ℂ → ℝ) : ℝ := -(1 / (2 * Real.pi * (laughlinFlux N : ℝ))) *
    sInf (spec (grandCanonical (laughlinFlux N) lam φ mu))

/-- The thermodynamic pressure increment `Δp(μ) = lim_N (p_N(μ) - p_N(μ₀))`. By Theorem 1.4 the limit exists for
`μ ∈ (μ_-, μ_+)`. -/
noncomputable def pressureIncrement (mu0 lam : ℝ) (φ : ℂ → ℝ) (mu : ℝ) : ℝ :=
  limUnder atTop fun N : ℕ => pressure N mu lam φ - pressure N mu0 lam φ

/-- The bulk particle density `ρ̄(μ) = ∂Δp/∂μ`. By Theorem 1.4 the derivative exists for `μ ∈ (μ_-, μ_+)`. -/
noncomputable def bulkDensity (mu0 lam : ℝ) (φ : ℂ → ℝ) (mu : ℝ) : ℝ := deriv (pressureIncrement mu0 lam φ) mu

/-- The bulk compressibility `κ(μ) = ∂ρ̄/∂μ`. By Theorem 1.4 the derivative exists for `μ ∈ (μ_-, μ_+)`. -/
noncomputable def compressibility (mu0 lam : ℝ) (φ : ℂ → ℝ) (mu : ℝ) : ℝ := deriv (bulkDensity mu0 lam φ) mu

/-! ## 6. The cited input: uniform stability of the spherical Laughlin gap [OAI26b] -/
/-- `|N - 𝒩|`. -/
def absDeficit (q N : ℕ) : FockOp q := Matrix.diagonal fun S => ((|(N : ℝ) - (S.card : ℝ)| : ℝ) : ℂ)

/-- The coercive Fock Hamiltonian `G_q = H_q + μ₀ (N - 𝒩)` of [OAI26b, (7.20) and (8.1)]. -/
noncomputable def coercive (q N : ℕ) (mu0 : ℝ) : FockOp q :=
  hamiltonian q + (mu0 : ℂ) • ((N : ℂ) • (1 : FockOp q) - number q)

/-- The coercivity constant `a = min(μ₀, [2(1 + C_num)]⁻¹)`. -/
noncomputable def coercivity (mu0 Cnum : ℝ) : ℝ := min mu0 (2 * (1 + Cnum))⁻¹

/-- The results of [OAI26a] and [OAI26b] on the spheres that Theorems 1.1 to 1.4 use, for the constants
`λ_*, N_*, μ₀, C_num, C₁` of [OAI26b] and all `N ≥ N_*`. They are cited and not proved here.

* `clean_gap`: [OAI26b, Lemma 2.1 and (2.10)], from [OAI26a, Corollary 1.2]. At `q = 3(N - 1)` the kernel of `H_q` in the
  `N`-particle sector is spanned by one vector, the Laughlin vector, and `H_q ≥ 1/25` on its orthogonal complement there.
* `number_control`: [OAI26b, Proposition 7.4], the first inequality of (7.21), with the constant
  `a = min(μ₀, [2(1 + C_num)]⁻¹)` of its proof.
* `transport`: [OAI26b, Section 8.2], formula (8.10) and `C₁ λ_* ≤ 1/4`. For every disorder `φ` and `|s| ≤ λ_*`, along a path
  `U(s)` of number-preserving unitaries that starts at the identity, the derivative of `U(s)* H_s U(s) - E₀(s)` lies between
  `-C₁ G_q` and `C₁ G_q`, where `H_s = H_q + s dΓ(T_q(φ))` and `E₀(s)` is its ground-state energy with `N` particles. -/
structure StabilityInput (lamStar : ℝ) (NStar : ℕ) (mu0 Cnum C1 : ℝ) : Prop where
  lamStar_pos : 0 < lamStar
  lamStar_le_one : lamStar ≤ 1
  two_le_NStar : 2 ≤ NStar
  mu0_pos : 0 < mu0
  Cnum_nonneg : 0 ≤ Cnum
  C1_nonneg : 0 ≤ C1
  C1_mul_lamStar : C1 * lamStar ≤ 1 / 4
  clean_gap : ∀ N, NStar ≤ N → ∃ Ω : FockVec (laughlinFlux N),
    star Ω ⬝ᵥ Ω = 1 ∧ InSector N Ω ∧ hamiltonian (laughlinFlux N) *ᵥ Ω = 0 ∧
      ∀ ψ : FockVec (laughlinFlux N), InSector N ψ → star Ω ⬝ᵥ ψ = 0 →
        1 / 25 * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (hamiltonian (laughlinFlux N) *ᵥ ψ)).re
  number_control : ∀ N, NStar ≤ N → (coercive (laughlinFlux N) N mu0 - (coercivity mu0 Cnum : ℂ) •
      (hamiltonian (laughlinFlux N) + absDeficit (laughlinFlux N) N)).PosSemidef
  transport : ∀ N, NStar ≤ N → ∀ φ, IsDisorder φ → ∃ U D : ℝ → FockOp (laughlinFlux N), U 0 = 1 ∧
      ∀ s ∈ Set.Icc (-lamStar) lamStar,
        (U s)ᴴ * U s = 1 ∧ U s * number (laughlinFlux N) = number (laughlinFlux N) * U s ∧
        (∀ S T, HasDerivWithinAt (fun t : ℝ => ((U t)ᴴ * perturbed (laughlinFlux N) t φ * U t -
            ((sectorEnergy (perturbed (laughlinFlux N) t φ) N : ℝ) : ℂ) •
              (1 : FockOp (laughlinFlux N))) S T) (D s S T) (Set.Icc (-lamStar) lamStar) s) ∧
        ((C1 : ℂ) • coercive (laughlinFlux N) N mu0 - D s).PosSemidef ∧
        (D s + (C1 : ℂ) • coercive (laughlinFlux N) N mu0).PosSemidef

/-! ## 7. The cited input of Theorem 1.3: the gap along the pinning path [OAI26b, Lemma 4.1] -/
/-- The pinning weight `g_{q,1}(j) = (1/2) log((q - j) / q)` of (4.1), for `0 ≤ j ≤ q - 1`. -/
noncomputable def pinWeight (q j : ℕ) : ℝ := 1 / 2 * Real.log (((q : ℝ) - (j : ℝ)) / (q : ℝ))

/-- The square of the norm of the weighted row with `i + j = p + 1`, the denominator in (4.4). -/
noncomputable def pinNormSq (q : ℕ) (s : ℝ) (p : ℕ) : ℝ :=
  ∑ i : Orbital (q - 1), ∑ j : Orbital (q - 1), if i < j then
    (pairCoeff (q - 1) p i j) ^ 2 * Real.exp (-2 * s * (pinWeight q i.val + pinWeight q j.val)) else 0

/-- The normalized pair annihilator `B_{q,1,b}(s)` of (4.4), `b = p + 1`, on `F_{q-1}`. -/
noncomputable def pinAnnihilate (q : ℕ) (s : ℝ) (p : ℕ) : FockOp (q - 1) :=
  ∑ i : Orbital (q - 1), ∑ j : Orbital (q - 1), if i < j then
    ((pairCoeff (q - 1) p i j * Real.exp (-s * (pinWeight q i.val + pinWeight q j.val)) /
      Real.sqrt (pinNormSq q s p) : ℝ) : ℂ) • (annihilate (q - 1) j * annihilate (q - 1) i) else 0

/-- `H_{q,1}(s) = ∑_b B_{q,1,b}(s)* B_{q,1,b}(s)`, `1 ≤ b ≤ 2(q - 1) - 1`. -/
noncomputable def pinHamiltonian (q : ℕ) (s : ℝ) : FockOp (q - 1) :=
  ∑ p ∈ Finset.range (2 * (q - 1) - 1), (pinAnnihilate q s p)ᴴ * pinAnnihilate q s p

/-- [OAI26b, Lemma 4.1] for `d = 1`: `H_{q,1}(s) ≥ γ_pin (1 - P_{q,1}(s))` on the entire Fock space `F_{q-1}`, for `q ≥ q_pin`
and `0 ≤ s ≤ 1`, where `P_{q,1}(s)` is the orthogonal projection onto the kernel. -/
structure PinningInput (qPin : ℕ) (gammaPin : ℝ) : Prop where
  two_le_qPin : 2 ≤ qPin
  gammaPin_pos : 0 < gammaPin
  gap : ∀ q, qPin ≤ q → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ψ : FockVec (q - 1),
    (∀ χ : FockVec (q - 1), pinHamiltonian q s *ᵥ χ = 0 → star χ ⬝ᵥ ψ = 0) →
      gammaPin * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (pinHamiltonian q s *ᵥ ψ)).re

end LaughlinFQHE.Sphere

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal Topology Matrix
open MeasureTheory Filter

/-! ## 8. The planar Parseval frame of Appendix B: windows, slots, atoms -/
/-- The cutoff `η` of (B.1): smooth, nonnegative, compactly supported in `(-2, 2)`, positive on `[-1, 1]`. -/
structure IsCutoff (η : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) η
  nonneg : ∀ t, 0 ≤ η t
  support : tsupport η ⊆ Set.Ioo (-2) 2
  pos : ∀ t, |t| ≤ 1 → 0 < η t

/-- The window `ξ_k(j) = η(√(1+j) - k) / (∑_{k' ≥ 1} η(√(1+j) - k')²)^{1/2}` of (B.1). For a cutoff `η` the sum is finite
and positive. -/
noncomputable def window (η : ℝ → ℝ) (k j : ℕ) : ℝ := η (Real.sqrt (1 + (j : ℝ)) - k) /
    Real.sqrt (∑' i : ℕ, η (Real.sqrt (1 + (j : ℝ)) - ((i : ℝ) + 1)) ^ 2)

/-- The slots `Λ_∞ = {(k, ℓ) : k ≥ 1, 0 ≤ ℓ < L_k}`, `L_k = 16 (k + 1)`. The first entry is `k - 1`. -/
abbrev Slot := Σ i : ℕ, Fin (16 * (i + 2))

/-- The window number `k ≥ 1` of a slot. -/
def Slot.num (x : Slot) : ℕ := x.1 + 1

/-- The Fourier length `L_k = 16 (k + 1)`. -/
def Slot.len (x : Slot) : ℕ := 16 * (x.1 + 2)

/-- The slot center `x_{kℓ} = √(2 m_k) e^{2πiℓ/L_k}`, `m_k = k² - 1`, of (B.2). -/
noncomputable def Slot.center (x : Slot) : ℂ := (Real.sqrt (2 * ((x.num : ℝ) ^ 2 - 1)) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (x.2.val : ℂ) / (x.len : ℂ))

/-- The coordinate `⟨ϕ_j, z_{kℓ}⟩ = L_k^{-1/2} ξ_k(j) e^{-2πijℓ/L_k}` of the frame atom of (B.2). -/
noncomputable def atomCoeff (η : ℝ → ℝ) (x : Slot) (j : ℕ) : ℂ :=
  (window η x.num j / Real.sqrt (x.len : ℝ) : ℝ) *
    Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (x.2.val : ℂ) / (x.len : ℂ)))

/-! ## 9. The lowest Landau level -/
/-- `ψ ∈ H_LLL`: `ψ(z) = f(z) e^{-|z|²/4}` with `f` entire, and `ψ ∈ L²(ℝ²)`. -/
def IsLLL (ψ : ℂ → ℂ) : Prop :=
  (∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z, ψ z = f z * Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ))) ∧ MemLp ψ 2 volume

/-- The inner product `⟨ψ, η⟩` for `ψ, η ∈ L²(ℝ²)`, conjugate-linear in the first slot. -/
noncomputable def braket (ψ η : ℂ → ℂ) : ℂ := ∫ z, conj (ψ z) * η z

/-- The frame atom `z_x^{(∞)} = ∑_j ⟨ϕ_j, z_x⟩ ϕ_j` of (B.2), for a cutoff `η` a finite sum. -/
noncomputable def atomFn (η : ℝ → ℝ) (x : Slot) (z : ℂ) : ℂ := ∑' j : ℕ, atomCoeff η x j * fockBargmann j z

/-! ## 10. Fermions on the slots -/
/-- A realization of the fermions on the slots `Λ_∞`: modes `a_x` with the canonical anticommutation relations in a
C*-algebra, the vacuum state (positive, normalized, `vac(A a_x) = 0`) and the gauge automorphisms `a_x ↦ e^{-iθ} a_x`. -/
structure SlotFermions (𝔅 : Type) [CStarAlgebra 𝔅] where
  a : Slot → 𝔅
  anti : ∀ x y, a x * a y + a y * a x = 0
  car : ∀ x y, a x * star (a y) + star (a y) * a x = if x = y then 1 else 0
  vac : 𝔅 →L[ℂ] ℂ
  vac_one : vac 1 = 1
  vac_nonneg : ∀ A, 0 ≤ (vac (star A * A)).re ∧ (vac (star A * A)).im = 0
  vac_annihilate : ∀ A x, vac (A * a x) = 0
  gauge : ℝ → 𝔅 ≃⋆ₐ[ℂ] 𝔅
  gauge_apply : ∀ θ x, gauge θ (a x) = Complex.exp (-(θ : ℂ) * Complex.I) • a x

/-! ## 11. States and gapped ground states of C*-algebras -/
/-- A state of a unital C*-algebra. -/
structure IsState {𝔄 : Type} [CStarAlgebra 𝔄] (ω : 𝔄 →L[ℂ] ℂ) : Prop where
  one : ω 1 = 1
  nonneg : ∀ A, 0 ≤ (ω (star A * A)).re ∧ (ω (star A * A)).im = 0

/-- A pure state: it is no proper mixture of two states. -/
def IsPure {𝔄 : Type} [CStarAlgebra 𝔄] (ω : 𝔄 →L[ℂ] ℂ) : Prop :=
  IsState ω ∧ ∀ (ω₁ ω₂ : 𝔄 →L[ℂ] ℂ) (s : ℝ), IsState ω₁ → IsState ω₂ → 0 < s → s < 1 →
    ω = (s : ℂ) • ω₁ + ((1 - s : ℝ) : ℂ) • ω₂ → ω₁ = ω

/-- A GNS representation of `ω`: a *-representation with a cyclic vector that gives `ω`. -/
structure GNSData {𝔄 : Type} [CStarAlgebra 𝔄] (ω : 𝔄 →L[ℂ] ℂ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  rep : 𝔄 →⋆ₐ[ℂ] (H →L[ℂ] H)
  vec : H
  cyclic : Dense (Set.range fun A => rep A vec)
  apply : ∀ A, ⟪vec, rep A vec⟫_ℂ = ω A

/-- For a one-parameter group `τ` and `Δ > 0`: `ω` is a state, and a ground state of `τ` with GNS gap at least `Δ`. In every
GNS representation the dynamics is implemented by a strongly continuous unitary group `U_t = e^{itG}` with
`U_t π(A) Ω = π(τ_t(A)) Ω`, and its generator satisfies `⟨ξ, G ξ⟩ ≥ Δ (‖ξ‖² - |⟨Ω, ξ⟩|²)` for every `ξ` in its domain. This
says that `G ≥ 0`, `ker G = ℂ Ω` and `G` has no spectrum in `(0, Δ)`. -/
def IsGappedGround {𝔄 : Type} [CStarAlgebra 𝔄] (ω : 𝔄 →L[ℂ] ℂ) (τ : ℝ → 𝔄 ≃⋆ₐ[ℂ] 𝔄)
    (Δ : ℝ) : Prop :=
  IsState ω ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : GNSData ω H), ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
    (∀ t A, U t (R.rep A R.vec) = R.rep (τ t A) R.vec) ∧ (∀ ξ, Continuous fun t => U t ξ) ∧
    ∀ ξ ζ : H, HasDerivAt (fun t => U t ξ) (Complex.I • ζ) 0 →
      (⟪ξ, ζ⟫_ℂ).im = 0 ∧ Δ * (‖ξ‖ ^ 2 - ‖⟪R.vec, ξ⟫_ℂ‖ ^ 2) ≤ (⟪ξ, ζ⟫_ℂ).re

/-! ## 12. Filter and spectral flow on the sphere, zero-energy spaces -/
/-- `F` is a smooth odd real filter with `F(ω) = -1/ω` for `|ω| ≥ Δ` and `F(ω) = 0` for `|ω| ≤ Δ/2`, and `W` is its real odd
time kernel with all moments, `∫ W(t) e^{iωt} dt = i F(ω)`: (3.5) and (3.6). -/
structure IsFilter (Δ : ℝ) (Fil W : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Fil
  odd : ∀ w, Fil (-w) = -Fil w
  tail : ∀ w, Δ ≤ |w| → Fil w = -(1 / w)
  core : ∀ w, |w| ≤ Δ / 2 → Fil w = 0
  moments : ∀ n : ℕ, Integrable fun t => |t| ^ n * W t
  kernel_odd : ∀ t, W (-t) = -W t
  transform : ∀ w : ℝ, ∫ t : ℝ, (W t : ℂ) * Complex.exp (Complex.I * (w * t : ℝ)) =
    Complex.I * (Fil w : ℂ)

/-- The Heisenberg evolution `e^{itH} M e^{-itH}`, `H = H_q(s, φ)`, on the Fock space of the sphere. -/
noncomputable def sphereEvolve (q : ℕ) (s : ℝ) (φ : ℂ → ℝ) (t : ℝ) (M : Sphere.FockOp q) : Sphere.FockOp q :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • Sphere.perturbed q s φ) * M *
    NormedSpace.exp (-((t : ℂ) * Complex.I) • Sphere.perturbed q s φ)

/-- The generator `D_q(s) = ∫ W(t) τ_t^{(q,s,φ)}(dΓ(T_q(φ))) dt` of the spectral flow, for integrable `W`. -/
noncomputable def quasiGen (q : ℕ) (φ : ℂ → ℝ) (W : ℝ → ℝ) (s : ℝ) : Sphere.FockOp q := fun S T =>
  ∫ t : ℝ, (W t : ℂ) * sphereEvolve q s φ t (Sphere.secondQuant q (Sphere.toeplitz q φ)) S T

/-- `U = U_q` solves `U'(s) = -i D_q(s) U(s)`, `U(0) = 1`: the spectral flow of (3.8). -/
def IsSphereFlow (q : ℕ) (φ : ℂ → ℝ) (W : ℝ → ℝ) (U : ℝ → Sphere.FockOp q) : Prop :=
  U 0 = 1 ∧ ∀ (s : ℝ) (S T : Sphere.Occ q),
    HasDerivAt (fun r => U r S T) ((-Complex.I • (quasiGen q φ W s * U s)) S T) s

/-- The zero-energy space `Z_{N,q}` of `H_q` in the `N`-particle sector. -/
def zeroSpace (q N : ℕ) : Submodule ℂ (Sphere.FockVec q) where
  carrier := {ψ | Sphere.InSector N ψ ∧ Sphere.hamiltonian q *ᵥ ψ = 0}
  add_mem' h k := ⟨fun S hS => by rw [Pi.add_apply, h.1 S hS, k.1 S hS, add_zero],
    by rw [Matrix.mulVec_add, h.2, k.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, Matrix.mulVec_zero _⟩
  smul_mem' c ψ h := ⟨fun S hS => by rw [Pi.smul_apply, h.1 S hS, smul_zero],
    by rw [Matrix.mulVec_smul, h.2, smul_zero]⟩

/-! ## 13. One-particle operators -/
/-- The Bergman projection `(Π v)(z) = ∫ Π(z, w) v(w) d²w` of `L²(ℝ²)` onto `H_LLL`. It is used for `v ∈ L²(ℝ²)`, where the
integral converges absolutely. -/
noncomputable def bergProj (v : ℂ → ℂ) (z : ℂ) : ℂ := ∫ w, bergmanKernel z w * v w

/-- The operator `Π f Π` on `H_LLL`, `u ↦ Π(f u)`, for a bounded real Borel function `f`. -/
noncomputable def toeplitz (f : ℂ → ℝ) (u : ℂ → ℂ) : ℂ → ℂ := bergProj fun w => (f w : ℂ) * u w

/-- The commutator `[f, Π]` of the multiplication by `f` with the projection: `v ↦ f Π v - Π(f v)`, for a
bounded real Borel function `f` and `v ∈ L²(ℝ²)`. -/
noncomputable def projComm (f : ℂ → ℝ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f z : ℂ) * bergProj v z - bergProj (fun w => (f w : ℂ) * v w) z

/-- `χ₁^{(a)}`, the indicator function of `{x₁ ≥ a}`. -/
noncomputable def cutRe (a : ℝ) (z : ℂ) : ℝ := if a ≤ z.re then 1 else 0

/-- `χ₂^{(b)}`, the indicator function of `{x₂ ≥ b}`. -/
noncomputable def cutIm (b : ℝ) (z : ℂ) : ℝ := if b ≤ z.im then 1 else 0

/-- The indicator function of the strip `{|x₁| ≤ R}`. -/
noncomputable def stripRe (R : ℝ) (z : ℂ) : ℝ := if |z.re| ≤ R then 1 else 0

/-- The indicator function of the box `B₁(M) = [0, 2M] × [-2M, 2M]` of (4.4). -/
noncomputable def boxOne (M : ℝ) (z : ℂ) : ℝ := if (0 ≤ z.re ∧ z.re ≤ 2 * M) ∧ |z.im| ≤ 2 * M then 1 else 0

/-- The corner commutator `C_{(0,0)} = [Π χ₁ Π, Π χ₂ Π]` of (4.1), on `u ∈ H_LLL`. -/
noncomputable def cornerOp (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  toeplitz (cutRe 0) (toeplitz (cutIm 0) u) z - toeplitz (cutIm 0) (toeplitz (cutRe 0) u) z

/-- The one-particle operator of the strip-cut contact current of Appendix C, on `u ∈ H_LLL`:
`Π([1_{B₁(M)}, Π] E [χ₂, Π] - [χ₂, Π] E [1_{B₁(M)}, Π])Π`, with the multiplication `E` by the indicator function of
`{|x₁| ≤ R₂}`. -/
noncomputable def contactOp (R M : ℝ) (u : ℂ → ℂ) : ℂ → ℂ := bergProj fun z =>
  projComm (boxOne M) (fun w => (stripRe R w : ℂ) * projComm (cutIm 0) u w) z -
    projComm (cutIm 0) (fun w => (stripRe R w : ℂ) * projComm (boxOne M) u w) z

/-- `∑_j ‖A ϕ_j‖ < ∞` for the basis `ϕ_j` of `H_LLL`. Then `A` is trace class on `H_LLL`, with trace norm at most this sum,
and `∑_j c*(A ϕ_j) c(ϕ_j)` converges absolutely in norm. It is used for operators `A` built from bounded symbols, where every
`A ϕ_j` lies in `L²(ℝ²)`. -/
def RowSummable (A : (ℂ → ℂ) → ℂ → ℂ) : Prop :=
  Summable fun j : ℕ => Real.sqrt (braket (A (fockBargmann j)) (A (fockBargmann j))).re

/-- `ξ` is a unit ground vector of `Ĥ + V`, where `Ĥ` is the generator of the unitary group `U_t = e^{itĤ}` and `V` is
bounded and self-adjoint: `ξ` is in the domain of `Ĥ`, `(Ĥ + V) ξ = E ξ`, and `⟨ζ, (Ĥ + V) ζ⟩ ≥ E ‖ζ‖²` on the domain. -/
def IsGroundVector {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (V : H →L[ℂ] H) (ξ : H) : Prop :=
  ‖ξ‖ = 1 ∧ ∃ E : ℝ, (∃ ζ, HasDerivAt (fun t => U t ξ) (Complex.I • ζ) 0 ∧ ζ + V ξ = (E : ℂ) • ξ) ∧
    ∀ ξ' ζ' : H, HasDerivAt (fun t => U t ξ') (Complex.I • ζ') 0 → E * ‖ξ'‖ ^ 2 ≤ (⟪ξ', ζ' + V ξ'⟫_ℂ).re

/-! ## 14. Quasiholes on the sphere -/
/-- The flux `q = 3(N - 1) + k` of `N` particles with `k` quasiholes. -/
def holeFlux (N k : ℕ) : ℕ := Sphere.laughlinFlux N + k

/-- The pinning term `∑_{j=0}^{k-1} c_j* c_j` at the north pole of the sphere. -/
noncomputable def pinning (q k : ℕ) : Sphere.FockOp q := ∑ j : Sphere.Orbital q,
    if j.val < k then (Sphere.annihilate q j)ᴴ * Sphere.annihilate q j else 0

/-- `Ψ` is a normalized `k`-quasihole Laughlin vector pinned at the north pole: a unit vector with `N` particles at flux
`q = 3(N - 1) + k` and `(H_q + ∑_{j<k} c_j* c_j) Ψ = 0`. -/
def IsQuasihole (N k : ℕ) (Ψ : Sphere.FockVec (holeFlux N k)) : Prop := star Ψ ⬝ᵥ Ψ = 1 ∧ Sphere.InSector N Ψ ∧
    (Sphere.hamiltonian (holeFlux N k) + pinning (holeFlux N k) k) *ᵥ Ψ = 0

/-- The indicator function of the closed disk `B_R(0)`. -/
noncomputable def diskFn (R : ℝ) (z : ℂ) : ℝ := if ‖z‖ ≤ R then 1 else 0

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) (η : ℝ → ℝ)

/-! ## 15. The algebra of the lowest Landau level, local observables -/
/-- `c(ψ) = ∑_x conj⟨z_x, ψ⟩ a_x`, the annihilation operator of `ψ ∈ H_LLL`. For these `ψ` and a cutoff
`η` the sum converges in norm. -/
noncomputable def field (ψ : ℂ → ℂ) : 𝔅 := ∑' x : Slot, braket ψ (atomFn η x) • F.a x

/-- `A_LLL = CAR(H_LLL)`, the unital C*-algebra generated by the `c(ψ)`, `ψ ∈ H_LLL`, for a cutoff `η`. -/
def lllAlgebra : StarSubalgebra ℂ 𝔅 :=
  (StarAlgebra.adjoin ℂ {A : 𝔅 | ∃ ψ, IsLLL ψ ∧ A = F.field η ψ}).topologicalClosure

/-- The neutral elements: every `gauge θ` fixes them. On the algebra of the modes this is the gauge action. -/
def IsNeutral (A : 𝔅) : Prop := ∀ θ, F.gauge θ A = A

/-- `A_LLL^neut`, the C*-algebra of the neutral elements of `A_LLL`. -/
def neutralAlgebra : StarSubalgebra ℂ 𝔅 where
  carrier := {A | A ∈ F.lllAlgebra η ∧ F.IsNeutral A}
  mul_mem' hA hB := ⟨mul_mem hA.1 hB.1, fun θ => by rw [map_mul, hA.2 θ, hB.2 θ]⟩
  add_mem' hA hB := ⟨add_mem hA.1 hB.1, fun θ => by rw [map_add, hA.2 θ, hB.2 θ]⟩
  algebraMap_mem' r := ⟨algebraMap_mem _ r, fun θ => AlgHomClass.commutes (F.gauge θ) r⟩
  star_mem' hA := ⟨star_mem hA.1, fun θ => by rw [map_star, hA.2 θ]⟩

/-- `A_LLL` is closed, hence a C*-algebra. -/
instance isClosed_lllAlgebra : IsClosed (F.lllAlgebra η : Set 𝔅) := StarSubalgebra.isClosed_topologicalClosure _

/-- `A_LLL^neut` is closed, hence a C*-algebra. -/
instance isClosed_neutralAlgebra : IsClosed (F.neutralAlgebra η : Set 𝔅) := by
  have h : (F.neutralAlgebra η : Set 𝔅) =
      (F.lllAlgebra η : Set 𝔅) ∩ ⋂ θ, {A | F.gauge θ A = A} := by
    ext A
    simp [neutralAlgebra, IsNeutral]
  rw [h]
  refine (isClosed_lllAlgebra F η).inter (isClosed_iInter fun θ => isClosed_eq ?_ continuous_id)
  exact (StarAlgEquiv.isometry (F.gauge θ)).continuous

/-- `A_slot(B_r(x))`: the algebra generated by the modes with center in the closed disk `B_r(x)`. -/
def slotAlgebra (x : ℂ) (r : ℝ) : StarSubalgebra ℂ 𝔅 :=
  StarAlgebra.adjoin ℂ {A : 𝔅 | ∃ y : Slot, ‖y.center - x‖ ≤ r ∧ A = F.a y}

/-- The seminorm (2.14), `‖A‖_{x,l} = ‖A‖ + sup_{r ≥ 1} (1+r)^l inf {‖A - A_r‖ : A_r ∈ A_slot(B_r(x))}`, in `[0, ∞]`. -/
noncomputable def locNorm (x : ℂ) (l : ℝ) (A : 𝔅) : ℝ≥0∞ :=
  ‖A‖ₑ + ⨆ r : {r : ℝ // 1 ≤ r}, ENNReal.ofReal ((1 + r.1) ^ l) * ⨅ B : F.slotAlgebra x r.1, ‖A - B.1‖ₑ

/-- `A ∈ A_rloc`: rapidly local, that is `A ∈ A_LLL` and `‖A‖_{0,l} < ∞` for every `l > 0`. The center does not matter. -/
def IsRapid (A : 𝔅) : Prop := A ∈ F.lllAlgebra η ∧ ∀ l : ℝ, 0 < l → F.locNorm 0 l A < ⊤

/-! ## 16. Interaction density and derivations -/
/-- The pair annihilator `B(W_z^{⊗2} v_0) = c(W_z ϕ_1) c(W_z ϕ_0)`, `v_0 = ϕ_0 ∧ ϕ_1`. -/
noncomputable def pairField (z : ℂ) : 𝔅 :=
  F.field η (magTrans z (fockBargmann 1)) * F.field η (magTrans z (fockBargmann 0))

/-- The interaction density `h_z(λ, φ) = (1/π) B(W_z v_0)* B(W_z v_0) + (λ/2π) φ(z) c*(k_z) c(k_z)`. -/
noncomputable def density (lam : ℝ) (φ : ℂ → ℝ) (z : ℂ) : 𝔅 :=
  ((1 / Real.pi : ℝ) : ℂ) • (star (F.pairField η z) * F.pairField η z) + ((lam / (2 * Real.pi) * φ z : ℝ) : ℂ) •
      (star (F.field η (coherentState z)) * F.field η (coherentState z))

/-- The derivation `δ_{λ,φ}(A) = i ∫ [h_z(λ, φ), A] d²z` of (3.1). It is used for rapidly local `A` only, where the integral
converges absolutely (Theorem 3.1). -/
noncomputable def derivation (lam : ℝ) (φ : ℂ → ℝ) (A : 𝔅) : 𝔅 :=
  Complex.I • ∫ z, (F.density η lam φ z * A - A * F.density η lam φ z)

/-- The number derivation `δ_𝒩 = [𝒩, ·]`, from `γ_θ = e^{iθ δ_𝒩}`. It is used for rapidly local `A` only, where `θ ↦ γ_θ(A)`
is differentiable. -/
noncomputable def numberDerivation (A : 𝔅) : 𝔅 := -Complex.I • deriv (fun θ => F.gauge θ A) 0

/-- The grand-canonical derivation `δ^{(μ)} = δ_{λ,φ} - i μ δ_𝒩` of (3.1). -/
noncomputable def grandDerivation (lam : ℝ) (φ : ℂ → ℝ) (mu : ℝ) (A : 𝔅) : 𝔅 :=
  F.derivation η lam φ A - ((mu : ℂ) * Complex.I) • F.numberDerivation A

/-- `τ` is the dynamics generated by the closure of `δ^{(μ)}`: a strongly continuous group of *-automorphisms of `A_LLL` that
leaves the rapidly local observables invariant and is differentiable there with derivative `δ^{(μ)}`, given by absolutely
convergent integrals. By Nelson's theorem these observables are a core, so there is only one such `τ`. -/
structure IsDynamics (lam : ℝ) (φ : ℂ → ℝ) (mu : ℝ)
    (τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) : Prop where
  zero : ∀ A, τ 0 A = A
  add : ∀ s t A, τ (s + t) A = τ s (τ t A)
  continuous : ∀ A, Continuous fun t => τ t A
  rapid : ∀ t (A : F.lllAlgebra η), F.IsRapid η A → F.IsRapid η (τ t A)
  dense : Dense {A : F.lllAlgebra η | F.IsRapid η A}
  integrable : ∀ A : F.lllAlgebra η, F.IsRapid η A →
    Integrable fun z => F.density η lam φ z * A - A * F.density η lam φ z
  gauge_differentiable : ∀ A : F.lllAlgebra η, F.IsRapid η A → DifferentiableAt ℝ (fun θ => F.gauge θ (A : 𝔅)) 0
  hasDerivAt : ∀ A : F.lllAlgebra η, F.IsRapid η A →
    HasDerivAt (fun t => (τ t A : 𝔅)) (F.grandDerivation η lam φ mu A) 0

/-! ## 17. States of the spheres on the plane, the cited comparison [OAI26b, Lemma 5.4] -/
/-- The creation operators `c*(ϕ_{i₁}) ... c*(ϕ_{iₙ})` of an occupation set `i₁ < ... < iₙ`. -/
noncomputable def createSet {q : ℕ} (S : Sphere.Occ q) : 𝔅 :=
  ((S.sort (· ≤ ·)).map fun i => star (F.field η (fockBargmann i.val))).prod

/-- The state of a unit vector `Ω ∈ F_q` of the sphere on the algebra of the plane: orbitals `e_j ↦ ϕ_j` (`j ≤ q`), all other
orbitals empty (Theorem 1.1 (1)). With `Ψ = ∑_S Ω(S) c*_S` it is `A ↦ vac(Ψ* A Ψ)`. -/
noncomputable def sphereState {q : ℕ} (Ω : Sphere.FockVec q) (A : 𝔅) : ℂ :=
  F.vac (star (∑ S, Ω S • F.createSet η S) * A * ∑ S, Ω S • F.createSet η S)

/-- `ρ` is the embedding `J_q` of the operators of the sphere: `c(e_j) ↦ c(ϕ_j)`. -/
def IsEmbedding {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) : Prop :=
  ∀ j, ρ (Sphere.annihilate q j) = F.field η (fockBargmann j.val)

/-- The cited comparison [OAI26b, Lemma 5.4] at hole number `h = 0`, together with the cited agreement of the slots of the
sphere and of the plane in the northern third, (B.4) from [OAI26b, Lemma 3.2], for the constants `c, b₀, C` and `C_D` of that
lemma. Whether it is true does not depend on `F`: the anticommutation relations and `vac_annihilate` fix the vacuum state on
the slot algebra. It says: at `q' = 3N`, `N ≥ N₀`, `N ≥ 2`, there is an isometry `J : Z_{N, q'-3} → Z_{N+1, q'}` of the zero
spaces, the branch map, such that for every neutral self-adjoint slot observable `O` of norm at most one in the ball `B_r(0)`,
`r ≥ 2`, with `q' > C r^{b₀}`, the form `J* O J - O` on `Z_{N, q'-3}` is bounded by `C r^c q'^{-2} + C_D q'^{-D}`, for every
`D`. A slot observable acts on a state of the sphere through the common slots, as in (B.4): `b₀` and `C` are taken so large
(`b₀ ≥ 2`, `C ≥ 3`) that the ball lies in the northern part, where the slots of the sphere and of the plane are the same. -/
structure NorthernInput (NZero : ℕ) (cExp bExp C : ℝ) (Crem : ℕ → ℝ) : Prop where
  cExp_nonneg : 0 ≤ cExp
  two_le_bExp : 2 ≤ bExp
  three_le_C : 3 ≤ C
  branch : ∀ N : ℕ, NZero ≤ N → 2 ≤ N → ∃ J : Sphere.FockVec (3 * N - 3) →ₗ[ℂ] Sphere.FockVec (3 * N),
    (∀ ψ ∈ zeroSpace (3 * N - 3) N, J ψ ∈ zeroSpace (3 * N) (N + 1) ∧ star (J ψ) ⬝ᵥ J ψ = star ψ ⬝ᵥ ψ) ∧
    ∀ (r : ℝ) (O : 𝔅), 2 ≤ r → C * r ^ bExp < 3 * N → O ∈ F.slotAlgebra 0 r → IsSelfAdjoint O →
      F.IsNeutral O → ‖O‖ ≤ 1 → ∀ (D : ℕ), ∀ ψ ∈ zeroSpace (3 * N - 3) N, star ψ ⬝ᵥ ψ = 1 →
        ‖F.sphereState η (J ψ) O - F.sphereState η ψ O‖ ≤
          C * r ^ cExp / (3 * N : ℝ) ^ 2 + Crem D / (3 * N : ℝ) ^ D

/-- The monomial `c*(f₁) ... c*(f_m) c(g₁) ... c(g_n)`. -/
noncomputable def monomial (fs gs : List (ℂ → ℂ)) : 𝔅 :=
  (fs.map fun f => star (F.field η f)).prod * (gs.map fun g => F.field η g).prod

/-- The rotation `(R_θ ψ)(z) = ψ(e^{-iθ} z)` of the plane. -/
noncomputable def rotate (θ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ := ψ (Complex.exp (-(θ : ℂ) * Complex.I) * z)

/-- The state `ω` on `A_LLL` is invariant under the one-particle operator `V`:
`ω(c*(V f₁) ... c(V g_n)) = ω(c*(f₁) ... c(g_n))` for all `f_i, g_j ∈ H_LLL`. The monomials span a dense subspace, so for a
unitary `V` of `H_LLL` this says that `ω` is invariant under the Bogoliubov automorphism of `V`. -/
def IsInvariant (ω : F.lllAlgebra η →L[ℂ] ℂ) (V : (ℂ → ℂ) → ℂ → ℂ) : Prop :=
  ∀ fs gs : List (ℂ → ℂ), (∀ f ∈ fs, IsLLL f) → (∀ g ∈ gs, IsLLL g) →
    ∀ A B : F.lllAlgebra η, (A : 𝔅) = F.monomial η (fs.map V) (gs.map V) →
      (B : 𝔅) = F.monomial η fs gs → ω A = ω B

/-- The restriction of a functional on `A_LLL` to the neutral elements. -/
noncomputable def restrictNeutral (ω : F.lllAlgebra η →L[ℂ] ℂ) : F.neutralAlgebra η →L[ℂ] ℂ where
  toFun A := ω ⟨A.1, A.2.1⟩
  map_add' A B := by rw [← map_add]; rfl
  map_smul' c A := by rw [RingHom.id_apply, ← map_smul]; rfl
  cont := ω.continuous.comp (continuous_subtype_val.subtype_mk _)

/-! ## 18. Theorem 1.1: statement -/
/-- Theorem 1.1 (1), clean part: `ω₀` is a state on `A_LLL` and the full weak-* limit of the Laughlin states, with rate
`C ‖A‖_{0,D₀} / N` for rapidly local `A` and `N ≥ N_*`. It is invariant under gauge transformations, rotations and magnetic
translations, and its one-particle density matrix is `Π/3`. -/
structure IsCleanLimit (NStar : ℕ) (ω₀ : F.lllAlgebra η →L[ℂ] ℂ) : Prop where
  state : IsState ω₀
  exists_ground : ∀ N, NStar ≤ N → ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N),
    Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω
  limit : ∀ Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N),
    (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
      (1 / 25) (Ω N)) →
    ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω₀ A))
  rate : ∃ (C : ℝ) (D₀ : ℝ), 0 < C ∧ 0 < D₀ ∧ ∀ N, NStar ≤ N → ∀ Ω : Sphere.FockVec (Sphere.laughlinFlux N),
      Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω →
      ∀ A : F.lllAlgebra η, F.IsRapid η A →
        ‖F.sphereState η Ω A - ω₀ A‖ₑ ≤ ENNReal.ofReal (C / N) * F.locNorm 0 D₀ A
  gauge : ∀ θ : ℝ, ∀ A B : F.lllAlgebra η, (B : 𝔅) = F.gauge θ A → ω₀ B = ω₀ A
  rotation : ∀ θ : ℝ, F.IsInvariant η ω₀ (rotate θ)
  translation : ∀ a : ℂ, F.IsInvariant η ω₀ (magTrans a)
  densityMatrix : ∀ f g : ℂ → ℂ, IsLLL f → IsLLL g → ∀ A : F.lllAlgebra η,
    (A : 𝔅) = star (F.field η f) * F.field η g → ω₀ A = 1 / 3 * braket g f

/-- Theorem 1.1 (1), disordered part, for the spectral flow with the time kernel `W`: `α` is an automorphism of `A_LLL` and
the strong limit in norm of the spectral flows `α_q(A) = U_q(λ)* A U_q(λ)` of the spheres. It commutes with the gauge action
and, with its inverse, keeps rapidly local observables. The solutions `U_q` of the flow equation and the embeddings `J_q`
exist and are unique. -/
structure IsFlowLimit (W : ℝ → ℝ) (lam : ℝ) (φ : ℂ → ℝ)
    (α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) : Prop where
  flow_limit : ∃ (U : (N : ℕ) → ℝ → Sphere.FockOp (Sphere.laughlinFlux N))
    (ρ : (N : ℕ) → Sphere.FockOp (Sphere.laughlinFlux N) →⋆ₐ[ℂ] 𝔅),
    (∀ N, IsSphereFlow (Sphere.laughlinFlux N) φ W (U N)) ∧ (∀ N, F.IsEmbedding η (ρ N)) ∧ ∀ A : F.lllAlgebra η,
        Tendsto (fun N => ‖star (ρ N (U N lam)) * A * ρ N (U N lam) - α A‖) atTop (𝓝 0)
  gauge : ∀ θ : ℝ, ∀ A B : F.lllAlgebra η, (B : 𝔅) = F.gauge θ A → (α B : 𝔅) = F.gauge θ (α A)
  rapid : ∀ A : F.lllAlgebra η, F.IsRapid η A → F.IsRapid η (α A) ∧ F.IsRapid η (α.symm A)

/-- Theorem 1.1 (1), disordered part: `ω` is a state and the full weak-* limit of the ground states of the disordered spheres.
-/
structure IsGroundLimit (NStar : ℕ) (lam : ℝ) (φ : ℂ → ℝ) (ω : F.lllAlgebra η →L[ℂ] ℂ) : Prop where
  state : IsState ω
  exists_ground : ∀ N, NStar ≤ N → ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N),
    Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N (1 / 50) Ω
  limit : ∀ Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N),
    (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N
      (1 / 50) (Ω N)) →
    ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω A))

/-- The state `ω₀ ∘ α`. -/
noncomputable def transported (ω₀ : F.lllAlgebra η →L[ℂ] ℂ)
    (α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) : F.lllAlgebra η →L[ℂ] ℂ where
  toFun A := ω₀ (α A)
  map_add' A B := by rw [map_add, map_add]
  map_smul' c A := by rw [map_smul, map_smul, RingHom.id_apply]
  cont := ω₀.continuous.comp (StarAlgEquiv.isometry α).continuous

/-- Theorem 1.1 (2): the state `ω` is pure on `A_LLL` and on `A_LLL^neut`. The derivations `δ_{λ,φ}` and `δ_{λ,φ}^{(μ₀)}`
generate dynamics `τ` and `τ'` of `A_LLL`. On the neutral algebra `ω` is a gapped ground state of `τ` with gap at least
`1/50`, at `λ = 0` at least `1/25`, and on `A_LLL` it is a gapped ground state of `τ'` with gap at least `min(1/50, 3a/4)`. -/
def HasBulkGap (ω : F.lllAlgebra η →L[ℂ] ℂ) (lam : ℝ) (φ : ℂ → ℝ) (mu0 a : ℝ) : Prop :=
  IsPure ω ∧ IsPure (F.restrictNeutral η ω) ∧ ∃ (τ τ' : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η)
      (τn : ℝ → F.neutralAlgebra η ≃⋆ₐ[ℂ] F.neutralAlgebra η),
      F.IsDynamics η lam φ 0 τ ∧ F.IsDynamics η lam φ mu0 τ' ∧
      (∀ t (A : F.neutralAlgebra η) (B : F.lllAlgebra η), (A : 𝔅) = B → (τn t A : 𝔅) = τ t B) ∧
      IsGappedGround (F.restrictNeutral η ω) τn (1 / 50) ∧
      (lam = 0 → IsGappedGround (F.restrictNeutral η ω) τn (1 / 25)) ∧
      IsGappedGround ω τ' (min (1 / 50) (3 / 4 * a))

/-- Theorem 1.1 (3): for every `D > 0` the correlation of rapidly local `A` and `B` in a state of the family `ω` is at most
`C (1 + |x - y|)^{-D} ‖A‖_{x,D'} ‖B‖_{y,D'}`. The constants `C`, `D'` depend neither on the state nor on `A`, `B`, `x`, `y`.
-/
def HasUniformClustering {J : Type*} (ω : J → F.lllAlgebra η →L[ℂ] ℂ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C D' : ℝ, 0 < C ∧ 0 < D' ∧ ∀ (j : J) (x y : ℂ) (A B : F.lllAlgebra η),
    F.IsRapid η A → F.IsRapid η B → ‖ω j (A * B) - ω j A * ω j B‖ₑ ≤
        ENNReal.ofReal (C * (1 + ‖x - y‖) ^ (-D)) * F.locNorm x D' A * F.locNorm y D' B

/-- The parameters `(λ, φ)` of Theorem 1.1: `|λ| ≤ λ_*` and a disorder potential `φ`. -/
abbrev Parameters (lamStar : ℝ) : Type := {e : ℝ × (ℂ → ℝ) // |e.1| ≤ lamStar ∧ Sphere.IsDisorder e.2}

/-- **Theorem 1.1.** There are a clean limit state `ω₀` and states `ω_{λ,φ}` for every `|λ| ≤ λ_*` and every disorder
potential `φ`, the limits of the ground states of the spheres. Spectral filters with `Δ = 1/50` exist, and for each of them
there are automorphisms `α_{λ,φ}`, the limits of the spectral flows of the spheres, with `ω_{λ,φ} = ω₀ ∘ α_{λ,φ}`. The
automorphisms may depend on the filter, the states do not. The states `ω_{λ,φ}` have the properties (2) and (3). The gap
`min(1/50, 3a/4)` is at least `3g/4 > 0`, `g = a/25`. -/
def Theorem11 (lamStar : ℝ) (NStar : ℕ) (mu0 a : ℝ) : Prop :=
  ∃ (ω₀ : F.lllAlgebra η →L[ℂ] ℂ) (ω : Parameters lamStar → F.lllAlgebra η →L[ℂ] ℂ),
    F.IsCleanLimit η NStar ω₀ ∧ (∀ e, F.IsGroundLimit η NStar e.1.1 e.1.2 (ω e)) ∧
    ((∃ Fil W, IsFilter (1 / 50) Fil W) ∧ ∀ Fil W, IsFilter (1 / 50) Fil W → ∀ e,
      ∃ α, F.IsFlowLimit η W e.1.1 e.1.2 α ∧ ω e = F.transported η ω₀ α) ∧
    (∀ e, F.HasBulkGap η (ω e) e.1.1 e.1.2 mu0 a) ∧
    (0 < 3 / 4 * (a / 25) ∧ 3 / 4 * (a / 25) ≤ min (1 / 50) (3 / 4 * a)) ∧
    F.HasUniformClustering η ω

/-- The second quantization `dΓ(A) = ∑_j c*(A ϕ_j) c(ϕ_j)`. It is used only for operators with `RowSummable A`. -/
noncomputable def secondQuant (A : (ℂ → ℂ) → ℂ → ℂ) : 𝔅 :=
  ∑' j : ℕ, star (F.field η (A (fockBargmann j))) * F.field η (fockBargmann j)

/-! ## 19. Boundary currents -/
/-- `[B_z, dΓ(Π g Π)] = c(T ϕ_{1,z}) c(ϕ_{0,z}) + c(ϕ_{1,z}) c(T ϕ_{0,z})`, `T = Π g Π`, by the rule `[c(u), dΓ(T)] = c(T* u)`
of (4.6). -/
noncomputable def pairFieldComm (g : ℂ → ℝ) (z : ℂ) : 𝔅 :=
  F.field η (toeplitz g (magTrans z (fockBargmann 1))) * F.field η (magTrans z (fockBargmann 0)) +
    F.field η (magTrans z (fockBargmann 1)) * F.field η (toeplitz g (magTrans z (fockBargmann 0)))

/-- The boundary current density (4.6), `j_z = i [h_z(λ, φ), dΓ(Π (f - f(z)) Π)]`, evaluated on the monomials of `h_z` with
`[c(u), dΓ(T)] = c(T* u)` and `[c*(u), dΓ(T)] = -c*(T u)`. For `f = χ_j` it is `j_{j,z}`. -/
noncomputable def current (lam : ℝ) (φ : ℂ → ℝ) (f : ℂ → ℝ) (z : ℂ) : 𝔅 := Complex.I •
    (((1 / Real.pi : ℝ) : ℂ) • (star (F.pairField η z) * F.pairFieldComm η (fun u => f u - f z) z -
          star (F.pairFieldComm η (fun u => f u - f z) z) * F.pairField η z) +
      ((lam / (2 * Real.pi) * φ z : ℝ) : ℂ) • (star (F.field η (coherentState z)) *
            F.field η (toeplitz (fun u => f u - f z) (coherentState z)) -
          star (F.field η (toeplitz (fun u => f u - f z) (coherentState z))) * F.field η (coherentState z)))

/-- The line integral `j₁(y₂) = ∫ j_{1,(y₁,y₂)} dy₁` of the current across `{x₁ = 0}`. It converges (`line_re` below). -/
noncomputable def lineCurrentRe (lam : ℝ) (φ : ℂ → ℝ) (y : ℝ) : 𝔅 := ∫ x : ℝ, F.current η lam φ (cutRe 0) ⟨x, y⟩

/-- The line integral `j₂(x₁) = ∫ j_{2,(x₁,x₂)} dx₂` of the current across `{x₂ = 0}`. It converges (`line_im` below). -/
noncomputable def lineCurrentIm (lam : ℝ) (φ : ℂ → ℝ) (x : ℝ) : 𝔅 := ∫ y : ℝ, F.current η lam φ (cutIm 0) ⟨x, y⟩

/-! ## 20. Dressings and the Hall observable -/
open Classical in
/-- The dressing `I(A) = ∫ W(t) τ_t(A) dt` of `A ∈ A_LLL`, for integrable `W` and a strongly continuous `τ`. (The dynamics is
defined on `A_LLL` only, other elements are never used, see the first clauses of `HasHallObservable`.) -/
noncomputable def dress (W : ℝ → ℝ) (τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) (A : 𝔅) : 𝔅 :=
  if h : A ∈ F.lllAlgebra η then ∫ t : ℝ, W t • (τ t ⟨A, h⟩ : 𝔅) else 0

/-- The integrand `[k₁(y₂), k₂(x₁)]` of (4.7) at `p = (x₁, y₂)`, with the line dressings `k₁(y₂) = I(j₁(y₂))` and
`k₂(x₁) = I(j₂(x₁))`. -/
noncomputable def dressComm (lam : ℝ) (φ : ℂ → ℝ) (W : ℝ → ℝ)
    (τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) (p : ℝ × ℝ) : 𝔅 :=
  F.dress η W τ (F.lineCurrentRe η lam φ p.2) * F.dress η W τ (F.lineCurrentIm η lam φ p.1) -
    F.dress η W τ (F.lineCurrentIm η lam φ p.1) * F.dress η W τ (F.lineCurrentRe η lam φ p.2)

/-- The Hall conductance observable (4.8), `Σ = 2πi (dΓ(C_{(0,0)}) - [K₁, K₂])`, with `[K₁, K₂] = ∬ [k₁(y₂), k₂(x₁)] dy₂ dx₁`
of (4.7). -/
noncomputable def hallObservable (lam : ℝ) (φ : ℂ → ℝ) (W : ℝ → ℝ)
    (τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) : 𝔅 :=
  (2 * Real.pi * Complex.I : ℂ) • (F.secondQuant η cornerOp - ∫ p : ℝ × ℝ, F.dressComm η lam φ W τ p)

/-! ## 21. Linear response -/
/-- The charge `Q_{1,M} = dΓ(Π 1_{B₁(M)} Π)` of the box, the step potential of (4.11). -/
noncomputable def boxCharge (M : ℝ) : 𝔅 := F.secondQuant η (toeplitz (boxOne M))

/-- The current `J₂^seg = ∫_{-R₂}^{R₂} j₂(x₁) dx₁` across the segment `[-R₂, R₂] × {0}`. -/
noncomputable def segmentCurrent (lam : ℝ) (φ : ℂ → ℝ) (R : ℝ) : 𝔅 := ∫ x in (-R)..R, F.lineCurrentIm η lam φ x

/-- The strip-cut contact current `J₂^cont(M)` of Appendix C. -/
noncomputable def contactCurrent (R M : ℝ) : 𝔅 := Complex.I • F.secondQuant η (contactOp R M)

/-! ## 22. Theorem 1.2: statement -/
/-- Theorem 1.2 (1), first part, for the filter kernel `W` and the dynamics `τ`. The line integrals of the boundary currents
converge absolutely and lie in `A_LLL`. The commutator `[k₁(y₂), k₂(x₁)]` is bounded in every seminorm `‖·‖_{0,D}`, `D > 0`,
by an integrable function of `(x₁, y₂)`, so the double integral (4.7) converges absolutely in norm and in all these seminorms.
The corner commutator is trace class, with `∑_j ‖C_{(0,0)} ϕ_j‖ < ∞`. And `S = Σ(λ, φ)` is neutral, Hermitian and rapidly
local.
 -/
structure HasHallObservable (lam : ℝ) (φ : ℂ → ℝ) (W : ℝ → ℝ)
    (τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) (S : F.lllAlgebra η) : Prop where
  line_re : ∀ y : ℝ, Integrable (fun x : ℝ => F.current η lam φ (cutRe 0) ⟨x, y⟩) ∧
    F.lineCurrentRe η lam φ y ∈ F.lllAlgebra η
  line_im : ∀ x : ℝ, Integrable (fun y : ℝ => F.current η lam φ (cutIm 0) ⟨x, y⟩) ∧
    F.lineCurrentIm η lam φ x ∈ F.lllAlgebra η
  integrable : Integrable (F.dressComm η lam φ W τ)
  converges : ∀ D : ℝ, 0 < D → ∃ C : ℝ, ∀ p : ℝ × ℝ,
    F.locNorm 0 D (F.dressComm η lam φ W τ p) ≤ ENNReal.ofReal (C * (1 + ‖p‖) ^ (-3 : ℝ))
  trace_class : RowSummable cornerOp
  eq : (S : 𝔅) = F.hallObservable η lam φ W τ
  neutral : F.IsNeutral (S : 𝔅)
  hermitian : IsSelfAdjoint S
  rapid : F.IsRapid η (S : 𝔅)

/-- Theorem 1.2 (1), second part: the linear response identity (4.11), with value `σ`.

`Q M = Q_{1,M}` is the charge of the box `B₁(M)`, `Y M = -i I(Q_{1,M})`, `Js R₂` the current through the segment and `Jc R₂ M`
the contact current. The one-particle operators of `Q` and `Jc` are trace class and the integral of `Js` converges. In every
GNS representation `(H, π, Ω)` of `ω` on the neutral algebra the dynamics is implemented by `U_t = e^{itĤ}`. For `R₂ ≥ 1`,
`M > 2 R₂` and `ε` near `0` the operator `Ĥ + ε π(Q_{1,M})` has a unit ground vector `Ω_ε`, unique up to a phase, and the
derivative of `⟨Ω_ε, π(Js + ε Jc) Ω_ε⟩` at `ε = 0` is `ω(Jc) - ω([Y, Js])`. The limits `M → ∞` first and then `R₂ → ∞` of `2π`
times this derivative exist, and the last one is `σ`. -/
def HasLinearResponse (ω : F.lllAlgebra η →L[ℂ] ℂ) (lam : ℝ) (φ : ℂ → ℝ) (W : ℝ → ℝ)
    (τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) (σ : ℂ) : Prop :=
  ∃ (Q Y Js : ℝ → F.neutralAlgebra η) (Jc : ℝ → ℝ → F.neutralAlgebra η)
    (τn : ℝ → F.neutralAlgebra η ≃⋆ₐ[ℂ] F.neutralAlgebra η) (L : ℝ → ℂ),
    (∀ M, RowSummable (toeplitz (boxOne M))) ∧ (∀ R M, RowSummable (contactOp R M)) ∧
    (∀ R, IntervalIntegrable (F.lineCurrentIm η lam φ) volume (-R) R) ∧
    (∀ M, (Q M : 𝔅) = F.boxCharge η M) ∧
    (∀ M, (Y M : 𝔅) = -Complex.I • F.dress η W τ (F.boxCharge η M)) ∧
    (∀ R, (Js R : 𝔅) = F.segmentCurrent η lam φ R) ∧
    (∀ R M, (Jc R M : 𝔅) = F.contactCurrent η R M) ∧
    (∀ t (A : F.neutralAlgebra η) (B : F.lllAlgebra η), (A : 𝔅) = B → (τn t A : 𝔅) = τ t B) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (G : GNSData (F.restrictNeutral η ω) H), ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
      (∀ t A, U t (G.rep A G.vec) = G.rep (τn t A) G.vec) ∧ (∀ ξ, Continuous fun t => U t ξ) ∧
      ∀ R M : ℝ, 1 ≤ R → 2 * R < M → (∀ᶠ ε : ℝ in 𝓝 0, (∃ ξ, IsGroundVector U ((ε : ℂ) • G.rep (Q M)) ξ) ∧
          ∀ ξ ξ', IsGroundVector U ((ε : ℂ) • G.rep (Q M)) ξ →
            IsGroundVector U ((ε : ℂ) • G.rep (Q M)) ξ' → ∃ c : ℂ, ‖c‖ = 1 ∧ ξ' = c • ξ) ∧
        ∀ ξ : ℝ → H, (∀ᶠ ε : ℝ in 𝓝 0, IsGroundVector U ((ε : ℂ) • G.rep (Q M)) (ξ ε)) →
          HasDerivAt (fun ε : ℝ => ⟪ξ ε, G.rep (Js R + (ε : ℂ) • Jc R M) (ξ ε)⟫_ℂ)
            (F.restrictNeutral η ω (Jc R M) - F.restrictNeutral η ω (Y M * Js R - Js R * Y M)) 0) ∧
    (∀ R : ℝ, 1 ≤ R → Tendsto (fun M : ℝ => (2 * Real.pi : ℂ) *
      (F.restrictNeutral η ω (Jc R M) - F.restrictNeutral η ω (Y M * Js R - Js R * Y M)))
        atTop (𝓝 (L R))) ∧
    Tendsto L atTop (𝓝 σ)

/-- **Theorem 1.2.** Let `ω_{λ,φ}` be the limit states of Theorem 1.1. The dynamics `τ` of `δ_{λ,φ}` and filters with
`Δ = 1/50` exist, and for each such filter, `|λ| ≤ λ_*` and disorder potential `φ`: (1) the Hall observable `Σ(λ, φ)` is well
defined, neutral, Hermitian and rapidly local, and its expectation is the linear response (4.11); (2)
`ω_{λ,φ}(Σ(λ, φ)) = 1/3`. In particular the expectation does not depend on the filter. -/
def Theorem12 (lamStar : ℝ) (NStar : ℕ) : Prop := ∃ ω : Parameters lamStar → F.lllAlgebra η →L[ℂ] ℂ,
    (∀ e, F.IsGroundLimit η NStar e.1.1 e.1.2 (ω e)) ∧ (∃ Fil W, IsFilter (1 / 50) Fil W) ∧
    ∀ e : Parameters lamStar, (∃ τ, F.IsDynamics η e.1.1 e.1.2 0 τ) ∧
      ∀ τ, F.IsDynamics η e.1.1 e.1.2 0 τ → ∀ Fil W, IsFilter (1 / 50) Fil W →
        ∃ S : F.lllAlgebra η, F.HasHallObservable η e.1.1 e.1.2 W τ S ∧
          F.HasLinearResponse η (ω e) e.1.1 e.1.2 W τ (ω e S) ∧ ω e S = 1 / 3

/-- The pinning term `W_k = ∑_{j=0}^{k-1} c_j* c_j` of the plane, `c_j = c(ϕ_j)`. -/
noncomputable def planePinning (k : ℕ) : 𝔅 :=
  ∑ j ∈ Finset.range k, star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)

/-- `O = C_phys(A) = Γ(S_∞)* A Γ(S_∞)`, the vacuum compression of a slot observable `A` to `A_LLL`: the element of `A_LLL`
with `⟨X Ω, O Y Ω⟩ = ⟨X Ω, A Y Ω⟩` for all `X, Y ∈ A_LLL`, where `Ω` is the vacuum. The vectors `Y Ω` are dense in the Fock
space over `H_LLL`, so there is at most one. -/
def IsVacCompression (A : 𝔅) (O : F.lllAlgebra η) : Prop :=
  ∀ X Y : F.lllAlgebra η, F.vac (star (X : 𝔅) * O * Y) = F.vac (star (X : 𝔅) * A * Y)

/-- The particle number `N_{B_R} = dΓ(Π 1_{B_R(0)} Π)` of the disk. -/
noncomputable def diskNumber (R : ℝ) : 𝔅 := F.secondQuant η (toeplitz (diskFn R))

/-! ## 23. Theorem 1.3: the limit state -/
/-- The first part of Theorem 1.3: for `N ≥ N_*` the `k`-quasihole vector exists, is unique up to a phase and is a zero mode
of `H_q`. The state `ω` is pure and the full weak-* limit of the quasihole states. It is a ground state of the clean dynamics
with energy zero: `ω(h_z) = 0` for every `z`, and `-i ω(A* δ_{0,0}(A)) ≥ 0` for every rapidly local `A` of `A_LLL`. The first
`k` orbitals are empty, `ω(W_k) = 0`. The elements `h_z`, `A* δ_{0,0}(A)` and `W_k` lie in `A_LLL`. -/
structure IsQuasiholeLimit (NStar k : ℕ) (ω : F.lllAlgebra η →L[ℂ] ℂ) : Prop where
  exists_vector : ∀ N, NStar ≤ N → ∃ Ψ, IsQuasihole N k Ψ
  unique_vector : ∀ N, NStar ≤ N → ∀ Ψ Ψ', IsQuasihole N k Ψ → IsQuasihole N k Ψ' →
    ∃ c : ℂ, ‖c‖ = 1 ∧ Ψ' = c • Ψ
  zero_mode : ∀ N Ψ, IsQuasihole N k Ψ → Sphere.hamiltonian (holeFlux N k) *ᵥ Ψ = 0
  pure : IsPure ω
  limit : ∀ Ψ : (N : ℕ) → Sphere.FockVec (holeFlux N k), (∀ N, NStar ≤ N → IsQuasihole N k (Ψ N)) →
    ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ψ N) A) atTop (𝓝 (ω A))
  density_mem : ∀ z : ℂ, F.density η 0 (fun _ => 0) z ∈ F.lllAlgebra η
  zero_energy : ∀ (z : ℂ) (A : F.lllAlgebra η), (A : 𝔅) = F.density η 0 (fun _ => 0) z → ω A = 0
  derivation_mem : ∀ A : F.lllAlgebra η, F.IsRapid η A →
    star (A : 𝔅) * F.derivation η 0 (fun _ => 0) A ∈ F.lllAlgebra η
  ground : ∀ A B : F.lllAlgebra η, F.IsRapid η A → (B : 𝔅) = star (A : 𝔅) * F.derivation η 0 (fun _ => 0) A →
      0 ≤ (-Complex.I * ω B).re ∧ (-Complex.I * ω B).im = 0
  pinning_mem : F.planePinning η k ∈ F.lllAlgebra η
  pinned : ∀ A : F.lllAlgebra η, (A : 𝔅) = F.planePinning η k → ω A = 0

/-! ## 24. Theorem 1.3: screening and charge, statement -/
/-- Theorem 1.3 (1) for a pair of states: `|ω'(O) - ω(O)| ≤ C (1+r)⁸ / R²` for the vacuum compression `O` of every neutral
slot observable `A` of norm at most one in the ball `B_r(x)`, `r ≥ 2`, `R = |x| ≥ 4r`, and
`|ω'(O) - ω(O)| ≤ C ‖O‖_{x,12} / R²` for every neutral rapidly local `O` and every center `x ≠ 0`. -/
def IsScreened (C : ℝ) (ω' ω : F.lllAlgebra η →L[ℂ] ℂ) : Prop :=
  (∀ (x : ℂ) (r : ℝ) (A : 𝔅) (O : F.lllAlgebra η), 2 ≤ r → 4 * r ≤ ‖x‖ → A ∈ F.slotAlgebra x r →
    F.IsNeutral A → ‖A‖ ≤ 1 → F.IsVacCompression η A O → ‖ω' O - ω O‖ ≤ C * (1 + r) ^ 8 / ‖x‖ ^ 2) ∧
  ∀ (x : ℂ) (O : F.lllAlgebra η), x ≠ 0 → F.IsRapid η O → F.IsNeutral (O : 𝔅) →
    ‖ω' O - ω O‖ₑ ≤ ENNReal.ofReal (C / ‖x‖ ^ 2) * F.locNorm x 12 O

/-- Theorem 1.3 (2) for a pair of states: `|ω'(N_{B_R}) - ω(N_{B_R}) + κ| ≤ C / R^{1/2}` for every `R > 0`, and so the excess
charge `lim_{R → ∞} (ω'(N_{B_R}) - ω(N_{B_R}))` is `-κ`. -/
def HasExcessCharge (C κ : ℝ) (ω' ω : F.lllAlgebra η →L[ℂ] ℂ) : Prop :=
  ∀ n : ℝ → F.lllAlgebra η, (∀ R, 0 < R → (n R : 𝔅) = F.diskNumber η R) →
    (∀ R, 0 < R → ‖ω' (n R) - ω (n R) + κ‖ ≤ C / Real.sqrt R) ∧
      Tendsto (fun R => ω' (n R) - ω (n R)) atTop (𝓝 (-κ : ℂ))

/-- **Theorem 1.3.** Let `ω₀` be the clean limit state of Theorem 1.1. For every `k ≥ 1` the `k`-quasihole states of the
spheres converge to a pure ground state `ω₀^{(k)}` of energy zero, which is screened with respect to `ω₀` and has the excess
charge `-k/3`. For every filter with `Δ = 1/50` there is a constant such that for all `|λ| ≤ λ_*`, all disorder potentials `φ`
and the spectral flow `α` of Theorem 1.1, the state `ω₀^{(k)} ∘ α` is screened with respect to `ω_{λ,φ} = ω₀ ∘ α`, the limit
of the disordered ground states, and has the excess charge `-k/3`, with this constant. The first clauses say that the
compression `C_phys(A)` of every slot observable `A` of a ball exists and is unique, and that `N_{B_R}` is a well-defined
element of `A_LLL` for `R > 0`. -/
def Theorem13 (lamStar : ℝ) (NStar : ℕ) : Prop :=
  (∀ (x : ℂ) (r : ℝ), ∀ A ∈ F.slotAlgebra x r, ∃! O : F.lllAlgebra η, F.IsVacCompression η A O) ∧
  (∀ R : ℝ, 0 < R → RowSummable (toeplitz (diskFn R)) ∧ F.diskNumber η R ∈ F.lllAlgebra η) ∧
  ∃ ω₀ : F.lllAlgebra η →L[ℂ] ℂ, F.IsCleanLimit η NStar ω₀ ∧
    ∀ k : ℕ, 1 ≤ k → ∃ ωk : F.lllAlgebra η →L[ℂ] ℂ, F.IsQuasiholeLimit η NStar k ωk ∧
      (∃ C : ℝ, F.IsScreened η C ωk ω₀ ∧ F.HasExcessCharge η C ((k : ℝ) / 3) ωk ω₀) ∧
      (∃ Fil W, IsFilter (1 / 50) Fil W) ∧ ∀ Fil W, IsFilter (1 / 50) Fil W → ∃ C : ℝ,
        ∀ e : Parameters lamStar, (∃ α, F.IsFlowLimit η W e.1.1 e.1.2 α) ∧
          ∀ α, F.IsFlowLimit η W e.1.1 e.1.2 α → F.IsGroundLimit η NStar e.1.1 e.1.2 (F.transported η ω₀ α) ∧
            (∀ A : F.lllAlgebra η, (A : 𝔅) = F.planePinning η k → F.transported η ωk α (α.symm A) = 0) ∧
            F.IsScreened η C (F.transported η ωk α) (F.transported η ω₀ α) ∧
            F.HasExcessCharge η C ((k : ℝ) / 3) (F.transported η ωk α) (F.transported η ω₀ α)

/-! ## 25. Theorem 1.4 (3): the plateau in infinite volume -/
/-- **Theorem 1.4 (3).** There are states `ω_{λ,φ}`, the limits of the ground states of the spheres with `N` particles
(Theorem 1.1), such that for every chemical potential `μ'` with `|μ' - μ₀| < 3a/4` the same state `ω_{λ,φ}` is pure on `A_LLL`
and a gapped ground state of the dynamics that `δ_{λ,φ}^{(μ')}` generates, with gap at least
`min(1/50, 3a/4 - |μ' - μ₀|) > 0`. -/
def Theorem14Plateau (lamStar : ℝ) (NStar : ℕ) (mu0 a : ℝ) : Prop :=
  ∃ ω : Parameters lamStar → F.lllAlgebra η →L[ℂ] ℂ, (∀ e, F.IsGroundLimit η NStar e.1.1 e.1.2 (ω e)) ∧
    ∀ (e : Parameters lamStar) (mu : ℝ), |mu - mu0| < 3 / 4 * a →
      0 < min (1 / 50) (3 / 4 * a - |mu - mu0|) ∧ IsPure (ω e) ∧
        ∃ τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η, F.IsDynamics η e.1.1 e.1.2 mu τ ∧
          IsGappedGround (ω e) τ (min (1 / 50) (3 / 4 * a - |mu - mu0|))

end SlotFermions

end LaughlinFQHE.Plane

namespace LaughlinFQHE

open Filter Matrix Sphere Plane

/-! ## 1. The choices in front of the theorems exist -/
/-- There is a cutoff `η` as in (B.1): smooth, nonnegative, supported in `(-2, 2)`, positive on `[-1, 1]`. -/
theorem exists_cutoff : ∃ η : ℝ → ℝ, IsCutoff η := by
  sorry

/-- There is a C*-algebra with fermion modes on the slots `Λ_∞`, a vacuum state and gauge automorphisms. -/
theorem exists_fermions : ∃ (𝔅 : Type) (_ : CStarAlgebra 𝔅), Nonempty (SlotFermions 𝔅) := by
  sorry

/-! ## 2. The main theorems -/
/-- **Theorem 1.1.** The clean limit state, the disordered limit states and the spectral flow, purity, gaps on the
neutral and on the whole algebra, and clustering of rapidly local observables faster than every power, uniform in
`|λ| ≤ λ_*` and in the disorder.
For every realization `F` of the slot fermions and every cutoff `η`, given `StabilityInput` and `NorthernInput`. The
constants `λ_*`, `N_*`, `μ₀` are those of the input, fixed before `λ`, `φ` and `N`, and `a = min(μ₀, [2(1 + C_num)]⁻¹)`. -/
theorem theorem_1_1 {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)
    {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem) :
    F.Theorem11 η lamStar NStar mu0 (coercivity mu0 Cnum) := by
  sorry

/-- **Theorem 1.2.** The Hall observable is well defined, neutral, Hermitian and rapidly local. Its expectation is the linear
response (4.11) and equals `1/3`, for `|λ| ≤ λ_*`, every disorder and every filter with `Δ = 1/50`. Given `StabilityInput` and
`NorthernInput`, for every realization `F` of the slot fermions and every cutoff `η`. -/
theorem theorem_1_2 {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)
    {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem) :
    F.Theorem12 η lamStar NStar := by
  sorry

/-- **Theorem 1.3.** For every `k ≥ 1` the `k`-quasihole states of the spheres converge to a pure ground state of energy zero
with excess charge `-k/3`. It is screened at the rate `R⁻²`, and so are its images under the spectral flows, for `|λ| ≤ λ_*`,
with constants that depend neither on `λ` nor on the disorder. Given `StabilityInput`, `NorthernInput` and `PinningInput`, for
every realization `F` of the slot fermions and every cutoff `η`. -/
theorem theorem_1_3 {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)
    {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem)
    {qPin : ℕ} {gammaPin : ℝ} (hP : PinningInput qPin gammaPin) :
    F.Theorem13 η lamStar NStar := by
  sorry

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
      DifferentiableAt ℝ (bulkDensity mu0 lam φ) mu ∧ compressibility mu0 lam φ mu = 0 := by
  sorry

/-- **Theorem 1.4 (3)**, for the infinite plane: for every `μ'` with `|μ' - μ₀| < (3/4) a` the limit states of
Theorem 1.1 are pure gapped ground states of the grand-canonical dynamics on the whole algebra `A_LLL`, with gap at least
`min(1/50, (3/4) a - |μ' - μ₀|) > 0`. The states do not depend on `μ'`. Given `StabilityInput` and `NorthernInput`, for
every realization `F` of the slot fermions and every cutoff `η`. -/
theorem theorem_1_4_plane {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)
    {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem) :
    F.Theorem14Plateau η lamStar NStar mu0 (coercivity mu0 Cnum) := by
  sorry

end LaughlinFQHE
