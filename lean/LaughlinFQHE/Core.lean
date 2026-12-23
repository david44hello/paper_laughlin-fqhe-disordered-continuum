/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-!
# Quantities of Sections 2, 4 and 5

Coefficients, kernels and integrals that the section files use, beside the definitions of `Defs/Model.lean`:

- Section 2.1: expansion coefficients `coherentCoeff` of the coherent states, `V₁` pair coefficients `v1PairCoeff`, pair
  functions `v1PairWavefn`, the two-particle kernel `v1PairKernel`;
- Section 2.2: binomial and Poisson weights, spherical pair coefficients `v1SphPairCoeff`, matrix elements of the rotations
  of the sphere and of the magnetic translations;
- Section 4: the Gaussian integral `bergmanChernTrace` of Proposition 4.2, boxes and ramps;
- Section 5: `shiftCoherentTerm`, the block generator `blockSkewGen`, the cutoffs `chiHat` and `gCutoff`.
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators
open MeasureTheory

/-! ## 1. Planar LLL Bargmann-Fock Geometry and Haldane V₁ Pair Kernel (Section 2.1) -/

/-- Fock-Bargmann expansion coefficient `c_j(w) = ⟨ϕ_j, k_w^{(∞)}⟩` of the normalized coherent
state `k_w^{(∞)}` (Eq. (2.2)). -/
noncomputable def coherentCoeff (w : ℂ) (j : ℕ) : ℂ :=
  ((starRingEnd ℂ w / (Real.sqrt 2 : ℂ)) ^ j / (Real.sqrt (j.factorial : ℝ) : ℂ)) *
    Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ))

/-- Two-particle diagonal magnetic translation `(W_a^{⊗ 2} Ψ)(z₁, z₂)`. -/
noncomputable def magTransTwo (a : ℂ) (Ψ : ℂ → ℂ → ℂ) (z₁ z₂ : ℂ) : ℂ :=
  magTrans a (fun u₁ => magTrans a (fun u₂ => Ψ u₁ u₂) z₂) z₁

/-- Positive Haldane `V₁` pair expansion coefficient `v_{b-1}^{(∞)}(i, j)` for `i + j = b`,
`0 ≤ i < j` (Eq. (2.5)). -/
noncomputable def v1PairCoeff (b i j : ℕ) : ℝ :=
  ((j : ℝ) - (i : ℝ)) *
    Real.sqrt (((b - 1).factorial : ℝ) /
      ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * (j.factorial : ℝ)))

/-- Planar relative-angular-momentum-one pair basis wavefunction
`v_{b-1}^{(∞)}(z₁, z₂) = -ϕ_{b-1}(Z) ϕ₁(ζ)` (Eq. (2.5)). -/
noncomputable def v1PairWavefn (b : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  -(fockBargmann (b - 1) ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) *
    fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ)))

/-- Integral kernel of the planar Haldane `V₁` pair projector
`P^{(1)} = Π_CM ⊗ |ϕ₁(ζ)⟩⟨ϕ₁(ζ)|` (Lemma 2.1, Eq. (2.6)). -/
noncomputable def v1PairKernel (z₁ z₂ w₁ w₂ : ℂ) : ℂ :=
  bergmanKernel ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) ((w₁ + w₂) / (Real.sqrt 2 : ℂ)) *
    fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) *
    starRingEnd ℂ (fockBargmann 1 ((w₁ - w₂) / (Real.sqrt 2 : ℂ)))

/-! ## 2. Spherical-to-Planar Curvature Quantities (Section 2.2) -/

/-- Spherical coherent-state binomial probability weight `p_{q,m}(j)` extended by `0` for `j > q`
(Eq. (2.10)). -/
noncomputable def binomWeight (q : ℕ) (m : ℝ) (j : ℕ) : ℝ :=
  if j ≤ q then
    (Nat.choose q j : ℝ) * (m / (q : ℝ)) ^ j * (1 - m / (q : ℝ)) ^ (q - j)
  else 0

/-- Planar coherent-state Poisson probability weight `p_{∞,m}(j) = (m^j / j!) exp(-m)`
(Section 2.2). -/
noncomputable def poissonWeight (m : ℝ) (j : ℕ) : ℝ :=
  (m ^ j / (j.factorial : ℝ)) * Real.exp (-m)

/-- Squared ratio `(v_{b-1}^{(q)}(i,j) / v_{b-1}^{(∞)}(i,j))^2` of spherical to planar `V₁` pair
coefficients (Lemma 2.2(2)). -/
noncomputable def v1PairRatioSq (q b i j : ℕ) : ℝ :=
  (∏ r ∈ Finset.range i, (1 - (r : ℝ) / (q : ℝ))) *
    (∏ s ∈ Finset.range j, (1 - (s : ℝ) / (q : ℝ))) /
    (∏ u ∈ Finset.Ico 1 b, (1 - ((u : ℝ) + 1) / (2 * (q : ℝ))))

/-- Spherical `V₁` pair basis coefficient `v_{b-1}^{(q)}(i, j)` (Lemma 2.2(2)). -/
noncomputable def v1SphPairCoeff (q b i j : ℕ) : ℝ :=
  v1PairCoeff b i j * Real.sqrt (v1PairRatioSq q b i j)

/-- Exact finite-sphere `SU(2)` rotation matrix element `⟨ϕ_k, J_q U_q(g_{q,a}) e_j^{(q)}⟩`
(Lemma 2.2(3)). -/
noncomputable def su2MatrixElem (q j k : ℕ) (a : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (min j k + 1),
    (Nat.choose j r : ℂ) *
      (((Real.sqrt (Nat.choose q j : ℝ) * (Nat.choose (q - j) (k - r) : ℝ)) /
        Real.sqrt (Nat.choose q k : ℝ)) : ℂ) *
      ((Real.sqrt (1 - Complex.normSq a / (2 * (q : ℝ))) ^ (q + 2 * r - j - k) : ℝ) : ℂ) *
      (-a / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (j - r) *
      (starRingEnd ℂ a / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (k - r)

/-- Exact planar magnetic-translation matrix element `⟨ϕ_k, W_a ϕ_j⟩` (Lemma 2.2(3)). -/
noncomputable def magTransMatrixElem (j k : ℕ) (a : ℂ) : ℂ :=
  Complex.exp (-((Complex.normSq a : ℝ) / 4 : ℂ)) *
    ∑ r ∈ Finset.range (min j k + 1),
      (Nat.choose j r : ℂ) *
        ((-a / (Real.sqrt 2 : ℂ)) ^ (j - r) *
          (starRingEnd ℂ a / (Real.sqrt 2 : ℂ)) ^ (k - r) /
          ((k - r).factorial : ℂ)) *
        (Real.sqrt ((k.factorial : ℝ) / (j.factorial : ℝ)) : ℂ)

/-! ## 3. Bergman Chern Commutator, Staggered-Box, and Ramp Geometry (Section 4) -/

/-- Euclidean distance on `ℝ × ℝ`. -/
noncomputable def dist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- 4D Gaussian generating integral `I(λ)` for the Bergman Chern commutator (Proposition 4.2). -/
noncomputable def bergmanChernGen (lam : ℝ) : ℂ :=
  (1 / ((2 * Real.pi : ℂ) ^ 3)) *
    ∫ a : ℝ × ℝ, ∫ b : ℝ × ℝ,
      Complex.exp (-((((a.1 ^ 2 + a.2 ^ 2 + b.1 ^ 2 + b.2 ^ 2 -
        (a.1 * b.1 + a.2 * b.2)) / 2 : ℝ) : ℂ)) -
        Complex.I * (lam : ℂ) * ((a.1 * b.2 - a.2 * b.1 : ℝ) : ℂ))

/-- Exact 4D integral representation of `Tr_{H_LLL}(C_{(0,0)})` (Proposition 4.2, Eq. (4.3)). -/
noncomputable def bergmanChernTrace : ℂ :=
  (1 / ((2 * Real.pi : ℂ) ^ 3)) *
    ∫ a : ℝ × ℝ, ∫ b : ℝ × ℝ,
      Complex.exp (-((((a.1 ^ 2 + a.2 ^ 2 + b.1 ^ 2 + b.2 ^ 2 -
        (a.1 * b.1 + a.2 * b.2)) / 2 : ℝ) : ℂ)) -
        (Complex.I / 2) * ((a.1 * b.2 - a.2 * b.1 : ℝ) : ℂ)) *
        ((a.1 * b.2 - a.2 * b.1 : ℝ) : ℂ)

/-- Point `p` lies on the boundary of the staggered rectangle
`B₁(M) = [0, 2M] × [-2M, 2M]` (Eq. (4.4)). -/
def onBox1Boundary (M : ℝ) (p : ℝ × ℝ) : Prop :=
  ((p.1 = 0 ∨ p.1 = 2 * M) ∧ -2 * M ≤ p.2 ∧ p.2 ≤ 2 * M) ∨
  ((p.2 = -2 * M ∨ p.2 = 2 * M) ∧ 0 ≤ p.1 ∧ p.1 ≤ 2 * M)

/-- Point `q` lies on the boundary of the staggered rectangle
`B₂(M) = [-M, M] × [0, M]` (Eq. (4.4)). -/
def onBox2Boundary (M : ℝ) (q : ℝ × ℝ) : Prop :=
  ((q.1 = -M ∨ q.1 = M) ∧ 0 ≤ q.2 ∧ q.2 ≤ M) ∨
  ((q.2 = 0 ∨ q.2 = M) ∧ -M ≤ q.1 ∧ q.1 ≤ M)

/-- 1-Lipschitz ramp function `R_L(x) = min(max(x + L, 0), 2L)` (Eq. (4.18)). -/
def rampFunc (L x : ℝ) : ℝ :=
  min (max (x + L) 0) (2 * L)

/-! ## 4. Quasihole Shift-Dilation, Isometric Block Exponential, and Cutoffs (Section 5) -/

/-- `j`-th coefficient difference in `ι₁^* k_z^{(∞)} - e^{-i arg x} W_{a_x} k_z^{(∞)}`
with `a_x = -x / |x|^2` and `e^{-i arg x} = x̄ / |x|` (Lemma 5.2(1), Eq. (5.3)). -/
noncomputable def shiftCoherentTerm (x z : ℂ) (j : ℕ) : ℂ :=
  let ax : ℂ := -x / ((Complex.normSq x : ℝ) : ℂ)
  coherentCoeff z (j + 1) -
    (starRingEnd ℂ x / (‖x‖ : ℂ)) *
      Complex.exp ((starRingEnd ℂ ax * z - ax * starRingEnd ℂ z) / 4) *
      coherentCoeff (z + ax) j

/-- Finite-dimensional skew-adjoint block generator `G(J) = (π/2) [[0, J], [-J*, 0]]`
for an isometric dilation `J : ℂ^m → ℂ^p` (Lemma 5.2(2)). -/
noncomputable def blockSkewGen {p m : ℕ} (J : Matrix (Fin p) (Fin m) ℂ) :
    Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) • Matrix.fromBlocks 0 J (-J.conjTranspose) 0

/-- Smooth Fock-Bargmann radial cutoff symbol `χ̂_R(j)` (Proposition 5.4). -/
noncomputable def chiHat (χ : ℝ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ),
    χ ((u - R ^ 2 / 2) / R ^ (3 / 2 : ℝ)) * (u ^ j * Real.exp (-u) / (j.factorial : ℝ))

/-- Nonnegative radial cutoff density `g_R(u) = -d/du χ((u - R^2/2)/R^{3/2})`
(Proposition 5.4). -/
noncomputable def gCutoff (χ : ℝ → ℝ) (R u : ℝ) : ℝ :=
  -deriv (fun t => χ ((t - R ^ 2 / 2) / R ^ (3 / 2 : ℝ))) u

end LaughlinFQHE
