/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Core Definitions for `LaughlinFQHE`

Shared mathematical definitions and explicit typed interfaces for the Lean 4 formalization of
*Laughlin's (1983) One-Third Fractional Quantum Hall Phase Holds in Disordered Continua* (`v1.00`):

- Section 2.1: Planar Fock-Bargmann basis `fockBargmann`, Bergman kernel `bergmanKernel`,
  normalized coherent states `coherentState` and expansion coefficients `coherentCoeff`,
  magnetic translation operator `magTrans`, Haldane `V₁` pair coefficients `v1PairCoeff`,
  pair wavefunctions `v1PairWavefn`, and two-particle projection kernel `v1PairKernel`;
- Section 2.2: Binomial and Poisson weights `binomWeight`, `poissonWeight`, spherical-to-planar
  pair-vector coefficients `v1SphPairCoeff`, and `SU(2)` / magnetic-translation matrix elements
  `su2MatrixElem`, `magTransMatrixElem`;
- Section 4: Bergman Chern generating integral `bergmanChernGen` and exact trace
  `bergmanChernTrace`, Euclidean 2D distance `dist2`, staggered-box boundary predicates
  `onBox1Boundary`, `onBox2Boundary`, and ramp functions `rampFunc`;
- Section 5: Shift-to-magnetic-translation coherent difference `shiftCoherentTerm`,
  finite-dimensional skew-adjoint block generator `blockSkewGen`, and smooth radial cutoff
  integrals `chiHat`, `gCutoff`;
- Sections 3, 4, 5, 6: Transparent explicit typed interfaces (`SphericalPlanarLimitSystem`,
  `ContinuumKuboSystem`, `QuasiholeSystem`, `GrandCanonicalFockSystem`) recording the imported
  spherical stability/coercivity inputs of OpenAI (2026a, 2026b) and the infinite-dimensional
  CAR/GNS/Lieb-Robinson functional-analytic interfaces.
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators
open MeasureTheory

/-! ## 1. Planar LLL Bargmann-Fock Geometry and Haldane V₁ Pair Kernel (Section 2.1) -/

/-- Orthonormal planar Fock-Bargmann basis function `ϕ_j(z)` in symmetric gauge (`ℓ_B = 1`,
`B = 1`, Eq. (2.1)). -/
noncomputable def fockBargmann (j : ℕ) (z : ℂ) : ℂ :=
  (z ^ j) / (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ) *
    Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ))

/-- Orthogonal planar LLL Bergman projector kernel `Π(z, w)` (Eq. (2.2)). -/
noncomputable def bergmanKernel (z w : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    Complex.exp (-((((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) -
      2 * z * starRingEnd ℂ w) / 4))

/-- Normalized planar LLL coherent state `k_w^{(∞)}(z) = √(2π) Π(z, w)` (Eq. (2.2)). -/
noncomputable def coherentState (w z : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * bergmanKernel z w

/-- Fock-Bargmann expansion coefficient `c_j(w) = ⟨ϕ_j, k_w^{(∞)}⟩` of the normalized coherent
state `k_w^{(∞)}` (Eq. (2.2)). -/
noncomputable def coherentCoeff (w : ℂ) (j : ℕ) : ℂ :=
  ((starRingEnd ℂ w / (Real.sqrt 2 : ℂ)) ^ j / (Real.sqrt (j.factorial : ℝ) : ℂ)) *
    Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ))

/-- Magnetic translation unitary `(W_a ψ)(z) = exp((z ā - z̄ a)/4) ψ(z - a)` (Eq. (2.3)). -/
noncomputable def magTrans (a : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((z * starRingEnd ℂ a - starRingEnd ℂ z * a) / 4) * ψ (z - a)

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

/-! ## 5. Sector Minimum Helper (Section 6) -/

/-- Exact minimum of a real-valued sequence `f` over sectors `0 ≤ n ≤ m`. -/
def minSectorEnergy (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | m + 1 => min (minSectorEnergy f m) (f (m + 1))

/-! ## 6. Explicit Typed Interfaces for Theorems 1.1–1.4 -/

/-- Explicit interface for Theorem 1.1 (Propositions 3.3, 3.4, 3.5), recording the imported
spherical comparison and coercivity bounds of OpenAI (2026a, 2026b) together with the
planar CAR/GNS/Lieb-Robinson interfaces. -/
structure SphericalPlanarLimitSystem where
  Obs : Type
  Disorder : Type
  obsNorm : Obs → ℝ
  obsSub : Obs → Obs → Obs
  isNeutral : Obs → Prop
  isRloc : Obs → Prop
  rlocNorm : (ℝ × ℝ) → ℝ → Obs → ℝ
  numOp0 : Obs
  lamStar : ℝ
  hlamStar_pos : 0 < lamStar
  hlamStar_le : lamStar ≤ 1
  μ₀ : ℝ
  hμ₀_pos : 0 < μ₀
  g : ℝ
  hg_pos : 0 < g
  C₁ : ℝ
  hC₁_nonneg : 0 ≤ C₁
  hC₁Lam : C₁ * lamStar ≤ 1 / 4
  D₀ : ℝ
  hD₀_pos : 0 < D₀
  Cstep : ℝ
  hCstep_nonneg : 0 ≤ Cstep
  NStar : ℕ
  hNStar_ge : 2 ≤ NStar
  ω0Fin : ℕ → Obs → ℂ
  αFin : ℕ → ℝ → Disorder → Obs → Obs
  αInf : ℝ → Disorder → Obs → Obs
  hRlocNorm_nonneg : ∀ x D A, 0 ≤ rlocNorm x D A
  hObsNorm_nonneg : ∀ A, 0 ≤ obsNorm A
  hObsNorm_le_rloc : ∀ x D A, obsNorm A ≤ rlocNorm x D A
  hω0Fin_sub : ∀ N A B, ω0Fin N (obsSub A B) = ω0Fin N A - ω0Fin N B
  hω0Fin_bound : ∀ N A, ‖ω0Fin N A‖ ≤ obsNorm A
  hAlpha_rloc : ∀ s φ A, |s| ≤ lamStar → isRloc A → isRloc (αInf s φ A)
  /-- Internal shell-summed reduction of OpenAI (2026b, Lemma 5.4) northern comparison. -/
  hStepCauchy : ∀ (N : ℕ) (A : Obs), 1 ≤ N → isRloc A →
    ‖ω0Fin (N + 1) A - ω0Fin N A‖ ≤ Cstep * rlocNorm (0, 0) D₀ A / ((N : ℝ) ^ 2)
  /-- Exact `SU(2)`-invariant one-particle filling at `q = 3(N - 1)`. -/
  hFillFin : ∀ (N : ℕ), NStar ≤ N → ω0Fin N numOp0 = (((N : ℝ) / (3 * (N : ℝ) - 2)) : ℂ)
  hNumOp0_rloc : isRloc numOp0
  /-- Strong norm convergence of finite-sphere spectral flow (Proposition 3.2(2)). -/
  hAlphaConv : ∀ (s : ℝ) (φ : Disorder) (A : Obs), |s| ≤ lamStar →
    Filter.Tendsto (fun N => obsNorm (obsSub (αFin N s φ A) (αInf s φ A)))
      Filter.atTop (nhds 0)
  /-- Finite-sphere and planar neutral/grand-canonical GNS quadratic forms. -/
  dirichletNeutFin : ℕ → ℝ → Disorder → Obs → ℝ
  dirichletNeut : ℝ → Disorder → Obs → ℝ
  dirichletGCFin : ℕ → ℝ → Disorder → Obs → ℝ
  dirichletGC : ℝ → Disorder → Obs → ℝ
  varNormFin : ℕ → ℝ → Disorder → Obs → ℝ
  varNorm : ℝ → Disorder → Obs → ℝ
  hVarNonneg : ∀ N s φ A, 0 ≤ varNormFin N s φ A
  hDirNeutConv : ∀ s φ A, |s| ≤ lamStar → isRloc A → isNeutral A →
    Filter.Tendsto (fun N => dirichletNeutFin N s φ A) Filter.atTop
      (nhds (dirichletNeut s φ A))
  hDirGCConv : ∀ s φ A, |s| ≤ lamStar → isRloc A →
    Filter.Tendsto (fun N => dirichletGCFin N s φ A) Filter.atTop
      (nhds (dirichletGC s φ A))
  hVarConv : ∀ s φ A, |s| ≤ lamStar → isRloc A →
    Filter.Tendsto (fun N => varNormFin N s φ A) Filter.atTop (nhds (varNorm s φ A))
  /-- Internal integrated finite-sphere neutral gap from OpenAI (2026a, 2026b):
  `(1 - C₁|s|)(1/25)` for `N ≥ NStar`. -/
  hGapNeutFin : ∀ N s φ A, NStar ≤ N → |s| ≤ lamStar → isRloc A → isNeutral A →
    dirichletNeutFin N s φ A ≥ (1 - C₁ * |s|) * (1 / 25 : ℝ) * varNormFin N s φ A
  /-- Internal integrated finite-sphere coercive Fock gap from OpenAI (2026b, Prop. 7.4,
  Prop. 8.1, and Eq. (8.10)): `(1 - C₁|s|) g` for `N ≥ NStar`. -/
  hGapGCFin : ∀ N s φ A, NStar ≤ N → |s| ≤ lamStar → isRloc A →
    dirichletGCFin N s φ A ≥ (1 - C₁ * |s|) * g * varNormFin N s φ A
  /-- Connected correlation `ω_{s,φ}(AB) - ω_{s,φ}(A) ω_{s,φ}(B)` and its Hastings-Koma
  spectral/Lieb-Robinson decomposition (Proposition 3.5). -/
  connCorr : ℝ → Disorder → Obs → Obs → ℂ
  expFilterCorr : ℝ → Disorder → Obs → Obs → ℝ → ℂ
  filterTermI : ℝ → Disorder → Obs → Obs → ℝ → ℝ → ℂ
  filterTermII : ℝ → Disorder → Obs → Obs → ℝ → ℝ → ℂ
  filterTermIII : ℝ → Disorder → Obs → Obs → ℝ → ℝ → ℂ
  C₀ : ℝ
  hC₀_nonneg : 0 ≤ C₀
  L₀ : ℝ
  hRlocMono : ∀ x D₁ D₂ A, D₁ ≤ D₂ → rlocNorm x D₁ A ≤ rlocNorm x D₂ A
  hCorrBoundTriv : ∀ s φ A B, |s| ≤ lamStar →
    ‖connCorr s φ A B‖ ≤ 2 * obsNorm A * obsNorm B
  hCorrHeatApprox : ∀ s φ y A B b, |s| ≤ lamStar → isRloc A → isRloc B → 0 < b →
    ‖connCorr s φ A B - expFilterCorr s φ A B b‖ ≤
      C₀ * b * obsNorm A * rlocNorm y L₀ B
  hCorrSplit : ∀ s φ A B α b, |s| ≤ lamStar → isRloc A → isRloc B → 0 < α → 0 < b →
    expFilterCorr s φ A B b =
      filterTermI s φ A B α b + filterTermII s φ A B α b + filterTermIII s φ A B α b
  hTermIBound : ∀ s φ A B α b, |s| ≤ lamStar → isRloc A → isRloc B → 0 < α → 0 < b →
    ‖filterTermI s φ A B α b‖ ≤
      obsNorm A * obsNorm B * ((1 / 2) * Real.exp (-((3 / 4 * g) ^ 2) / (4 * α)))
  hTermIIIBound : ∀ s φ A B α b, |s| ≤ lamStar → isRloc A → isRloc B → 0 < α → 0 < b →
    2 * α * b ≤ (3 / 4 * g) / 2 → α * b ^ 2 ≤ 1 / 2 →
    ‖filterTermIII s φ A B α b‖ ≤
      obsNorm A * obsNorm B *
        (2 * α * b ^ 2 + Real.exp (-((3 / 4 * g) ^ 2) / (16 * α)))
  hTermIIBound : ∀ (D : ℝ), 0 < D →
    ∃ (C_LR M_L L' : ℝ), 0 ≤ C_LR ∧ 0 ≤ M_L ∧ L₀ ≤ L' ∧
      ∀ s φ x y A B α S b, |s| ≤ lamStar → isRloc A → isRloc B →
        0 < α → 0 < S → 0 < b →
        ‖filterTermII s φ A B α b‖ ≤
          (1 / (2 * Real.pi)) *
            (C_LR * (1 + S) ^ M_L * rlocNorm x L' A * rlocNorm y L' B *
              (1 + dist2 x y) ^ (-(D + 1)) *
              (∫ t in (-S)..S, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹) +
            2 * obsNorm A * obsNorm B *
              (∫ t in {t : ℝ | S < |t|},
                Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2)))

/-- Explicit interface for Theorem 1.2 (Proposition 4.5, Theorem 4.7, Theorem 4.10), encoding the
continuum LLL Kubo observable, staggered-box decomposition, compact-disorder localization, and
double-cutoff ramp-averaging identity. -/
structure ContinuumKuboSystem where
  Disorder : Type
  lamStar : ℝ
  hlamStar_pos : 0 < lamStar
  hlamStar_le : lamStar ≤ 1
  cutoff : Disorder → ℝ → Disorder
  chernExpect : ℝ → Disorder → ℝ → ℝ → ℂ
  dressComm : ℝ → Disorder → ℝ → ℝ → ℂ
  boxQComm : ℝ → ℝ → Disorder → ℂ
  boxKComm : ℝ → ℝ → Disorder → ℂ
  cornerComm : Disorder → ℝ → Int → Int → ℂ
  C_box : ℝ
  hC_box_nonneg : 0 ≤ C_box
  C_rem : ℝ
  hC_rem_nonneg : 0 ≤ C_rem
  C_cut : ℝ
  hC_cut_nonneg : 0 ≤ C_cut
  C_lat : ℝ
  hC_lat_nonneg : 0 ≤ C_lat
  /-- Finite-box cancellation `ω([Q_{B₁}, Q_{B₂}]) = ω([K_{B₁}, K_{B₂}])` (Eq. (4.10)). -/
  hBoxCancel : ∀ M s φ, 2 ≤ M → |s| ≤ lamStar → boxQComm M s φ = boxKComm M s φ
  /-- Staggered-box two-corner trace & dressing decomposition (Lemmas 4.3 & 4.6). -/
  hTwoCorner : ∀ M s φ, 2 ≤ M → |s| ≤ lamStar →
    ‖(boxQComm M s φ - boxKComm M s φ) -
      ((chernExpect s φ 0 0 - dressComm s φ 0 0) -
        (chernExpect s φ 0 M - dressComm s φ 0 M))‖ ≤ C_box / M ^ 2
  /-- Remote clean-corner localization for compactly supported disorder `φ_R` (Theorem 4.7). -/
  hRemoteClean : ∀ R M s φ, 1 ≤ R → 4 * R ≤ M → |s| ≤ lamStar →
    ‖(chernExpect s (cutoff φ R) 0 M - dressComm s (cutoff φ R) 0 M) -
      (chernExpect 0 (cutoff φ R) 0 M - dressComm 0 (cutoff φ R) 0 M)‖ ≤
      C_rem / (M - R) ^ 2
  /-- Independence of the clean (`λ = 0`) state from `φ` and magnetic-translation invariance. -/
  hCleanIndep : ∀ φ₁ φ₂ a b,
    chernExpect 0 φ₁ a b = chernExpect 0 φ₂ a b ∧ dressComm 0 φ₁ a b = dressComm 0 φ₂ a b
  hCleanTransInv : ∀ φ a b,
    chernExpect 0 φ a b = chernExpect 0 φ 0 0 ∧ dressComm 0 φ a b = dressComm 0 φ 0 0
  /-- Tail approximation `φ_R → φ` at the origin (Theorem 4.7). -/
  hCutoffOrigin : ∀ R s φ, 1 ≤ R → |s| ≤ lamStar →
    ‖(2 * Real.pi * Complex.I) * (chernExpect s φ 0 0 - dressComm s φ 0 0) -
      (2 * Real.pi * Complex.I) *
        (chernExpect s (cutoff φ R) 0 0 - dressComm s (cutoff φ R) 0 0)‖ ≤
      C_cut / R ^ 2
  /-- Clean 1-RDM evaluation `ω₀(dΓ(C_{(0,0)})) = (1/3) Tr(C_{(0,0)})` (Prop. 3.3 & Eq. (4.17)). -/
  hCleanChern : ∀ φ, chernExpect 0 φ 0 0 = (1 / 3 : ℂ) * bergmanChernTrace
  /-- Double-cutoff `4L^2` spatial ramp-averaging identity (Lemma 4.9, Eq. (4.21)). -/
  hRampAvg : ∀ L φ, 1 ≤ L →
    ((4 * L ^ 2 : ℝ) : ℂ) * dressComm 0 φ 0 0 =
      cornerComm φ L (-1) (-1) + cornerComm φ L (-1) 1 +
      cornerComm φ L 1 (-1) + cornerComm φ L 1 1
  /-- Uniform rapid-locality lattice sum bound at each of the four corners `(σL, τL)`
  (Eq. (4.20) & Theorem 4.10). -/
  hCornerBound : ∀ L φ σ τ, 1 ≤ L → (σ = -1 ∨ σ = 1) → (τ = -1 ∨ τ = 1) →
    ‖cornerComm φ L σ τ‖ ≤
      C_lat * ∑' p : ℤ × ℤ,
        (1 + Real.sqrt (((p.1 : ℝ) - (σ : ℝ) * L) ^ 2 +
          ((p.2 : ℝ) - (τ : ℝ) * L) ^ 2)) ^ (-4 : ℝ)

/-- Continuum Kubo Hall conductance `σ_H(ω_{λ,φ})` defined by Eq. (4.8). -/
noncomputable def ContinuumKuboSystem.sigmaH (S : ContinuumKuboSystem) (s : ℝ)
    (φ : S.Disorder) : ℂ :=
  (2 * Real.pi * Complex.I) * (S.chernExpect s φ 0 0 - S.dressComm s φ 0 0)

/-- Explicit interface for Theorem 1.3 (Propositions 5.3, 5.4, 5.5), recording the north-flipped
single-flux pinning transport (Lemma A.2), shift-to-magnetic-translation dilation (Lemma 5.2(2)),
core-and-shell decompositions, and disk/smoothed number expectations. -/
structure QuasiholeSystem where
  SlotObs : Type
  Obs : Type
  Disorder : Type
  lamStar : ℝ
  hlamStar_pos : 0 < lamStar
  hlamStar_le : lamStar ≤ 1
  slotNorm : SlotObs → ℝ
  obsNorm : Obs → ℝ
  isNeutralSlot : SlotObs → Prop
  isNeutralObs : Obs → Prop
  suppInBall : (ℝ × ℝ) → ℝ → SlotObs → Prop
  cPhys : SlotObs → Obs
  rlocNorm12 : (ℝ × ℝ) → Obs → ℝ
  ωClean : ℕ → Obs → ℂ
  αInf : ℝ → Disorder → Obs → Obs
  βPin : Obs → Obs
  shiftComp : Obs → Obs
  magShift : (ℝ × ℝ) → Obs → Obs
  numDisk : ℝ → Obs
  numSmooth : ℝ → Obs
  hSlotNorm_nonneg : ∀ A, 0 ≤ slotNorm A
  hRloc12_nonneg : ∀ x O, 0 ≤ rlocNorm12 x O
  hCPhys_bound : ∀ A, obsNorm (cPhys A) ≤ slotNorm A
  hAlpha_bound : ∀ s φ O, |s| ≤ lamStar → obsNorm (αInf s φ O) ≤ obsNorm O
  hBetaPin_bound : ∀ O, obsNorm (βPin O) ≤ obsNorm O
  hωClean_bound : ∀ m O, ‖ωClean m O‖ ≤ obsNorm O
  hω0_magInv : ∀ x O, ωClean 0 (magShift x O) = ωClean 0 O
  /-- Single-flux pinning recursion `ω_0^{(m)} = ω_0^{(m-1)} ∘ β_pin ∘ (Γ(ι₁)^* · Γ(ι₁))`
  (Lemma 5.1(3)). -/
  hPinStep : ∀ m O, ωClean (m + 1) O = ωClean m (βPin (shiftComp O))
  /-- Paper-internal north-flipped single-flux pinning transport bound (Appendix A, Lemma A.2(1)). -/
  C_pin : ℝ
  hC_pin_nonneg : 0 ≤ C_pin
  hPinTransport : ∀ m B x t, isNeutralSlot B → suppInBall x t B →
    2 ≤ t → 4 * t ≤ dist2 x (0, 0) →
    ‖ωClean m (βPin (cPhys B)) - ωClean m (cPhys B)‖ ≤
      C_pin * slotNorm B * (1 + t) ^ 8 / (dist2 x (0, 0)) ^ 2
  /-- Shift-to-magnetic-translation comparison on physical compressions (Lemma 5.2(2)). -/
  C_sh : ℝ
  hC_sh_nonneg : 0 ≤ C_sh
  hShiftToMag : ∀ m A x r, isNeutralSlot A → suppInBall x r A →
    2 ≤ r → 4 * r ≤ dist2 x (0, 0) →
    ‖ωClean m (βPin (shiftComp (cPhys A))) - ωClean m (βPin (magShift x (cPhys A)))‖ ≤
      C_sh * slotNorm A * (1 + r) ^ 4 / (dist2 x (0, 0)) ^ 2
  /-- Core-and-shell dyadic decomposition for magnetic shift `β_{a_x}(C_phys(A))`
  (Proposition 5.3, Step 3). -/
  C₀ : ℝ
  hC₀_ge : 2 ≤ C₀
  C_core : ℝ
  hC_core_nonneg : 0 ≤ C_core
  C_shell : ℝ
  hC_shell_nonneg : 0 ≤ C_shell
  hShiftDecomp : ∀ (A : SlotObs) (x : ℝ × ℝ) (r : ℝ),
    isNeutralSlot A → suppInBall x r A → 2 ≤ r → 8 * C₀ * r ≤ dist2 x (0, 0) →
    ∃ (x' : ℝ × ℝ) (B : ℕ → SlotObs),
      dist2 x (0, 0) / 2 ≤ dist2 x' (0, 0) ∧
      (∀ ν, isNeutralSlot (B ν)) ∧
      (∀ ν, suppInBall x' ((2 : ℝ) ^ ν * C₀ * r) (B ν)) ∧
      slotNorm (B 0) ≤ C_core * slotNorm A ∧
      (∀ ν, 1 ≤ ν →
        slotNorm (B ν) ≤ C_shell * slotNorm A * (1 + r) ^ 2 *
          ((2 : ℝ) ^ ν * C₀ * r) ^ (-12 : ℝ)) ∧
      (∀ m,
        HasSum (fun ν => ωClean m (βPin (cPhys (B ν))) - ωClean m (cPhys (B ν)))
          (ωClean m (βPin (magShift x (cPhys A))) - ωClean m (magShift x (cPhys A))) ∧
        HasSum (fun ν => ωClean m (cPhys (B ν)) - ωClean 0 (cPhys (B ν)))
          (ωClean m (magShift x (cPhys A)) - ωClean 0 (magShift x (cPhys A))))
  /-- Core-and-shell dyadic decomposition for the spectral flow `α_{λ,φ}(C_phys(A))`
  (Proposition 5.3, disordered bound). -/
  C₁_rad : ℝ
  hC₁_rad_ge : 2 ≤ C₁_rad
  hAlphaDecomp : ∀ (s : ℝ) (φ : Disorder) (A : SlotObs) (x : ℝ × ℝ) (r : ℝ),
    |s| ≤ lamStar → isNeutralSlot A → suppInBall x r A →
    2 ≤ r → 4 * C₁_rad * r ≤ dist2 x (0, 0) →
    ∃ (B : ℕ → SlotObs),
      (∀ ν, isNeutralSlot (B ν)) ∧
      (∀ ν, suppInBall x ((2 : ℝ) ^ ν * C₁_rad * r) (B ν)) ∧
      slotNorm (B 0) ≤ C_core * slotNorm A ∧
      (∀ ν, 1 ≤ ν →
        slotNorm (B ν) ≤ C_shell * slotNorm A * (1 + r) ^ 2 *
          ((2 : ℝ) ^ ν * C₁_rad * r) ^ (-12 : ℝ)) ∧
      (∀ k,
        HasSum (fun ν => ωClean k (cPhys (B ν)) - ωClean 0 (cPhys (B ν)))
          (ωClean k (αInf s φ (cPhys A)) - ωClean 0 (αInf s φ (cPhys A))))
  /-- Rapidly local ball-shell expansion (Proposition 5.3, Eq. (5.5')). -/
  C_rloc : ℝ
  hC_rloc_nonneg : 0 ≤ C_rloc
  hRlocDecomp : ∀ (O : Obs) (x : ℝ × ℝ),
    isNeutralObs O → 8 ≤ dist2 x (0, 0) →
    ∃ (B : ℕ → SlotObs),
      (∀ ν, isNeutralSlot (B ν)) ∧
      (∀ ν, suppInBall x ((2 : ℝ) ^ (ν + 1)) (B ν)) ∧
      (∀ ν, slotNorm (B ν) ≤ C_rloc * rlocNorm12 x O * (2 : ℝ) ^ (-(12 * (ν : ℝ)))) ∧
      (∀ k, HasSum (fun ν => ωClean k (cPhys (B ν)) - ωClean 0 (cPhys (B ν)))
          (ωClean k O - ωClean 0 O)) ∧
      (∀ k s φ, |s| ≤ lamStar →
        HasSum (fun ν =>
            ωClean k (αInf s φ (cPhys (B ν))) - ωClean 0 (αInf s φ (cPhys (B ν))))
          (ωClean k (αInf s φ O) - ωClean 0 (αInf s φ O)))
  /-- Annulus comparison between `N_{B_R}` and `Ñ_R` driven by `O(R^{-2})` screening
  (Proposition 5.4, Eq. (5.7)). -/
  C_ann : ℝ
  hC_ann_nonneg : 0 ≤ C_ann
  hAnnulus : ∀ (k : ℕ) (Ck : ℝ), 0 ≤ Ck →
    (∀ A x r, isNeutralSlot A → suppInBall x r A → slotNorm A ≤ 1 →
      2 ≤ r → 4 * r ≤ dist2 x (0, 0) →
      ‖ωClean k (cPhys A) - ωClean 0 (cPhys A)‖ ≤ Ck * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2) →
    ∀ R : ℝ, 4 * ((k : ℝ) + 1) ≤ R →
      ‖(ωClean k (numDisk R) - ωClean 0 (numDisk R)) -
        (ωClean k (numSmooth R) - ωClean 0 (numSmooth R))‖ ≤
        C_ann * Ck / R ^ (1 / 2 : ℝ)
  /-- Single-flux smoothed number decomposition `I_r + II_r` for `4(r + 1) ≤ R`
  (Proposition 5.4 and paper-internal Lemma A.2(2) extension of OpenAI (2026b, Prop. 4.4)). -/
  termI : ℕ → ℝ → ℂ
  termII : ℕ → ℝ → ℂ
  C_I : ℝ
  hC_I_nonneg : 0 ≤ C_I
  C_II : ℕ → ℝ
  hC_II_nonneg : ∀ r, 0 ≤ C_II r
  hSmoothStep : ∀ (r : ℕ) (R : ℝ), 1 ≤ r → 4 * ((r : ℝ) + 1) ≤ R →
    ωClean r (numSmooth R) - ωClean (r - 1) (numSmooth R) = termI r R + termII r R
  hTermIBound : ∀ (r : ℕ) (R : ℝ), 1 ≤ r → 4 * ((r : ℝ) + 1) ≤ R →
    ∃ q : ℕ, ‖termI r R‖ ≤
      C_I * ∫ t in (0 : ℝ)..(Real.sqrt (2 * (q : ℝ))),
        (1 / (1 + t ^ 2 / 2)) *
          (R⁻¹ * (1 + Metric.infDist t
            (Set.Icc R (Real.sqrt (R ^ 2 + 2 * R ^ (3 / 2 : ℝ))))) ^ (-6 : ℝ)) * t
  hTermIIBound : ∀ (r : ℕ) (R : ℝ), 1 ≤ r → 4 * ((r : ℝ) + 1) ≤ R →
    ‖termII r R + (1 / 3 : ℂ)‖ ≤ C_II r / R ^ 2
  /-- Disorder invariance integral bound driven by `O(R^{-2})` screening (Proposition 5.5). -/
  C_dis : ℝ
  hC_dis_nonneg : 0 ≤ C_dis
  C_in : ℝ
  hC_in_nonneg : 0 ≤ C_in
  hDisorderDiff : ∀ (k : ℕ) (Ck : ℝ), 0 ≤ Ck →
    (∀ A x r, isNeutralSlot A → suppInBall x r A → slotNorm A ≤ 1 →
      2 ≤ r → 4 * r ≤ dist2 x (0, 0) →
      ‖ωClean k (cPhys A) - ωClean 0 (cPhys A)‖ ≤ Ck * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2) →
    ∀ s φ R, |s| ≤ lamStar → 2 ≤ R →
      ‖(ωClean k (αInf s φ (numDisk R)) - ωClean 0 (αInf s φ (numDisk R))) -
        (ωClean k (numDisk R) - ωClean 0 (numDisk R))‖ ≤
        C_dis * Ck * (∫ r in Set.Ioi (R / 2), (2 * Real.pi * r) / (r ^ 2 * (1 + |r - R|) ^ 12)) +
          C_in / R ^ 10

/-- Disorder-transported `k`-quasihole state `ω_{λ,φ}^{(k)} := ω_0^{(k)} ∘ α_{λ,φ}`. -/
def QuasiholeSystem.ωDis (Q : QuasiholeSystem) (k : ℕ) (s : ℝ) (φ : Q.Disorder) (O : Q.Obs) : ℂ :=
  Q.ωClean k (Q.αInf s φ O)

/-- Explicit interface for Theorem 1.4 (Section 6), recording the full-Fock-space coercivity
and `N`-sector gap inputs of OpenAI (2026b, Propositions 7.4, 8.1 and Section 8.2). -/
structure GrandCanonicalFockSystem where
  Disorder : Type
  Obs : Type
  isRloc : Obs → Prop
  μ₀ : ℝ
  hμ₀_pos : 0 < μ₀
  C_num : ℝ
  hC_num_nonneg : 0 ≤ C_num
  lamStar : ℝ
  hlamStar_pos : 0 < lamStar
  hlamStar_le : lamStar ≤ 1
  C₁ : ℝ
  hC₁_nonneg : 0 ≤ C₁
  hC₁Lam : C₁ * lamStar ≤ 1 / 4
  NStar : ℕ
  hNStar_ge : 2 ≤ NStar
  /-- Lowest eigenvalue `E_0^{(n)}(λ, φ_q)` of `H_q(λ, φ_q)` in the `n`-particle sector. -/
  E0 : ℕ → ℕ → ℝ → Disorder → ℝ
  /-- First excited eigenvalue `E_1^{(N)}(λ, φ_q)` in the `N`-particle sector. -/
  E1N : ℕ → ℝ → Disorder → ℝ
  /-- Paper-internal integrated full-Fock-space coercive sector bound from OpenAI (2026b,
  Prop. 7.4, Prop. 8.1, and Eq. (8.10)) (paper Eq. (6.2)). -/
  hCoerciveSector : ∀ (N n : ℕ) (s : ℝ) (φ : Disorder),
    NStar ≤ N → n ≤ 3 * (N - 1) + 1 → |s| ≤ lamStar →
    E0 N n s φ - E0 N N s φ - μ₀ * ((n : ℝ) - (N : ℝ)) ≥
      (1 - C₁ * |s|) * min μ₀ (2 * (1 + C_num))⁻¹ * |(n : ℝ) - (N : ℝ)|
  /-- Uniform `N`-sector gap `≥ Δ_* = 1/50` from OpenAI (2026b, Theorem 1.1). -/
  hNSectorGap : ∀ (N : ℕ) (s : ℝ) (φ : Disorder),
    NStar ≤ N → |s| ≤ lamStar → E1N N s φ - E0 N N s φ ≥ (1 / 50 : ℝ)
  /-- Planar grand-canonical GNS Dirichlet form and variance for `ω_{λ,φ}` (`μ'`-independent
  state across `(μ_-, μ_+)`). -/
  dirichletGC : ℝ → Disorder → ℝ → Obs → ℝ
  varNorm : ℝ → Disorder → Obs → ℝ
  hGNSGapTransfer : ∀ (s : ℝ) (φ : Disorder) (μ' γ : ℝ),
    |s| ≤ lamStar → 0 < γ →
    (∀ N, NStar ≤ N →
      (E1N N s φ - μ' * (N : ℝ)) - (E0 N N s φ - μ' * (N : ℝ)) ≥ γ ∧
      (∀ n, n ≤ 3 * (N - 1) + 1 → n ≠ N →
        (E0 N n s φ - μ' * (n : ℝ)) - (E0 N N s φ - μ' * (N : ℝ)) ≥ γ)) →
    ∀ A, isRloc A → dirichletGC s φ μ' A ≥ γ * varNorm s φ A

/-- Coercivity constant `a = min(μ₀, [2(1 + C_num)]^{-1})` (Section 6, Eq. (6.1)). -/
noncomputable def GrandCanonicalFockSystem.aCoerc (G : GrandCanonicalFockSystem) : ℝ :=
  min G.μ₀ (2 * (1 + G.C_num))⁻¹

/-- Lower plateau endpoint `μ_- = μ₀ - (3/4) a` (Theorem 1.4). -/
noncomputable def GrandCanonicalFockSystem.μMinus (G : GrandCanonicalFockSystem) : ℝ :=
  G.μ₀ - (3 / 4 : ℝ) * G.aCoerc

/-- Upper plateau endpoint `μ_+ = μ₀ + (3/4) a` (Theorem 1.4). -/
noncomputable def GrandCanonicalFockSystem.μPlus (G : GrandCanonicalFockSystem) : ℝ :=
  G.μ₀ + (3 / 4 : ℝ) * G.aCoerc

/-- Uniform grand-canonical gap bound `Δ_GC(μ') = min(1/50, (3/4)a - |μ' - μ₀|)` (Theorem 1.4(1)). -/
noncomputable def GrandCanonicalFockSystem.ΔGC (G : GrandCanonicalFockSystem) (μ' : ℝ) : ℝ :=
  min (1 / 50 : ℝ) ((3 / 4 : ℝ) * G.aCoerc - |μ' - G.μ₀|)

/-- Exact finite-volume grand-canonical pressure
`p_N(μ', λ, φ_q) = -(1 / (2π q)) inf_{0 ≤ n ≤ q + 1} (E_0^{(n)} - μ' n)` with `q = 3(N - 1)`
(Theorem 1.4(2)). -/
noncomputable def GrandCanonicalFockSystem.pressure (G : GrandCanonicalFockSystem)
    (N : ℕ) (μ' s : ℝ) (φ : G.Disorder) : ℝ :=
  -(1 / (2 * Real.pi * (3 * ((N : ℝ) - 1)))) *
    minSectorEnergy (fun n => G.E0 N n s φ - μ' * (n : ℝ)) (3 * (N - 1) + 1)

end LaughlinFQHE
