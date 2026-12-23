/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.NumberPhase
public import LaughlinFQHE.Plane.CleanLimitState
public import LaughlinFQHE.Sphere.CarHom

/-!
# Endomorphisms of `A_LLL` from orthonormal systems, and compressions along them

An orthonormal system `g_0, g_1, ...` in `H_LLL` gives the endomorphism `σ` of `A_LLL` with
`σ(c(ϕ_j)) = c(g_j)`, which keeps the vacuum. The compression of a slot observable `A` along `σ` is the element
`O` of `A_LLL` with `⟨X Ω, O Y Ω⟩ = ⟨σ(X) Ω, A σ(Y) Ω⟩`, that is `O = Γ(V)* A Γ(V)` for the isometry
`V ϕ_j = g_j`. For the identity it is `C_phys`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) (η : ℝ → ℝ)

/-- `σ` is the endomorphism of `A_LLL` with `σ(c(ϕ_j)) = c(g_j)`. -/
structure IsFieldHom (g : ℕ → ℂ → ℂ) (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) : Prop where
  lll : ∀ j, IsLLL (g j)
  map : ∀ (j : ℕ) (A : F.lllAlgebra η), (A : 𝔅) = F.field η (fockBargmann j) →
    (σ A : 𝔅) = F.field η (g j)

/-- `O` is the compression of `A` along `σ`: `⟨X Ω, O Y Ω⟩ = ⟨σ(X) Ω, A σ(Y) Ω⟩` for `X, Y ∈ A_LLL`. -/
def IsCompression (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) (A : 𝔅) (O : F.lllAlgebra η) : Prop :=
  ∀ X Y : F.lllAlgebra η, F.vac (star (X : 𝔅) * O * Y) = F.vac (star (σ X : 𝔅) * A * σ Y)

section Helpers

open scoped Matrix NNReal ENNReal

-- A nonnegative real quadratic polynomial has nonpositive discriminant.
private lemma quad_discrim_le {a b d : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t + d) : b ^ 2 ≤ 4 * a * d := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · have hb : b = 0 := by
      by_contra hb
      have h1 := h (-(d + 1) / b)
      have h2 : b * (-(d + 1) / b) = -(d + 1) := mul_div_cancel₀ _ hb
      linarith
    simp [hb]
  · have h1 := h (-b / (2 * a))
    have ha0 : a ≠ 0 := hpos.ne'
    have h2 : 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + d) = 4 * a * d - b ^ 2 := by
      field_simp [ha0]
      ring
    nlinarith

-- The vacuum expectation of `P* P` equals the cast of its real part.
private lemma vac_mul_star_self_eq_re (P : 𝔅) :
    F.vac (star P * P) = ((F.vac (star P * P)).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [(F.vac_nonneg P).2]

-- Expanding `vac ((t z P + Q)* (t z P + Q))` gives a nonnegative real quadratic in `t`.
private lemma vac_quad_nonneg (P Q : 𝔅) (t : ℝ) :
    0 ≤ (‖F.vac (star P * Q)‖ ^ 2 * (F.vac (star P * P)).re) * t ^ 2 +
      (2 * ‖F.vac (star P * Q)‖ ^ 2) * t + (F.vac (star Q * Q)).re := by
  set z : ℂ := F.vac (star P * Q) with hz
  have hQP : F.vac (star Q * P) = conj z := by
    have hs : star (star P * Q) = star Q * P := by rw [star_mul, star_star]
    rw [← hs]
    exact map_star_of_nonneg F.vac_one F.vac_nonneg (star P * Q)
  have hzz : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hzz' : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let R : 𝔅 := ((t : ℂ) * z) • P + Q
  have hR : star R * R = ((t ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) • (star P * P) +
      ((t : ℂ) * conj z) • (star P * Q) + ((t : ℂ) * z) • (star Q * P) + star Q * Q := by
    have hst : star R = ((t : ℂ) * conj z) • star P + star Q := by
      simp [R, star_add, star_smul, Complex.star_def]
    have hcoeff : ((t : ℂ) * conj z) * ((t : ℂ) * z) = ((t ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      calc ((t : ℂ) * conj z) * ((t : ℂ) * z)
          = ((t : ℂ) * (t : ℂ)) * (conj z * z) := by ring
        _ = ((t ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]; push_cast; ring
    rw [hst, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm, hcoeff]
    abel
  have hre := (F.vac_nonneg R).1
  have hvac : F.vac (star R * R) = ((t ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * F.vac (star P * P) +
      ((t * ‖z‖ ^ 2 : ℝ) : ℂ) + ((t * ‖z‖ ^ 2 : ℝ) : ℂ) + F.vac (star Q * Q) := by
    rw [hR, map_add, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, ← hz, hQP, mul_assoc, hzz, hzz', ← Complex.ofReal_mul]
  rw [hvac] at hre
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  linarith

-- Cauchy-Schwarz inequality for the vacuum state.
private lemma norm_vac_mul_sq_le (P Q : 𝔅) :
    ‖F.vac (star P * Q)‖ ^ 2 ≤ (F.vac (star P * P)).re * (F.vac (star Q * Q)).re := by
  have hd := quad_discrim_le
    (mul_nonneg (sq_nonneg ‖F.vac (star P * Q)‖) (F.vac_nonneg P).1) (F.vac_quad_nonneg P Q)
  rcases eq_or_lt_of_le (sq_nonneg ‖F.vac (star P * Q)‖) with hz0 | hzpos
  · rw [← hz0]
    exact mul_nonneg (F.vac_nonneg P).1 (F.vac_nonneg Q).1
  · nlinarith

-- Operator norm bound on conjugated vacuum expectations.
private lemma vac_conj_le (A Y : 𝔅) :
    (F.vac (star (A * Y) * (A * Y))).re ≤ ‖A‖ ^ 2 * (F.vac (star Y * Y)).re := by
  set r := (F.vac (star Y * Y)).re
  rcases eq_or_lt_of_le (F.vac_nonneg Y).1 with hr0 | hr
  · have hcs := F.norm_vac_mul_sq_le Y (star A * A * Y)
    rw [← hr0, zero_mul] at hcs
    have h0 : F.vac (star Y * (star A * A * Y)) = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (F.vac (star Y * (star A * A * Y)))])
    have heq : star (A * Y) * (A * Y) = star Y * (star A * A * Y) := by
      simp [star_mul, mul_assoc]
    rw [heq, h0, Complex.zero_re]
    exact mul_nonneg (sq_nonneg _) (F.vac_nonneg Y).1
  · let ω : 𝔅 →L[ℂ] ℂ :=
      ((r⁻¹ : ℝ) : ℂ) • (F.vac.comp (ContinuousLinearMap.mulLeftRight ℂ 𝔅 (star Y) Y))
    have hω_app : ∀ B, ω B = ((r⁻¹ : ℝ) : ℂ) * F.vac (star Y * B * Y) := fun B => by
      simp [ω, ContinuousLinearMap.mulLeftRight_apply]
    have h1 : ω 1 = 1 := by
      rw [hω_app, mul_one, F.vac_mul_star_self_eq_re, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
    have hω : ∀ B, 0 ≤ (ω (star B * B)).re ∧ (ω (star B * B)).im = 0 := by
      intro B
      have heq : star Y * (star B * B) * Y = star (B * Y) * (B * Y) := by
        simp [star_mul, mul_assoc]
      rw [hω_app, heq]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      exact ⟨mul_nonneg (inv_nonneg.mpr hr.le) (F.vac_nonneg (B * Y)).1,
        by rw [(F.vac_nonneg (B * Y)).2, mul_zero]⟩
    have hbd : ‖ω (star A * A)‖ ≤ ‖star A * A‖ := norm_map_le_of_nonneg h1 hω (star A * A)
    have hre : (ω (star A * A)).re ≤ ‖A‖ ^ 2 := by
      refine (Complex.re_le_norm _).trans (hbd.trans ?_)
      rw [CStarRing.norm_star_mul_self, sq]
    have heq : star Y * (star A * A) * Y = star (A * Y) * (A * Y) := by
      simp [star_mul, mul_assoc]
    rw [hω_app, heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    have hmul := mul_le_mul_of_nonneg_left hre hr.le
    rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_comm r] at hmul

-- Matrix elements of any observable between vacuum vectors satisfy the Cauchy-Schwarz bound.
private lemma norm_vac_mul_le (A X Y : 𝔅) : ‖F.vac (star X * A * Y)‖ ≤
    ‖A‖ * Real.sqrt (F.vac (star X * X)).re * Real.sqrt (F.vac (star Y * Y)).re := by
  have hx : 0 ≤ (F.vac (star X * X)).re := (F.vac_nonneg X).1
  have hy : 0 ≤ (F.vac (star Y * Y)).re := (F.vac_nonneg Y).1
  have h1 : ‖F.vac (star X * (A * Y))‖ ^ 2 ≤
      (F.vac (star X * X)).re * (F.vac (star (A * Y) * (A * Y))).re :=
    F.norm_vac_mul_sq_le X (A * Y)
  have h2 : (F.vac (star (A * Y) * (A * Y))).re ≤ ‖A‖ ^ 2 * (F.vac (star Y * Y)).re :=
    F.vac_conj_le A Y
  have hsq : ‖F.vac (star X * A * Y)‖ ^ 2 ≤
      (‖A‖ * Real.sqrt (F.vac (star X * X)).re * Real.sqrt (F.vac (star Y * Y)).re) ^ 2 := by
    rw [mul_assoc]
    calc ‖F.vac (star X * (A * Y))‖ ^ 2
        ≤ (F.vac (star X * X)).re * (‖A‖ ^ 2 * (F.vac (star Y * Y)).re) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hx)
      _ = (‖A‖ * Real.sqrt (F.vac (star X * X)).re * Real.sqrt (F.vac (star Y * Y)).re) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
          ring
  have hrhs : 0 ≤ ‖A‖ * Real.sqrt (F.vac (star X * X)).re * Real.sqrt (F.vac (star Y * Y)).re := by
    positivity
  by_contra hlt
  push_neg at hlt
  nlinarith [norm_nonneg (F.vac (star X * A * Y))]

-- The vacuum annihilates every smeared field operator on the right.
private lemma vac_field_right (A : 𝔅) (ψ : ℂ → ℂ) : F.vac (A * F.field η ψ) = 0 := by
  let L : 𝔅 →L[ℂ] ℂ := F.vac.comp (ContinuousLinearMap.mulLeftRight ℂ 𝔅 A 1)
  have hL : ∀ B, L B = F.vac (A * B) := fun B => by
    simp [L, ContinuousLinearMap.mulLeftRight_apply]
  rw [← hL, field]
  by_cases hs : Summable fun x : Slot => braket ψ (atomFn η x) • F.a x
  · rw [L.map_tsum hs]
    simp [hL, mul_smul_comm, map_smul, F.vac_annihilate]
  · rw [tsum_eq_zero_of_not_summable hs, map_zero]

-- The diagonal matrix units sum to the identity matrix.
private lemma single_diag_sum (q : ℕ) :
    ∑ S : Sphere.Occ q, Matrix.single S S (1 : ℂ) = (1 : Sphere.FockOp q) := by
  ext R U
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hRU : R = U
  · subst hRU; simp
  · refine (Finset.sum_eq_zero fun S _ => ?_).trans (if_neg hRU).symm
    rw [if_neg fun h => hRU (h.1.symm.trans h.2)]

-- A matrix unit with nonempty column index factors through an annihilation operator on the right.
private lemma single_eq_mul_annihilate {q : ℕ} {j : Sphere.Orbital q} {S T : Sphere.Occ q}
    (hj : j ∈ T) :
    Matrix.single S T (1 : ℂ) =
      (occSign j T • Matrix.single S (T.erase j) (1 : ℂ)) * Sphere.annihilate q j := by
  ext R U
  simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply,
    smul_eq_mul, annihilate_apply]
  rw [Finset.sum_eq_single (T.erase j)]
  · by_cases hSR : S = R
    · subst hSR
      by_cases hTU : T = U
      · subst hTU
        simp [hj, occSign_mul_self]
      · have hne : ¬ (j ∈ U ∧ T.erase j = U.erase j) := by
          rintro ⟨hjU, her⟩
          exact hTU (by rw [← Finset.insert_erase hj, ← Finset.insert_erase hjU, her])
        simp [hTU, hne]
    · simp [hSR]
  · intro x _ hx
    simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

-- The conjugate transpose of a matrix unit swaps its indices.
private lemma single_conjTranspose {q : ℕ} (S T : Sphere.Occ q) :
    (Matrix.single S T (1 : ℂ))ᴴ = Matrix.single T S (1 : ℂ) := by
  ext R U
  simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]

-- A representation killed on the right by the vacuum vanishes on matrix units with nonempty column.
private lemma vac_map_single_right {q : ℕ} {τ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hτ : ∀ A j, F.vac (A * τ (Sphere.annihilate q j)) = 0)
    {S T : Sphere.Occ q} (hT : T ≠ ∅) : F.vac (τ (Matrix.single S T 1)) = 0 := by
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  rw [single_eq_mul_annihilate hj, map_mul]
  exact hτ _ j

-- A representation killed on the right by the vacuum vanishes on matrix units with nonempty row.
private lemma vac_map_single_left {q : ℕ} {τ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hτ : ∀ A j, F.vac (A * τ (Sphere.annihilate q j)) = 0)
    {S T : Sphere.Occ q} (hS : S ≠ ∅) : F.vac (τ (Matrix.single S T 1)) = 0 := by
  rw [← single_conjTranspose T S]
  change F.vac (τ (star (Matrix.single T S 1))) = 0
  rw [map_star, map_star_of_nonneg F.vac_one F.vac_nonneg,
    F.vac_map_single_right hτ hS, map_zero]

-- On the vacuum projection `E_{∅,∅}`, the vacuum state evaluates to one.
private lemma vac_map_single_empty {q : ℕ} {τ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hτ : ∀ A j, F.vac (A * τ (Sphere.annihilate q j)) = 0) :
    F.vac (τ (Matrix.single (∅ : Sphere.Occ q) (∅ : Sphere.Occ q) 1)) = 1 := by
  have h1 : F.vac (τ (1 : Sphere.FockOp q)) = 1 := by rw [map_one, F.vac_one]
  rw [← single_diag_sum q, map_sum, map_sum] at h1
  rw [Finset.sum_eq_single (∅ : Sphere.Occ q)] at h1
  · exact h1
  · intro S _ hS
    exact F.vac_map_single_right hτ hS
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

-- Any representation annihilated on the right by the vacuum has expectation `M ∅ ∅`.
private lemma vac_map_fockOp {q : ℕ} {τ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hτ : ∀ A j, F.vac (A * τ (Sphere.annihilate q j)) = 0) (M : Sphere.FockOp q) :
    F.vac (τ M) = M ∅ ∅ := by
  rw [map_eq_sum τ M, map_sum]
  rw [Finset.sum_eq_single (∅ : Sphere.Occ q)]
  · rw [map_sum, Finset.sum_eq_single (∅ : Sphere.Occ q)]
    · rw [map_smul, smul_eq_mul, F.vac_map_single_empty hτ, mul_one]
    · intro T _ hT
      rw [map_smul, smul_eq_mul, F.vac_map_single_right hτ hT, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro S _ hS
    rw [map_sum]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [map_smul, smul_eq_mul, F.vac_map_single_left hτ hS, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

-- Matrix unit conjugation isolates the `(S, T)` entry times the identity.
private lemma sum_single_mul_single {q : ℕ} (M : Sphere.FockOp q) (S T : Sphere.Occ q) :
    ∑ A : Sphere.Occ q, Matrix.single A S (1 : ℂ) * M * Matrix.single T A (1 : ℂ) =
      M S T • (1 : Sphere.FockOp q) := by
  ext R U
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ A : Sphere.Occ q,
      ∑ W, (∑ V, (if A = R ∧ S = V then (1 : ℂ) else 0) * M V W) *
        (if T = W ∧ A = U then 1 else 0) =
      if A = R ∧ A = U then M S T else 0 := by
    intro A
    rw [Finset.sum_eq_single T]
    · rw [Finset.sum_eq_single S]
      · by_cases hAR : A = R <;> by_cases hAU : A = U <;> simp [hAR, hAU]
      · intro V _ hV; simp [hV.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro W _ hW; simp [hW.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Finset.sum_eq_single R]
  · by_cases hRU : R = U <;> simp [hRU]
  · intro A _ hA; simp [hA]
  · intro h; exact absurd (Finset.mem_univ _) h

include F in
-- Every unital *-homomorphism from `FockOp q` into `𝔅` is injective.
private lemma fockOp_injective {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) :
    Function.Injective ρ := by
  intro M N hMN
  have hsub : ρ (M - N) = 0 := by rw [map_sub, hMN, sub_self]
  suffices h0 : M - N = 0 from sub_eq_zero.mp h0
  ext S T
  have h1 : (M - N) S T • (1 : 𝔅) = 0 := by
    calc (M - N) S T • (1 : 𝔅)
        = ρ ((M - N) S T • (1 : Sphere.FockOp q)) := by rw [map_smul, map_one]
      _ = ρ (∑ A : Sphere.Occ q, Matrix.single A S 1 * (M - N) * Matrix.single T A 1) := by
          rw [sum_single_mul_single]
      _ = ∑ A : Sphere.Occ q, ρ (Matrix.single A S 1) * ρ (M - N) * ρ (Matrix.single T A 1) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun A _ => by rw [map_mul, map_mul]
      _ = 0 := by simp [hsub]
  have h2 := congrArg F.vac h1
  simpa [map_smul, F.vac_one] using h2

-- Every unital *-homomorphism between C*-algebras is contractive.
private lemma norm_starAlgHom_le {𝔄 𝔅' : Type*} [CStarAlgebra 𝔄] [CStarAlgebra 𝔅']
    (φ : 𝔄 →⋆ₐ[ℂ] 𝔅') (a : 𝔄) : ‖φ a‖ ≤ ‖a‖ := by
  by_cases hnt : Nontrivial 𝔅'
  · haveI : Nontrivial 𝔄 := ⟨1, 0, fun h => by
      have h1 : (1 : 𝔅') = 0 := by simpa [map_one, map_zero] using congrArg φ h
      exact one_ne_zero h1⟩
    have hH : IsSelfAdjoint (star a * a) := by simp [IsSelfAdjoint, star_mul]
    have hφH : IsSelfAdjoint (φ (star a * a)) := by rw [IsSelfAdjoint, ← map_star, hH.star_eq]
    haveI : IsStarNormal (star a * a) := ⟨by rw [hH.star_eq]⟩
    haveI : IsStarNormal (φ (star a * a)) := ⟨by rw [hφH.star_eq]⟩
    have hsp : spectralRadius ℂ (φ (star a * a)) ≤ spectralRadius ℂ (star a * a) := by
      simp only [spectralRadius_eq_of_unital]
      exact biSup_mono (AlgHom.spectrum_apply_subset φ.toAlgHom (star a * a))
    rw [IsStarNormal.spectralRadius_eq_nnnorm, IsStarNormal.spectralRadius_eq_nnnorm,
      ENNReal.coe_le_coe] at hsp
    have hnorm : ‖φ (star a * a)‖ ≤ ‖star a * a‖ := hsp
    rw [map_mul, map_star, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at hnorm
    by_contra hlt
    push_neg at hlt
    nlinarith [norm_nonneg a, norm_nonneg (φ a)]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim (φ a) 0, norm_zero]
    exact norm_nonneg a

-- Every unital *-homomorphism between C*-algebras is continuous.
private lemma continuous_starAlgHom {𝔄 𝔅' : Type*} [CStarAlgebra 𝔄] [CStarAlgebra 𝔅']
    (φ : 𝔄 →⋆ₐ[ℂ] 𝔅') : Continuous φ := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simpa [dist_eq_norm, ← map_sub] using norm_starAlgHom_le φ (x - y)

-- An injective *-homomorphism from `FockOp q` preserves the matrix spectrum.
private lemma spectrum_subset_of_injective {q : ℕ} {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : Function.Injective ρ) (H : Sphere.FockOp q) :
    spectrum ℂ H ⊆ spectrum ℂ (ρ H) := by
  intro μ hμ hunit
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  rcases hμ with ⟨w, hw, hAw⟩
  let N : Sphere.FockOp q := fun R U => if U = ∅ then w R else 0
  have hN0 : N ≠ 0 := by
    intro h0
    apply hw
    funext R
    have := congrFun (congrFun h0 R) ∅
    simpa [N] using this
  have hAN : (μ • (1 : Sphere.FockOp q) - H) * N = 0 := by
    ext R U
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hU : U = ∅
    · subst hU
      have hR := congrFun hAw R
      simpa [N, Matrix.mulVec, dotProduct] using hR
    · simp [N, hU]
  have hρAN : ρ (μ • (1 : Sphere.FockOp q) - H) * ρ N = 0 := by
    rw [← map_mul, hAN, map_zero]
  have hunit' : IsUnit (ρ (μ • (1 : Sphere.FockOp q) - H)) := by
    rwa [map_sub, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
  rcases hunit' with ⟨u, hu⟩
  have h1 : (↑u⁻¹ : 𝔅) * ((u : 𝔅) * ρ N) = 0 := by rw [hu, hρAN, mul_zero]
  rw [← mul_assoc, Units.inv_mul, one_mul] at h1
  exact hN0 (hρ (h1.trans (map_zero ρ).symm))

include F in
-- Any two unital *-homomorphisms from `FockOp q` into `𝔅` induce the same norm.
private lemma norm_map_eq_of_injective {q : ℕ} (ρ ρ' : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (M : Sphere.FockOp q) : ‖ρ' M‖ = ‖ρ M‖ := by
  haveI := F.nontrivial_alg
  have hle : ∀ (τ₁ τ₂ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅), ‖τ₂ M‖ ≤ ‖τ₁ M‖ := by
    intro τ₁ τ₂
    let H := star M * M
    have hH : IsSelfAdjoint H := by simp [H, IsSelfAdjoint, star_mul]
    have h1 : IsSelfAdjoint (τ₁ H) := by rw [IsSelfAdjoint, ← map_star, hH.star_eq]
    have h2 : IsSelfAdjoint (τ₂ H) := by rw [IsSelfAdjoint, ← map_star, hH.star_eq]
    haveI : IsStarNormal (τ₁ H) := ⟨by rw [h1.star_eq]⟩
    haveI : IsStarNormal (τ₂ H) := ⟨by rw [h2.star_eq]⟩
    have hsub : spectrum ℂ (τ₂ H) ⊆ spectrum ℂ (τ₁ H) :=
      (AlgHom.spectrum_apply_subset τ₂.toAlgHom H).trans
        (spectrum_subset_of_injective (F.fockOp_injective τ₁) H)
    have hsp : spectralRadius ℂ (τ₂ H) ≤ spectralRadius ℂ (τ₁ H) := by
      simp only [spectralRadius_eq_of_unital]
      exact biSup_mono hsub
    rw [IsStarNormal.spectralRadius_eq_nnnorm, IsStarNormal.spectralRadius_eq_nnnorm,
      ENNReal.coe_le_coe] at hsp
    have hnorm : ‖τ₂ (star M * M)‖ ≤ ‖τ₁ (star M * M)‖ := hsp
    rw [map_mul, map_star, map_mul, map_star, CStarRing.norm_star_mul_self,
      CStarRing.norm_star_mul_self] at hnorm
    by_contra hlt
    push_neg at hlt
    nlinarith [norm_nonneg (τ₁ M), norm_nonneg (τ₂ M)]
  exact le_antisymm (hle ρ ρ') (hle ρ' ρ)

-- Matrices at flux `q₁ ≤ q₂` lift compatibly through paired representations.
private lemma exists_lift_pair {q₁ q₂ : ℕ} (hle : q₁ ≤ q₂)
    (ρ₁ : Sphere.FockOp q₁ →⋆ₐ[ℂ] 𝔅) (ρ₂ : Sphere.FockOp q₂ →⋆ₐ[ℂ] 𝔅)
    (ρ₁' : Sphere.FockOp q₁ →⋆ₐ[ℂ] 𝔅) (ρ₂' : Sphere.FockOp q₂ →⋆ₐ[ℂ] 𝔅)
    (h1 : ∀ j : Sphere.Orbital q₁,
      ρ₂ (Sphere.annihilate q₂ (Fin.castLE (Nat.add_le_add_right hle 1) j)) =
        ρ₁ (Sphere.annihilate q₁ j))
    (h2 : ∀ j : Sphere.Orbital q₁,
      ρ₂' (Sphere.annihilate q₂ (Fin.castLE (Nat.add_le_add_right hle 1) j)) =
        ρ₁' (Sphere.annihilate q₁ j))
    (M₁ : Sphere.FockOp q₁) :
    ∃ M₂ : Sphere.FockOp q₂, ρ₂ M₂ = ρ₁ M₁ ∧ ρ₂' M₂ = ρ₁' M₁ := by
  refine fockOp_induction
    (P := fun M₁ => ∃ M₂ : Sphere.FockOp q₂, ρ₂ M₂ = ρ₁ M₁ ∧ ρ₂' M₂ = ρ₁' M₁)
    ⟨1, by rw [map_one, map_one], by rw [map_one, map_one]⟩
    (fun _ _ ⟨A, hA1, hA2⟩ ⟨B, hB1, hB2⟩ =>
      ⟨A + B, by rw [map_add, map_add, hA1, hB1], by rw [map_add, map_add, hA2, hB2]⟩)
    (fun z _ ⟨A, hA1, hA2⟩ =>
      ⟨z • A, by rw [map_smul, map_smul, hA1], by rw [map_smul, map_smul, hA2]⟩)
    (fun _ _ ⟨A, hA1, hA2⟩ ⟨B, hB1, hB2⟩ =>
      ⟨A * B, by rw [map_mul, map_mul, hA1, hB1], by rw [map_mul, map_mul, hA2, hB2]⟩)
    (fun j => ⟨Sphere.annihilate q₂ (Fin.castLE (Nat.add_le_add_right hle 1) j), h1 j, h2 j⟩)
    (fun j => ⟨(Sphere.annihilate q₂ (Fin.castLE (Nat.add_le_add_right hle 1) j))ᴴ,
      by rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, map_star, map_star, h1 j],
      by rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, map_star, map_star, h2 j]⟩)
    M₁

include F in
-- Compatible families of representations assign a unique image to each embedded element.
private lemma map_eq_of_embed_eq {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (a b : ℕ → 𝔅) (hρ : ∀ q j, ρ q (Sphere.annihilate q j) = a j.val)
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    {q₁ q₂ : ℕ} {M₁ : Sphere.FockOp q₁} {M₂ : Sphere.FockOp q₂}
    (heq : ρ q₁ M₁ = ρ q₂ M₂) : ρ' q₁ M₁ = ρ' q₂ M₂ := by
  let q := max q₁ q₂
  have hlift₁ := exists_lift_pair (le_max_left q₁ q₂) (ρ q₁) (ρ q) (ρ' q₁) (ρ' q)
    (fun j => by rw [hρ, hρ]; rfl) (fun j => by rw [hρ', hρ']; rfl) M₁
  have hlift₂ := exists_lift_pair (le_max_right q₁ q₂) (ρ q₂) (ρ q) (ρ' q₂) (ρ' q)
    (fun j => by rw [hρ, hρ]; rfl) (fun j => by rw [hρ', hρ']; rfl) M₂
  rcases hlift₁ with ⟨N₁, hN₁, hN₁'⟩
  rcases hlift₂ with ⟨N₂, hN₂, hN₂'⟩
  have hN : N₁ = N₂ := F.fockOp_injective (ρ q) (by rw [hN₁, heq, ← hN₂])
  rw [← hN₁', hN, hN₂']

open Classical in
-- The induced map on the union of the embedded finite-flux matrix algebras.
private noncomputable def mapOrb (ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) (A : 𝔅) : 𝔅 :=
  if h : ∃ q, ∃ M : Sphere.FockOp q, ρ q M = A then
    ρ' h.choose h.choose_spec.choose
  else 0

include F in
-- On the image of `ρ q`, `mapOrb` agrees with `ρ' q`.
private lemma mapOrb_apply {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (a b : ℕ → 𝔅) (hρ : ∀ q j, ρ q (Sphere.annihilate q j) = a j.val)
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (q : ℕ) (M : Sphere.FockOp q) : mapOrb ρ ρ' (ρ q M) = ρ' q M := by
  have hex : ∃ q', ∃ M' : Sphere.FockOp q', ρ q' M' = ρ q M := ⟨q, M, rfl⟩
  rw [mapOrb, dif_pos hex]
  exact F.map_eq_of_embed_eq a b hρ hρ' hex.choose_spec.choose_spec

-- The ordered product of creation operators for an occupation set as a Fock matrix.
private def createMat (q : ℕ) (S : Sphere.Occ q) : Sphere.FockOp q :=
  orderedProd (fun i : Sphere.Orbital q => (Sphere.annihilate q i)ᴴ) S

-- The vacuum column of `createMat q S` is the standard basis vector `e_S`.
private lemma createMat_apply_empty (q : ℕ) (S : Sphere.Occ q) :
    ∀ R : Sphere.Occ q, createMat q S R ∅ = if R = S then 1 else 0 := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro R
    simp [createMat, orderedProd_empty, Matrix.one_apply]
  | insert a s ha ih =>
    intro R
    rw [createMat, orderedProd_insert _ ha]
    change ((Sphere.annihilate q a)ᴴ * createMat q s) R ∅ = _
    simp only [Matrix.mul_apply, ih, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, annihilate_conjTranspose_apply]
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hle : ∀ b ∈ s, a ≤ b := fun b hb => le_of_lt (ha b hb)
    simp [has, occSign_of_le hle]

-- An embedding sends `createMat q S` to `F.createSet η S`.
private lemma map_createMat {η : ℝ → ℝ} {q : ℕ} {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : F.IsEmbedding η ρ) (S : Sphere.Occ q) :
    ρ (createMat q S) = F.createSet η S := by
  simp only [createMat, orderedProd, createSet, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  change ρ (star (Sphere.annihilate q i)) = star (F.field η (fockBargmann i.val))
  rw [map_star, hρ i]

-- The matrix creating a Fock vector `v` from the vacuum.
private def createVecMat {q : ℕ} (v : Sphere.FockVec q) : Sphere.FockOp q :=
  ∑ S, v S • createMat q S

-- An embedding sends `createVecMat v` to `F.createVec η v`.
private lemma map_createVecMat {η : ℝ → ℝ} {q : ℕ} {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : F.IsEmbedding η ρ) (v : Sphere.FockVec q) :
    ρ (createVecMat v) = F.createVec η v := by
  simp [createVecMat, createVec, map_sum, map_smul, F.map_createMat hρ]

-- The vacuum column of `createVecMat v` is `v`.
private lemma createVecMat_apply_empty {q : ℕ} (v : Sphere.FockVec q) (R : Sphere.Occ q) :
    createVecMat v R ∅ = v R := by
  simp [createVecMat, Matrix.sum_apply, Matrix.smul_apply, createMat_apply_empty]

-- The vacuum entry of `(createVecMat v)ᴴ * M * createVecMat w` is `⟨v, M w⟩`.
private lemma createVecMat_form {q : ℕ} (M : Sphere.FockOp q) (v w : Sphere.FockVec q) :
    ((createVecMat v)ᴴ * M * createVecMat w) ∅ ∅ = star v ⬝ᵥ (M *ᵥ w) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, createVecMat_apply_empty,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

-- The Hermitian inner product `star v ⬝ᵥ v` equals the cast of `Sphere.sqNorm v`.
private lemma star_dotProduct_self_eq_sqNorm {q : ℕ} (v : Sphere.FockVec q) :
    star v ⬝ᵥ v = (Sphere.sqNorm v : ℂ) := by
  rw [Sphere.sqNorm_eq]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

-- A bilinear form bound on `M` implies an L2 operator norm bound on `M *ᵥ w`.
private lemma sqNorm_mulVec_le_of_form {q : ℕ} {M : Sphere.FockOp q} {R : ℝ} (hR : 0 ≤ R)
    (hform : ∀ v w : Sphere.FockVec q,
      ‖star v ⬝ᵥ (M *ᵥ w)‖ ≤ R * Real.sqrt (Sphere.sqNorm v) * Real.sqrt (Sphere.sqNorm w))
    (w : Sphere.FockVec q) : Sphere.sqNorm (M *ᵥ w) ≤ R ^ 2 * Sphere.sqNorm w := by
  have h1 := hform (M *ᵥ w) w
  rw [star_dotProduct_self_eq_sqNorm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Sphere.sqNorm_nonneg _)] at h1
  set s := Real.sqrt (Sphere.sqNorm (M *ᵥ w))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Sphere.sqNorm (M *ᵥ w) := Real.sq_sqrt (Sphere.sqNorm_nonneg _)
  have hle : s ≤ R * Real.sqrt (Sphere.sqNorm w) := by
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  have hsq : s ^ 2 ≤ (R * Real.sqrt (Sphere.sqNorm w)) ^ 2 := by
    nlinarith [mul_nonneg hR (Real.sqrt_nonneg (Sphere.sqNorm w))]
  rwa [hs2, mul_pow, Real.sq_sqrt (Sphere.sqNorm_nonneg w)] at hsq

-- An L2 operator bound on `M` bounds every eigenvalue of `star M * M`.
private lemma spectrum_star_mul_self_le {q : ℕ} {M : Sphere.FockOp q} {R : ℝ} (hR : 0 ≤ R)
    (hbd : ∀ w : Sphere.FockVec q, Sphere.sqNorm (M *ᵥ w) ≤ R ^ 2 * Sphere.sqNorm w)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (star M * M)) : ‖μ‖ ≤ R ^ 2 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  rcases hμ with ⟨w, hw, hAw⟩
  have hHw : (star M * M) *ᵥ w = μ • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hAw
    exact hAw.symm
  have hquad : star w ⬝ᵥ ((star M * M) *ᵥ w) = star (M *ᵥ w) ⬝ᵥ (M *ᵥ w) := by
    simp only [Matrix.star_eq_conjTranspose, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul, Finset.mul_sum,
      Finset.sum_mul]
    calc ∑ r, ∑ t, ∑ s, star (w r) * (star (M s r) * M s t * w t)
        = ∑ r, ∑ s, ∑ t, star (w r) * (star (M s r) * M s t * w t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s, ∑ r, ∑ t, star (w r) * (star (M s r) * M s t * w t) := Finset.sum_comm
      _ = ∑ s, ∑ t, ∑ r, star (w r) * (star (M s r) * M s t * w t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
  have heq : μ * (Sphere.sqNorm w : ℂ) = (Sphere.sqNorm (M *ᵥ w) : ℂ) := by
    rw [← star_dotProduct_self_eq_sqNorm w, ← star_dotProduct_self_eq_sqNorm (M *ᵥ w),
      ← hquad, hHw, dotProduct_smul, smul_eq_mul]
  have hnorm := congrArg norm heq
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Sphere.sqNorm_nonneg _)] at hnorm
  have hpos : 0 < Sphere.sqNorm w := Sphere.sqNorm_pos hw
  nlinarith [hbd w]

-- An L2 operator bound on `M` bounds the C*-norm of `ρ M`.
private lemma norm_embed_le_of_sqNorm {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    {M : Sphere.FockOp q} {R : ℝ} (hR : 0 ≤ R)
    (hbd : ∀ w : Sphere.FockVec q, Sphere.sqNorm (M *ᵥ w) ≤ R ^ 2 * Sphere.sqNorm w) :
    ‖ρ M‖ ≤ R := by
  by_cases hnt : Nontrivial 𝔅
  · let H := star M * M
    have hH : IsSelfAdjoint (ρ H) := by
      have : IsSelfAdjoint H := by simp [H, IsSelfAdjoint, star_mul]
      rw [IsSelfAdjoint, ← map_star, this.star_eq]
    haveI : IsStarNormal (ρ H) := ⟨by rw [hH.star_eq]⟩
    let r : ℝ≥0 := ⟨R ^ 2, sq_nonneg R⟩
    have hsp : spectralRadius ℂ (ρ H) ≤ r := by
      simp only [spectralRadius_eq_of_unital]
      refine iSup₂_le fun μ hμ => ?_
      have hμ' : μ ∈ spectrum ℂ H := AlgHom.spectrum_apply_subset ρ.toAlgHom H hμ
      simpa using ENNReal.coe_le_coe.mpr (show ‖μ‖₊ ≤ r from spectrum_star_mul_self_le hR hbd hμ')
    rw [IsStarNormal.spectralRadius_eq_nnnorm, ENNReal.coe_le_coe] at hsp
    have hnorm : ‖ρ (star M * M)‖ ≤ R ^ 2 := hsp
    rw [map_mul, map_star, CStarRing.norm_star_mul_self] at hnorm
    by_contra hlt
    push_neg at hlt
    nlinarith [norm_nonneg (ρ M)]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim (ρ M) 0, norm_zero]
    exact hR

end Helpers

open scoped Matrix

variable {η} (hη : IsCutoff η)
include hη

-- Every element of `A_LLL` is the limit of a sequence in `orbitalAlgebra`.
private lemma exists_orb_seq (A : F.lllAlgebra η) :
    ∃ u : ℕ → F.lllAlgebra η, (∀ n, (u n : 𝔅) ∈ F.orbitalAlgebra η) ∧
      Tendsto u atTop (𝓝 A) := by
  have hex : ∀ n : ℕ, ∃ x : F.lllAlgebra η,
      x ∈ Metric.ball A ((n : ℝ) + 1)⁻¹ ∧ (x : 𝔅) ∈ F.orbitalAlgebra η := fun n =>
    Metric.dense_iff.mp (F.dense_orbitalAlgebra hη) A ((n : ℝ) + 1)⁻¹ (by positivity)
  refine ⟨fun n => (hex n).choose, fun n => (hex n).choose_spec.2, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 : dist (hex n).choose A < ((n : ℝ) + 1)⁻¹ := Metric.mem_ball.mp (hex n).choose_spec.1
  have h2 : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
  have h3 : ((N : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hN
  linarith

-- Two elements of `orbitalAlgebra` come from a common finite flux.
private lemma exists_common_embed {ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : ∀ q, F.IsEmbedding η (ρ q)) {A B : 𝔅}
    (hA : A ∈ F.orbitalAlgebra η) (hB : B ∈ F.orbitalAlgebra η) :
    ∃ q, ∃ M N : Sphere.FockOp q, ρ q M = A ∧ ρ q N = B := by
  obtain ⟨qA, hqA⟩ := F.exists_embed hρ hA
  obtain ⟨qB, hqB⟩ := F.exists_embed hρ hB
  obtain ⟨M, hM⟩ := hqA (max qA qB) (le_max_left _ _)
  obtain ⟨N, hN⟩ := hqB (max qA qB) (le_max_right _ _)
  exact ⟨max qA qB, M, N, hM, hN⟩

-- Algebraic and isometric properties of `mapOrb` on `orbitalAlgebra`.
private lemma mapOrb_props {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    {b : ℕ → 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η) :
    (∀ {A}, A ∈ F.orbitalAlgebra η → mapOrb ρ ρ' A ∈ F.lllAlgebra η) ∧
    (∀ {A B}, A ∈ F.orbitalAlgebra η → B ∈ F.orbitalAlgebra η →
      mapOrb ρ ρ' (A + B) = mapOrb ρ ρ' A + mapOrb ρ ρ' B) ∧
    (∀ {A B}, A ∈ F.orbitalAlgebra η → B ∈ F.orbitalAlgebra η →
      mapOrb ρ ρ' (A * B) = mapOrb ρ ρ' A * mapOrb ρ ρ' B) ∧
    (∀ {A}, A ∈ F.orbitalAlgebra η → mapOrb ρ ρ' (star A) = star (mapOrb ρ ρ' A)) ∧
    (∀ {A B}, A ∈ F.orbitalAlgebra η → B ∈ F.orbitalAlgebra η →
      ‖mapOrb ρ ρ' A - mapOrb ρ ρ' B‖ = ‖A - B‖) := by
  have happ : ∀ q M, mapOrb ρ ρ' (ρ q M) = ρ' q M := fun q M =>
    F.mapOrb_apply (fun k => F.field η (fockBargmann k)) b (fun q j => hρ q j) hρ' q M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨q, hq⟩ := F.exists_embed hρ hA
    obtain ⟨M, rfl⟩ := hq q le_rfl
    rw [happ]; exact hρ'_mem q M
  · intro A B hA hB
    obtain ⟨q, M, N, rfl, rfl⟩ := F.exists_common_embed hη hρ hA hB
    rw [← map_add, happ, happ, happ, map_add]
  · intro A B hA hB
    obtain ⟨q, M, N, rfl, rfl⟩ := F.exists_common_embed hη hρ hA hB
    rw [← map_mul, happ, happ, happ, map_mul]
  · intro A hA
    obtain ⟨q, hq⟩ := F.exists_embed hρ hA
    obtain ⟨M, rfl⟩ := hq q le_rfl
    rw [← map_star, happ, happ, map_star]
  · intro A B hA hB
    obtain ⟨q, M, N, rfl, rfl⟩ := F.exists_common_embed hη hρ hA hB
    rw [happ, happ, ← map_sub, ← map_sub]
    exact F.norm_map_eq_of_injective (ρ q) (ρ' q) (M - N)

-- Every element of `A_LLL` has a unique continuous-extension limit under `mapOrb`.
private lemma exists_ext_limit {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    {b : ℕ → 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η) (A : F.lllAlgebra η) :
    ∃ L ∈ F.lllAlgebra η, ∀ u : ℕ → 𝔅, (∀ n, u n ∈ F.orbitalAlgebra η) →
      Tendsto u atTop (𝓝 (A : 𝔅)) → Tendsto (fun n => mapOrb ρ ρ' (u n)) atTop (𝓝 L) := by
  have ⟨hmem, _, _, _, hiso⟩ := F.mapOrb_props hη hρ hρ' hρ'_mem
  obtain ⟨u₀, hu₀_orb, hu₀_lim⟩ := F.exists_orb_seq hη A
  have hu₀_lim' : Tendsto (fun n => (u₀ n : 𝔅)) atTop (𝓝 (A : 𝔅)) :=
    (continuous_subtype_val.tendsto A).comp hu₀_lim
  have hcauchy : CauchySeq (fun n => mapOrb ρ ρ' (u₀ n : 𝔅)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu₀_lim'.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, hiso (hu₀_orb m) (hu₀_orb n), ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_mem : L ∈ F.lllAlgebra η :=
    (F.isClosed_lllAlgebra η).mem_of_tendsto hL (Eventually.of_forall fun n => hmem (hu₀_orb n))
  refine ⟨L, hL_mem, fun u hu_orb hu_lim => ?_⟩
  have hdiff0 : Tendsto (fun n => ‖u n - (u₀ n : 𝔅)‖) atTop (𝓝 0) := by
    simpa [sub_self] using (hu_lim.sub hu₀_lim').norm
  have hdiff : Tendsto (fun n => mapOrb ρ ρ' (u n) - mapOrb ρ ρ' (u₀ n : 𝔅)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [fun n => hiso (hu_orb n) (hu₀_orb n)] using hdiff0
  simpa using hdiff.add hL

-- An orthonormal system in `H_LLL` defines a finite-flux CAR representation inside `A_LLL`.
private lemma exists_car_embed_g {g : ℕ → ℂ → ℂ} (hg : ∀ j, IsLLL (g j))
    (horth : ∀ i j, braket (g i) (g j) = if i = j then 1 else 0) (q : ℕ) :
    ∃ ρ' : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅,
      (∀ j, ρ' (Sphere.annihilate q j) = F.field η (g j.val)) ∧
      (∀ M, ρ' M ∈ F.lllAlgebra η) := by
  have hanti : ∀ i j : Sphere.Orbital q,
      F.field η (g i.val) * F.field η (g j.val) +
        F.field η (g j.val) * F.field η (g i.val) = 0 :=
    fun i j => F.field_anti hη (hg i.val) (hg j.val)
  have hcar : ∀ i j : Sphere.Orbital q,
      F.field η (g i.val) * star (F.field η (g j.val)) +
        star (F.field η (g j.val)) * F.field η (g i.val) = if i = j then 1 else 0 := by
    intro i j
    have h := F.field_car hη (hg i.val) (hg j.val)
    by_cases hij : i = j
    · subst hij
      simpa [horth, Algebra.algebraMap_eq_smul_one] using h
    · have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
      simpa [hij, hne, Ne.symm hne, horth, Algebra.algebraMap_eq_smul_one] using h
  obtain ⟨ρ', hρ'⟩ :=
    Sphere.exists_carHom (fun j : Sphere.Orbital q => F.field η (g j.val)) hanti hcar
  refine ⟨ρ', hρ', fun M => fockOp_induction (P := fun M => ρ' M ∈ F.lllAlgebra η)
    (by rw [map_one]; exact one_mem _)
    (fun _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
    (fun z _ h1 => by rw [map_smul]; exact (F.lllAlgebra η).smul_mem h1 z)
    (fun _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2)
    (fun j => by rw [hρ' j]; exact F.field_mem (hg j.val))
    (fun j => by
      rw [← Matrix.star_eq_conjTranspose, map_star, hρ' j]
      exact star_mem (F.field_mem (hg j.val))) M⟩

-- The continuous extension of `mapOrb` to `A_LLL`.
private noncomputable def extOrb {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    {b : ℕ → 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η) (A : F.lllAlgebra η) : F.lllAlgebra η :=
  ⟨(F.exists_ext_limit hη hρ hρ' hρ'_mem A).choose,
   (F.exists_ext_limit hη hρ hρ' hρ'_mem A).choose_spec.1⟩

-- Any approximating sequence in `orbitalAlgebra` maps to `extOrb A`.
private lemma extOrb_tendsto {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    {b : ℕ → 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η) (A : F.lllAlgebra η)
    {u : ℕ → 𝔅} (hu_orb : ∀ n, u n ∈ F.orbitalAlgebra η)
    (hu_lim : Tendsto u atTop (𝓝 (A : 𝔅))) :
    Tendsto (fun n => mapOrb ρ ρ' (u n)) atTop (𝓝 (F.extOrb hη hρ hρ' hρ'_mem A : 𝔅)) :=
  (F.exists_ext_limit hη hρ hρ' hρ'_mem A).choose_spec.2 u hu_orb hu_lim

-- On `orbitalAlgebra`, `extOrb` agrees with `mapOrb`.
private lemma extOrb_of_mem {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    {b : ℕ → 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η) (A : F.lllAlgebra η)
    (hA : (A : 𝔅) ∈ F.orbitalAlgebra η) :
    (F.extOrb hη hρ hρ' hρ'_mem A : 𝔅) = mapOrb ρ ρ' A :=
  tendsto_nhds_unique
    (F.extOrb_tendsto hη hρ hρ' hρ'_mem A (fun _ => hA) tendsto_const_nhds)
    tendsto_const_nhds

-- `extOrb` preserves multiplication.
private lemma extOrb_mul {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    {b : ℕ → 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η) (A B : F.lllAlgebra η) :
    F.extOrb hη hρ hρ' hρ'_mem (A * B) =
      F.extOrb hη hρ hρ' hρ'_mem A * F.extOrb hη hρ hρ' hρ'_mem B := by
  have ⟨_, _, hmul, _, _⟩ := F.mapOrb_props hη hρ hρ' hρ'_mem
  refine Subtype.ext ?_
  obtain ⟨u, hu_orb, hu_lim⟩ := F.exists_orb_seq hη A
  obtain ⟨v, hv_orb, hv_lim⟩ := F.exists_orb_seq hη B
  have hu' := (continuous_subtype_val.tendsto A).comp hu_lim
  have hv' := (continuous_subtype_val.tendsto B).comp hv_lim
  have h1 := F.extOrb_tendsto hη hρ hρ' hρ'_mem (A * B)
    (fun n => mul_mem (hu_orb n) (hv_orb n)) (hu'.mul hv')
  have h2 := (F.extOrb_tendsto hη hρ hρ' hρ'_mem A hu_orb hu').mul
    (F.extOrb_tendsto hη hρ hρ' hρ'_mem B hv_orb hv')
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hmul (hu_orb n) (hv_orb n)).symm)

-- `extOrb` preserves addition.
private lemma extOrb_add {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    {b : ℕ → 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η) (A B : F.lllAlgebra η) :
    F.extOrb hη hρ hρ' hρ'_mem (A + B) =
      F.extOrb hη hρ hρ' hρ'_mem A + F.extOrb hη hρ hρ' hρ'_mem B := by
  have ⟨_, hadd, _, _, _⟩ := F.mapOrb_props hη hρ hρ' hρ'_mem
  refine Subtype.ext ?_
  obtain ⟨u, hu_orb, hu_lim⟩ := F.exists_orb_seq hη A
  obtain ⟨v, hv_orb, hv_lim⟩ := F.exists_orb_seq hη B
  have hu' := (continuous_subtype_val.tendsto A).comp hu_lim
  have hv' := (continuous_subtype_val.tendsto B).comp hv_lim
  have h1 := F.extOrb_tendsto hη hρ hρ' hρ'_mem (A + B)
    (fun n => add_mem (hu_orb n) (hv_orb n)) (hu'.add hv')
  have h2 := (F.extOrb_tendsto hη hρ hρ' hρ'_mem A hu_orb hu').add
    (F.extOrb_tendsto hη hρ hρ' hρ'_mem B hv_orb hv')
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hadd (hu_orb n) (hv_orb n)).symm)

-- `extOrb` preserves the adjoint.
private lemma extOrb_star {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    {b : ℕ → 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η) (A : F.lllAlgebra η) :
    F.extOrb hη hρ hρ' hρ'_mem (star A) = star (F.extOrb hη hρ hρ' hρ'_mem A) := by
  have ⟨_, _, _, hstar, _⟩ := F.mapOrb_props hη hρ hρ' hρ'_mem
  refine Subtype.ext ?_
  obtain ⟨u, hu_orb, hu_lim⟩ := F.exists_orb_seq hη A
  have hu' := (continuous_subtype_val.tendsto A).comp hu_lim
  have h1 := F.extOrb_tendsto hη hρ hρ' hρ'_mem (star A)
    (fun n => star_mem (hu_orb n)) ((continuous_star.tendsto (A : 𝔅)).comp hu')
  have h2 := (continuous_star.tendsto _).comp
    (F.extOrb_tendsto hη hρ hρ' hρ'_mem A hu_orb hu')
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hstar (hu_orb n)).symm)

-- Extending a paired family of finite-flux representations to a *-endomorphism of `A_LLL`.
private lemma exists_starAlgHom_of_pair {ρ ρ' : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    {b : ℕ → 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val)
    (hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η) :
    ∃ σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η,
      ∀ (A : F.lllAlgebra η), (A : 𝔅) ∈ F.orbitalAlgebra η → (σ A : 𝔅) = mapOrb ρ ρ' A := by
  have happ : ∀ q M, mapOrb ρ ρ' (ρ q M) = ρ' q M := fun q M =>
    F.mapOrb_apply (fun k => F.field η (fockBargmann k)) b (fun q j => hρ q j) hρ' q M
  let σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η :=
    { toFun := F.extOrb hη hρ hρ' hρ'_mem
      map_one' := Subtype.ext <| by
        rw [F.extOrb_of_mem hη hρ hρ' hρ'_mem 1 (one_mem _)]
        calc mapOrb ρ ρ' (1 : 𝔅) = mapOrb ρ ρ' (ρ 0 1) := by rw [map_one]
          _ = ρ' 0 1 := happ 0 1
          _ = 1 := map_one _
      map_mul' := F.extOrb_mul hη hρ hρ' hρ'_mem
      map_zero' := Subtype.ext <| by
        rw [F.extOrb_of_mem hη hρ hρ' hρ'_mem 0 (zero_mem _)]
        calc mapOrb ρ ρ' (0 : 𝔅) = mapOrb ρ ρ' (ρ 0 0) := by rw [map_zero]
          _ = ρ' 0 0 := happ 0 0
          _ = 0 := map_zero _
      map_add' := F.extOrb_add hη hρ hρ' hρ'_mem
      commutes' := fun r => Subtype.ext <| by
        rw [F.extOrb_of_mem hη hρ hρ' hρ'_mem (algebraMap ℂ (F.lllAlgebra η) r) (algebraMap_mem _ r)]
        calc mapOrb ρ ρ' (algebraMap ℂ 𝔅 r) =
              mapOrb ρ ρ' (ρ 0 (algebraMap ℂ (Sphere.FockOp 0) r)) := by
              rw [AlgHomClass.commutes]
          _ = ρ' 0 (algebraMap ℂ (Sphere.FockOp 0) r) := happ 0 _
          _ = algebraMap ℂ 𝔅 r := AlgHomClass.commutes _ r
      map_star' := F.extOrb_star hη hρ hρ' hρ'_mem }
  exact ⟨σ, fun A hA => F.extOrb_of_mem hη hρ hρ' hρ'_mem A hA⟩

/-- Every orthonormal system in `H_LLL` gives an endomorphism of `A_LLL`. -/
theorem exists_fieldHom {g : ℕ → ℂ → ℂ} (hg : ∀ j, IsLLL (g j))
    (horth : ∀ i j, braket (g i) (g j) = if i = j then 1 else 0) :
    ∃ σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η, F.IsFieldHom η g σ := by
  let ρ := fun q => (F.exists_embedding hη q).choose
  have hρ : ∀ q, F.IsEmbedding η (ρ q) := fun q => (F.exists_embedding hη q).choose_spec.1
  let ρ' := fun q => (F.exists_car_embed_g hη hg horth q).choose
  let b : ℕ → 𝔅 := fun j => F.field η (g j)
  have hρ' : ∀ q j, ρ' q (Sphere.annihilate q j) = b j.val :=
    fun q => (F.exists_car_embed_g hη hg horth q).choose_spec.1
  have hρ'_mem : ∀ q M, ρ' q M ∈ F.lllAlgebra η :=
    fun q => (F.exists_car_embed_g hη hg horth q).choose_spec.2
  obtain ⟨σ, hσ⟩ := F.exists_starAlgHom_of_pair (b := b) hη hρ hρ' hρ'_mem
  refine ⟨σ, hg, fun j A hA => ?_⟩
  let j0 : Sphere.Orbital j := ⟨j, Nat.lt_succ_self j⟩
  have hA_eq : (A : 𝔅) = ρ j (Sphere.annihilate j j0) := by rw [hA, hρ j j0]
  have hA_orb : (A : 𝔅) ∈ F.orbitalAlgebra η := by
    rw [hA_eq]; exact F.embed_mem_orbitalAlgebra (hρ j) _
  rw [hσ A hA_orb, hA_eq,
    F.mapOrb_apply (fun k => F.field η (fockBargmann k)) b (fun q i => hρ q i) hρ' j _, hρ' j j0]

omit hη in
-- Composing an embedding into `A_LLL` with an endomorphism of `A_LLL`.
private def compEmbedding {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (hρ_mem : ∀ M, ρ M ∈ F.lllAlgebra η)
    (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅 where
  toFun M := (σ ⟨ρ M, hρ_mem M⟩ : 𝔅)
  map_one' := by
    have h1 : (⟨ρ 1, hρ_mem 1⟩ : F.lllAlgebra η) = 1 := Subtype.ext (map_one ρ)
    rw [h1, map_one]; rfl
  map_mul' M N := by
    have hm : (⟨ρ (M * N), hρ_mem (M * N)⟩ : F.lllAlgebra η) =
        ⟨ρ M, hρ_mem M⟩ * ⟨ρ N, hρ_mem N⟩ := Subtype.ext (map_mul ρ M N)
    rw [hm, map_mul]; rfl
  map_zero' := by
    have h0 : (⟨ρ 0, hρ_mem 0⟩ : F.lllAlgebra η) = 0 := Subtype.ext (map_zero ρ)
    rw [h0, map_zero]; rfl
  map_add' M N := by
    have ha : (⟨ρ (M + N), hρ_mem (M + N)⟩ : F.lllAlgebra η) =
        ⟨ρ M, hρ_mem M⟩ + ⟨ρ N, hρ_mem N⟩ := Subtype.ext (map_add ρ M N)
    rw [ha, map_add]; rfl
  commutes' r := by
    have hc : (⟨ρ (algebraMap ℂ _ r), hρ_mem _⟩ : F.lllAlgebra η) =
        algebraMap ℂ (F.lllAlgebra η) r := Subtype.ext (AlgHomClass.commutes ρ r)
    rw [hc, AlgHomClass.commutes σ r]; rfl
  map_star' M := by
    have hs : (⟨ρ (star M), hρ_mem (star M)⟩ : F.lllAlgebra η) =
        star ⟨ρ M, hρ_mem M⟩ := Subtype.ext (map_star ρ M)
    rw [hs, map_star]; rfl

/-- The endomorphism keeps the vacuum state. -/
theorem IsFieldHom.vac_map {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (h : F.IsFieldHom η g σ) (A : F.lllAlgebra η) : F.vac (σ A : 𝔅) = F.vac (A : 𝔅) := by
  let ρ := fun q => (F.exists_embedding hη q).choose
  have hρ : ∀ q, F.IsEmbedding η (ρ q) := fun q => (F.exists_embedding hη q).choose_spec.1
  have hρ_mem : ∀ q M, ρ q M ∈ F.lllAlgebra η := fun q => (F.exists_embedding hη q).choose_spec.2
  have horb : ∀ X : F.lllAlgebra η, (X : 𝔅) ∈ F.orbitalAlgebra η →
      F.vac (σ X : 𝔅) = F.vac (X : 𝔅) := by
    intro X hX
    obtain ⟨q, hq⟩ := F.exists_embed hρ hX
    obtain ⟨M, hM⟩ := hq q le_rfl
    have hXeq : X = ⟨ρ q M, hρ_mem q M⟩ := Subtype.ext hM.symm
    let τ := F.compEmbedding (ρ q) (hρ_mem q) σ
    have hτ_kill : ∀ B j, F.vac (B * τ (Sphere.annihilate q j)) = 0 := by
      intro B j
      have hτj : τ (Sphere.annihilate q j) = F.field η (g j.val) :=
        h.map j.val ⟨ρ q (Sphere.annihilate q j), hρ_mem q _⟩ (hρ q j)
      rw [hτj]
      exact F.vac_field_right η B (g j.val)
    have hρ_kill : ∀ B j, F.vac (B * ρ q (Sphere.annihilate q j)) = 0 := by
      intro B j
      rw [hρ q j]
      exact F.vac_field_right η B (fockBargmann j.val)
    rw [hXeq]
    change F.vac (τ M) = F.vac (ρ q M)
    rw [F.vac_map_fockOp hτ_kill M, F.vac_map_fockOp hρ_kill M]
  obtain ⟨u, hu_orb, hu_lim⟩ := F.exists_orb_seq hη A
  have hcont1 : Continuous fun X : F.lllAlgebra η => F.vac (σ X : 𝔅) :=
    F.vac.continuous.comp (continuous_subtype_val.comp (continuous_starAlgHom σ))
  have hcont2 : Continuous fun X : F.lllAlgebra η => F.vac (X : 𝔅) :=
    F.vac.continuous.comp continuous_subtype_val
  have h1 := (hcont1.tendsto A).comp hu_lim
  have h2 := (hcont2.tendsto A).comp hu_lim
  exact tendsto_nhds_unique h1 (h2.congr fun n => (horb (u n) (hu_orb n)).symm)

omit hη in
-- Vacuum matrix elements of `ρ M` between `createVec` vectors equal `⟨v, M w⟩`.
private lemma vac_createVec_form {q : ℕ} {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : F.IsEmbedding η ρ) (M : Sphere.FockOp q) (v w : Sphere.FockVec q) :
    F.vac (star (F.createVec η v) * ρ M * F.createVec η w) = star v ⬝ᵥ (M *ᵥ w) := by
  have hρ_kill : ∀ B j, F.vac (B * ρ (Sphere.annihilate q j)) = 0 := fun B j => by
    rw [hρ j]
    exact F.vac_field_right η B (fockBargmann j.val)
  have heq : star (F.createVec η v) * ρ M * F.createVec η w =
      ρ ((createVecMat v)ᴴ * M * createVecMat w) := by
    rw [← Matrix.star_eq_conjTranspose, map_mul, map_mul, map_star,
      F.map_createVecMat hρ v, F.map_createVecMat hρ w]
  rw [heq, F.vac_map_fockOp hρ_kill, createVecMat_form]

omit hη in
-- The vacuum expectation of `(createVec v)* (createVec v)` equals `Sphere.sqNorm v`.
private lemma vac_createVec_self {q : ℕ} {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : F.IsEmbedding η ρ) (v : Sphere.FockVec q) :
    (F.vac (star (F.createVec η v) * F.createVec η v)).re = Sphere.sqNorm v := by
  have h := F.vac_createVec_form hρ (1 : Sphere.FockOp q) v v
  rw [map_one, mul_one, Matrix.one_mulVec, star_dotProduct_self_eq_sqNorm] at h
  rw [h, Complex.ofReal_re]

omit hη in
-- A vacuum matrix-element bound on `O` bounds any nearby finite-flux approximant `P`.
private lemma norm_embed_le_of_vac {O P : F.lllAlgebra η} {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    {q : ℕ} {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ)
    (hρ_mem : ∀ M, ρ M ∈ F.lllAlgebra η) (M : Sphere.FockOp q) (hM : ρ M = (P : 𝔅))
    (h : ∀ X Y : F.lllAlgebra η, ‖F.vac (star (X : 𝔅) * O * Y)‖ ≤
      c * Real.sqrt (F.vac (star (X : 𝔅) * X)).re * Real.sqrt (F.vac (star (Y : 𝔅) * Y)).re)
    (hOP : ‖(O : 𝔅) - (P : 𝔅)‖ ≤ δ) : ‖(P : 𝔅)‖ ≤ c + δ := by
  have hform : ∀ v w : Sphere.FockVec q,
      ‖star v ⬝ᵥ (M *ᵥ w)‖ ≤ (c + δ) * Real.sqrt (Sphere.sqNorm v) * Real.sqrt (Sphere.sqNorm w) := by
    intro v w
    let X : F.lllAlgebra η := ⟨F.createVec η v, by rw [← F.map_createVecMat hρ v]; exact hρ_mem _⟩
    let Y : F.lllAlgebra η := ⟨F.createVec η w, by rw [← F.map_createVecMat hρ w]; exact hρ_mem _⟩
    have hXP : F.vac (star (X : 𝔅) * (P : 𝔅) * Y) = star v ⬝ᵥ (M *ᵥ w) := by
      rw [← hM]; exact F.vac_createVec_form hρ M v w
    have hXX : (F.vac (star (X : 𝔅) * X)).re = Sphere.sqNorm v := F.vac_createVec_self hρ v
    have hYY : (F.vac (star (Y : 𝔅) * Y)).re = Sphere.sqNorm w := F.vac_createVec_self hρ w
    have hsplit : star (X : 𝔅) * (P : 𝔅) * Y =
        star (X : 𝔅) * (O : 𝔅) * Y + star (X : 𝔅) * ((P : 𝔅) - (O : 𝔅)) * Y := by
      rw [mul_sub, sub_mul]; abel
    have h1 := h X Y
    have h2 := F.norm_vac_mul_le ((P : 𝔅) - (O : 𝔅)) X Y
    rw [hXX, hYY] at h1 h2
    have hPO : ‖(P : 𝔅) - (O : 𝔅)‖ ≤ δ := by rwa [norm_sub_rev]
    have h2' : ‖F.vac (star (X : 𝔅) * ((P : 𝔅) - (O : 𝔅)) * Y)‖ ≤
        δ * Real.sqrt (Sphere.sqNorm v) * Real.sqrt (Sphere.sqNorm w) := by
      refine h2.trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hPO (by positivity)
    rw [← hXP, hsplit, map_add]
    have htri := norm_add_le (F.vac (star (X : 𝔅) * (O : 𝔅) * Y))
      (F.vac (star (X : 𝔅) * ((P : 𝔅) - (O : 𝔅)) * Y))
    rw [add_mul, add_mul]
    linarith
  rw [← hM]
  exact norm_embed_le_of_sqNorm ρ (add_nonneg hc hδ)
    (sqNorm_mulVec_le_of_form (add_nonneg hc hδ) hform)

/-- The vacuum representation of `A_LLL` is isometric: a bound of all matrix elements bounds the norm. -/
theorem norm_le_of_vac {O : F.lllAlgebra η} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X Y : F.lllAlgebra η, ‖F.vac (star (X : 𝔅) * O * Y)‖ ≤
      c * Real.sqrt (F.vac (star (X : 𝔅) * X)).re * Real.sqrt (F.vac (star (Y : 𝔅) * Y)).re) :
    ‖O‖ ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨P, hPO, hP_orb⟩ := Metric.dense_iff.mp (F.dense_orbitalAlgebra hη) O (ε / 2) hε2
  have hOP : ‖(O : 𝔅) - (P : 𝔅)‖ < ε / 2 := by
    have hdist : dist P O < ε / 2 := Metric.mem_ball.mp hPO
    rw [dist_eq_norm] at hdist
    change ‖(P : 𝔅) - (O : 𝔅)‖ < ε / 2 at hdist
    rwa [norm_sub_rev] at hdist
  let ρ := fun q => (F.exists_embedding hη q).choose
  have hρ : ∀ q, F.IsEmbedding η (ρ q) := fun q => (F.exists_embedding hη q).choose_spec.1
  have hρ_mem : ∀ q M, ρ q M ∈ F.lllAlgebra η := fun q => (F.exists_embedding hη q).choose_spec.2
  obtain ⟨q, hq⟩ := F.exists_embed hρ hP_orb
  obtain ⟨M, hM⟩ := hq q le_rfl
  have hP_le : ‖(P : 𝔅)‖ ≤ c + ε / 2 :=
    F.norm_embed_le_of_vac hc hε2.le (hρ q) (hρ_mem q) M hM h hOP.le
  have htri : ‖(O : 𝔅)‖ ≤ ‖(O : 𝔅) - (P : 𝔅)‖ + ‖(P : 𝔅)‖ := by
    simpa [sub_add_cancel] using norm_add_le ((O : 𝔅) - (P : 𝔅)) (P : 𝔅)
  change ‖(O : 𝔅)‖ ≤ c + ε
  linarith

omit hη in
/-- Matrix elements of an observable between vacuum vectors. -/
theorem norm_vac_le (A X Y : 𝔅) : ‖F.vac (star X * A * Y)‖ ≤
    ‖A‖ * Real.sqrt (F.vac (star X * X)).re * Real.sqrt (F.vac (star Y * Y)).re :=
  F.norm_vac_mul_le A X Y

end SlotFermions

end LaughlinFQHE.Plane
