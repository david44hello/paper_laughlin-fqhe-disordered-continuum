/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.Basic

/-!
# Theorem 1.4 (1) and (2) on the real finite-sphere objects

The full Fock-space coercivity (6.2) is proved here by integrating the cited formula (8.10) of
[OAI26b]. From it follow the linear sector penalty (D.1), the charge gap, the unique
grand-canonical ground state with its gap, the affine pressure increment, the constant bulk density
and the vanishing compressibility.
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate ComplexOrder Topology
open MeasureTheory Filter

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}

/-! ## 1. Constants -/

lemma coercivity_pos (h0 : 0 < mu0) (hC : 0 ≤ Cnum) : 0 < coercivity mu0 Cnum :=
  lt_min h0 (inv_pos.mpr (by linarith))

lemma coercivity_le : coercivity mu0 Cnum ≤ mu0 := min_le_left _ _

/-- `0 < μ₀/4 ≤ μ_- < μ_+`. -/
theorem plateau_open (h0 : 0 < mu0) (hC : 0 ≤ Cnum) :
    0 < 1 / 4 * mu0 ∧ 1 / 4 * mu0 ≤ mu0 - 3 / 4 * coercivity mu0 Cnum ∧
      mu0 - 3 / 4 * coercivity mu0 Cnum < mu0 + 3 / 4 * coercivity mu0 Cnum := by
  have h1 := coercivity_pos h0 hC
  have h2 : coercivity mu0 Cnum ≤ mu0 := coercivity_le
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## 2. The coercive operator on a sector -/

lemma qf_number {q n : ℕ} {ψ : FockVec q} (h : InSector n ψ) :
    qf (number q) ψ = n * sqNorm ψ := by
  have h1 : number q *ᵥ ψ = (((n : ℝ) : ℝ) : ℂ) • ψ := by
    rw [number_mulVec h]; norm_num
  exact qf_of_eigen h1

lemma qf_coercive {q n : ℕ} (N : ℕ) (mu : ℝ) {ψ : FockVec q} (h : InSector n ψ) :
    qf (coercive q N mu) ψ = qf (hamiltonian q) ψ + mu * ((N : ℝ) - n) * sqNorm ψ := by
  have h1 : qf ((N : ℂ) • (1 : FockOp q)) ψ = N * sqNorm ψ := by
    have := qf_smul (N : ℝ) (1 : FockOp q) ψ
    rw [qf_one] at this
    simpa using this
  rw [coercive, qf_add, qf_smul, qf_sub, qf_number h, h1]
  ring

lemma qf_absDeficit {q n : ℕ} (N : ℕ) {ψ : FockVec q} (h : InSector n ψ) :
    qf (absDeficit q N) ψ = |(N : ℝ) - n| * sqNorm ψ := by
  apply qf_of_eigen
  ext S
  rw [absDeficit, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hS : S.card = n
  · rw [hS]
  · rw [h S hS, mul_zero, mul_zero]

/-! ## 3. The integrated coercivity (6.2) and the sector penalty (D.1) -/

lemma sectorEnergy_zero_disorder (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) (φ : ℂ → ℝ) :
    sectorEnergy (perturbed (laughlinFlux N) 0 φ) N = 0 := by
  have h0 : perturbed (laughlinFlux N) 0 φ = hamiltonian (laughlinFlux N) := by
    simp [perturbed]
  rw [h0]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨ψ, h1, h2, h3, -⟩ := H.clean_gap N hN
    exact ⟨ψ, by rintro rfl; simp at h1, h2, by rw [h3]; simp⟩
  · rintro e ⟨ψ, h1, _, h3⟩
    have h4 := qf_nonneg (hamiltonian_posSemidef (q := laughlinFlux N)) ψ
    rw [qf_of_eigen h3] at h4
    exact nonneg_of_mul_nonneg_left h4 (sqNorm_pos h1)

/-- **(6.2), the integrated form of (8.10)**, as a bound for the quadratic form on the `n`-particle
sector: `U(λ)* H_q(λ, φ) U(λ) - E₀(λ) ≥ (3/4) G_q - μ₀ (N - n)`. -/
lemma integrated_coercivity (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) :
    ∃ V : FockOp (laughlinFlux N), Vᴴ * V = 1 ∧
      V * number (laughlinFlux N) = number (laughlinFlux N) * V ∧
      ∀ (n : ℕ) (χ : FockVec (laughlinFlux N)), InSector n χ →
        3 / 4 * qf (coercive (laughlinFlux N) N mu0) χ - mu0 * ((N : ℝ) - n) * sqNorm χ ≤
          qf (Vᴴ * perturbed (laughlinFlux N) lam φ * V) χ -
            sectorEnergy (perturbed (laughlinFlux N) lam φ) N * sqNorm χ := by
  obtain ⟨U, D, hU0, hUD⟩ := H.transport N hN φ hφ
  have hlam' : lam ∈ Set.Icc (-lamStar) lamStar := abs_le.mp hlam
  have hzero : (0 : ℝ) ∈ Set.Icc (-lamStar) lamStar :=
    ⟨by linarith [H.lamStar_pos], H.lamStar_pos.le⟩
  refine ⟨U lam, (hUD lam hlam').1, (hUD lam hlam').2.1, fun n χ hχn => ?_⟩
  set E : ℝ → ℝ := fun t => sectorEnergy (perturbed (laughlinFlux N) t φ) N with hE
  set f : ℝ → ℝ := fun t => qf ((U t)ᴴ * perturbed (laughlinFlux N) t φ * U t -
    (E t : ℂ) • (1 : FockOp (laughlinFlux N))) χ with hf
  have hflam : f lam = qf ((U lam)ᴴ * perturbed (laughlinFlux N) lam φ * U lam) χ -
      E lam * sqNorm χ := by
    rw [hf]
    simp only
    rw [qf_sub, qf_smul, qf_one]
  have hf0 : f 0 = qf (hamiltonian (laughlinFlux N)) χ := by
    have h1 : E 0 = 0 := sectorEnergy_zero_disorder H hN φ
    have h2 : perturbed (laughlinFlux N) 0 φ = hamiltonian (laughlinFlux N) := by
      simp [perturbed]
    rw [hf]
    simp only
    rw [hU0, h1, h2]
    simp
  set g : ℝ := qf (coercive (laughlinFlux N) N mu0) χ with hg
  have hbound : ∀ t ∈ Set.Icc (-lamStar) lamStar, ‖qf (D t) χ‖ ≤ C1 * g := by
    intro t ht
    obtain ⟨-, -, -, h4, h5⟩ := hUD t ht
    have h4' := qf_nonneg h4 χ
    have h5' := qf_nonneg h5 χ
    rw [qf_sub, qf_smul] at h4'
    rw [qf_add, qf_smul] at h5'
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hmean : ‖f lam - f 0‖ ≤ C1 * g * ‖lam - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun t => qf (D t) χ)
      (fun t ht => hasDerivWithinAt_qf (hUD t ht).2.2.1 χ) hbound (convex_Icc _ _) hzero hlam'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, hflam, hf0] at hmean
  have hmean' := (abs_le.mp hmean).1
  have hG : g = qf (hamiltonian (laughlinFlux N)) χ + mu0 * ((N : ℝ) - n) * sqNorm χ :=
    qf_coercive N mu0 hχn
  have hnum := qf_nonneg (H.number_control N hN) χ
  rw [qf_sub, qf_smul, qf_add, qf_absDeficit N hχn] at hnum
  have hH := qf_nonneg (hamiltonian_posSemidef (q := laughlinFlux N)) χ
  have ha := coercivity_pos H.mu0_pos H.Cnum_nonneg
  have hg0 : 0 ≤ g := by
    have h1 : 0 ≤ coercivity mu0 Cnum * (qf (hamiltonian (laughlinFlux N)) χ +
        |(N : ℝ) - n| * sqNorm χ) :=
      mul_nonneg ha.le (add_nonneg hH (mul_nonneg (abs_nonneg _) (sqNorm_nonneg χ)))
    linarith
  have hC : C1 * g * |lam| ≤ 1 / 4 * g := by
    have h1 : C1 * |lam| ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hlam H.C1_nonneg).trans H.C1_mul_lamStar
    nlinarith
  linarith

/-- Pulling a vector back by a number-preserving unitary keeps its sector. -/
lemma pullback_sector {q n : ℕ} {V : FockOp q} (hV : Vᴴ * V = 1)
    (hVn : V * number q = number q * V) {ψ : FockVec q} (hψ : InSector n ψ) :
    InSector n (Vᴴ *ᵥ ψ) := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  apply inSector_of_number
  have h1 : Vᴴ * number q = number q * Vᴴ := by
    calc Vᴴ * number q = Vᴴ * (number q * V) * Vᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hV', Matrix.mul_one]
      _ = Vᴴ * (V * number q) * Vᴴ := by rw [hVn]
      _ = number q * Vᴴ := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, ← h1, ← Matrix.mulVec_mulVec, number_mulVec hψ, Matrix.mulVec_smul]

/-- (D.1) for a single eigenvalue of `H_q(λ, φ)` in the `n`-particle sector. -/
lemma sector_eigenvalue_ge (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) {n : ℕ}
    {e : ℝ} (he : e ∈ sectorSpec (perturbed (laughlinFlux N) lam φ) n) :
    sectorEnergy (perturbed (laughlinFlux N) lam φ) N + mu0 * ((n : ℝ) - N) +
      3 / 4 * coercivity mu0 Cnum * |(n : ℝ) - N| ≤ e := by
  obtain ⟨V, hV, hVn, hform⟩ := integrated_coercivity H hN hφ hlam
  obtain ⟨ψ, hψ0, hψn, hψ⟩ := he
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  set χ : FockVec (laughlinFlux N) := Vᴴ *ᵥ ψ with hχ
  have hVχ : V *ᵥ χ = ψ := by rw [hχ, Matrix.mulVec_mulVec, hV', Matrix.one_mulVec]
  have hχ0 : χ ≠ 0 := fun h => hψ0 (by rw [← hVχ, h, Matrix.mulVec_zero])
  have hχn : InSector n χ := pullback_sector hV hVn hψn
  have h1 : (Vᴴ * perturbed (laughlinFlux N) lam φ * V) *ᵥ χ = (e : ℂ) • χ := by
    rw [← Matrix.mulVec_mulVec, hVχ, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul]
  have h2 := hform n χ hχn
  rw [qf_of_eigen h1] at h2
  have hnum := qf_nonneg (H.number_control N hN) χ
  rw [qf_sub, qf_smul, qf_add, qf_absDeficit N hχn, abs_sub_comm] at hnum
  have hH := qf_nonneg (hamiltonian_posSemidef (q := laughlinFlux N)) χ
  have ha := coercivity_pos H.mu0_pos H.Cnum_nonneg
  have hs := sqNorm_pos hχ0
  have h3 := mul_nonneg ha.le hH
  refine le_of_mul_le_mul_right ?_ hs
  nlinarith

/-! ## 3a. The gap in the `N`-particle sector, as in (8.11) -/

lemma sectorSpec_finite {q : ℕ} (A : FockOp q) (n : ℕ) : (sectorSpec A n).Finite := by
  have h1 : {z : ℂ | Module.End.HasEigenvalue (Matrix.toLin' A) z}.Finite :=
    Module.End.finite_hasEigenvalue _
  refine Set.Finite.of_finite_image (f := fun e : ℝ => (e : ℂ)) (h1.subset ?_)
    (fun _ _ _ _ h => Complex.ofReal_injective h)
  rintro _ ⟨e, ⟨ψ, h2, -, h3⟩, rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (x := ψ) ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact h3), h2⟩

lemma InSector.add {q n : ℕ} {ψ χ : FockVec q} (h1 : InSector n ψ) (h2 : InSector n χ) :
    InSector n (ψ + χ) := fun S hS => by rw [Pi.add_apply, h1 S hS, h2 S hS, add_zero]

lemma InSector.smul {q n : ℕ} {ψ : FockVec q} (c : ℂ) (h1 : InSector n ψ) :
    InSector n (c • ψ) := fun S hS => by rw [Pi.smul_apply, h1 S hS, smul_zero]

/-- Two orthogonal eigenvectors in the `N`-particle sector: the higher eigenvalue lies at least
`3/100` above the ground-state energy, by min-max from `(3/4) H_q ≥ 3/100` off the Laughlin line. -/
lemma second_eigenvalue_ge (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar)
    {ψ₁ ψ₂ : FockVec (laughlinFlux N)} (h₁ : ψ₁ ≠ 0) (h₂ : ψ₂ ≠ 0) (hs₁ : InSector N ψ₁)
    (hs₂ : InSector N ψ₂) (horth : star ψ₁ ⬝ᵥ ψ₂ = 0) {e : ℝ}
    (he₁ : perturbed (laughlinFlux N) lam φ *ᵥ ψ₁ =
      (sectorEnergy (perturbed (laughlinFlux N) lam φ) N : ℂ) • ψ₁)
    (he₂ : perturbed (laughlinFlux N) lam φ *ᵥ ψ₂ = (e : ℂ) • ψ₂) :
    sectorEnergy (perturbed (laughlinFlux N) lam φ) N + 3 / 100 ≤ e := by
  obtain ⟨V, hV, hVn, hform⟩ := integrated_coercivity H hN hφ hlam
  obtain ⟨Ω, hΩ1, hΩ2, hΩ3, hΩ4⟩ := H.clean_gap N hN
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  set E := sectorEnergy (perturbed (laughlinFlux N) lam φ) N with hE
  -- a combination of the two vectors whose pullback is orthogonal to the Laughlin vector
  obtain ⟨α, β, hαβ, hperp⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
      star Ω ⬝ᵥ (Vᴴ *ᵥ (α • ψ₁ + β • ψ₂)) = 0 := by
    by_cases h : star Ω ⬝ᵥ (Vᴴ *ᵥ ψ₁) = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simpa using h⟩
    · refine ⟨star Ω ⬝ᵥ (Vᴴ *ᵥ ψ₂), -(star Ω ⬝ᵥ (Vᴴ *ᵥ ψ₁)), Or.inr (neg_ne_zero.mpr h), ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
  set ψ := α • ψ₁ + β • ψ₂ with hψ
  set χ : FockVec (laughlinFlux N) := Vᴴ *ᵥ ψ with hχ
  have hVχ : V *ᵥ χ = ψ := by rw [hχ, Matrix.mulVec_mulVec, hV', Matrix.one_mulVec]
  have hψs : InSector N ψ := (hs₁.smul α).add (hs₂.smul β)
  have hχs : InSector N χ := pullback_sector hV hVn hψs
  have hstar : ∀ M : FockOp (laughlinFlux N), qf (Vᴴ * M * V) χ = qf M ψ := by
    intro M
    unfold qf
    rw [← Matrix.mulVec_mulVec, hVχ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, hVχ]
  have hnorm : sqNorm χ = sqNorm ψ := by
    have := hstar 1
    rwa [Matrix.mul_one, hV, qf_one, qf_one] at this
  have horth' : star ψ₂ ⬝ᵥ ψ₁ = 0 := by rw [Matrix.star_dotProduct, horth, star_zero]
  have key : ∀ (c : ℂ) (r : ℝ) (z : ℂ),
      (c * ((r : ℂ) * (star c * z))).re = ‖c‖ ^ 2 * (r * z.re) := by
    intro c r z
    have h1 : c * ((r : ℂ) * (star c * z)) = ((‖c‖ ^ 2 * r : ℝ) : ℂ) * z := by
      have h2 : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc c * ((r : ℂ) * (star c * z)) = (c * star c) * r * z := by ring
        _ = _ := by rw [h2]; push_cast; ring
    rw [h1, Complex.re_ofReal_mul, mul_assoc]
  have hψnorm : sqNorm ψ = ‖α‖ ^ 2 * sqNorm ψ₁ + ‖β‖ ^ 2 * sqNorm ψ₂ := by
    simp only [sqNorm, hψ, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, horth, horth', smul_eq_mul, mul_zero, add_zero, zero_add, Complex.add_re]
    have h1 := key α 1 (star ψ₁ ⬝ᵥ ψ₁)
    have h2 := key β 1 (star ψ₂ ⬝ᵥ ψ₂)
    simp only [Complex.ofReal_one, one_mul] at h1 h2
    rw [h1, h2]
  have hψform : qf (perturbed (laughlinFlux N) lam φ) ψ =
      ‖α‖ ^ 2 * (E * sqNorm ψ₁) + ‖β‖ ^ 2 * (e * sqNorm ψ₂) := by
    simp only [qf, sqNorm, hψ, Matrix.mulVec_add, Matrix.mulVec_smul, he₁, he₂, star_add,
      star_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, horth, horth',
      smul_eq_mul, mul_zero, add_zero, zero_add, Complex.add_re]
    rw [key, key]
  have h1 := hform N χ hχs
  rw [hstar, hnorm, qf_coercive N mu0 hχs, hψform, hψnorm] at h1
  simp only [sub_self, mul_zero, zero_mul, add_zero, sub_zero] at h1
  have h2 : 1 / 25 * sqNorm χ ≤ qf (hamiltonian (laughlinFlux N)) χ := hΩ4 χ hχs hperp
  rw [hnorm, hψnorm] at h2
  have hp1 := sqNorm_pos h₁
  have hp2 := sqNorm_pos h₂
  by_contra hlt
  push Not at hlt
  have h3 : 0 ≤ ‖α‖ ^ 2 * sqNorm ψ₁ := by positivity
  have h4 : 0 ≤ ‖β‖ ^ 2 * sqNorm ψ₂ := by positivity
  have h5 : ‖β‖ ^ 2 * sqNorm ψ₂ * (e - E - 3 / 100) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h4 (by linarith)
  have h6 : ‖α‖ ^ 2 * sqNorm ψ₁ = 0 := by nlinarith
  have hα : α = 0 := by
    rcases mul_eq_zero.mp h6 with h7 | h7
    · exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h7)
    · exact absurd h7 hp1.ne'
  have hβ : β ≠ 0 := hαβ.resolve_left (not_not.mpr hα)
  have h7 : 0 < ‖β‖ ^ 2 * sqNorm ψ₂ := by
    have := norm_pos_iff.mpr hβ
    positivity
  nlinarith

/-- **The gap in the `N`-particle sector.** For `|λ| ≤ λ_*` the ground state of `H_q(λ, φ)` with `N`
particles is unique, with gap at least `Δ_* = 1/50`. -/
theorem sector_gap (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) :
    ∃ Ω, IsSectorGround (perturbed (laughlinFlux N) lam φ) N (1 / 50) Ω := by
  have hne : (sectorSpec (perturbed (laughlinFlux N) lam φ) N).Nonempty :=
    sectorSpec_nonempty (perturbed_isHermitian lam φ) (shifts_perturbed lam φ)
      (by have := H.two_le_NStar; unfold laughlinFlux; omega)
  obtain ⟨ψ₀, hψ0, hψs, hψ⟩ := hne.csInf_mem (sectorSpec_finite _ N)
  change perturbed (laughlinFlux N) lam φ *ᵥ ψ₀ =
    (sectorEnergy (perturbed (laughlinFlux N) lam φ) N : ℂ) • ψ₀ at hψ
  set A := perturbed (laughlinFlux N) lam φ with hA
  have hpos := sqNorm_pos hψ0
  have hreal : star ψ₀ ⬝ᵥ ψ₀ = (sqNorm ψ₀ : ℂ) := by
    refine Complex.ext rfl ?_
    have : star (star ψ₀ ⬝ᵥ ψ₀) = star ψ₀ ⬝ᵥ ψ₀ := (Matrix.star_dotProduct _ _).symm
    rw [Complex.star_def] at this
    exact Complex.conj_eq_iff_im.mp this
  set c : ℂ := (((Real.sqrt (sqNorm ψ₀))⁻¹ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  refine ⟨c • ψ₀, ?_, hψs.smul c, ?_, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hreal, hc, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_one]
    congr 1
    have := Real.mul_self_sqrt hpos.le
    have h0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    nlinarith
  · rw [Matrix.mulVec_smul, hψ, smul_comm]
  · intro χ hχs hχ
    set b : ℂ := (star ψ₀ ⬝ᵥ χ) / (sqNorm ψ₀ : ℂ) with hb
    have h1 : star ψ₀ ⬝ᵥ (χ + (-b) • ψ₀) = 0 := by
      rw [dotProduct_add, dotProduct_smul, hreal, smul_eq_mul, hb, neg_mul,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne'), add_neg_cancel]
    by_cases h2 : χ + (-b) • ψ₀ = 0
    · refine ⟨b * c⁻¹, ?_⟩
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      have := eq_neg_of_add_eq_zero_left h2
      rw [this, neg_smul, neg_neg]
    · exfalso
      have h3 := second_eigenvalue_ge H hN hφ hlam hψ0 h2 hψs (hχs.add (hψs.smul (-b))) h1 hψ
        (e := sectorEnergy A N) (by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hχ, hψ, smul_add, smul_comm])
      linarith
  · rintro e ⟨χ, hχ0, hχs, hχ⟩ hne'
    have hherm : A.IsHermitian := perturbed_isHermitian lam φ
    have h1 : star ψ₀ ⬝ᵥ χ = 0 := by
      have h2 : star ψ₀ ⬝ᵥ (A *ᵥ χ) = star (A *ᵥ ψ₀) ⬝ᵥ χ := by
        rw [Matrix.star_mulVec, hherm.eq, Matrix.dotProduct_mulVec]
      rw [hχ, hψ, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul, smul_eq_mul] at h2
      have h3 : ((e : ℂ) - (sectorEnergy A N : ℂ)) * (star ψ₀ ⬝ᵥ χ) = 0 := by
        rw [sub_mul, h2, sub_self]
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (Complex.ofReal_injective (sub_eq_zero.mp h4)) hne'
      · exact h4
    have := second_eigenvalue_ge H hN hφ hlam hψ0 hχ0 hψs hχs h1 hψ hχ
    linarith

/-- (D.1): the linear sector penalty
`E₀⁽ⁿ⁾ - E₀⁽ᴺ⁾ - μ₀ (n - N) ≥ (3/4) a |n - N|` for `0 ≤ n ≤ q + 1`. -/
theorem sector_penalty (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) {n : ℕ}
    (hn : n ≤ laughlinFlux N + 1) :
    3 / 4 * coercivity mu0 Cnum * |(n : ℝ) - N| ≤
      sectorEnergy (perturbed (laughlinFlux N) lam φ) n -
        sectorEnergy (perturbed (laughlinFlux N) lam φ) N - mu0 * ((n : ℝ) - N) := by
  have h1 : sectorEnergy (perturbed (laughlinFlux N) lam φ) N + mu0 * ((n : ℝ) - N) +
      3 / 4 * coercivity mu0 Cnum * |(n : ℝ) - N| ≤
      sectorEnergy (perturbed (laughlinFlux N) lam φ) n :=
    le_csInf (sectorSpec_nonempty (perturbed_isHermitian lam φ) (shifts_perturbed lam φ) hn)
      fun e he => sector_eigenvalue_ge H hN hφ hlam he
  linarith

/-- The uniform bulk charge gap `Δ_c ≥ (3/2) a`. -/
theorem chargeGap_ge (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) :
    3 / 2 * coercivity mu0 Cnum ≤ chargeGap N lam φ := by
  have hN2 : 2 ≤ N := H.two_le_NStar.trans hN
  have h1 := sector_penalty H hN hφ hlam (n := N + 1) (by unfold laughlinFlux; omega)
  have h2 := sector_penalty H hN hφ hlam (n := N - 1) (by unfold laughlinFlux; omega)
  have h3 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [h3] at h2
  push_cast at h1
  have h4 : |(N : ℝ) + 1 - N| = 1 := by rw [add_sub_cancel_left, abs_one]
  have h5 : |(N : ℝ) - 1 - N| = 1 := by
    rw [show (N : ℝ) - 1 - N = -1 by ring, abs_neg, abs_one]
  rw [h4] at h1
  rw [h5] at h2
  unfold chargeGap
  linarith

/-! ## 4. The grand-canonical ground state -/

/-- Every eigenvector of `K = H - μ 𝒩` splits into eigenvectors of `H` in the sectors. -/
lemma sectorPart_eigen {q : ℕ} {lam mu e : ℝ} {φ : ℂ → ℝ} {ψ : FockVec q}
    (h : grandCanonical q lam φ mu *ᵥ ψ = (e : ℂ) • ψ) (n : ℕ) :
    perturbed q lam φ *ᵥ sectorPart n ψ = ((e + mu * n : ℝ) : ℂ) • sectorPart n ψ := by
  have h1 : perturbed q lam φ *ᵥ ψ = (e : ℂ) • ψ + (mu : ℂ) • (number q *ᵥ ψ) := by
    rw [← h, grandCanonical, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_add_cancel]
  rw [(shifts_perturbed lam φ).mulVec_sectorPart, h1]
  ext S
  by_cases hS : S.card = n
  · simp only [sectorPart, hS, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, number,
      Matrix.mulVec_diagonal]
    push_cast
    ring
  · simp [sectorPart, hS]

lemma grandCanonical_mulVec {q n : ℕ} {lam mu e : ℝ} {φ : ℂ → ℝ} {ψ : FockVec q}
    (hn : InSector n ψ) (h : perturbed q lam φ *ᵥ ψ = (e : ℂ) • ψ) :
    grandCanonical q lam φ mu *ᵥ ψ = ((e - mu * n : ℝ) : ℂ) • ψ := by
  rw [grandCanonical, Matrix.sub_mulVec, Matrix.smul_mulVec, h, number_mulVec hn, smul_smul,
    ← sub_smul]
  push_cast
  rfl

/-- `inf Spec(H_q(λ, φ) - μ 𝒩) = E₀⁽ᴺ⁾ - μ N` on the plateau. -/
theorem sInf_spec_grandCanonical (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) {mu : ℝ}
    (hmu : |mu - mu0| < 3 / 4 * coercivity mu0 Cnum) :
    sInf (spec (grandCanonical (laughlinFlux N) lam φ mu)) =
      sectorEnergy (perturbed (laughlinFlux N) lam φ) N - mu * N := by
  obtain ⟨Ω, hΩ1, hΩ2, hΩ3, -, -⟩ := sector_gap H hN hφ hlam
  have hΩ0 : Ω ≠ 0 := by
    rintro rfl
    simp at hΩ1
  refine IsLeast.csInf_eq ⟨⟨Ω, hΩ0, grandCanonical_mulVec hΩ2 hΩ3⟩, ?_⟩
  rintro e ⟨ψ, hψ0, hψ⟩
  obtain ⟨n, -, hn⟩ := exists_sectorPart_ne_zero hψ0
  have h1 := sector_eigenvalue_ge H hN hφ hlam
    ⟨sectorPart n ψ, hn, inSector_sectorPart n ψ, sectorPart_eigen hψ n⟩
  have h2 : (mu - mu0) * ((n : ℝ) - N) ≤ |mu - mu0| * |(n : ℝ) - N| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 : |mu - mu0| * |(n : ℝ) - N| ≤ 3 / 4 * coercivity mu0 Cnum * |(n : ℝ) - N| :=
    mul_le_mul_of_nonneg_right hmu.le (abs_nonneg _)
  nlinarith

/-- **Theorem 1.4 (1), the grand-canonical part.** On all of Fock space the perturbed Laughlin
vector is the unique ground state of `H_q(λ, φ) - μ 𝒩`, with gap at least
`min(Δ_*, (3/4) a - |μ - μ₀|)`. -/
theorem fockGround (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) {mu : ℝ}
    (hmu : |mu - mu0| < 3 / 4 * coercivity mu0 Cnum) {Ω : FockVec (laughlinFlux N)}
    (hΩ : IsSectorGround (perturbed (laughlinFlux N) lam φ) N (1 / 50) Ω) :
    IsFockGround (grandCanonical (laughlinFlux N) lam φ mu)
      (min (1 / 50) (3 / 4 * coercivity mu0 Cnum - |mu - mu0|)) Ω := by
  obtain ⟨hΩ1, hΩ2, hΩ3, hΩ4, hΩ5⟩ := hΩ
  have hinf := sInf_spec_grandCanonical H hN hφ hlam hmu
  set E := sectorEnergy (perturbed (laughlinFlux N) lam φ) N with hE
  set δ := 3 / 4 * coercivity mu0 Cnum - |mu - mu0| with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- eigenvalues with a component outside the `N`-particle sector are high
  have hout : ∀ {e : ℝ} {ψ : FockVec (laughlinFlux N)},
      grandCanonical (laughlinFlux N) lam φ mu *ᵥ ψ = (e : ℂ) • ψ → ∀ n, n ≠ N →
      sectorPart n ψ ≠ 0 → E - mu * N + δ ≤ e := by
    intro e ψ hψ n hnN hn
    have h1 := sector_eigenvalue_ge H hN hφ hlam
      ⟨sectorPart n ψ, hn, inSector_sectorPart n ψ, sectorPart_eigen hψ n⟩
    have h2 : (mu - mu0) * ((n : ℝ) - N) ≤ |mu - mu0| * |(n : ℝ) - N| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 : (1 : ℝ) ≤ |(n : ℝ) - N| := by
      have h4 : (n : ℤ) - N ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnN)
      have h5 := Int.one_le_abs h4
      exact_mod_cast h5
    have h4 : δ * 1 ≤ δ * |(n : ℝ) - N| := mul_le_mul_of_nonneg_left h3 hδ0.le
    rw [hδ] at h4 ⊢
    nlinarith
  refine ⟨hΩ1, ?_, ?_, ?_⟩
  · rw [hinf]
    exact grandCanonical_mulVec hΩ2 hΩ3
  · intro ψ hψ
    rw [hinf] at hψ
    have h1 : InSector N ψ := sectorPart_eq_self fun m hm => by
      by_contra h2
      have := hout hψ m hm h2
      linarith
    refine hΩ4 ψ h1 ?_
    have h2 := sectorPart_eigen hψ N
    have h3 : sectorPart N ψ = ψ := by
      ext S
      by_cases hS : S.card = N
      · simp [sectorPart, hS]
      · simp [sectorPart, hS, h1 S hS]
    rw [h3] at h2
    rw [h2]
    congr 2
    ring
  · rintro e ⟨ψ, hψ0, hψ⟩ hne
    rw [hinf] at hne ⊢
    obtain ⟨n, -, hn⟩ := exists_sectorPart_ne_zero hψ0
    by_cases hnN : n = N
    · subst hnN
      have h1 := hΩ5 (e + mu * n)
        ⟨sectorPart n ψ, hn, inSector_sectorPart n ψ, sectorPart_eigen hψ n⟩
        (fun h => hne (by linarith))
      have := min_le_left (1 / 50 : ℝ) δ
      linarith
    · have h1 := hout hψ n hnN hn
      have := min_le_right (1 / 50 : ℝ) δ
      linarith

/-! ## 5. Pressure, density, compressibility -/

/-- **Theorem 1.4 (2), the affine increment.**
`p_N(μ) - p_N(μ₀) = N / (6π(N-1)) (μ - μ₀)` on the plateau. -/
theorem pressure_increment (H : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ}
    (hN : NStar ≤ N) {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) {mu : ℝ}
    (hmu : |mu - mu0| < 3 / 4 * coercivity mu0 Cnum) :
    pressure N mu lam φ - pressure N mu0 lam φ =
      (N : ℝ) / (6 * Real.pi * ((N : ℝ) - 1)) * (mu - mu0) := by
  have hN2 : 2 ≤ N := H.two_le_NStar.trans hN
  have ha := coercivity_pos H.mu0_pos H.Cnum_nonneg
  have hmu0 : |mu0 - mu0| < 3 / 4 * coercivity mu0 Cnum := by
    rw [sub_self, abs_zero]; linarith
  have hq : (laughlinFlux N : ℝ) = 3 * ((N : ℝ) - 1) := by
    unfold laughlinFlux
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have h1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    exact ne_of_gt (by linarith)
  unfold pressure
  rw [sInf_spec_grandCanonical H hN hφ hlam hmu, sInf_spec_grandCanonical H hN hφ hlam hmu0, hq]
  field_simp
  ring

/-- **Theorem 1.4 (2), the limit.** The increments converge to `(μ - μ₀) / (6π)`, uniformly on the
open plateau. -/
theorem pressure_increment_tendsto (H : StabilityInput lamStar NStar mu0 Cnum C1)
    {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) :
    TendstoUniformlyOn (fun (N : ℕ) (mu : ℝ) => pressure N mu lam φ - pressure N mu0 lam φ)
      (fun mu => 1 / (6 * Real.pi) * (mu - mu0)) atTop
      (Set.Ioo (mu0 - 3 / 4 * coercivity mu0 Cnum) (mu0 + 3 / 4 * coercivity mu0 Cnum)) := by
  have ha := coercivity_pos H.mu0_pos H.Cnum_nonneg
  set b := 3 / 4 * coercivity mu0 Cnum with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have hpi := Real.pi_pos
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (b / (6 * Real.pi) / ε + 1)
  filter_upwards [eventually_ge_atTop (max NStar M)] with N hN mu hmu
  have hN1 : NStar ≤ N := (le_max_left _ _).trans hN
  have hN2 : (M : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hmu' : |mu - mu0| < b := by
    rw [abs_lt]; constructor <;> linarith [hmu.1, hmu.2]
  rw [pressure_increment H hN1 hφ hlam hmu', Real.dist_eq]
  have h1 : 0 < (N : ℝ) - 1 := by
    have : 0 < b / (6 * Real.pi) / ε := by positivity
    linarith
  have h2 : 1 / (6 * Real.pi) * (mu - mu0) - (N : ℝ) / (6 * Real.pi * ((N : ℝ) - 1)) * (mu - mu0)
      = -((mu - mu0) / (6 * Real.pi * ((N : ℝ) - 1))) := by
    field_simp
    ring
  rw [h2, abs_neg, abs_div, abs_of_pos (show 0 < 6 * Real.pi * ((N : ℝ) - 1) by positivity),
    div_lt_iff₀ (by positivity)]
  have h3 : b / (6 * Real.pi) / ε < (N : ℝ) - 1 := by linarith
  rw [div_div, div_lt_iff₀ (by positivity)] at h3
  linarith

lemma pressureIncrement_eq (H : StabilityInput lamStar NStar mu0 Cnum C1)
    {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) {mu : ℝ}
    (hmu : mu ∈ Set.Ioo (mu0 - 3 / 4 * coercivity mu0 Cnum) (mu0 + 3 / 4 * coercivity mu0 Cnum)) :
    pressureIncrement mu0 lam φ mu = 1 / (6 * Real.pi) * (mu - mu0) :=
  ((pressure_increment_tendsto H hφ hlam).tendsto_at hmu).limUnder_eq

lemma bulkDensity_eq (H : StabilityInput lamStar NStar mu0 Cnum C1)
    {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) {mu : ℝ}
    (hmu : mu ∈ Set.Ioo (mu0 - 3 / 4 * coercivity mu0 Cnum) (mu0 + 3 / 4 * coercivity mu0 Cnum)) :
    HasDerivAt (pressureIncrement mu0 lam φ) (1 / (6 * Real.pi)) mu := by
  have h1 : HasDerivAt (fun x : ℝ => 1 / (6 * Real.pi) * (x - mu0)) (1 / (6 * Real.pi) * 1) mu :=
    ((hasDerivAt_id mu).sub_const mu0).const_mul _
  rw [mul_one] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hmu] with x hx
  exact pressureIncrement_eq H hφ hlam hx

lemma compressibility_hasDerivAt (H : StabilityInput lamStar NStar mu0 Cnum C1)
    {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) {mu : ℝ}
    (hmu : mu ∈ Set.Ioo (mu0 - 3 / 4 * coercivity mu0 Cnum) (mu0 + 3 / 4 * coercivity mu0 Cnum)) :
    HasDerivAt (bulkDensity mu0 lam φ) 0 mu := by
  refine (hasDerivAt_const mu (1 / (6 * Real.pi))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hmu] with x hx
  exact (bulkDensity_eq H hφ hlam hx).deriv

/-! ## 6. The theorem -/

/-- **Theorem 1.4 (1) and (2)** of the paper, over the Fock space `F_q` of the sphere with Haldane's
`V₁` Hamiltonian and an arbitrary Borel disorder with values in `[-1, 1]`, given the cited results of
[OAI26a] and [OAI26b]. With `a = min(μ₀, [2(1 + C_num)]⁻¹)`, `μ_± = μ₀ ± (3/4) a` and `q = 3(N - 1)`:

* `0 < μ₀/4 ≤ μ_- < μ_+`;
* for `N ≥ N_*`: the linear sector penalty for `0 ≤ n ≤ q + 1`, the charge gap `Δ_c ≥ (3/2) a > 0`,
  and for every `μ ∈ (μ_-, μ_+)` one vector `Ω`, the ground state of `H_q(λ, φ)` with `N`
  particles, is the unique ground state of `H_q(λ, φ) - μ 𝒩` on all of `F_q`, with gap at least
  `min(Δ_*, (3/4) a - |μ - μ₀|) > 0`, `Δ_* = 1/50`; at `λ = 0` this `Ω` is the Laughlin vector, the
  zero vector of `H_q`;
* for `N ≥ N_*` the pressure increment is `N / (6π(N-1)) (μ - μ₀)`; it converges uniformly on
  `(μ_-, μ_+)` to `Δp(μ) = (μ - μ₀) / (6π)`; the bulk density `∂Δp/∂μ` is `1/(6π)` and the
  compressibility `∂ρ̄/∂μ` is `0` there, both as existing derivatives. -/
theorem thm1_4_finite_volume (H : StabilityInput lamStar NStar mu0 Cnum C1)
    {φ : ℂ → ℝ} (hφ : IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ lamStar) :
    let a := coercivity mu0 Cnum
    let muMinus := mu0 - 3 / 4 * a
    let muPlus := mu0 + 3 / 4 * a
    (0 < 1 / 4 * mu0 ∧ 1 / 4 * mu0 ≤ muMinus ∧ muMinus < muPlus) ∧
    (∀ N, NStar ≤ N →
      (∀ n : ℕ, n ≤ laughlinFlux N + 1 →
        3 / 4 * a * |(n : ℝ) - N| ≤
          sectorEnergy (perturbed (laughlinFlux N) lam φ) n -
            sectorEnergy (perturbed (laughlinFlux N) lam φ) N - mu0 * ((n : ℝ) - N)) ∧
      (3 / 2 * a ≤ chargeGap N lam φ ∧ 0 < 3 / 2 * a) ∧
      ∃ Ω : FockVec (laughlinFlux N),
        IsSectorGround (perturbed (laughlinFlux N) lam φ) N (1 / 50) Ω ∧
        (lam = 0 → hamiltonian (laughlinFlux N) *ᵥ Ω = 0) ∧
        ∀ mu ∈ Set.Ioo muMinus muPlus,
          0 < min (1 / 50) (3 / 4 * a - |mu - mu0|) ∧
          IsFockGround (grandCanonical (laughlinFlux N) lam φ mu)
            (min (1 / 50) (3 / 4 * a - |mu - mu0|)) Ω) ∧
    (∀ N, NStar ≤ N → ∀ mu ∈ Set.Ioo muMinus muPlus,
      pressure N mu lam φ - pressure N mu0 lam φ =
        (N : ℝ) / (6 * Real.pi * ((N : ℝ) - 1)) * (mu - mu0)) ∧
    TendstoUniformlyOn (fun (N : ℕ) (mu : ℝ) => pressure N mu lam φ - pressure N mu0 lam φ)
      (pressureIncrement mu0 lam φ) atTop (Set.Ioo muMinus muPlus) ∧
    ∀ mu ∈ Set.Ioo muMinus muPlus,
      pressureIncrement mu0 lam φ mu = 1 / (6 * Real.pi) * (mu - mu0) ∧
      DifferentiableAt ℝ (pressureIncrement mu0 lam φ) mu ∧
      bulkDensity mu0 lam φ mu = 1 / (6 * Real.pi) ∧
      DifferentiableAt ℝ (bulkDensity mu0 lam φ) mu ∧
      compressibility mu0 lam φ mu = 0 := by
  intro a muMinus muPlus
  have ha : 0 < a := coercivity_pos H.mu0_pos H.Cnum_nonneg
  have habs : ∀ mu ∈ Set.Ioo muMinus muPlus, |mu - mu0| < 3 / 4 * a := fun mu hmu => by
    have h1 : mu0 - 3 / 4 * a < mu := hmu.1
    have h2 : mu < mu0 + 3 / 4 * a := hmu.2
    rw [abs_lt]; constructor <;> linarith
  refine ⟨plateau_open H.mu0_pos H.Cnum_nonneg, fun N hN => ⟨fun n hn =>
    sector_penalty H hN hφ hlam hn, ⟨chargeGap_ge H hN hφ hlam, by linarith⟩, ?_⟩,
    fun N hN mu hmu => pressure_increment H hN hφ hlam (habs mu hmu), ?_, fun mu hmu =>
    ⟨pressureIncrement_eq H hφ hlam hmu, (bulkDensity_eq H hφ hlam hmu).differentiableAt,
      (bulkDensity_eq H hφ hlam hmu).deriv, (compressibility_hasDerivAt H hφ hlam hmu).differentiableAt,
      (compressibility_hasDerivAt H hφ hlam hmu).deriv⟩⟩
  · obtain ⟨Ω, hΩ⟩ := sector_gap H hN hφ hlam
    refine ⟨Ω, hΩ, ?_, fun mu hmu => ⟨lt_min (by norm_num) (by linarith [habs mu hmu]), ?_⟩⟩
    · rintro rfl
      have h1 := hΩ.2.2.1
      have h2 : perturbed (laughlinFlux N) 0 φ = hamiltonian (laughlinFlux N) := by
        simp [perturbed]
      rw [sectorEnergy_zero_disorder H hN φ, h2] at h1
      simpa using h1
    exact fockGround H hN hφ hlam (habs mu hmu) hΩ
  · refine (pressure_increment_tendsto H hφ hlam).congr_right fun mu hmu => ?_
    exact (pressureIncrement_eq H hφ hlam hmu).symm

end LaughlinFQHE.Sphere
