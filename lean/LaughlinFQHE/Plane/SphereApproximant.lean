/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.North
public import LaughlinFQHE.Sphere.Basic

/-!
# The disordered spheres as approximants of the disordered plane

The commutators with the Hamiltonians and the potentials of the spheres, integrated over the Lambert
disk, agree with the derivations of the northern systems up to every power of `1/q`, with constants
that do not depend on the disorder.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract

variable {η : ℝ → ℝ} {𝔅 : Type} [CStarAlgebra 𝔅]

/-- The area of the Lambert disk is `2πq`. -/
lemma volume_disk (q : ℕ) :
    (volume : Measure ℂ).real (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) = 2 * Real.pi * q := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), ENNReal.coe_toReal,
    NNReal.coe_real_pi]
  ring

namespace SlotFermions

variable (F : SlotFermions 𝔅) (hη : IsCutoff η)

/-- Outside the disk the northern energy density vanishes. -/
lemma northEnergy_eq_zero {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) (q : ℕ) {s : ℝ} (hs : |s| ≤ 1)
    {z : ℂ} (hz : ¬ InDisk q z) : ((F.northCoeffs hη hφ q).model s).energy z = 0 := by
  have h1 : ∀ u : ℕ → ℂ, smearOf F.a (northCoeff η q u z) = 0 := fun u => by
    rw [smearOf]
    refine (tsum_congr fun x => ?_).trans tsum_zero
    rw [northCoeff_neg fun h => hz h.2, zero_smul]
  rw [F.northEnergy_eq hη hφ q hs z, h1, h1, pairEnergy, mul_zero, star_zero, mul_zero, smul_zero,
    smul_zero, add_zero]

/-- **The Hamiltonian of the disordered sphere near the pole,** compared with the derivation of the
northern system. The constant does not depend on the disorder. -/
theorem exists_generator_close (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)
    (q : ℕ), 1 ≤ q → ∀ (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅), F.IsEmbedding η ρ → ∀ s : ℝ, |s| ≤ 1 →
    ∀ (C : ℝ) (B : 𝔅), (F.roof hη).LocBd 0 (2 * (k + 1 + 1)) C B →
      ‖Complex.I • (ρ (Sphere.perturbed q s φ) * B - B * ρ (Sphere.perturbed q s φ)) -
        ((F.northCoeffs hη hφ q).sys.slice s).der B‖ ≤ c * C * ((q : ℝ) ^ k)⁻¹ := by
  obtain ⟨c, hc, hle⟩ := F.exists_density_close hη (k + 1)
  refine ⟨2 * Real.pi * c, by positivity, fun {φ} hφ q hq ρ hρ s hs C B hB => ?_⟩
  have hC := hB.pos
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hB4 : (F.roof hη).LocBd 0 4 C B := hB.mono (by omega) le_rfl
  obtain ⟨hint, heq⟩ := F.embedding_perturbed hη hq hρ hφ s
  set ball := Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))) with hball
  set E' := fun z => ((F.northCoeffs hη hφ q).model s).energy z with hE'
  have h1 : ρ (Sphere.perturbed q s φ) * B - B * ρ (Sphere.perturbed q s φ) =
      ∫ z in ball, (F.sphereEnergy η q s φ z * B - B * F.sphereEnergy η q s φ z) := by
    have h2 := (commL B).integral_comp_comm hint
    simp only [commL_apply] at h2
    rw [heq]
    exact h2.symm
  have hint1 : IntegrableOn (fun z => F.sphereEnergy η q s φ z * B - B * F.sphereEnergy η q s φ z)
      ball := (commL B).integrable_comp hint
  have hint2 : Integrable fun z => E' z * B - B * E' z := by
    have h2 := DensityFamily.integrable_comm_dens
      (((F.northCoeffs hη hφ q).locBd_model s).mpr hB4)
    simpa only [PairModel.family_dens] using h2
  have h3 : ((F.northCoeffs hη hφ q).sys.slice s).der B =
      Complex.I • ∫ z in ball, (E' z * B - B * E' z) := by
    rw [(F.northCoeffs hη hφ q).der_sys hB4 s]
    congr 1
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have h4 : ¬ InDisk q z := fun h => hz (mem_ball_zero_iff.mpr h)
    simp only [hE', F.northEnergy_eq_zero hη hφ q hs h4, zero_mul, mul_zero, sub_zero]
  rw [h1, h3, ← smul_sub, ← integral_sub hint1 hint2.integrableOn, norm_smul, Complex.norm_I, one_mul]
  refine (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun z hz =>
    hle hφ q hq s hs z (mem_ball_zero_iff.mp hz) C B hB).trans ?_
  rw [volume_disk]
  have hq1 : (q : ℝ) ≠ 0 := by linarith
  have h5 : ((q : ℝ) ^ (k + 1 + 1))⁻¹ * q ≤ ((q : ℝ) ^ k)⁻¹ := by
    have h6 : ((q : ℝ) ^ (k + 1 + 1))⁻¹ * q = ((q : ℝ) ^ (k + 1))⁻¹ := by
      rw [pow_succ (q : ℝ) (k + 1)]
      field_simp
    rw [h6]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hq0 (Nat.le_succ k))
  calc c * C * ((q : ℝ) ^ (k + 1 + 1))⁻¹ * (2 * Real.pi * q)
      = 2 * Real.pi * c * C * (((q : ℝ) ^ (k + 1 + 1))⁻¹ * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

lemma perturbed_one_sub_zero (q : ℕ) (φ : ℂ → ℝ) : Sphere.secondQuant q (Sphere.toeplitz q φ) =
    Sphere.perturbed q 1 φ - Sphere.perturbed q 0 φ := by
  simp only [Sphere.perturbed, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero,
    add_sub_cancel_left]

/-- The spheres approximate the plane, also with potentials `φ_q` that vary with the flux and converge
pointwise. -/
theorem approximant_family {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {φs : ℕ → ℂ → ℝ}
    (hφs : ∀ q, Sphere.IsDisorder (φs q)) (hlim : ∀ z, Tendsto (fun q => φs q z) atTop (𝓝 (φ z)))
    {ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q)) :
    Approximant (F.roof hη) (F.planeCoeffs hη hφ).sys (F.planeCoeffs hη hφ).pot
      (fun q => (F.northCoeffs hη (hφs q) q).sys) (fun q => (F.northCoeffs hη (hφs q) q).pot)
      (fun q s => ρ q (Sphere.perturbed q s (φs q)))
      (fun q _ => ρ q (Sphere.secondQuant q (Sphere.toeplitz q (φs q)))) := by
  haveI := F.nontrivial_alg
  have hconv := (F.tends_northCoeffs_family hη hφ hφs hlim).converges
  refine ⟨hconv.1, hconv.2, fun q s => ?_, ⟨2, 1, zero_le_two, fun q hq s _ => ?_⟩,
    fun k => ?_, fun k => ?_⟩
  · rw [IsSelfAdjoint, ← map_star]
    exact congrArg _ (Sphere.perturbed_isHermitian s (φs q))
  · have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    refine (F.norm_embedding_potential_le hη hq (hρ q) (hφs q)).trans ?_
    rw [pow_one]
    linarith
  · obtain ⟨c, hc, hle⟩ := F.exists_generator_close hη k
    exact ⟨2 * (k + 1 + 1), c, by omega, hc, fun q hq s hs C B hB =>
      hle (hφs q) q hq (ρ q) (hρ q) s hs C B hB⟩
  · obtain ⟨c, hc, hle⟩ := F.exists_generator_close hη k
    refine ⟨2 * (k + 1 + 1), 2 * c, by omega, by positivity, fun q hq s _ C B hB => ?_⟩
    have h1 := hle (hφs q) q hq (ρ q) (hρ q) 1 (by simp) C B hB
    have h0 := hle (hφs q) q hq (ρ q) (hρ q) 0 (by simp) C B hB
    have hB4 : (F.roof hη).LocBd 0 4 C B := hB.mono (by omega) le_rfl
    refine le_of_eq_of_le (congrArg (fun X => ‖Complex.I •
      (ρ q (Sphere.secondQuant q (Sphere.toeplitz q (φs q))) * B -
        B * ρ q (Sphere.secondQuant q (Sphere.toeplitz q (φs q)))) - X‖)
      ((F.northCoeffs hη (hφs q) q).der_pot hB4 s)) ?_
    rw [perturbed_one_sub_zero, map_sub]
    have h2 : Complex.I • ((ρ q (Sphere.perturbed q 1 (φs q)) - ρ q (Sphere.perturbed q 0 (φs q))) * B -
        B * (ρ q (Sphere.perturbed q 1 (φs q)) - ρ q (Sphere.perturbed q 0 (φs q)))) -
          (((F.northCoeffs hη (hφs q) q).sys.slice 1).der B - ((F.northCoeffs hη (hφs q) q).sys.slice 0).der B) =
        (Complex.I • (ρ q (Sphere.perturbed q 1 (φs q)) * B - B * ρ q (Sphere.perturbed q 1 (φs q))) -
          ((F.northCoeffs hη (hφs q) q).sys.slice 1).der B) -
        (Complex.I • (ρ q (Sphere.perturbed q 0 (φs q)) * B - B * ρ q (Sphere.perturbed q 0 (φs q))) -
          ((F.northCoeffs hη (hφs q) q).sys.slice 0).der B) := by
      rw [sub_mul, mul_sub, sub_sub_sub_comm, smul_sub]
      abel
    rw [h2]
    refine (norm_sub_le _ _).trans ((add_le_add h1 h0).trans (le_of_eq (by ring)))

/-- **The spheres approximate the plane:** Hamiltonians `H_q(s, φ)` and potentials `dΓ(T_q(φ))`. -/
theorem approximant {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)
    {ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q)) :
    Approximant (F.roof hη) (F.planeCoeffs hη hφ).sys (F.planeCoeffs hη hφ).pot
      (fun q => (F.northCoeffs hη hφ q).sys) (fun q => (F.northCoeffs hη hφ q).pot)
      (fun q s => ρ q (Sphere.perturbed q s φ))
      (fun q _ => ρ q (Sphere.secondQuant q (Sphere.toeplitz q φ))) :=
  F.approximant_family hη hφ (fun _ => hφ) (fun _ => tendsto_const_nhds) hρ

end SlotFermions

end LaughlinFQHE.Plane
