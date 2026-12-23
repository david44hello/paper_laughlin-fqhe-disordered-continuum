/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.GroundPerturb
public import LaughlinFQHE.Abstract.FilteredTerms

/-!
# The reduced resolvent of a gapped ground state from the filter kernel

`G ξ = i ∫ W(t) U_t ξ dt`. If `∫ W(t) U_t (Ĥ-derivative of ξ) dt = ξ - ⟨Ω, ξ⟩ Ω` on a dense set of `ξ` in the
domain of the generator, then `Ĥ G ξ = ξ - ⟨Ω, ξ⟩ Ω` for every `ξ` (`isolatedGround_of_core`).
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped InnerProductSpace Topology
open MeasureTheory Filter Abstract

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H ≃ₗᵢ[ℂ] H} {W : ℝ → ℝ}

lemma integrable_kernel_orbit (hcont : ∀ ξ, Continuous fun t => U t ξ) (hW : Integrable W) (ξ : H) :
    Integrable fun t => W t • U t ξ := by
  refine (hW.norm.mul_const ‖ξ‖).mono'
    (hW.aestronglyMeasurable.smul (hcont ξ).aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [norm_smul, LinearIsometryEquiv.norm_map]

/-- The operator `ξ ↦ i ∫ W(t) U_t ξ dt`. -/
noncomputable def kernelResolvent (hcont : ∀ ξ, Continuous fun t => U t ξ) (hW : Integrable W) :
    H →L[ℂ] H := Complex.I • LinearMap.mkContinuous
  { toFun := fun ξ => ∫ t, W t • U t ξ
    map_add' := fun ξ ζ => by
      rw [← integral_add (integrable_kernel_orbit hcont hW ξ) (integrable_kernel_orbit hcont hW ζ)]
      simp only [map_add, smul_add]
    map_smul' := fun c ξ => by
      rw [RingHom.id_apply, ← integral_smul]
      simp only [map_smul]
      exact integral_congr_ae (.of_forall fun t => smul_comm _ _ _) }
  (∫ t, ‖W t‖) fun ξ => by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun t => by
      simp only [norm_smul, LinearIsometryEquiv.norm_map])

variable (hcont : ∀ ξ, Continuous fun t => U t ξ) (hW : Integrable W)

lemma kernelResolvent_apply (ξ : H) :
    kernelResolvent hcont hW ξ = Complex.I • ∫ t, W t • U t ξ := rfl

/-- The resolvent commutes with the group. -/
lemma kernelResolvent_comm (hadd : ∀ s t ξ, U (s + t) ξ = U s (U t ξ)) (s : ℝ) (ξ : H) :
    U s (kernelResolvent hcont hW ξ) = kernelResolvent hcont hW (U s ξ) := by
  rw [kernelResolvent_apply, kernelResolvent_apply, map_smul]
  congr 1
  have h1 := (U s).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (integrable_kernel_orbit hcont hW ξ)
  refine h1.symm.trans (integral_congr_ae (.of_forall fun t => ?_))
  change U s (W t • U t ξ) = W t • U t (U s ξ)
  rw [← hadd, add_comm, hadd, ← Complex.coe_smul, map_smul, Complex.coe_smul]

/-- **The reduced resolvent from the filter kernel.** -/
theorem isolatedGround_of_core {Ω : H} {Δ : ℝ} (hzero : ∀ ξ, U 0 ξ = ξ)
    (hadd : ∀ s t ξ, U (s + t) ξ = U s (U t ξ)) (hfix : ∀ t, U t Ω = Ω) (hnorm : ‖Ω‖ = 1)
    (hΔ : 0 < Δ) (hform : ∀ ξ ζ : H, HasDerivAt (fun t => U t ξ) (Complex.I • ζ) 0 →
      (⟪ξ, ζ⟫_ℂ).im = 0 ∧ Δ * (‖ξ‖ ^ 2 - ‖⟪Ω, ξ⟫_ℂ‖ ^ 2) ≤ (⟪ξ, ζ⟫_ℂ).re)
    (hodd : ∀ t, W (-t) = -W t) {P : Set H} (hP : Dense P)
    (hcore : ∀ ξ ∈ P, ∃ ζ, HasDerivAt (fun t => U t ξ) ζ 0 ∧
      ∫ t, W t • U t ζ = ξ - ⟪Ω, ξ⟫_ℂ • Ω) :
    IsolatedGround U Ω Δ (kernelResolvent hcont hW) := by
  set G := kernelResolvent hcont hW with hG
  have hW0 : ∫ t, W t = 0 := by
    have h1 : ∫ t, W (-t) = ∫ t, W t := integral_neg_eq_self W volume
    simp only [hodd, integral_neg] at h1
    linarith
  -- the projection onto the complement of `Ω`
  set Q : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - (innerSL ℂ Ω).smulRight Ω with hQ
  have hQa : ∀ ξ, Q ξ = ξ - ⟪Ω, ξ⟫_ℂ • Ω := fun ξ => rfl
  -- the derivative of the orbit of a vector of the core
  have hder : ∀ ξ ζ, HasDerivAt (fun t => U t ξ) ζ 0 → ∀ s, HasDerivAt (fun t => U t ξ) (U s ζ) s :=
    fun ξ ζ h s => by
      have h1 : HasDerivAt (fun t => U (t - s) ξ) ζ s := by
        have h2 : HasDerivAt (fun t => U t ξ) ζ (s - s) := by rwa [sub_self]
        exact h2.comp_sub_const s s
      have h3 := ((U s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
        ℝ).hasFDerivAt.comp_hasDerivAt s h1
      refine h3.congr_of_eventuallyEq (.of_forall fun t => ?_)
      change U t ξ = U s (U (t - s) ξ)
      rw [← hadd, add_sub_cancel]
  -- the integrated identity on the core
  have hint : ∀ t, ∀ ξ ∈ P, U t (G ξ) - G ξ = Complex.I • ∫ s in (0 : ℝ)..t, U s (Q ξ) :=
    fun t ξ hξ => by
      obtain ⟨ζ, h1, h2⟩ := hcore ξ hξ
      have h3 : ∀ s, HasDerivAt (fun r => G (U r ξ)) (Complex.I • U s (Q ξ)) s := fun s => by
        have h4 := (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hder ξ ζ h1 s)
        refine h4.congr_deriv ?_
        change G (U s ζ) = _
        rw [← kernelResolvent_comm hcont hW hadd, kernelResolvent_apply, h2, map_smul, hQa]
      have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ => h3 s) (((hcont (Q ξ)).const_smul Complex.I).intervalIntegrable _ _)
      rw [intervalIntegral.integral_smul] at h5
      rw [h5, ← kernelResolvent_comm hcont hW hadd, hzero]
  -- both sides are continuous in the vector
  have hall : ∀ t ξ, U t (G ξ) - G ξ = Complex.I • ∫ s in (0 : ℝ)..t, U s (Q ξ) := fun t => by
    have c1 : Continuous fun ξ => U t (G ξ) - G ξ :=
      ((U t).continuous.comp G.continuous).sub G.continuous
    have c2 : Continuous fun ξ => Complex.I • ∫ s in (0 : ℝ)..t, U s (Q ξ) := by
      refine Continuous.const_smul ?_ _
      refine continuous_iff_continuousAt.mpr fun ξ₀ => ?_
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have h1 : ∀ ξ, ‖(∫ s in (0 : ℝ)..t, U s (Q ξ)) - ∫ s in (0 : ℝ)..t, U s (Q ξ₀)‖ ≤
          ‖Q ξ - Q ξ₀‖ * |t - 0| := fun ξ => by
        rw [← intervalIntegral.integral_sub ((hcont _).intervalIntegrable _ _)
          ((hcont _).intervalIntegrable _ _)]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      refine squeeze_zero (fun _ => norm_nonneg _) h1 ?_
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp (Q.continuous.tendsto ξ₀)).mul_const |t - 0|
      rwa [zero_mul] at h2
    exact fun ξ => congrFun (Continuous.ext_on hP c1 c2 (hint t)) ξ
  refine ⟨hzero, hadd, hfix, hnorm, hΔ, hform, fun ξ => ?_, ?_, fun ξ => ?_⟩
  · have h1 : (fun t => U t (G ξ)) = fun t => G ξ + Complex.I • ∫ s in (0 : ℝ)..t, U s (Q ξ) :=
      funext fun t => by rw [← hall t ξ, add_sub_cancel]
    rw [h1]
    have h2 := intervalIntegral.integral_hasDerivAt_right ((hcont (Q ξ)).intervalIntegrable 0 0)
      (hcont (Q ξ)).stronglyMeasurable.stronglyMeasurableAtFilter (hcont (Q ξ)).continuousAt
    rw [hzero] at h2
    exact (h2.const_smul Complex.I).const_add _
  · rw [kernelResolvent_apply]
    simp only [hfix]
    rw [integral_smul_const, hW0, zero_smul, smul_zero]
  · rw [kernelResolvent_apply, inner_smul_right,
      ← integral_inner (integrable_kernel_orbit hcont hW ξ) Ω]
    have h1 : ∀ t, ⟪Ω, W t • U t ξ⟫_ℂ = (W t : ℂ) * ⟪Ω, ξ⟫_ℂ := fun t => by
      rw [← Complex.coe_smul, inner_smul_right]
      congr 1
      calc ⟪Ω, U t ξ⟫_ℂ = ⟪U t Ω, U t ξ⟫_ℂ := by rw [hfix]
        _ = _ := (U t).inner_map_map _ _
    simp only [h1]
    rw [integral_mul_const, integral_complex_ofReal, hW0, Complex.ofReal_zero, zero_mul, mul_zero]

end LaughlinFQHE.Plane
