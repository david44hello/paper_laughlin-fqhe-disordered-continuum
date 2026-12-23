/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.HoleState
public import LaughlinFQHE.Plane.ShiftCharge

/-!
# The charge of one more quasihole

The shift moves a third of a particle out of the disk, the flow of the pinning path moves only `O(1/R)`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate ComplexOrder Matrix Topology
open MeasureTheory Filter Abstract Sphere

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

variable {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {E : F.lllAlgebra η →L[ℂ] F.lllAlgebra η} {α : 𝔅 → 𝔅}
  {β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η}

/-- The compression of the particle number of a disk along the shift, moved by the flow of the pinning path. -/
theorem exists_charge_step (h : F.IsShiftFlow hη σ E α β) {ω₀ ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hdens : ∀ f g : ℂ → ℂ, IsLLL f → IsLLL g → ∀ X : F.lllAlgebra η,
      (X : 𝔅) = star (F.field η f) * F.field η g → ω₀ X = 1 / 3 * braket g f)
    (hω : IsState ω) {C : ℝ} (hC : 0 ≤ C) (hs : F.IsNearScreened hη C ω ω₀) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R, 1 ≤ R → ∀ n : F.lllAlgebra η, (n : 𝔅) = F.diskNumber η R →
      ‖F.nextState E β ω n - ω n + 1 / 3‖ ≤ C' / R := by
  obtain ⟨Cn, hCn, hnear⟩ := h.near
  obtain ⟨Cd, hCd, hdisk⟩ := h.disk
  obtain ⟨K₄, hK₄, hloc4⟩ := F.shiftNumber_local hη 4
  obtain ⟨K₈, hK₈, hloc8⟩ := F.shiftNumber_local hη 8
  refine ⟨Cd + (Cn * K₄ + C * K₈ + 1), by positivity, fun R hR n hn => ?_⟩
  have hR0 : 0 < R := by linarith
  set pt : ℝ → ℂ := fun θ => R * Complex.exp (θ * Complex.I) with hpt
  have hnorm : ∀ θ, ‖pt θ‖ = R := fun θ => by
    rw [hpt]
    simp only
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hcomp := h.comp n
  have hcomp' : F.IsCompression η σ (F.diskNumber η R) (E n) := by
    rw [← hn]
    exact hcomp
  obtain ⟨hcont, hO⟩ := F.compression_diskNumber hη h.shift hR0 hcomp'
  set sh : ℝ → F.lllAlgebra η := fun θ => ⟨F.shiftNumber η (pt θ), (hloc4 (pt θ) (by rw [hnorm]; exact hR)).1⟩
    with hsh
  have hshc : Continuous sh := hcont.subtype_mk _
  have hO' : E n = n - ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), sh θ := by
    refine Subtype.ext (hO.trans ?_)
    change _ = (n : 𝔅) - ((2 * Real.pi)⁻¹ : ℝ) • ((∫ θ in (0 : ℝ)..(2 * Real.pi), sh θ : F.lllAlgebra η) : 𝔅)
    rw [hn, intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
      F.coe_integral_lll]
  set L := F.transported η ω β with hL
  have hLn : ‖L n - ω n‖ ≤ Cd / R := by
    change ‖ω (β n) - ω n‖ ≤ _
    rw [← map_sub]
    refine (isState_norm_le hω _).trans ?_
    change ‖(β n : 𝔅) - n‖ ≤ _
    rw [h.coe, hn]
    exact (hdisk R hR0).trans (div_le_div_of_nonneg_left hCd hR0 (by linarith))
  -- the value on one point of the circle
  have hpoint : ∀ θ, ‖L (sh θ) - 1 / 3‖ ≤ (Cn * K₄ + C * K₈ + 1) / R := fun θ => by
    obtain ⟨-, m2, m3⟩ := hloc4 (pt θ) (by rw [hnorm]; exact hR)
    obtain ⟨-, -, m4⟩ := hloc8 (pt θ) (by rw [hnorm]; exact hR)
    have hne : pt θ ≠ 0 := fun h0 => by
      have := hnorm θ
      rw [h0, norm_zero] at this
      linarith
    have k1 : ‖L (sh θ) - ω (sh θ)‖ ≤ Cn * K₄ / R := by
      change ‖ω (β (sh θ)) - ω (sh θ)‖ ≤ _
      rw [← map_sub]
      refine (isState_norm_le hω _).trans ?_
      change ‖(β (sh θ) : 𝔅) - sh θ‖ ≤ _
      rw [h.coe]
      refine (hnear (pt θ) K₄ _ m3).trans ?_
      rw [hnorm, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hR0 (by nlinarith)
    have k2 : ‖ω (sh θ) - ω₀ (sh θ)‖ ≤ C * K₈ / R := by
      refine (hs (pt θ) K₈ (sh θ : 𝔅) (sh θ) hne (F.lllAlgebra_le_allSlots hη (sh θ).2) m2 m4
        (F.isCompression_id (sh θ))).trans ?_
      rw [hnorm]
      exact div_le_div_of_nonneg_left (by positivity) hR0 (by nlinarith)
    have k3 : ‖ω₀ (sh θ) - 1 / 3‖ ≤ 1 / R := by
      rw [F.shiftNumber_value hη hdens (pt θ) (sh θ) rfl, hnorm]
      have e1 : ((1 / 3 * (1 - Real.exp (-(R ^ 2 / 2))) : ℝ) : ℂ) - 1 / 3 =
          ((-(1 / 3 * Real.exp (-(R ^ 2 / 2))) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e1, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
      have e2 : Real.exp (-(R ^ 2 / 2)) ≤ 2 / R := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hR0]
        have := Real.add_one_le_exp (R ^ 2 / 2)
        nlinarith
      have e3 : 2 / R = 2 * (1 / R) := by ring
      have e4 : 0 ≤ 1 / R := by positivity
      linarith
    have e5 : L (sh θ) - 1 / 3 = (L (sh θ) - ω (sh θ)) + (ω (sh θ) - ω₀ (sh θ)) + (ω₀ (sh θ) - 1 / 3) := by ring
    rw [e5]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add k1 k2) k3).trans (le_of_eq (by ring)))
  have havg : ‖((2 * Real.pi)⁻¹ : ℝ) • (∫ θ in (0 : ℝ)..(2 * Real.pi), L (sh θ)) - 1 / 3‖ ≤
      (Cn * K₄ + C * K₈ + 1) / R := by
    have hLc : Continuous fun θ => L (sh θ) := L.continuous.comp hshc
    have e1 : ((2 * Real.pi)⁻¹ : ℝ) • (∫ θ in (0 : ℝ)..(2 * Real.pi), L (sh θ)) - 1 / 3 =
        ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), (L (sh θ) - 1 / 3) := by
      rw [intervalIntegral.integral_sub (hLc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_sub, smul_smul, sub_zero, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e1, norm_smul, Real.norm_of_nonneg (by positivity)]
    have e2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun θ => L (sh θ) - 1 / 3) fun θ _ => hpoint θ
    rw [sub_zero, abs_of_nonneg (by positivity)] at e2
    calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * ((Cn * K₄ + C * K₈ + 1) / R * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by field_simp
  have hval : F.nextState E β ω n - ω n + 1 / 3 =
      (L n - ω n) - (((2 * Real.pi)⁻¹ : ℝ) • (∫ θ in (0 : ℝ)..(2 * Real.pi), L (sh θ)) - 1 / 3) := by
    have e0 : F.nextState E β ω n = L (E n) := F.nextState_apply E β ω n
    rw [e0, hO', map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul,
      ← L.intervalIntegral_comp_comm (hshc.intervalIntegrable _ _)]
    ring
  rw [hval]
  refine (norm_sub_le _ _).trans ((add_le_add hLn havg).trans (le_of_eq (by ring)))

end SlotFermions

end LaughlinFQHE.Plane
