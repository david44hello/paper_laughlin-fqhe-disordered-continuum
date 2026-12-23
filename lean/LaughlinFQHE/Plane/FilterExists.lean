/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Filter
public import LaughlinFQHE.Defs.Model

/-! # The spectral filter of (3.5) and (3.6) exists -/

@[expose] public section

namespace LaughlinFQHE.Plane

/-- There is a filter with gap parameter `Δ`. -/
theorem exists_isFilter {Δ : ℝ} (hΔ : 0 < Δ) : ∃ Fil W : ℝ → ℝ, IsFilter Δ Fil W := by
  let χ : ContDiffBump (0 : ℝ) := ⟨Δ / 2, Δ, by positivity, by linarith⟩
  have hin : ∀ w, |w| ≤ Δ / 2 → χ w = 1 := fun w hw =>
    χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hw)
  have hout : ∀ w, Δ ≤ |w| → χ w = 0 := fun w hw =>
    χ.zero_of_le_dist (by simpa [Real.dist_eq] using hw)
  set Fil : ℝ → ℝ := fun w => -((1 - χ w) / w) with hFil
  have hcore : ∀ w, |w| ≤ Δ / 2 → Fil w = 0 := fun w hw => by
    simp only [hFil, hin w hw, sub_self, zero_div, neg_zero]
  have htail : ∀ w, Δ ≤ |w| → Fil w = -(1 / w) := fun w hw => by
    simp only [hFil, hout w hw, sub_zero]
  have hodd : ∀ w, Fil (-w) = -Fil w := fun w => by
    simp only [hFil, χ.neg, div_neg]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) Fil := by
    refine contDiff_iff_contDiffAt.mpr fun w => ?_
    by_cases hw : w = 0
    · have h1 : Fil =ᶠ[nhds w] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds w (by positivity : 0 < Δ / 2)] with v hv
        rw [hw, Metric.mem_ball, Real.dist_eq, sub_zero] at hv
        exact hcore v hv.le
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · exact ((contDiffAt_const.sub χ.contDiffAt).div contDiffAt_id hw).neg
  obtain ⟨W, h1, h2, h3⟩ := Abstract.exists_time_kernel hΔ hsmooth hodd htail
  exact ⟨Fil, W, hsmooth, hodd, htail, hcore, h1, h2, h3⟩

end LaughlinFQHE.Plane
