/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FilterDensity
public import LaughlinFQHE.Abstract.FilterTail

/-! # The time kernel of a spectral filter -/

@[expose] public section

namespace LaughlinFQHE.Abstract

open MeasureTheory

private lemma oddTail_neg (density : ℝ → ℝ) (t : ℝ) : oddTail density (-t) = -oddTail density t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 : 0 < -t := neg_pos.mpr h
    simp only [oddTail, h1, if_true, h, not_lt.mpr h.le, if_false]
  · simp only [oddTail, h, neg_zero, lt_irrefl, if_false]
  · have h1 : -t < 0 := neg_neg_iff_pos.mpr h
    simp only [oddTail, h1, if_true, h, not_lt.mpr h1.le, if_false, neg_neg]

/-- The sign in front of the tail. -/
private noncomputable def tailSign (t : ℝ) : ℝ := if 0 < t then -1 else if t < 0 then 1 else 0

private lemma measurable_tailSign : Measurable tailSign :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma abs_tailSign_le (t : ℝ) : ‖tailSign t‖ ≤ 1 := by
  unfold tailSign
  split_ifs <;> simp

private lemma oddTail_eq (density : ℝ → ℝ) (t : ℝ) :
    oddTail density t = tailSign t * ∫ x : ℝ in Set.Ioi |t|, density x := by
  rcases lt_trichotomy t 0 with h | h | h
  · simp only [oddTail, tailSign, h, not_lt.mpr h.le, if_true, if_false, abs_of_neg h, one_mul]
  · simp only [oddTail, tailSign, h, lt_irrefl, if_false, zero_mul]
  · simp only [oddTail, tailSign, h, if_true, abs_of_pos h, neg_one_mul]

/-- An integrable function times a measurable function bounded by one is integrable. -/
private lemma integrable_mul_of_le_one {f g : ℝ → ℝ} (hf : Integrable f) (hg : Measurable g)
    (h : ∀ t, ‖g t‖ ≤ 1) : Integrable fun t => g t * f t :=
  hf.mono (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h t))

/-- For every smooth odd real `F` with `F(ω) = -1/ω` for `|ω| ≥ Δ` there is a real odd integrable
time kernel `W` with all moments and `∫ W(t) e^{iωt} dt = i F(ω)` for every real `ω`. -/
theorem exists_time_kernel {F : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hodd : ∀ w, F (-w) = -F w) (htail : ∀ w, Δ ≤ |w| → F w = -(1 / w)) :
    ∃ W : ℝ → ℝ, (∀ n : ℕ, Integrable fun t => |t| ^ n * W t) ∧ (∀ t, W (-t) = -W t) ∧
      ∀ w : ℝ, ∫ t : ℝ, (W t : ℂ) * Complex.exp (Complex.I * (w * t : ℝ)) = Complex.I * (F w : ℂ) := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) fun w => 1 + w * F w := contDiff_const.add (contDiff_id.mul hF)
  have hsupp : HasCompactSupport fun w => 1 + w * F w := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) Δ) fun w hw => ?_
    have h1 : Δ < |w| := by simpa [Real.dist_eq] using hw
    have h2 : w ≠ 0 := abs_pos.mp (hΔ.trans h1)
    rw [htail w h1.le]
    field_simp
    ring
  set window : SchwartzMap ℝ ℝ := hsupp.toSchwartzMap hsmooth with hwindow
  have hval : ∀ w, window w = 1 + w * F w := fun _ => rfl
  have heven : ∀ w, window (-w) = window w := fun w => by
    rw [hval, hval, hodd, neg_mul_neg]
  obtain ⟨hcont, hdecay, hinv⟩ := windowDensity_props window heven
  set ρ := windowDensity window with hρ
  have hρeven : ∀ x, ρ (-x) = ρ x := fun x => by
    rw [hρ, windowDensity, windowDensity]
    simp only [mul_neg, Real.cos_neg]
  have hone : ∫ x, ρ x = 1 := by
    have h1 := hinv 0
    simpa only [zero_mul, Real.cos_zero, mul_one, hval, add_zero] using h1
  have hsinpos : ∀ w, 0 < w → ∫ t, oddTail ρ t * Real.sin (w * t) = F w := fun w hw => by
    rw [oddTail_sine hcont hρeven hdecay hw, hinv, hone, hval, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hw.ne']
  have hsin : ∀ w, ∫ t, oddTail ρ t * Real.sin (w * t) = F w := fun w => by
    rcases lt_trichotomy w 0 with h | h | h
    · have h1 := hsinpos (-w) (neg_pos.mpr h)
      simp only [neg_mul, Real.sin_neg, mul_neg, integral_neg, hodd] at h1
      exact neg_inj.mp h1
    · have h1 : F 0 = 0 := by
        have h2 := hodd 0
        rw [neg_zero] at h2
        linarith
      simp only [h, zero_mul, Real.sin_zero, mul_zero, integral_zero, h1]
    · exact hsinpos w h
  have hmom : ∀ n : ℕ, Integrable fun t => |t| ^ n * oddTail ρ t := fun n => by
    refine (integrable_mul_of_le_one (integrable_tail_moment hcont hdecay n) measurable_tailSign
      abs_tailSign_le).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [oddTail_eq]
    ring
  have hint : Integrable (oddTail ρ) := by simpa only [pow_zero, one_mul] using hmom 0
  refine ⟨oddTail ρ, hmom, oddTail_neg ρ, fun w => ?_⟩
  have hs : Integrable fun t => oddTail ρ t * Real.sin (w * t) := by
    refine (integrable_mul_of_le_one hint (g := fun t => Real.sin (w * t)) (by fun_prop)
      fun t => Real.abs_sin_le_one _).congr (Filter.Eventually.of_forall fun t => mul_comm _ _)
  have hc : Integrable fun t => oddTail ρ t * Real.cos (w * t) := by
    refine (integrable_mul_of_le_one hint (g := fun t => Real.cos (w * t)) (by fun_prop)
      fun t => Real.abs_cos_le_one _).congr (Filter.Eventually.of_forall fun t => mul_comm _ _)
  have hc0 : ∫ t, oddTail ρ t * Real.cos (w * t) = 0 := by
    have h1 := integral_neg_eq_self (fun t => oddTail ρ t * Real.cos (w * t)) volume
    simp only [oddTail_neg, mul_neg, Real.cos_neg, neg_mul, integral_neg] at h1
    linarith
  have h1 : ∀ t : ℝ, (oddTail ρ t : ℂ) * Complex.exp (Complex.I * (w * t : ℝ)) =
      ((oddTail ρ t * Real.cos (w * t) : ℝ) : ℂ) +
        Complex.I * ((oddTail ρ t * Real.sin (w * t) : ℝ) : ℂ) := fun t => by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  simp only [h1]
  rw [integral_add hc.ofReal (hs.ofReal.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, hc0, hsin, Complex.ofReal_zero, zero_add]

end LaughlinFQHE.Abstract
