/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FilterDefs

/-! # The density of an even Schwartz window: rapid decay and Fourier inversion -/

@[expose] public section

namespace LaughlinFQHE.Abstract

open MeasureTheory
open scoped FourierTransform

/-- Multiplication by the cosine factor preserves integrability of the window. -/
private lemma window_cos_integrable (window : SchwartzMap ℝ ℝ) (time : ℝ) :
    Integrable (fun frequency : ℝ =>
      window frequency * Real.cos (frequency * time)) := by
  refine window.integrable.norm.mono' ?_ ?_
  · exact
      (window.continuous.mul
        (Real.continuous_cos.comp
          (continuous_id.mul continuous_const))).aestronglyMeasurable
  · filter_upwards [] with frequency
    simpa only [Real.norm_eq_abs, abs_mul, mul_one] using
      mul_le_mul_of_nonneg_left
        (Real.abs_cos_le_one (frequency * time))
        (abs_nonneg (window frequency))

/-- The absolute integral of the window gives a uniform bound for its density. -/
private lemma windowDensity_uniform_bound (window : SchwartzMap ℝ ℝ) (time : ℝ) :
    |windowDensity window time| ≤
      |(2 * Real.pi)⁻¹| * ∫ frequency : ℝ, |window frequency| := by
  have integral_bound :
      (∫ frequency : ℝ,
        ‖window frequency * Real.cos (frequency * time)‖) ≤
      ∫ frequency : ℝ, ‖window frequency‖ := by
    apply integral_mono_ae
      (window_cos_integrable window time).norm window.integrable.norm
    filter_upwards [] with frequency
    simpa only [Real.norm_eq_abs, abs_mul, mul_one] using
      mul_le_mul_of_nonneg_left
        (Real.abs_cos_le_one (frequency * time))
        (abs_nonneg (window frequency))
  have norm_bound :
      ‖∫ frequency : ℝ,
        window frequency * Real.cos (frequency * time)‖ ≤
      ∫ frequency : ℝ, ‖window frequency‖ :=
    (norm_integral_le_integral_norm _).trans integral_bound
  simpa only [windowDensity, Real.norm_eq_abs, abs_mul] using
    mul_le_mul_of_nonneg_left norm_bound
      (norm_nonneg ((2 * Real.pi)⁻¹))

/-- Domination by the integrable window makes its cosine density continuous. -/
private lemma windowDensity_continuous (window : SchwartzMap ℝ ℝ) :
    Continuous (windowDensity window) := by
  have continuous_integral :
      Continuous (fun time : ℝ =>
        ∫ frequency : ℝ, window frequency * Real.cos (frequency * time)) := by
    apply continuous_of_dominated
      (bound := fun frequency : ℝ => ‖window frequency‖)
    · intro time
      exact (window_cos_integrable window time).aestronglyMeasurable
    · intro time
      filter_upwards [] with frequency
      simpa only [Real.norm_eq_abs, abs_mul, mul_one] using
        mul_le_mul_of_nonneg_left
          (Real.abs_cos_le_one (frequency * time))
          (abs_nonneg (window frequency))
    · exact window.integrable.norm
    · filter_upwards [] with frequency
      exact continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  change Continuous (fun time : ℝ =>
    (2 * Real.pi)⁻¹ *
      ∫ frequency : ℝ, window frequency * Real.cos (frequency * time))
  exact continuous_const.mul continuous_integral

/-- The complex Fourier transform of the real window is a Schwartz function. -/
private noncomputable def windowSpectrum (window : SchwartzMap ℝ ℝ) :
    SchwartzMap ℝ ℂ :=
  SchwartzMap.fourierTransformCLM ℂ
    (SchwartzMap.postcompCLM Complex.ofRealCLM window)

/-- Positive rescaling and taking real parts preserve every polynomial decay bound. -/
private lemma schwartz_rescaled_re_decay (spectrum : SchwartzMap ℝ ℂ)
    (scale : ℝ) (hscale : 0 < scale) (power : ℕ) :
    ∃ bound : ℝ, ∀ time : ℝ,
      |time| ^ power * |scale⁻¹ * (spectrum (time / scale)).re| ≤ bound := by
  obtain ⟨bound, _, decay_bound⟩ := spectrum.decay power 0
  have decay_value (argument : ℝ) :
      |argument| ^ power * ‖spectrum argument‖ ≤ bound := by
    simpa [Real.norm_eq_abs] using decay_bound argument
  have factor_nonneg : 0 ≤ scale ^ power * scale⁻¹ :=
    mul_nonneg (pow_nonneg hscale.le _) (inv_nonneg.mpr hscale.le)
  refine ⟨(scale ^ power * scale⁻¹) * bound, ?_⟩
  intro time
  have abs_rescale : |time| = scale * |time / scale| := by
    rw [abs_div, abs_of_pos hscale]
    field_simp [ne_of_gt hscale]
  calc
    |time| ^ power * |scale⁻¹ * (spectrum (time / scale)).re| =
        (scale ^ power * scale⁻¹) *
          (|time / scale| ^ power * |(spectrum (time / scale)).re|) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hscale), abs_rescale, mul_pow]
      ring
    _ ≤ (scale ^ power * scale⁻¹) *
        (|time / scale| ^ power * ‖spectrum (time / scale)‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
          (pow_nonneg (abs_nonneg _) _)) factor_nonneg
    _ ≤ (scale ^ power * scale⁻¹) * bound :=
      mul_le_mul_of_nonneg_left (decay_value (time / scale)) factor_nonneg

/-- The cosine argument is unchanged when a nonzero scale is canceled. -/
private lemma cosine_rescale_argument (scale frequency time : ℝ)
    (hscale : scale ≠ 0) :
    scale * frequency * (time / scale) = frequency * time := by
  rw [div_eq_mul_inv]
  calc
    scale * frequency * (time * scale⁻¹) =
        (scale * scale⁻¹) * (frequency * time) := by ring
    _ = frequency * time := by
      rw [mul_inv_cancel₀ hscale, one_mul]

/-- A positive change of variables cancels the density's inverse scale factor. -/
private lemma rescaled_cosine_integral (density : ℝ → ℝ)
    (scale frequency : ℝ) (hscale : 0 < scale) :
    (∫ time : ℝ,
      scale⁻¹ * density (time / scale) * Real.cos (frequency * time)) =
      ∫ argument : ℝ,
        density argument * Real.cos (scale * frequency * argument) := by
  calc
    (∫ time : ℝ,
        scale⁻¹ * density (time / scale) * Real.cos (frequency * time)) =
        scale⁻¹ * (∫ time : ℝ,
          density (time / scale) *
            Real.cos (scale * frequency * (time / scale))) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with time
      rw [cosine_rescale_argument scale frequency time (ne_of_gt hscale)]
      ring
    _ = scale⁻¹ * (|scale| * ∫ argument : ℝ,
        density argument * Real.cos (scale * frequency * argument)) := by
      congr 1
      simpa only [smul_eq_mul] using
        (MeasureTheory.Measure.integral_comp_div
          (fun argument : ℝ =>
            density argument * Real.cos (scale * frequency * argument)) scale)
    _ = ∫ argument : ℝ,
        density argument * Real.cos (scale * frequency * argument) := by
      rw [abs_of_pos hscale, ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hscale), one_mul]

/-- Multiplication by a purely imaginary exponential preserves Schwartz integrability. -/
private lemma schwartz_exp_integrable (spectrum : SchwartzMap ℝ ℂ)
    (parameter : ℝ) :
    Integrable (fun frequency : ℝ =>
      Complex.exp (((frequency * parameter : ℝ) : ℂ) * Complex.I) *
        spectrum frequency) := by
  refine spectrum.integrable.norm.mono' ?_ ?_
  · exact
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)).mul continuous_const)).mul
        spectrum.continuous).aestronglyMeasurable
  · filter_upwards [] with frequency
    simp [norm_mul, Complex.norm_exp, Complex.mul_re]

/-- On the real line, the Fourier kernel can be written using a scalar exponential. -/
private lemma schwartz_fourier_exp_apply (spectrum : SchwartzMap ℝ ℂ)
    (argument : ℝ) :
    𝓕 (spectrum : ℝ → ℂ) argument =
      ∫ frequency : ℝ,
        Complex.exp
            (((frequency * (-(2 * Real.pi) * argument) : ℝ) : ℂ) * Complex.I) *
          spectrum frequency := by
  rw [Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards [] with frequency
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2 <;> push_cast <;> ring

/-- The real part of the Fourier transform of a real window is its cosine transform. -/
private lemma windowSpectrum_re (window : SchwartzMap ℝ ℝ) (argument : ℝ) :
    (windowSpectrum window argument).re =
      ∫ frequency : ℝ,
        window frequency * Real.cos (2 * Real.pi * frequency * argument) := by
  let complexWindow : SchwartzMap ℝ ℂ :=
    SchwartzMap.postcompCLM Complex.ofRealCLM window
  change (𝓕 (complexWindow : ℝ → ℂ) argument).re = _
  rw [schwartz_fourier_exp_apply]
  have commute :
      (∫ frequency : ℝ,
        Complex.exp
            (((frequency * (-(2 * Real.pi) * argument) : ℝ) : ℂ) * Complex.I) *
          complexWindow frequency).re =
        ∫ frequency : ℝ,
          (Complex.exp
              (((frequency * (-(2 * Real.pi) * argument) : ℝ) : ℂ) * Complex.I) *
            complexWindow frequency).re :=
    (Complex.reCLM.integral_comp_comm
      (schwartz_exp_integrable complexWindow (-(2 * Real.pi) * argument))).symm
  rw [commute]
  apply integral_congr_ae
  filter_upwards [] with frequency
  change
    (Complex.exp
        (((frequency * (-(2 * Real.pi) * argument) : ℝ) : ℂ) * Complex.I) *
      (window frequency : ℂ)).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [show frequency * (-(2 * Real.pi) * argument) =
    -(2 * Real.pi * frequency * argument) by ring, Real.cos_neg]
  ring

/-- The sine transform of an even real window vanishes by reflection. -/
private lemma window_sine_integral_zero (window : SchwartzMap ℝ ℝ)
    (heven : ∀ frequency, window (-frequency) = window frequency)
    (argument : ℝ) :
    (∫ frequency : ℝ,
      window frequency * Real.sin (2 * Real.pi * frequency * argument)) = 0 := by
  let integrand : ℝ → ℝ := fun frequency =>
    window frequency * Real.sin (2 * Real.pi * frequency * argument)
  have reflection :
      (∫ frequency : ℝ, integrand (-frequency)) =
        ∫ frequency : ℝ, integrand frequency := by
    simpa using
      (MeasureTheory.Measure.integral_comp_mul_left integrand (-1))
  have reflected (frequency : ℝ) :
      integrand (-frequency) = -integrand frequency := by
    dsimp [integrand]
    rw [heven]
    rw [show 2 * Real.pi * (-frequency) * argument =
      -(2 * Real.pi * frequency * argument) by ring]
    rw [Real.sin_neg, mul_neg]
  simp_rw [reflected] at reflection
  rw [integral_neg] at reflection
  change (∫ frequency : ℝ, integrand frequency) = 0
  linarith

/-- Evenness makes the Fourier transform of the real window real-valued. -/
private lemma windowSpectrum_im (window : SchwartzMap ℝ ℝ)
    (heven : ∀ frequency, window (-frequency) = window frequency)
    (argument : ℝ) :
    (windowSpectrum window argument).im = 0 := by
  let complexWindow : SchwartzMap ℝ ℂ :=
    SchwartzMap.postcompCLM Complex.ofRealCLM window
  change (𝓕 (complexWindow : ℝ → ℂ) argument).im = 0
  rw [schwartz_fourier_exp_apply]
  have commute :
      (∫ frequency : ℝ,
        Complex.exp
            (((frequency * (-(2 * Real.pi) * argument) : ℝ) : ℂ) * Complex.I) *
          complexWindow frequency).im =
        ∫ frequency : ℝ,
          (Complex.exp
              (((frequency * (-(2 * Real.pi) * argument) : ℝ) : ℂ) * Complex.I) *
            complexWindow frequency).im :=
    (Complex.imCLM.integral_comp_comm
      (schwartz_exp_integrable complexWindow (-(2 * Real.pi) * argument))).symm
  rw [commute]
  have integrand_eq (frequency : ℝ) :
      (Complex.exp
          (((frequency * (-(2 * Real.pi) * argument) : ℝ) : ℂ) * Complex.I) *
        complexWindow frequency).im =
        -(window frequency * Real.sin (2 * Real.pi * frequency * argument)) := by
    change
      (Complex.exp
          (((frequency * (-(2 * Real.pi) * argument) : ℝ) : ℂ) * Complex.I) *
        (window frequency : ℂ)).im = _
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, Complex.exp_ofReal_mul_I_im]
    rw [show frequency * (-(2 * Real.pi) * argument) =
      -(2 * Real.pi * frequency * argument) by ring, Real.sin_neg]
    ring
  simp_rw [integrand_eq]
  rw [integral_neg, window_sine_integral_zero window heven argument, neg_zero]

/-- Schwartz Fourier inversion recovers the complex-valued version of the window. -/
private lemma windowSpectrum_inverse_integral (window : SchwartzMap ℝ ℝ)
    (frequency : ℝ) :
    (∫ argument : ℝ,
      Complex.exp
          (((argument * (2 * Real.pi * frequency) : ℝ) : ℂ) * Complex.I) *
        windowSpectrum window argument) = (window frequency : ℂ) := by
  let complexWindow : SchwartzMap ℝ ℂ :=
    SchwartzMap.postcompCLM Complex.ofRealCLM window
  have inversion :
      𝓕⁻ (windowSpectrum window : ℝ → ℂ) frequency =
        (window frequency : ℂ) := by
    change 𝓕⁻ (𝓕 (complexWindow : ℝ → ℂ)) frequency =
      complexWindow frequency
    have inverse_schwartz :
        (𝓕⁻ (𝓕 complexWindow : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) =
          complexWindow := by
      apply FourierTransform.fourierInv_fourier_eq
    have inverse_eq := congrArg
      (fun spectrum : SchwartzMap ℝ ℂ => spectrum frequency)
      inverse_schwartz
    simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] using inverse_eq
  rw [Real.fourierInv_eq_fourier_neg, schwartz_fourier_exp_apply] at inversion
  convert inversion using 1
  apply integral_congr_ae
  filter_upwards [] with argument
  congr 2 <;> push_cast <;> ring

/-- Taking real parts of Fourier inversion gives cosine inversion for an even window. -/
private lemma windowSpectrum_cosine_inversion (window : SchwartzMap ℝ ℝ)
    (heven : ∀ frequency, window (-frequency) = window frequency)
    (frequency : ℝ) :
    (∫ argument : ℝ,
      (windowSpectrum window argument).re *
        Real.cos (2 * Real.pi * frequency * argument)) = window frequency := by
  have real_inversion :=
    congrArg Complex.re (windowSpectrum_inverse_integral window frequency)
  have commute :
      (∫ argument : ℝ,
        Complex.exp
            (((argument * (2 * Real.pi * frequency) : ℝ) : ℂ) * Complex.I) *
          windowSpectrum window argument).re =
        ∫ argument : ℝ,
          (Complex.exp
              (((argument * (2 * Real.pi * frequency) : ℝ) : ℂ) * Complex.I) *
            windowSpectrum window argument).re :=
    (Complex.reCLM.integral_comp_comm
      (schwartz_exp_integrable (windowSpectrum window) (2 * Real.pi * frequency))).symm
  rw [commute] at real_inversion
  calc
    (∫ argument : ℝ,
        (windowSpectrum window argument).re *
          Real.cos (2 * Real.pi * frequency * argument)) =
        ∫ argument : ℝ,
          (Complex.exp
              (((argument * (2 * Real.pi * frequency) : ℝ) : ℂ) * Complex.I) *
            windowSpectrum window argument).re := by
      apply integral_congr_ae
      filter_upwards [] with argument
      rw [Complex.mul_re, windowSpectrum_im window heven argument]
      simp only [mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
      rw [show argument * (2 * Real.pi * frequency) =
        2 * Real.pi * frequency * argument by ring]
      ring
    _ = window frequency := by
      simpa only [Complex.ofReal_re] using real_inversion

/-- The normalized Fourier transform has the cosine kernel and cosine inversion. -/
private lemma windowSpectrum_cosine_data (window : SchwartzMap ℝ ℝ)
    (heven : ∀ frequency, window (-frequency) = window frequency) :
    (∀ argument : ℝ,
      (windowSpectrum window argument).re =
        ∫ frequency : ℝ,
          window frequency * Real.cos (2 * Real.pi * frequency * argument)) ∧
      ∀ frequency : ℝ,
        ∫ argument : ℝ,
          (windowSpectrum window argument).re *
            Real.cos (2 * Real.pi * frequency * argument) =
          window frequency := by
  exact ⟨windowSpectrum_re window, windowSpectrum_cosine_inversion window heven⟩

/-- Fourier identification and cosine inversion are the remaining analytic identities. -/
private lemma windowDensity_fourier_data (window : SchwartzMap ℝ ℝ)
    (heven : ∀ frequency, window (-frequency) = window frequency) :
    (∀ time : ℝ,
      windowDensity window time =
        (2 * Real.pi)⁻¹ *
          (windowSpectrum window (time / (2 * Real.pi))).re) ∧
      ∀ frequency : ℝ,
        ∫ time : ℝ, windowDensity window time * Real.cos (frequency * time) =
          window frequency := by
  obtain ⟨spectrum_re, cosine_inversion⟩ :=
    windowSpectrum_cosine_data window heven
  have density_eq (time : ℝ) :
      windowDensity window time =
        (2 * Real.pi)⁻¹ *
          (windowSpectrum window (time / (2 * Real.pi))).re := by
    rw [spectrum_re]
    unfold windowDensity
    congr 1
    apply integral_congr_ae
    filter_upwards [] with frequency
    rw [cosine_rescale_argument (2 * Real.pi) frequency time (by positivity)]
  refine ⟨density_eq, ?_⟩
  intro frequency
  simp_rw [density_eq]
  rw [rescaled_cosine_integral
    (fun argument : ℝ => (windowSpectrum window argument).re)
    (2 * Real.pi) frequency (by positivity)]
  exact cosine_inversion frequency

/-- The remaining Fourier claims are positive-power decay and cosine inversion. -/
private lemma windowDensity_decay_inversion (window : SchwartzMap ℝ ℝ)
    (heven : ∀ frequency, window (-frequency) = window frequency) :
    (∀ power : ℕ, ∃ bound : ℝ, ∀ time : ℝ,
      |time| ^ (power + 1) * |windowDensity window time| ≤ bound) ∧
      ∀ frequency : ℝ,
        ∫ time : ℝ, windowDensity window time * Real.cos (frequency * time) =
          window frequency := by
  obtain ⟨density_eq, inversion⟩ := windowDensity_fourier_data window heven
  refine ⟨?_, inversion⟩
  intro power
  obtain ⟨bound, decay_bound⟩ :=
    schwartz_rescaled_re_decay (windowSpectrum window)
      (2 * Real.pi) (by positivity) (power + 1)
  refine ⟨bound, ?_⟩
  intro time
  rw [density_eq time]
  exact decay_bound time

/-- Continuity combines with the positive-power decay and inversion properties. -/
private lemma windowDensity_positive_props (window : SchwartzMap ℝ ℝ)
    (heven : ∀ frequency, window (-frequency) = window frequency) :
    Continuous (windowDensity window) ∧
      (∀ power : ℕ, ∃ bound : ℝ, ∀ time : ℝ,
        |time| ^ (power + 1) * |windowDensity window time| ≤ bound) ∧
      ∀ frequency : ℝ,
        ∫ time : ℝ, windowDensity window time * Real.cos (frequency * time) =
          window frequency := by
  obtain ⟨positive_decay, inversion⟩ :=
    windowDensity_decay_inversion window heven
  exact ⟨windowDensity_continuous window, positive_decay, inversion⟩

/-- The density of an even Schwartz window is continuous, decays faster than every power, and its
cosine transform gives the window back. -/
theorem windowDensity_props (window : SchwartzMap ℝ ℝ)
    (heven : ∀ frequency, window (-frequency) = window frequency) :
    Continuous (windowDensity window) ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |windowDensity window x| ≤ C) ∧
      ∀ w : ℝ, ∫ x : ℝ, windowDensity window x * Real.cos (w * x) = window w := by
  obtain ⟨continuous_density, positive_decay, inversion⟩ :=
    windowDensity_positive_props window heven
  refine ⟨continuous_density, ?_, inversion⟩
  intro power
  cases power with
  | zero =>
      refine ⟨|(2 * Real.pi)⁻¹| * ∫ frequency : ℝ, |window frequency|, ?_⟩
      intro time
      simpa only [pow_zero, one_mul] using windowDensity_uniform_bound window time
  | succ power =>
      exact positive_decay power

end LaughlinFQHE.Abstract
