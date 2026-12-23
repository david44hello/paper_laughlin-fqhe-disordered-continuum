/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FilterDensity

/-! # An even time kernel whose transform is `1/|E|` away from zero -/

@[expose] public section

namespace LaughlinFQHE.Abstract

open MeasureTheory
open scoped Topology ContDiff

/-- A positive gap admits an even Schwartz cutoff with the required plateau and support. -/
private lemma exists_even_schwartz_cutoff {gap : ℝ} (hgap : 0 < gap) :
    ∃ cutoff : SchwartzMap ℝ ℝ,
      HasCompactSupport (fun energy : ℝ => cutoff energy) ∧
      (∀ energy : ℝ, cutoff (-energy) = cutoff energy) ∧
      (∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1) ∧
      (∀ energy : ℝ, gap ≤ |energy| → cutoff energy = 0) := by
  let bump : ContDiffBump (0 : ℝ) :=
    { rIn := gap / 2
      rOut := gap
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let cutoff : SchwartzMap ℝ ℝ :=
    bump.hasCompactSupport.toSchwartzMap bump.contDiff
  refine ⟨cutoff, ?_, ?_, ?_, ?_⟩
  · change HasCompactSupport (fun energy : ℝ => bump energy)
    exact bump.hasCompactSupport
  · intro energy
    change bump (-energy) = bump energy
    exact bump.neg energy
  · intro energy henergy
    change bump energy = 1
    apply bump.one_of_mem_closedBall
    change dist energy (0 : ℝ) ≤ gap / 2
    simpa only [Real.dist_eq, sub_zero] using henergy
  · intro energy henergy
    change bump energy = 0
    apply bump.zero_of_le_dist
    change gap ≤ dist energy (0 : ℝ)
    simpa only [Real.dist_eq, sub_zero] using henergy

/-- The derivative of an even real Schwartz function is odd. -/
private lemma cutoff_deriv_neg
    (cutoff : SchwartzMap ℝ ℝ)
    (heven : ∀ energy : ℝ, cutoff (-energy) = cutoff energy)
    (energy : ℝ) :
    deriv (fun argument : ℝ => cutoff argument) (-energy) =
      -deriv (fun argument : ℝ => cutoff argument) energy := by
  have hchain :
      HasDerivAt (fun argument : ℝ => cutoff (-argument))
        (-deriv (fun argument : ℝ => cutoff argument) (-energy)) energy := by
    convert! ((cutoff.differentiable (-energy)).hasDerivAt.comp energy
      (hasDerivAt_id energy).neg) using 1 <;> simp [Function.comp_def]
  have heq :
      (fun argument : ℝ => cutoff (-argument)) =
        (fun argument : ℝ => cutoff argument) :=
    funext heven
  rw [heq] at hchain
  have hderiv := hchain.deriv
  linarith

/-- The derivative vanishes in the interior of the cutoff's plateau. -/
private lemma cutoff_deriv_eq_zero {gap : ℝ}
    (cutoff : SchwartzMap ℝ ℝ)
    (hone : ∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1)
    {energy : ℝ} (henergy : |energy| < gap / 2) :
    deriv (fun argument : ℝ => cutoff argument) energy = 0 := by
  have hnear :
      ∀ᶠ nearby : ℝ in 𝓝 energy, |nearby| < gap / 2 :=
    (continuous_abs.tendsto energy).eventually (gt_mem_nhds henergy)
  have hlocal :
      (fun argument : ℝ => cutoff argument) =ᶠ[𝓝 energy]
        (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [hnear] with nearby hnearby
    exact hone nearby hnearby.le
  simpa only [deriv_const] using hlocal.deriv_eq

/-- The derivative also vanishes strictly outside the cutoff's support bound. -/
private lemma cutoff_deriv_eq_zero_of_lt_abs {gap : ℝ}
    (cutoff : SchwartzMap ℝ ℝ)
    (hzero : ∀ energy : ℝ, gap ≤ |energy| → cutoff energy = 0)
    {energy : ℝ} (henergy : gap < |energy|) :
    deriv (fun argument : ℝ => cutoff argument) energy = 0 := by
  have hnear :
      ∀ᶠ nearby : ℝ in 𝓝 energy, gap < |nearby| :=
    (continuous_abs.tendsto energy).eventually (lt_mem_nhds henergy)
  have hlocal :
      (fun argument : ℝ => cutoff argument) =ᶠ[𝓝 energy]
        (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [hnear] with nearby hnearby
    exact hzero nearby hnearby.le
  simpa only [deriv_const] using hlocal.deriv_eq

/-- Reflecting the negative cutoff derivative gives an even frequency profile. -/
private noncomputable def cutoffFrequencyProfile
    (cutoff : SchwartzMap ℝ ℝ) (energy : ℝ) : ℝ :=
  -deriv (fun argument : ℝ => cutoff argument) |energy|

/-- The reflected derivative profile is pointwise even. -/
private lemma cutoffFrequencyProfile_even
    (cutoff : SchwartzMap ℝ ℝ) (energy : ℝ) :
    cutoffFrequencyProfile cutoff (-energy) =
      cutoffFrequencyProfile cutoff energy := by
  simp only [cutoffFrequencyProfile, abs_neg]

/-- The reflected derivative profile vanishes throughout the open plateau. -/
private lemma cutoffFrequencyProfile_eq_zero {gap : ℝ}
    (cutoff : SchwartzMap ℝ ℝ)
    (hone : ∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1)
    {energy : ℝ} (henergy : |energy| < gap / 2) :
    cutoffFrequencyProfile cutoff energy = 0 := by
  have hzero :
      deriv (fun argument : ℝ => cutoff argument) |energy| = 0 :=
    cutoff_deriv_eq_zero cutoff hone
      (energy := |energy|) (by simpa only [abs_abs] using henergy)
  simp only [cutoffFrequencyProfile, hzero, neg_zero]

/-- At sufficiently large scales the dilated frequency profile vanishes exactly. -/
private lemma cutoffFrequencyProfile_dilation_eq_zero {gap : ℝ} (hgap : 0 < gap)
    (cutoff : SchwartzMap ℝ ℝ)
    (hone : ∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1)
    (energy scale : ℝ) (hscale : 2 * |energy| / gap < scale) :
    cutoffFrequencyProfile cutoff (energy / scale) = 0 := by
  have hthreshold : 0 ≤ 2 * |energy| / gap := by positivity
  have hscale_pos : 0 < scale := lt_of_le_of_lt hthreshold hscale
  apply cutoffFrequencyProfile_eq_zero cutoff hone
  rw [abs_div, abs_of_pos hscale_pos]
  apply (div_lt_iff₀ hscale_pos).2
  have hbound : 2 * |energy| < scale * gap :=
    (div_lt_iff₀ hgap).1 hscale
  nlinarith

/-- Vanishing near zero removes the nonsmooth point of absolute value. -/
private lemma cutoffFrequencyProfile_contDiff {gap : ℝ} (hgap : 0 < gap)
    (cutoff : SchwartzMap ℝ ℝ)
    (hone : ∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1) :
    ContDiff ℝ ∞ (cutoffFrequencyProfile cutoff) := by
  have hderiv :
      ContDiff ℝ ∞ (deriv (fun argument : ℝ => cutoff argument)) :=
    (contDiff_infty_iff_deriv.mp (cutoff.smooth ⊤)).2
  rw [contDiff_iff_contDiffAt]
  intro energy
  by_cases henergy : energy = 0
  · subst energy
    have hsmall : |(0 : ℝ)| < gap / 2 := by
      simpa only [abs_zero] using half_pos hgap
    have hnear :
        ∀ᶠ nearby : ℝ in 𝓝 (0 : ℝ), |nearby| < gap / 2 :=
      (continuous_abs.tendsto 0).eventually (gt_mem_nhds hsmall)
    refine (show ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) 0 from
      contDiffAt_const).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with nearby hnearby
    exact cutoffFrequencyProfile_eq_zero cutoff hone hnearby
  · exact (hderiv.contDiffAt.comp energy (contDiffAt_abs henergy)).neg

/-- The reflected derivative profile has support in a compact interval. -/
private lemma cutoffFrequencyProfile_hasCompactSupport {gap : ℝ}
    (cutoff : SchwartzMap ℝ ℝ)
    (hzero : ∀ energy : ℝ, gap ≤ |energy| → cutoff energy = 0) :
    HasCompactSupport (cutoffFrequencyProfile cutoff) := by
  change IsCompact (closure (Function.support (cutoffFrequencyProfile cutoff)))
  refine (isCompact_Icc : IsCompact (Set.Icc (-gap) gap)).of_isClosed_subset
    isClosed_closure ?_
  refine closure_minimal ?_ isClosed_Icc
  intro energy hsupport
  change cutoffFrequencyProfile cutoff energy ≠ 0 at hsupport
  by_contra houtside
  have hlarge : gap < |energy| := by
    by_contra hnot
    exact houtside (abs_le.mp (le_of_not_gt hnot))
  have hderiv :
      deriv (fun argument : ℝ => cutoff argument) |energy| = 0 :=
    cutoff_deriv_eq_zero_of_lt_abs cutoff hzero
      (energy := |energy|) (by simpa only [abs_abs] using hlarge)
  apply hsupport
  simp only [cutoffFrequencyProfile, hderiv, neg_zero]

/-- Multiplication by absolute energy removes the reflection in the profile. -/
private lemma cutoffFrequencyProfile_mul_abs
    (cutoff : SchwartzMap ℝ ℝ)
    (heven : ∀ energy : ℝ, cutoff (-energy) = cutoff energy)
    (energy : ℝ) :
    |energy| * cutoffFrequencyProfile cutoff energy =
      -energy * deriv (fun argument : ℝ => cutoff argument) energy := by
  by_cases hnonnegative : 0 ≤ energy
  · simp only [cutoffFrequencyProfile, abs_of_nonneg hnonnegative]
    ring
  · have hnegative : energy < 0 := lt_of_not_ge hnonnegative
    simp only [cutoffFrequencyProfile, abs_of_neg hnegative,
      cutoff_deriv_neg cutoff heven energy]
    ring

/-- Differentiating a dilation of the cutoff produces the frequency profile. -/
private lemma cutoff_dilation_hasDerivAt
    (cutoff : SchwartzMap ℝ ℝ)
    (heven : ∀ energy : ℝ, cutoff (-energy) = cutoff energy)
    (energy scale : ℝ) (hscale : 0 < scale) :
    HasDerivAt (fun parameter : ℝ => cutoff (energy / parameter))
      ((|energy| * cutoffFrequencyProfile cutoff (energy / scale)) / scale ^ 2)
      scale := by
  have hquot : HasDerivAt (fun parameter : ℝ => energy / parameter)
      (-energy / scale ^ 2) scale := by
    convert! ((hasDerivAt_const scale energy).div
      (hasDerivAt_id scale) hscale.ne') using 1 <;> simp
  have hidentity :=
    cutoffFrequencyProfile_mul_abs cutoff heven (energy / scale)
  have hscaled :
      |energy| * cutoffFrequencyProfile cutoff (energy / scale) =
        -energy * deriv (fun argument : ℝ => cutoff argument) (energy / scale) := by
    calc
      _ = scale * (|energy / scale| *
          cutoffFrequencyProfile cutoff (energy / scale)) := by
        rw [abs_div, abs_of_pos hscale]
        field_simp [hscale.ne'] <;> ring
      _ = scale * (-(energy / scale) *
          deriv (fun argument : ℝ => cutoff argument) (energy / scale)) := by
        rw [hidentity]
      _ = _ := by field_simp [hscale.ne'] <;> ring
  have hcoefficient :
      deriv (fun argument : ℝ => cutoff argument) (energy / scale) *
          (-energy / scale ^ 2) =
        (|energy| * cutoffFrequencyProfile cutoff (energy / scale)) / scale ^ 2 := by
    rw [hscaled]
    ring
  rw [← hcoefficient]
  exact (cutoff.differentiable (energy / scale)).hasDerivAt.comp scale hquot

/-- Dilating towards zero makes the cutoff converge to its plateau value. -/
private lemma cutoff_dilation_tendsto_one {gap : ℝ} (hgap : 0 < gap)
    (cutoff : SchwartzMap ℝ ℝ)
    (hone : ∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1)
    (energy : ℝ) :
    Filter.Tendsto (fun scale : ℝ => cutoff (energy / scale))
      Filter.atTop (𝓝 (1 : ℝ)) := by
  have hzero : cutoff 0 = 1 :=
    hone 0 (by simpa only [abs_zero] using (half_pos hgap).le)
  have hinv :
      Filter.Tendsto (fun scale : ℝ => scale⁻¹)
        Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hinner :
      Filter.Tendsto (fun scale : ℝ => energy / scale)
        Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul energy
  have houter :
      Filter.Tendsto (fun argument : ℝ => cutoff argument)
        (𝓝 (0 : ℝ)) (𝓝 (cutoff 0)) :=
    cutoff.continuous.continuousAt.tendsto
  simpa only [Function.comp_def, hzero] using houter.comp hinner

/-- The improper fundamental theorem evaluates the weighted dilation integral. -/
private lemma cutoff_dilation_integral_weighted {gap : ℝ} (hgap : 0 < gap)
    (cutoff : SchwartzMap ℝ ℝ)
    (heven : ∀ energy : ℝ, cutoff (-energy) = cutoff energy)
    (hone : ∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1)
    (hzero : ∀ energy : ℝ, gap ≤ |energy| → cutoff energy = 0)
    (energy : ℝ) (henergy : gap ≤ |energy|)
    (hintegrable : IntegrableOn
      (fun scale : ℝ =>
        (|energy| * cutoffFrequencyProfile cutoff (energy / scale)) / scale ^ 2)
      (Set.Ioi 1)) :
    (∫ scale : ℝ in Set.Ioi 1,
      (|energy| * cutoffFrequencyProfile cutoff (energy / scale)) / scale ^ 2) = 1 := by
  have hderiv : ∀ scale ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun parameter : ℝ => cutoff (energy / parameter))
        ((|energy| * cutoffFrequencyProfile cutoff (energy / scale)) / scale ^ 2)
        scale := by
    intro scale hscale
    exact cutoff_dilation_hasDerivAt cutoff heven energy scale
      (lt_of_lt_of_le zero_lt_one hscale)
  have hresult :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintegrable
      (cutoff_dilation_tendsto_one hgap cutoff hone energy)
  simpa only [div_one, hzero energy henergy, sub_zero] using hresult

/-- Removing the nonzero energy factor gives the required scalar dilation identity. -/
private lemma cutoff_dilation_integral {gap : ℝ} (hgap : 0 < gap)
    (cutoff : SchwartzMap ℝ ℝ)
    (heven : ∀ energy : ℝ, cutoff (-energy) = cutoff energy)
    (hone : ∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1)
    (hzero : ∀ energy : ℝ, gap ≤ |energy| → cutoff energy = 0)
    (energy : ℝ) (henergy : gap ≤ |energy|)
    (hintegrable : IntegrableOn
      (fun scale : ℝ => cutoffFrequencyProfile cutoff (energy / scale) / scale ^ 2)
      (Set.Ioi 1)) :
    (∫ scale : ℝ in Set.Ioi 1,
      cutoffFrequencyProfile cutoff (energy / scale) / scale ^ 2) = 1 / |energy| := by
  have hfun :
      (fun scale : ℝ =>
        (|energy| * cutoffFrequencyProfile cutoff (energy / scale)) / scale ^ 2) =
      (fun scale : ℝ =>
        |energy| * (cutoffFrequencyProfile cutoff (energy / scale) / scale ^ 2)) := by
    funext scale
    ring
  have hweighted : IntegrableOn
      (fun scale : ℝ =>
        (|energy| * cutoffFrequencyProfile cutoff (energy / scale)) / scale ^ 2)
      (Set.Ioi 1) := by
    rw [hfun]
    exact hintegrable.const_mul |energy|
  have hintegral :=
    cutoff_dilation_integral_weighted hgap cutoff heven hone hzero
      energy henergy hweighted
  rw [hfun, integral_const_mul] at hintegral
  have habs_ne : |energy| ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le hgap henergy)
  apply (eq_div_iff habs_ne).2
  simpa only [mul_comm] using hintegral

/-- The scalar dilation integrand is continuous wherever the scale is at least one. -/
private lemma cutoffFrequencyProfile_dilation_continuousOn {gap : ℝ}
    (hgap : 0 < gap) (cutoff : SchwartzMap ℝ ℝ)
    (hone : ∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1)
    (energy : ℝ) :
    ContinuousOn
      (fun scale : ℝ => cutoffFrequencyProfile cutoff (energy / scale) / scale ^ 2)
      (Set.Ici 1) := by
  have hnonzero : ∀ scale ∈ Set.Ici (1 : ℝ), scale ≠ 0 := by
    intro scale hscale
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hscale)
  have hinner :
      ContinuousOn (fun scale : ℝ => energy / scale) (Set.Ici 1) :=
    continuousOn_const.div continuousOn_id hnonzero
  exact ((cutoffFrequencyProfile_contDiff hgap cutoff hone).continuous.comp_continuousOn
    hinner).div (continuousOn_id.pow 2)
      (fun scale hscale => pow_ne_zero 2 (hnonzero scale hscale))

/-- Continuity on a bounded interval and exact tail vanishing give dilation integrability. -/
private lemma cutoffFrequencyProfile_dilation_integrableOn {gap : ℝ}
    (hgap : 0 < gap) (cutoff : SchwartzMap ℝ ℝ)
    (hone : ∀ energy : ℝ, |energy| ≤ gap / 2 → cutoff energy = 1)
    (energy : ℝ) :
    IntegrableOn
      (fun scale : ℝ => cutoffFrequencyProfile cutoff (energy / scale) / scale ^ 2)
      (Set.Ioi 1) := by
  let cutoffScale : ℝ := max 1 (2 * |energy| / gap)
  have hbounded : IntegrableOn
      (fun scale : ℝ => cutoffFrequencyProfile cutoff (energy / scale) / scale ^ 2)
      (Set.Icc 1 cutoffScale) := by
    apply ContinuousOn.integrableOn_Icc
    exact (cutoffFrequencyProfile_dilation_continuousOn hgap cutoff hone energy).mono
      (fun _ hscale => hscale.1)
  have htail : IntegrableOn
      (fun scale : ℝ => cutoffFrequencyProfile cutoff (energy / scale) / scale ^ 2)
      (Set.Ioi cutoffScale) := by
    have hzero : Integrable (fun _ : ℝ => (0 : ℝ))
        (volume.restrict (Set.Ioi cutoffScale)) := by simp
    apply hzero.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with scale hscale
    have hlarge : 2 * |energy| / gap < scale :=
      lt_of_le_of_lt (le_max_right (1 : ℝ) (2 * |energy| / gap)) hscale
    change (0 : ℝ) = cutoffFrequencyProfile cutoff (energy / scale) / scale ^ 2
    rw [cutoffFrequencyProfile_dilation_eq_zero hgap cutoff hone energy scale hlarge,
      zero_div]
  refine (integrableOn_union.mpr ⟨hbounded, htail⟩).mono ?_ le_rfl
  intro scale hscale
  by_cases hbound : scale ≤ cutoffScale
  · exact Or.inl ⟨hscale.le, hbound⟩
  · exact Or.inr (lt_of_not_ge hbound)

/-- A continuous function that decays faster than every power has integrable moments. -/
private lemma integrable_moment_of_decay {ρ : ℝ → ℝ} (hc : Continuous ρ)
    (hd : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |ρ x| ≤ C) (n : ℕ) :
    Integrable fun u => |u| ^ n * ρ u := by
  obtain ⟨C₁, h1⟩ := hd n
  obtain ⟨C₂, h2⟩ := hd (n + 2)
  refine (integrable_inv_one_add_sq.const_mul (C₁ + C₂)).mono'
    (by fun_prop : Continuous fun u => |u| ^ n * ρ u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  have h3 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h3, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs]
  have h4 := h1 u
  have h5 := h2 u
  rw [pow_add, sq_abs] at h5
  linarith

/-- The dilated profile is integrable in time and scale, with every moment in time. -/
private lemma integrable_dilation {ρ : ℝ → ℝ} (hc : Continuous ρ)
    (hm : ∀ n : ℕ, Integrable fun u => |u| ^ n * ρ u) (n : ℕ) :
    Integrable (fun p : ℝ × ℝ => |p.1| ^ n * (p.2⁻¹ * ρ (p.2 * p.1)))
      (volume.prod (volume.restrict (Set.Ioi 1))) := by
  have hmeas : Measurable fun p : ℝ × ℝ => |p.1| ^ n * (p.2⁻¹ * ρ (p.2 * p.1)) :=
    (measurable_fst.abs.pow_const n).mul (measurable_snd.inv.mul
      (hc.measurable.comp (measurable_snd.mul measurable_fst)))
  have heq : ∀ s : ℝ, 1 < s → ∀ t : ℝ, |t| ^ n * (s⁻¹ * ρ (s * t)) =
      (s ^ (n + 1))⁻¹ * (|s * t| ^ n * ρ (s * t)) := fun s hs t => by
    have h0 : s ≠ 0 := by positivity
    rw [abs_mul, mul_pow, abs_of_pos (by positivity : 0 < s), pow_succ]
    field_simp
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [heq s hs]
    exact ((hm n).comp_mul_left' (by have : (1 : ℝ) < s := hs; positivity)).const_mul _
  · have h1 : IntegrableOn (fun s : ℝ => (∫ u, ‖|u| ^ n * ρ u‖) * s ^ (-((n : ℝ) + 2))) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
        one_pos).const_mul _
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs1 : (1 : ℝ) < s := hs
    have hs0 : 0 < s := by positivity
    simp only [heq s hs]
    have h2 : ∀ t : ℝ, ‖(s ^ (n + 1))⁻¹ * (|s * t| ^ n * ρ (s * t))‖ =
        (s ^ (n + 1))⁻¹ * (fun u => ‖|u| ^ n * ρ u‖) (s * t) := fun t => by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    simp only [h2]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun u => ‖|u| ^ n * ρ u‖) s, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hs0), Real.rpow_neg hs0.le]
    have h3 : s ^ ((n : ℝ) + 2) = s ^ (n + 2) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    rw [h3, pow_succ, pow_succ]
    field_simp

/-- The scale integral `∫_1^∞ ρ(s t) ds/s`. -/
private noncomputable def scaleKernel (ρ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Set.Ioi (1 : ℝ), s⁻¹ * ρ (s * t)

private lemma scaleKernel_moment {ρ : ℝ → ℝ} (hc : Continuous ρ)
    (hm : ∀ n : ℕ, Integrable fun u => |u| ^ n * ρ u) (n : ℕ) :
    Integrable fun t => |t| ^ n * scaleKernel ρ t := by
  refine (integrable_dilation hc hm n).integral_prod_left.congr
    (Filter.Eventually.of_forall fun t => ?_)
  exact integral_const_mul (|t| ^ n) fun s => s⁻¹ * ρ (s * t)

/-- The cosine transform of the scale integral. -/
private lemma scaleKernel_cos {ρ θ : ℝ → ℝ} (hc : Continuous ρ)
    (hm : ∀ n : ℕ, Integrable fun u => |u| ^ n * ρ u)
    (hθ : ∀ w : ℝ, ∫ x : ℝ, ρ x * Real.cos (w * x) = θ w) (E : ℝ) :
    ∫ t, scaleKernel ρ t * Real.cos (E * t) = ∫ s in Set.Ioi (1 : ℝ), θ (E / s) / s ^ 2 := by
  have h1 : Integrable (fun p : ℝ × ℝ => p.2⁻¹ * ρ (p.2 * p.1) * Real.cos (E * p.1))
      (volume.prod (volume.restrict (Set.Ioi 1))) := by
    have h2 := integrable_dilation hc hm 0
    simp only [pow_zero, one_mul] at h2
    refine h2.mono (h2.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun p : ℝ × ℝ => Real.cos (E * p.1)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have h3 : ∀ t, scaleKernel ρ t * Real.cos (E * t) =
      ∫ s in Set.Ioi (1 : ℝ), s⁻¹ * ρ (s * t) * Real.cos (E * t) := fun t =>
    (integral_mul_const _ _).symm
  simp only [h3]
  rw [integral_integral_swap h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs1 : (1 : ℝ) < s := hs
  have hs0 : 0 < s := by positivity
  have h4 : ∀ t, s⁻¹ * ρ (s * t) * Real.cos (E * t) =
      s⁻¹ * (fun u => ρ u * Real.cos (E / s * u)) (s * t) := fun t => by
    have h5 : E / s * (s * t) = E * t := by field_simp
    simp only [h5, mul_assoc]
  simp only [h4]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun u => ρ u * Real.cos (E / s * u)) s,
    hθ, smul_eq_mul, abs_of_pos (inv_pos.mpr hs0)]
  field_simp

/-- For every `g > 0` there is a real even kernel `j` with all moments and `∫ j(t) e^{iEt} dt = 1/|E|`
for `|E| ≥ g`. -/
theorem exists_sign_kernel {g : ℝ} (hg : 0 < g) : ∃ j : ℝ → ℝ,
    (∀ n : ℕ, Integrable fun t => |t| ^ n * j t) ∧ (∀ t, j (-t) = j t) ∧
      ∀ E : ℝ, g ≤ |E| →
        ∫ t : ℝ, (j t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) = ((1 / |E| : ℝ) : ℂ) := by
  obtain ⟨cutoff, hcompact, heven, hone, hzero⟩ := exists_even_schwartz_cutoff hg
  let θ : SchwartzMap ℝ ℝ := (cutoffFrequencyProfile_hasCompactSupport cutoff hzero).toSchwartzMap
    (cutoffFrequencyProfile_contDiff hg cutoff hone)
  have hθv : ∀ E, θ E = cutoffFrequencyProfile cutoff E := fun _ => rfl
  have hθe : ∀ E, θ (-E) = θ E := fun E => cutoffFrequencyProfile_even cutoff E
  obtain ⟨hc, hd, hinv⟩ := windowDensity_props θ hθe
  set ρ := windowDensity θ with hρ
  have hm := integrable_moment_of_decay hc hd
  have hρe : ∀ x, ρ (-x) = ρ x := fun x => by
    rw [hρ, windowDensity, windowDensity]
    simp only [mul_neg, Real.cos_neg]
  have hje : ∀ t, scaleKernel ρ (-t) = scaleKernel ρ t := fun t => by
    simp only [scaleKernel, mul_neg, hρe]
  have hmom := scaleKernel_moment hc hm
  have hint : Integrable (scaleKernel ρ) := by simpa only [pow_zero, one_mul] using hmom 0
  refine ⟨scaleKernel ρ, hmom, hje, fun E hE => ?_⟩
  have hb : ∀ {f : ℝ → ℝ}, Continuous f → (∀ t, |f t| ≤ 1) →
      Integrable fun t => scaleKernel ρ t * f t := fun {f} hf h => by
    refine hint.mono (hint.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h t)
  have hcos := hb (f := fun t => Real.cos (E * t)) (by fun_prop) fun t => Real.abs_cos_le_one _
  have hsin := hb (f := fun t => Real.sin (E * t)) (by fun_prop) fun t => Real.abs_sin_le_one _
  have hsin0 : ∫ t, scaleKernel ρ t * Real.sin (E * t) = 0 := by
    have h1 := integral_neg_eq_self (fun t => scaleKernel ρ t * Real.sin (E * t)) volume
    simp only [hje, mul_neg, Real.sin_neg, integral_neg] at h1
    linarith
  have h1 : ∀ t : ℝ, (scaleKernel ρ t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) =
      ((scaleKernel ρ t * Real.cos (E * t) : ℝ) : ℂ) +
        Complex.I * ((scaleKernel ρ t * Real.sin (E * t) : ℝ) : ℂ) := fun t => by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  simp only [h1]
  rw [integral_add hcos.ofReal (hsin.ofReal.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, hsin0, scaleKernel_cos hc hm hinv,
    Complex.ofReal_zero, mul_zero, add_zero]
  exact congrArg _ (cutoff_dilation_integral hg cutoff heven hone hzero E hE
    (cutoffFrequencyProfile_dilation_integrableOn hg cutoff hone E))

end LaughlinFQHE.Abstract
