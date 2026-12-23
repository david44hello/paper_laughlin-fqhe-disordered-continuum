/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FilterDefs

/-! # Moments and sine transform of the signed tail of a rapidly decaying density -/

@[expose] public section

namespace LaughlinFQHE.Abstract

open MeasureTheory
open scoped Topology

-- Two polynomial decay bounds give an integrable reciprocal-square majorant.
private lemma density_moment_majorant {density : ℝ → ℝ}
    (hdecay : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |density x| ≤ C)
    (order : ℕ) :
    ∃ constant : ℝ, 0 ≤ constant ∧ ∀ position : ℝ,
      ‖|position| ^ order * density position‖ ≤
        constant * (1 + position ^ 2)⁻¹ := by
  obtain ⟨lowConstant, hlow⟩ := hdecay order
  obtain ⟨highConstant, hhigh⟩ := hdecay (order + 2)
  refine ⟨|lowConstant| + |highConstant|,
    add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  intro position
  have hdenominator : 0 < 1 + position ^ 2 := by positivity
  have hweighted :
      (|position| ^ order * |density position|) * (1 + position ^ 2) ≤
        |lowConstant| + |highConstant| := by
    calc
      _ = |position| ^ order * |density position| +
          |position| ^ (order + 2) * |density position| := by
            rw [pow_add, sq_abs]
            ring
      _ ≤ |lowConstant| + |highConstant| :=
        add_le_add
          ((hlow position).trans (le_abs_self lowConstant))
          ((hhigh position).trans (le_abs_self highConstant))
  calc
    ‖|position| ^ order * density position‖ =
        |position| ^ order * |density position| := by
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
    _ ≤ (|lowConstant| + |highConstant|) / (1 + position ^ 2) :=
      (le_div_iff₀ hdenominator).2 hweighted
    _ = (|lowConstant| + |highConstant|) * (1 + position ^ 2)⁻¹ :=
      div_eq_mul_inv _ _

-- Every polynomially weighted density is integrable.
private lemma integrable_density_moment {density : ℝ → ℝ}
    (hcont : Continuous density)
    (hdecay : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |density x| ≤ C)
    (order : ℕ) :
    Integrable (fun position : ℝ => |position| ^ order * density position) := by
  obtain ⟨constant, _, hbound⟩ := density_moment_majorant hdecay order
  have hkernel : Integrable (fun position : ℝ => (1 + position ^ 2)⁻¹) := by
    simpa only [one_div] using integrable_inv_one_add_sq
  exact (hkernel.const_mul constant).mono'
    (((continuous_abs.pow order).mul hcont).aestronglyMeasurable)
    (Filter.Eventually.of_forall hbound)

-- Taking the norm gives integrability of every absolute density moment.
private lemma integrable_density_abs_moment {density : ℝ → ℝ}
    (hcont : Continuous density)
    (hdecay : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |density x| ≤ C)
    (order : ℕ) :
    Integrable (fun position : ℝ => |position| ^ order * |density position|) := by
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs] using
    (integrable_density_moment hcont hdecay order).norm

-- The right tail is a constant minus an interval-integral primitive.
private lemma tail_integral_eq_sub {density : ℝ → ℝ}
    (hdensity : Integrable density) (time : ℝ) :
    (∫ position : ℝ in Set.Ioi time, density position) =
      (∫ position : ℝ in Set.Ioi (0 : ℝ), density position) -
        ∫ position : ℝ in (0 : ℝ)..time, density position := by
  have hsplit :=
    intervalIntegral.integral_interval_add_Ioi
      (hdensity.integrableOn : IntegrableOn density (Set.Ioi (0 : ℝ)))
      (hdensity.integrableOn : IntegrableOn density (Set.Ioi time))
  linarith

-- Global continuity supplies the local measurability required by the FTC.
private lemma density_stronglyMeasurableAtFilter {density : ℝ → ℝ}
    (hcont : Continuous density) (time : ℝ) :
    StronglyMeasurableAtFilter density (𝓝 time) volume := by
  first
  | exact hcont.stronglyMeasurable.stronglyMeasurableAtFilter
  | exact hcont.stronglyMeasurable.stronglyMeasurableAtFilter _
  | exact hcont.stronglyMeasurable.stronglyMeasurableAtFilter _ _
  | exact hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
  | exact hcont.aestronglyMeasurable.stronglyMeasurableAtFilter _
  | exact hcont.aestronglyMeasurable.stronglyMeasurableAtFilter _ _
  | exact hcont.stronglyMeasurableAtFilter
  | exact hcont.stronglyMeasurableAtFilter _
  | exact hcont.stronglyMeasurableAtFilter _ _
  | exact ⟨Set.univ, Filter.univ_mem, by
      simpa using hcont.aestronglyMeasurable⟩
  | exact ⟨Set.univ, Filter.univ_mem, by
      simpa using hcont.stronglyMeasurable⟩

-- The derivative of the right tail is the negative density.
private lemma tail_hasDerivAt {density : ℝ → ℝ}
    (hcont : Continuous density) (hdensity : Integrable density) (time : ℝ) :
    HasDerivAt
      (fun endpoint : ℝ => ∫ position : ℝ in Set.Ioi endpoint, density position)
      (-density time) time := by
  have hprimitive :
      HasDerivAt
        (fun endpoint : ℝ =>
          ∫ position : ℝ in (0 : ℝ)..endpoint, density position)
        (density time) time :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (0 : ℝ) time)
      (density_stronglyMeasurableAtFilter hcont time) hcont.continuousAt
  have hfunctions :
      (fun endpoint : ℝ => ∫ position : ℝ in Set.Ioi endpoint, density position) =
        (fun endpoint : ℝ =>
          (∫ position : ℝ in Set.Ioi (0 : ℝ), density position) -
            ∫ position : ℝ in (0 : ℝ)..endpoint, density position) := by
    funext endpoint
    exact tail_integral_eq_sub hdensity endpoint
  rw [hfunctions]
  exact hprimitive.const_sub _

-- This nonnegative triangular kernel dominates the weighted tail kernel.
private noncomputable def tailMomentMajorant
    (density : ℝ → ℝ) (order : ℕ) (point : ℝ × ℝ) : ℝ :=
  if |point.2| < point.1 then |point.1| ^ order * |density point.1| else 0

-- The signed triangular kernel integrates to the desired tail moment.
private noncomputable def tailMomentKernel
    (density : ℝ → ℝ) (order : ℕ) (point : ℝ × ℝ) : ℝ :=
  if |point.2| < point.1 then |point.2| ^ order * density point.1 else 0

-- The majorant is pointwise nonnegative.
private lemma tailMomentMajorant_nonneg
    (density : ℝ → ℝ) (order : ℕ) (point : ℝ × ℝ) :
    0 ≤ tailMomentMajorant density order point := by
  unfold tailMomentMajorant
  split_ifs <;> positivity

-- A section of the majorant is constant on a bounded interval.
private lemma tailMomentMajorant_section
    (density : ℝ → ℝ) (order : ℕ) (position : ℝ) :
    (fun time : ℝ => tailMomentMajorant density order (position, time)) =
      (Set.Ioo (-position) position).indicator
        (fun _ : ℝ => |position| ^ order * |density position|) := by
  classical
  funext time
  simp only [tailMomentMajorant, Set.indicator_apply, Set.mem_Ioo, abs_lt]

-- Integrating a majorant section gives twice the positive density moment.
private lemma tailMomentMajorant_integral_norm
    (density : ℝ → ℝ) (order : ℕ) (position : ℝ) :
    (∫ time : ℝ, ‖tailMomentMajorant density order (position, time)‖) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun position : ℝ =>
          2 * (|position| ^ (order + 1) * |density position|)) position := by
  classical
  have hnorm (time : ℝ) :
      ‖tailMomentMajorant density order (position, time)‖ =
        tailMomentMajorant density order (position, time) := by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (tailMomentMajorant_nonneg density order (position, time))]
  simp_rw [hnorm]
  rw [tailMomentMajorant_section, integral_indicator measurableSet_Ioo]
  by_cases hposition : 0 < position
  · have hmem : position ∈ Set.Ioi (0 : ℝ) := hposition
    rw [Set.indicator_of_mem hmem, setIntegral_const,
      Real.volume_real_Ioo_of_le (a := -position) (b := position) (by linarith),
      smul_eq_mul]
    simp only [abs_of_pos hposition, pow_succ]
    ring
  · have hnotmem : position ∉ Set.Ioi (0 : ℝ) := hposition
    have hempty : Set.Ioo (-position) position = ∅ :=
      Set.Ioo_eq_empty_of_le (by linarith)
    rw [hempty, Set.indicator_of_notMem hnotmem]
    simp

-- Measurability of the density gives product measurability of the majorant.
private lemma tailMomentMajorant_aestronglyMeasurable {density : ℝ → ℝ}
    (hdensity : Integrable density) (order : ℕ) :
    AEStronglyMeasurable (tailMomentMajorant density order)
      (volume.prod volume) := by
  classical
  have hset : MeasurableSet {point : ℝ × ℝ | |point.2| < point.1} :=
    (isOpen_lt continuous_snd.abs continuous_fst).measurableSet
  have hdensity_prod :
      AEStronglyMeasurable (fun point : ℝ × ℝ => density point.1)
        (volume.prod volume) :=
    hdensity.aestronglyMeasurable.comp_fst
  have habsdensity_prod :
      AEStronglyMeasurable (fun point : ℝ × ℝ => |density point.1|)
        (volume.prod volume) := by
    simpa only [Real.norm_eq_abs] using hdensity_prod.norm
  have hpower : Continuous (fun point : ℝ × ℝ => |point.1| ^ order) :=
    continuous_fst.abs.pow order
  have hproduct :
      AEStronglyMeasurable
        (fun point : ℝ × ℝ => |point.1| ^ order * |density point.1|)
        (volume.prod volume) :=
    hpower.aestronglyMeasurable.mul habsdensity_prod
  change AEStronglyMeasurable
    ({point : ℝ × ℝ | |point.2| < point.1}.indicator
      (fun point : ℝ × ℝ => |point.1| ^ order * |density point.1|))
    (volume.prod volume)
  exact hproduct.indicator hset

-- Fubini turns the next density moment into integrability of the majorant.
private lemma integrable_tailMomentMajorant {density : ℝ → ℝ}
    (hdensity : Integrable density) (order : ℕ)
    (hmoment :
      Integrable (fun position : ℝ => |position| ^ (order + 1) * density position)) :
    Integrable (tailMomentMajorant density order) (volume.prod volume) := by
  have habsmoment :
      Integrable (fun position : ℝ =>
        |position| ^ (order + 1) * |density position|) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs] using hmoment.norm
  have hsections : ∀ position : ℝ,
      Integrable (fun time : ℝ => tailMomentMajorant density order (position, time)) := by
    intro position
    rw [tailMomentMajorant_section]
    exact (integrable_indicator_iff measurableSet_Ioo).2
      (integrableOn_const (hs := by
        first
        | exact measure_Ioo_lt_top.ne
        | simp [Real.volume_Ioo]))
  refine (integrable_prod_iff
    (tailMomentMajorant_aestronglyMeasurable hdensity order)).2
      ⟨Filter.Eventually.of_forall hsections, ?_⟩
  simp_rw [tailMomentMajorant_integral_norm]
  exact (habsmoment.const_mul 2).indicator measurableSet_Ioi

-- Measurability of the density also gives measurability of the signed kernel.
private lemma tailMomentKernel_aestronglyMeasurable {density : ℝ → ℝ}
    (hdensity : Integrable density) (order : ℕ) :
    AEStronglyMeasurable (tailMomentKernel density order)
      (volume.prod volume) := by
  classical
  have hset : MeasurableSet {point : ℝ × ℝ | |point.2| < point.1} :=
    (isOpen_lt continuous_snd.abs continuous_fst).measurableSet
  have hdensity_prod :
      AEStronglyMeasurable (fun point : ℝ × ℝ => density point.1)
        (volume.prod volume) :=
    hdensity.aestronglyMeasurable.comp_fst
  have hpower : Continuous (fun point : ℝ × ℝ => |point.2| ^ order) :=
    continuous_snd.abs.pow order
  change AEStronglyMeasurable
    ({point : ℝ × ℝ | |point.2| < point.1}.indicator
      (fun point : ℝ × ℝ => |point.2| ^ order * density point.1))
    (volume.prod volume)
  exact (hpower.aestronglyMeasurable.mul hdensity_prod).indicator hset

-- On the triangular support, the time power is bounded by the position power.
private lemma tailMomentKernel_norm_le
    (density : ℝ → ℝ) (order : ℕ) (point : ℝ × ℝ) :
    ‖tailMomentKernel density order point‖ ≤
      tailMomentMajorant density order point := by
  by_cases hpoint : |point.2| < point.1
  · simp only [tailMomentKernel, tailMomentMajorant, if_pos hpoint,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((le_of_lt hpoint).trans (le_abs_self point.1)) order
  · simp [tailMomentKernel, tailMomentMajorant, hpoint]

-- Integrating the signed kernel in position recovers the weighted tail.
private lemma tailMomentKernel_integral
    (density : ℝ → ℝ) (order : ℕ) (time : ℝ) :
    (∫ position : ℝ, tailMomentKernel density order (position, time)) =
      |time| ^ order * ∫ position : ℝ in Set.Ioi |time|, density position := by
  have hsection :
      (fun position : ℝ => tailMomentKernel density order (position, time)) =
        (Set.Ioi |time|).indicator
          (fun position : ℝ => |time| ^ order * density position) := by
    funext position
    rfl
  rw [hsection, integral_indicator measurableSet_Ioi, integral_const_mul]

-- A density with an integrable moment of order m + 1 has an integrable tail moment.
private lemma integrable_tail_moment_of_integrable_moment {density : ℝ → ℝ}
    (hdensity : Integrable density) (order : ℕ)
    (hmoment :
      Integrable (fun position : ℝ => |position| ^ (order + 1) * density position)) :
    Integrable (fun time : ℝ =>
      |time| ^ order * ∫ position : ℝ in Set.Ioi |time|, density position) := by
  have hmajorant := integrable_tailMomentMajorant hdensity order hmoment
  have hkernel :
      Integrable (tailMomentKernel density order) (volume.prod volume) :=
    hmajorant.mono' (tailMomentKernel_aestronglyMeasurable hdensity order)
      (Filter.Eventually.of_forall (tailMomentKernel_norm_le density order))
  have hintegral :
      Integrable (fun time : ℝ =>
        ∫ position : ℝ, tailMomentKernel density order (position, time)) := by
    first
    | exact hkernel.integral_prod_right
    | exact hkernel.integral_prod_left
  simpa only [tailMomentKernel_integral] using hintegral

/-- The tail of a rapidly decaying density has all moments. -/
theorem integrable_tail_moment {density : ℝ → ℝ} (hcont : Continuous density)
    (hdecay : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |density x| ≤ C) (m : ℕ) :
    Integrable fun time : ℝ => |time| ^ m * ∫ position : ℝ in Set.Ioi |time|, density position := by
  have hdensity : Integrable density := by
    simpa only [pow_zero, one_mul] using
      (integrable_density_moment hcont hdecay 0)
  exact integrable_tail_moment_of_integrable_moment hdensity m
    (integrable_density_moment hcont hdecay (m + 1))

-- Multiplication by a sine factor preserves integrability for any measure.
private lemma integrable_mul_sine {integrand : ℝ → ℝ} {measure : Measure ℝ}
    (hintegrable : Integrable integrand measure) (frequency : ℝ) :
    Integrable
      (fun time : ℝ => integrand time * Real.sin (frequency * time)) measure := by
  have hsin : Continuous (fun time : ℝ => Real.sin (frequency * time)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  refine hintegrable.norm.mono'
    (hintegrable.aestronglyMeasurable.mul hsin.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun time => by
    simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_of_le_one_right (abs_nonneg (integrand time))
        (Real.abs_sin_le_one (frequency * time))

-- Multiplication by a cosine factor preserves integrability for any measure.
private lemma integrable_mul_cosine {integrand : ℝ → ℝ} {measure : Measure ℝ}
    (hintegrable : Integrable integrand measure) (frequency : ℝ) :
    Integrable
      (fun time : ℝ => integrand time * Real.cos (frequency * time)) measure := by
  have hcos : Continuous (fun time : ℝ => Real.cos (frequency * time)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  refine hintegrable.norm.mono'
    (hintegrable.aestronglyMeasurable.mul hcos.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun time => by
    simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_of_le_one_right (abs_nonneg (integrand time))
        (Real.abs_cos_le_one (frequency * time))

-- The zeroth tail moment restricts to an integrable right tail on the positive half-line.
private lemma integrable_tail_Ioi {density : ℝ → ℝ}
    (hcont : Continuous density)
    (hdecay : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |density x| ≤ C) :
    IntegrableOn
      (fun time : ℝ => ∫ position : ℝ in Set.Ioi time, density position)
      (Set.Ioi (0 : ℝ)) := by
  have htail :
      Integrable
        (fun time : ℝ => ∫ position : ℝ in Set.Ioi |time|, density position) := by
    simpa only [pow_zero, one_mul] using integrable_tail_moment hcont hdecay 0
  refine htail.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with time htime
  rw [abs_of_pos htime]

-- The product of the right tail and cosine has the integration-by-parts derivative.
private lemma tail_cos_hasDerivAt {density : ℝ → ℝ}
    (hcont : Continuous density) (hdensity : Integrable density)
    (frequency time : ℝ) :
    HasDerivAt
      (fun endpoint : ℝ =>
        (∫ position : ℝ in Set.Ioi endpoint, density position) *
          Real.cos (frequency * endpoint))
      (-(density time * Real.cos (frequency * time)) -
        frequency *
          ((∫ position : ℝ in Set.Ioi time, density position) *
            Real.sin (frequency * time)))
      time := by
  have hcos :
      HasDerivAt (fun endpoint : ℝ => Real.cos (frequency * endpoint))
        (-Real.sin (frequency * time) * frequency) time := by
    simpa using (((hasDerivAt_id time).const_mul frequency).cos)
  have hproduct :
      HasDerivAt
        (fun endpoint : ℝ =>
          (∫ position : ℝ in Set.Ioi endpoint, density position) *
            Real.cos (frequency * endpoint))
        ((-density time) * Real.cos (frequency * time) +
          (∫ position : ℝ in Set.Ioi time, density position) *
            (-Real.sin (frequency * time) * frequency)) time :=
    (tail_hasDerivAt hcont hdensity time).mul hcos
  convert hproduct using 1 <;> ring

-- The right tail times cosine tends to zero because cosine is bounded.
private lemma tail_cos_tendsto_zero (density : ℝ → ℝ) (frequency : ℝ) :
    Filter.Tendsto
      (fun time : ℝ =>
        (∫ position : ℝ in Set.Ioi time, density position) *
          Real.cos (frequency * time))
      Filter.atTop (𝓝 (0 : ℝ)) := by
  have htail :
      Filter.Tendsto
        (fun time : ℝ => ∫ position : ℝ in Set.Ioi time, density position)
        Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_integral_Ioi_zero (f := density) Filter.tendsto_id
  refine Metric.tendsto_nhds.2 ?_
  intro epsilon hepsilon
  filter_upwards [Metric.tendsto_nhds.1 htail epsilon hepsilon] with time hsmall
  have hsmall' :
      |∫ position : ℝ in Set.Ioi time, density position| < epsilon := by
    simpa only [Real.dist_eq, sub_zero] using hsmall
  have hbound :
      |(∫ position : ℝ in Set.Ioi time, density position) *
          Real.cos (frequency * time)| ≤
        |∫ position : ℝ in Set.Ioi time, density position| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  simpa only [Real.dist_eq, sub_zero] using hbound.trans_lt hsmall'

-- Integral linearity separates a negative term and a constant multiple.
private lemma integral_neg_sub_const_mul {left right : ℝ → ℝ}
    {measure : Measure ℝ} (hleft : Integrable left measure)
    (hright : Integrable right measure) (constant : ℝ) :
    (∫ time : ℝ, -left time - constant * right time ∂measure) =
      -(∫ time : ℝ, left time ∂measure) -
        constant * ∫ time : ℝ, right time ∂measure := by
  calc
    _ = (∫ time : ℝ, -left time ∂measure) -
        ∫ time : ℝ, constant * right time ∂measure :=
      integral_sub hleft.neg (hright.const_mul constant)
    _ = _ := by rw [integral_neg, integral_const_mul]

-- Integrating the product derivative gives the linear sine-integral relation.
private lemma tail_cos_integral_relation {density : ℝ → ℝ}
    (hcont : Continuous density)
    (hdecay : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |density x| ≤ C)
    (frequency : ℝ) :
    -(∫ time : ℝ in Set.Ioi (0 : ℝ),
        density time * Real.cos (frequency * time)) -
      frequency * (∫ time : ℝ in Set.Ioi (0 : ℝ),
        (∫ position : ℝ in Set.Ioi time, density position) *
          Real.sin (frequency * time)) =
      -(∫ position : ℝ in Set.Ioi (0 : ℝ), density position) := by
  have hdensity : Integrable density := by
    simpa only [pow_zero, one_mul] using integrable_density_moment hcont hdecay 0
  have hcos :
      IntegrableOn (fun time : ℝ => density time * Real.cos (frequency * time))
        (Set.Ioi (0 : ℝ)) :=
    (integrable_mul_cosine hdensity frequency).integrableOn
  have hsin :
      IntegrableOn
        (fun time : ℝ =>
          (∫ position : ℝ in Set.Ioi time, density position) *
            Real.sin (frequency * time))
        (Set.Ioi (0 : ℝ)) :=
    integrable_mul_sine (integrable_tail_Ioi hcont hdecay) frequency
  have hcalc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun time (_ : time ∈ Set.Ici (0 : ℝ)) =>
      tail_cos_hasDerivAt hcont hdensity frequency time)
    (hcos.neg.sub (hsin.const_mul frequency))
    (tail_cos_tendsto_zero density frequency)
  have hlinear := integral_neg_sub_const_mul hcos hsin frequency
  rw [hlinear] at hcalc
  simpa only [mul_zero, Real.cos_zero, mul_one, zero_sub] using hcalc

-- Solving the product-derivative relation computes the negative-tail sine integral.
private lemma tail_sine_integral_Ioi {density : ℝ → ℝ}
    (hcont : Continuous density)
    (hdecay : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |density x| ≤ C)
    {frequency : ℝ} (hfrequency : 0 < frequency) :
    (∫ time : ℝ in Set.Ioi (0 : ℝ),
      (-(∫ position : ℝ in Set.Ioi time, density position)) *
        Real.sin (frequency * time)) =
      ((∫ position : ℝ in Set.Ioi (0 : ℝ),
          density position * Real.cos (frequency * position)) -
        ∫ position : ℝ in Set.Ioi (0 : ℝ), density position) / frequency := by
  simp_rw [neg_mul]
  rw [integral_neg]
  apply (eq_div_iff (ne_of_gt hfrequency)).2
  have hrelation := tail_cos_integral_relation hcont hdecay frequency
  nlinarith only [hrelation]

-- The signed-tail definition is odd without assumptions on the density.
private lemma oddTail_neg (density : ℝ → ℝ) (time : ℝ) :
    oddTail density (-time) = -oddTail density time := by
  unfold oddTail
  by_cases hpositive : 0 < time
  · have hnegative : -time < 0 := neg_neg_of_pos hpositive
    have hnotpositive : ¬ 0 < -time := not_lt.mpr (le_of_lt hnegative)
    simp [hpositive, hnegative, hnotpositive]
  · by_cases hnegative : time < 0
    · have hnegpositive : 0 < -time := neg_pos.mpr hnegative
      simp [hpositive, hnegative, hnegpositive]
    · have hzero : time = 0 :=
        le_antisymm (le_of_not_gt hpositive) (le_of_not_gt hnegative)
      subst time
      simp

-- Multiplication by the sine factor makes the signed-tail integrand even.
private lemma oddTail_sine_even (density : ℝ → ℝ) (frequency : ℝ) :
    Function.Even
      (fun time : ℝ => oddTail density time * Real.sin (frequency * time)) := by
  intro time
  change oddTail density (-time) * Real.sin (frequency * (-time)) =
    oddTail density time * Real.sin (frequency * time)
  rw [oddTail_neg, mul_neg, Real.sin_neg, neg_mul_neg]

-- An even real function has twice its positive-half-line integral.
private lemma even_integral_eq_two_mul_Ioi {integrand : ℝ → ℝ}
    (heven : Function.Even integrand) :
    (∫ time : ℝ, integrand time) =
      2 * ∫ time : ℝ in Set.Ioi (0 : ℝ), integrand time := by
  calc
    (∫ time : ℝ, integrand time) = ∫ time : ℝ, integrand |time| := by
      apply integral_congr_ae
      filter_upwards [] with time
      by_cases htime : 0 ≤ time
      · rw [abs_of_nonneg htime]
      · rw [abs_of_neg (lt_of_not_ge htime), heven time]
    _ = _ := integral_comp_abs

/-- The sine transform of the signed tail, by partial integration. -/
theorem oddTail_sine {density : ℝ → ℝ} (hcont : Continuous density)
    (heven : ∀ x, density (-x) = density x)
    (hdecay : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * |density x| ≤ C) {w : ℝ} (hw : 0 < w) :
    ∫ time : ℝ, oddTail density time * Real.sin (w * time) =
      ((∫ x : ℝ, density x * Real.cos (w * x)) - ∫ x : ℝ, density x) / w := by
  have hcosEven :
      Function.Even (fun position : ℝ => density position * Real.cos (w * position)) := by
    intro position
    change density (-position) * Real.cos (w * (-position)) =
      density position * Real.cos (w * position)
    rw [heven, mul_neg, Real.cos_neg]
  have hpositive :
      (∫ time : ℝ in Set.Ioi (0 : ℝ),
        oddTail density time * Real.sin (w * time)) =
      ∫ time : ℝ in Set.Ioi (0 : ℝ),
        (-(∫ position : ℝ in Set.Ioi time, density position)) *
          Real.sin (w * time) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro time htime
    change 0 < time at htime
    simp only [oddTail, if_pos htime]
  rw [even_integral_eq_two_mul_Ioi (oddTail_sine_even density w), hpositive,
    tail_sine_integral_Ioi hcont hdecay hw,
    even_integral_eq_two_mul_Ioi hcosEven,
    even_integral_eq_two_mul_Ioi heven]
  ring

end LaughlinFQHE.Abstract
