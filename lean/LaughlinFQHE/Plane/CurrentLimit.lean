/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CurrentLocal

/-!
# Boundary currents: continuity and averages in the symbol

The current density is continuous for pointwise convergence of the symbols, and the average of the currents
of the half planes `{x₂ ≥ b}` over `b ∈ [0, L]` is the current of the clamp.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter

-- The half-plane indicator `cutIm` is jointly measurable in the threshold and spatial point.
private lemma measurable_cutIm_uncurry :
    Measurable (Function.uncurry cutIm) := by
  have hClosed : IsClosed {pair : ℝ × ℂ | pair.1 ≤ pair.2.im} :=
    isClosed_le continuous_fst (Complex.continuous_im.comp continuous_snd)
  unfold Function.uncurry cutIm
  exact Measurable.ite hClosed.measurableSet measurable_const measurable_const

-- Any difference of two values of `cutIm` has absolute value at most one.
private lemma abs_cutIm_sub_le_one (threshold : ℝ) (first second : ℂ) :
    |cutIm threshold first - cutIm threshold second| ≤ 1 := by
  unfold cutIm
  split_ifs <;> norm_num

-- Every half-plane indicator `cutIm` is a tame symbol.
private lemma tame_cutIm (threshold : ℝ) : Tame (cutIm threshold) where
  measurable := by
    have hClosed : IsClosed {point : ℂ | threshold ≤ point.im} :=
      isClosed_le continuous_const Complex.continuous_im
    unfold cutIm
    exact Measurable.ite hClosed.measurableSet measurable_const measurable_const
  growth first second := by
    have hDiff : |cutIm threshold first - cutIm threshold second| ≤ 1 :=
      abs_cutIm_sub_le_one threshold first second
    have hNorm : 0 ≤ ‖first - second‖ := norm_nonneg _
    linarith

-- Taking the maximum with a fixed threshold is 1-Lipschitz.
private lemma abs_max_sub_max_le (first second bound : ℝ) :
    |max first bound - max second bound| ≤ |first - second| := by
  rw [abs_le]
  rcases le_total first bound with h1 | h1 <;> rcases le_total second bound with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;>
    constructor <;>
    linarith [neg_abs_le (first - second), le_abs_self (first - second),
      abs_nonneg (first - second)]

-- Taking the minimum with a fixed threshold is 1-Lipschitz.
private lemma abs_min_sub_min_le (first second bound : ℝ) :
    |min first bound - min second bound| ≤ |first - second| := by
  rw [abs_le]
  rcases le_total first bound with h1 | h1 <;> rcases le_total second bound with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    constructor <;>
    linarith [neg_abs_le (first - second), le_abs_self (first - second),
      abs_nonneg (first - second)]

-- The clamp function is 1-Lipschitz on the complex plane.
private lemma abs_clampIm_sub_le (limit : ℝ) (first second : ℂ) :
    |clampIm limit first - clampIm limit second| ≤ ‖first - second‖ := by
  have hIm : |first.im - second.im| ≤ ‖first - second‖ := by
    simpa using Complex.abs_im_le_norm (first - second)
  have hClamp : |clampIm limit first - clampIm limit second| ≤ |first.im - second.im| :=
    (abs_min_sub_min_le _ _ limit).trans (abs_max_sub_max_le first.im second.im 0)
  exact hClamp.trans hIm

-- Every clamped imaginary-part symbol is tame.
private lemma tame_clampIm (limit : ℝ) : Tame (clampIm limit) where
  measurable :=
    ((Complex.continuous_im.max continuous_const).min continuous_const).measurable
  growth first second := by
    have hLip : |clampIm limit first - clampIm limit second| ≤ ‖first - second‖ :=
      abs_clampIm_sub_le limit first second
    have hNorm : 0 ≤ ‖first - second‖ := norm_nonneg _
    linarith

-- Integrating `cutIm b u` over `b ∈ (0, L]` produces the clamped value `clampIm L u`.
private lemma integral_cutIm_Ioc {limit : ℝ} (hLimit : 0 ≤ limit) (point : ℂ) :
    ∫ threshold in Set.Ioc (0 : ℝ) limit, cutIm threshold point = clampIm limit point := by
  have hClampNonneg : 0 ≤ clampIm limit point := le_min (le_max_right _ _) hLimit
  have hClampLe : clampIm limit point ≤ limit := min_le_right _ _
  have hEq : Set.EqOn (fun threshold => cutIm threshold point)
      ((Set.Ioc (0 : ℝ) (clampIm limit point)).indicator (fun _ => (1 : ℝ)))
      (Set.Ioc (0 : ℝ) limit) := by
    intro threshold hThreshold
    simp only [Set.mem_Ioc] at hThreshold
    unfold cutIm clampIm
    by_cases hLe : threshold ≤ point.im
    · have hMem : threshold ∈ Set.Ioc (0 : ℝ) (min (max point.im 0) limit) :=
        ⟨hThreshold.1, le_min (hLe.trans (le_max_left _ _)) hThreshold.2⟩
      simp [hLe, hMem]
    · have hNotMem : threshold ∉ Set.Ioc (0 : ℝ) (min (max point.im 0) limit) := by
        intro hMem
        have hMax : threshold ≤ max point.im 0 := hMem.2.trans (min_le_left _ _)
        rcases le_max_iff.mp hMax with hImp | hZero
        · exact hLe hImp
        · linarith [hThreshold.1]
      simp [hLe, hNotMem]
  rw [setIntegral_congr_fun measurableSet_Ioc hEq,
    setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hClampLe),
    ← intervalIntegral.integral_of_le hClampNonneg,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

-- For a fixed spatial point, `b ↦ cutIm b point` is integrable on `(0, L]`.
private lemma integrableOn_cutIm_Ioc (limit : ℝ) (point : ℂ) :
    IntegrableOn (fun threshold => cutIm threshold point) (Set.Ioc (0 : ℝ) limit) volume := by
  have hClosed : IsClosed {threshold : ℝ | threshold ≤ point.im} :=
    isClosed_le continuous_id continuous_const
  have hMeas : AEStronglyMeasurable (fun threshold => cutIm threshold point)
      (volume.restrict (Set.Ioc (0 : ℝ) limit)) := by
    have hM : Measurable (fun threshold => cutIm threshold point) := by
      unfold cutIm
      exact Measurable.ite hClosed.measurableSet measurable_const measurable_const
    exact hM.aestronglyMeasurable
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) limit)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono' hMeas (Filter.Eventually.of_forall fun threshold => ?_)
  unfold cutIm
  split_ifs <;> norm_num

-- The real part of `conj z * z` is the squared norm `‖z‖ ^ 2`.
private lemma re_conj_mul_self (value : ℂ) : (conj value * value).re = ‖value‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]

-- Expanding the squared norm of a complex difference isolates the real part of the cross term.
private lemma norm_sub_sq_eq (first second : ℂ) :
    ‖first - second‖ ^ 2 =
      ‖first‖ ^ 2 - 2 * (conj second * first).re + ‖second‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  ring

-- The bracket of two square-integrable functions is the integral of `conj ψ · χ`.
private lemma braket_eq_integral {first second : ℂ → ℂ}
    (hFirst : MemLp first 2 volume) (hSecond : MemLp second 2 volume) :
    braket first second = ∫ point, conj (first point) * second point := by
  rw [← inner_toLp_eq hFirst hSecond, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hFirst.coeFn_toLp, hSecond.coeFn_toLp] with point h1 h2
  simp only [h1, h2, RCLike.inner_apply, Complex.star_def]
  ring

-- The squared norm of a square-integrable complex function is integrable.
private lemma integrable_sq_norm {wave : ℂ → ℂ} (hWave : MemLp wave 2 volume) :
    Integrable (fun point => ‖wave point‖ ^ 2) volume := by
  have hRe : Integrable (fun point => (conj (wave point) * wave point).re) volume := by
    simpa only [Complex.reCLM_apply] using
      Complex.reCLM.integrable_comp (integrable_conj_mul hWave hWave)
  simpa only [re_conj_mul_self] using hRe

-- The real part of the self-bracket of an `L²` function equals the integral of its squared norm.
private lemma re_braket_self {wave : ℂ → ℂ} (hWave : MemLp wave 2 volume) :
    (braket wave wave).re = ∫ point, ‖wave point‖ ^ 2 := by
  rw [braket_eq_integral hWave hWave]
  have hRe := Complex.reCLM.integral_comp_comm (integrable_conj_mul hWave hWave)
  simp only [Complex.reCLM_apply] at hRe
  rw [← hRe]
  refine integral_congr_ae (Filter.Eventually.of_forall fun point => ?_)
  dsimp only
  exact re_conj_mul_self (wave point)

-- The Bergman projection is a contraction in the `L²` norm.
private lemma sqrt_braket_bergProj_le {wave : ℂ → ℂ} (hWave : MemLp wave 2 volume) :
    Real.sqrt (braket (bergProj wave) (bergProj wave)).re ≤
      Real.sqrt (∫ point, ‖wave point‖ ^ 2) := by
  have hProjLLL : IsLLL (bergProj wave) := isLLL_bergProj hWave
  have hProjLp : MemLp (bergProj wave) 2 volume := hProjLLL.2
  have hCrossInt : Integrable (fun point => conj (bergProj wave point) * wave point) volume :=
    integrable_conj_mul hProjLp hWave
  have hCrossRe : Integrable (fun point => (conj (bergProj wave point) * wave point).re) volume := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hCrossInt
  have hWaveSq : Integrable (fun point => ‖wave point‖ ^ 2) volume := integrable_sq_norm hWave
  have hProjSq : Integrable (fun point => ‖bergProj wave point‖ ^ 2) volume :=
    integrable_sq_norm hProjLp
  have hDiffInt : Integrable
      (fun point => ‖wave point‖ ^ 2 - 2 * (conj (bergProj wave point) * wave point).re) volume :=
    hWaveSq.sub (hCrossRe.const_mul 2)
  have hNonneg : 0 ≤ ∫ point, ‖wave point - bergProj wave point‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hExpand :
      ∫ point, ‖wave point - bergProj wave point‖ ^ 2 =
        (∫ point, ‖wave point‖ ^ 2) -
          2 * (∫ point, (conj (bergProj wave point) * wave point).re) +
          ∫ point, ‖bergProj wave point‖ ^ 2 := by
    simp_rw [norm_sub_sq_eq]
    rw [integral_add hDiffInt hProjSq,
      integral_sub hWaveSq (hCrossRe.const_mul 2), integral_const_mul]
  have hCrossEq :
      ∫ point, (conj (bergProj wave point) * wave point).re =
        (braket (bergProj wave) (bergProj wave)).re := by
    have hRe := Complex.reCLM.integral_comp_comm hCrossInt
    simp only [Complex.reCLM_apply] at hRe
    rw [hRe, ← braket_eq_integral hProjLp hWave, ← braket_bergProj hProjLLL hWave]
  have hProjEq : ∫ point, ‖bergProj wave point‖ ^ 2 =
      (braket (bergProj wave) (bergProj wave)).re := (re_braket_self hProjLp).symm
  have hLe : (braket (bergProj wave) (bergProj wave)).re ≤ ∫ point, ‖wave point‖ ^ 2 := by
    linarith
  exact Real.sqrt_le_sqrt hLe

-- Pointwise fourth-power domination for the difference of two centered tame orbital waves.
private lemma norm_sq_centered_diff_le {first second : ℂ → ℝ} (hFirst : Tame first)
    (hSecond : Tame second) {orbConst : ℝ} (hOrbPos : 0 < orbConst) (orbitalIndex : ℕ)
    (center : ℂ) (hOrbConc : Conc 3 orbConst center (magTrans center (fockBargmann orbitalIndex)))
    (point : ℂ) :
    ‖((first point - first center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point -
        ((second point - second center : ℝ) : ℂ) *
          magTrans center (fockBargmann orbitalIndex) point‖ ^ 2 ≤
      (4 * orbConst) ^ 2 * ((1 + ‖point - center‖) ^ 4)⁻¹ := by
  have hFactor :
      ((first point - first center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point -
          ((second point - second center : ℝ) : ℂ) *
            magTrans center (fockBargmann orbitalIndex) point =
        (((first point - first center) - (second point - second center) : ℝ) : ℂ) *
          magTrans center (fockBargmann orbitalIndex) point := by
    push_cast; ring
  rw [hFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hSym : |(first point - first center) - (second point - second center)| ≤
      4 * (1 + ‖point - center‖) := by
    have h1 := hFirst.growth point center
    have h2 := hSecond.growth point center
    linarith [abs_sub (first point - first center) (second point - second center)]
  have hPos : 0 < 1 + ‖point - center‖ := by positivity
  have hProd : |(first point - first center) - (second point - second center)| *
      ‖magTrans center (fockBargmann orbitalIndex) point‖ ≤
        (4 * orbConst) * ((1 + ‖point - center‖) ^ 2)⁻¹ := by
    calc
      |(first point - first center) - (second point - second center)| *
          ‖magTrans center (fockBargmann orbitalIndex) point‖
          ≤ (4 * (1 + ‖point - center‖)) * (orbConst * ((1 + ‖point - center‖) ^ 3)⁻¹) :=
          mul_le_mul hSym (hOrbConc point) (norm_nonneg _) (by positivity)
      _ = (4 * orbConst) * ((1 + ‖point - center‖) ^ 2)⁻¹ := by field_simp
  have hSq := pow_le_pow_left₀ (by positivity) hProd 2
  calc
    (|(first point - first center) - (second point - second center)| *
        ‖magTrans center (fockBargmann orbitalIndex) point‖) ^ 2
        ≤ ((4 * orbConst) * ((1 + ‖point - center‖) ^ 2)⁻¹) ^ 2 := hSq
    _ = (4 * orbConst) ^ 2 * ((1 + ‖point - center‖) ^ 4)⁻¹ := by field_simp

-- Pointwise symbol convergence gives pointwise convergence of the squared centered wave difference.
private lemma tendsto_centered_wave_diff {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hConv : ∀ point, Tendsto (fun n => f n point) atTop (𝓝 (g point)))
    (orbitalIndex : ℕ) (center point : ℂ) :
    Tendsto (fun n =>
        ‖((f n point - f n center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point -
          ((g point - g center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point‖ ^ 2)
      atTop (𝓝 0) := by
  have hDiff : Tendsto (fun n => (f n point - f n center) - (g point - g center)) atTop (𝓝 0) := by
    simpa using ((hConv point).sub (hConv center)).sub_const (g point - g center)
  have hMul : Tendsto
      (fun n => (((f n point - f n center) - (g point - g center) : ℝ) : ℂ) *
        magTrans center (fockBargmann orbitalIndex) point) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hDiff).mul_const
      (magTrans center (fockBargmann orbitalIndex) point)
  have hWave : Tendsto (fun n =>
      ((f n point - f n center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point -
        ((g point - g center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point)
      atTop (𝓝 0) :=
    hMul.congr fun n => by push_cast; ring
  simpa using hWave.norm.pow 2

-- Dominated convergence sends the `L²` norm of the centered symbol differences to zero.
private lemma tendsto_sq_norm_centered_diff {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hf : ∀ n, Tame (f n)) (hg : Tame g)
    (hConv : ∀ point, Tendsto (fun n => f n point) atTop (𝓝 (g point)))
    (orbitalIndex : ℕ) (center : ℂ) :
    Tendsto (fun n => ∫ point,
        ‖((f n point - f n center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point -
          ((g point - g center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point‖ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨orbConst, hOrbPos, hOrbConc⟩ := conc_magTrans orbitalIndex 3
  have hMeas : ∀ n, AEStronglyMeasurable (fun point =>
      ‖((f n point - f n center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point -
        ((g point - g center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point‖ ^ 2)
      volume := fun n =>
    ((memLp_centered_magTrans (hf n) orbitalIndex center).sub
      (memLp_centered_magTrans hg orbitalIndex center)).aestronglyMeasurable.norm.pow 2
  have hInt := tendsto_integral_of_dominated_convergence
    (fun point => (4 * orbConst) ^ 2 * ((1 + ‖point - center‖) ^ 4)⁻¹)
    hMeas
    ((Abstract.integrable_decay center).const_mul ((4 * orbConst) ^ 2))
    (fun n => Filter.Eventually.of_forall fun point => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sq_centered_diff_le (hf n) hg hOrbPos orbitalIndex center (hOrbConc center) point)
    (Filter.Eventually.of_forall fun point =>
      tendsto_centered_wave_diff hConv orbitalIndex center point)
  simpa using hInt

-- The Fubini integrand for a centered half-plane symbol against an atom is jointly integrable.
private lemma integrable_cutIm_fubini_kernel {η : ℝ → ℝ} (hη : IsCutoff η)
    (limit : ℝ) (orbitalIndex : ℕ) (center : ℂ) (site : Slot) :
    Integrable
      (Function.uncurry fun threshold point =>
        ((cutIm threshold point - cutIm threshold center : ℝ) : ℂ) *
          (conj (magTrans center (fockBargmann orbitalIndex) point) * atomFn η site point))
      ((volume.restrict (Set.Ioc (0 : ℝ) limit)).prod volume) := by
  have hPhiLLL : IsLLL (magTrans center (fockBargmann orbitalIndex)) :=
    isLLL_magTrans (isLLL_fockBargmann orbitalIndex) center
  have hAtomLLL : IsLLL (atomFn η site) := isLLL_atomFn hη site
  have hConjCont : Continuous fun point => conj (magTrans center (fockBargmann orbitalIndex) point) := by
    simpa only [Complex.star_def] using hPhiLLL.continuous.star
  have hPairCont : Continuous fun point =>
      conj (magTrans center (fockBargmann orbitalIndex) point) * atomFn η site point :=
    hConjCont.mul hAtomLLL.continuous
  have hCutAtCenter : Measurable (fun pair : ℝ × ℂ => cutIm pair.1 center) := by
    have hClosed : IsClosed {pair : ℝ × ℂ | pair.1 ≤ center.im} :=
      isClosed_le continuous_fst continuous_const
    unfold cutIm
    exact Measurable.ite hClosed.measurableSet measurable_const measurable_const
  have hMeas : AEStronglyMeasurable
      (Function.uncurry fun threshold point =>
        ((cutIm threshold point - cutIm threshold center : ℝ) : ℂ) *
          (conj (magTrans center (fockBargmann orbitalIndex) point) * atomFn η site point))
      ((volume.restrict (Set.Ioc (0 : ℝ) limit)).prod volume) := by
    have hDiff : Measurable fun pair : ℝ × ℂ =>
        ((Function.uncurry cutIm pair - cutIm pair.1 center : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (measurable_cutIm_uncurry.sub hCutAtCenter)
    exact (hDiff.mul (hPairCont.measurable.comp measurable_snd)).aestronglyMeasurable
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) limit)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hDom : Integrable
      (fun pair : ℝ × ℂ =>
        (1 : ℝ) * ‖conj (magTrans center (fockBargmann orbitalIndex) pair.2) *
          atomFn η site pair.2‖)
      ((volume.restrict (Set.Ioc (0 : ℝ) limit)).prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod (integrable_conj_mul hPhiLLL.2 hAtomLLL.2).norm
  refine hDom.mono' hMeas (Filter.Eventually.of_forall fun ⟨threshold, point⟩ => ?_)
  simp only [Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_cutIm_sub_le_one threshold point center) (by positivity)

-- A centered Toeplitz atom coefficient equals an explicit integral against the orbital.
private lemma braket_toeplitz_centered_eq_integral {η : ℝ → ℝ} (hη : IsCutoff η)
    {symbol : ℂ → ℝ} (hSymbol : Tame symbol) (orbitalIndex : ℕ) (center : ℂ) (site : Slot) :
    braket (toeplitz (fun point => symbol point - symbol center)
        (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) =
      ∫ point, ((symbol point - symbol center : ℝ) : ℂ) *
        (conj (magTrans center (fockBargmann orbitalIndex) point) * atomFn η site point) := by
  rw [braket_toeplitz_centered_magTrans hη hSymbol orbitalIndex center site,
    braket_eq_integral (memLp_centered_magTrans hSymbol orbitalIndex center) (isLLL_atomFn hη site).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun point => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, mul_assoc]

-- Integrating the centered complexified half-plane symbol over `(0, L]` gives the centered clamp.
private lemma integral_ofReal_cutIm_diff_Ioc {limit : ℝ} (hLimit : 0 ≤ limit)
    (center point : ℂ) :
    ∫ threshold in Set.Ioc (0 : ℝ) limit,
        ((cutIm threshold point - cutIm threshold center : ℝ) : ℂ) =
      ((clampIm limit point - clampIm limit center : ℝ) : ℂ) := by
  have hInt := (integrableOn_cutIm_Ioc limit point).sub (integrableOn_cutIm_Ioc limit center)
  calc
    ∫ threshold in Set.Ioc (0 : ℝ) limit,
        ((cutIm threshold point - cutIm threshold center : ℝ) : ℂ)
        = ∫ threshold in Set.Ioc (0 : ℝ) limit,
            Complex.ofRealCLM (cutIm threshold point - cutIm threshold center) := by
          simp only [Complex.ofRealCLM_apply]
    _ = Complex.ofRealCLM
          (∫ threshold in Set.Ioc (0 : ℝ) limit,
            cutIm threshold point - cutIm threshold center) :=
        Complex.ofRealCLM.integral_comp_comm hInt
    _ = ((clampIm limit point - clampIm limit center : ℝ) : ℂ) := by
        rw [Complex.ofRealCLM_apply,
          integral_sub (integrableOn_cutIm_Ioc limit point) (integrableOn_cutIm_Ioc limit center),
          integral_cutIm_Ioc hLimit point, integral_cutIm_Ioc hLimit center]

-- Integrating each atom coefficient of a half-plane symbol over `(0, L]` gives the clamp coefficient.
private lemma integral_braket_cutIm_Ioc {η : ℝ → ℝ} (hη : IsCutoff η)
    {limit : ℝ} (hLimit : 0 ≤ limit) (orbitalIndex : ℕ) (center : ℂ) (site : Slot) :
    ∫ threshold in Set.Ioc (0 : ℝ) limit,
        braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
          (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) =
      braket (toeplitz (fun point => clampIm limit point - clampIm limit center)
        (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) := by
  simp_rw [braket_toeplitz_centered_eq_integral hη (tame_cutIm _) orbitalIndex center site]
  rw [braket_toeplitz_centered_eq_integral hη (tame_clampIm limit) orbitalIndex center site,
    integral_integral_swap (integrable_cutIm_fubini_kernel hη limit orbitalIndex center site)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun point => ?_)
  dsimp only
  rw [integral_mul_const, integral_ofReal_cutIm_diff_Ioc hLimit center point]

-- The atom coefficients of centered half-plane symbols decay uniformly in the threshold.
private lemma cutIm_coeff_decay {η : ℝ → ℝ} (hη : IsCutoff η)
    (orbitalIndex : ℕ) (center : ℂ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ (threshold : ℝ) (site : Slot),
      ‖braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
        (magTrans center (fockBargmann orbitalIndex))) (atomFn η site)‖ ≤
          bound * ((1 + ‖center - site.center‖) ^ 4)⁻¹ := by
  obtain ⟨orbConst, hOrbPos, hOrbConc⟩ := conc_magTrans orbitalIndex 16
  obtain ⟨coeffConst, hCoeffPos, hCoeffBound⟩ := conc_coeff hη 4
  refine ⟨coeffConst * orbConst, mul_pos hCoeffPos hOrbPos, fun threshold site => ?_⟩
  rw [braket_toeplitz_centered_magTrans hη (tame_cutIm threshold) orbitalIndex center site]
  have hMulConc : Conc 8 orbConst center
      (fun point => ((cutIm threshold point - cutIm threshold center : ℝ) : ℂ) *
        magTrans center (fockBargmann orbitalIndex) point) := by
    have h0 := conc_mul 8 (le_refl (0 : ℝ)) hOrbPos.le (hOrbConc center)
      (fun point => abs_cutIm_sub_le_one threshold point center)
      (fun point hLt => absurd hLt (not_lt.mpr (norm_nonneg _)))
    simpa using h0
  exact hCoeffBound center orbConst _ site hOrbPos.le hMulConc

-- Each slot coefficient of the centered half-plane field is integrable in the threshold on `(0, L]`.
private lemma integrableOn_cutIm_coeff {η : ℝ → ℝ} (hη : IsCutoff η)
    (limit : ℝ) (orbitalIndex : ℕ) (center : ℂ) (site : Slot) :
    IntegrableOn (fun threshold =>
        braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
          (magTrans center (fockBargmann orbitalIndex))) (atomFn η site))
      (Set.Ioc (0 : ℝ) limit) volume := by
  obtain ⟨bound, _, hDecay⟩ := cutIm_coeff_decay hη orbitalIndex center
  have hMeas : AEStronglyMeasurable (fun threshold =>
      braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
        (magTrans center (fockBargmann orbitalIndex))) (atomFn η site))
      (volume.restrict (Set.Ioc (0 : ℝ) limit)) :=
    (stronglyMeasurable_centered_coefficient_current hη measurable_cutIm_uncurry tame_cutIm
      measurable_const orbitalIndex site).aestronglyMeasurable
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) limit)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine (integrable_const (bound * ((1 + ‖center - site.center‖) ^ 4)⁻¹)).mono'
    hMeas (Filter.Eventually.of_forall fun threshold => hDecay threshold site)

-- The radial shell index of a frame slot is bounded by the norm of its center.
private lemma slot_fst_le_norm_center (site : Slot) :
    (site.1 : ℝ) ≤ ‖site.center‖ := by
  have hExp : ‖Complex.exp (Complex.I * (site.angle : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hNorm : ‖site.center‖ = Real.sqrt (2 * ((site.num : ℝ) ^ 2 - 1)) := by
    rw [Slot.center_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hExp, mul_one]
  rw [hNorm]
  simp only [Slot.num, Nat.cast_add, Nat.cast_one]
  have hIdx : (0 : ℝ) ≤ (site.1 : ℝ) := Nat.cast_nonneg _
  have hSqLe : (site.1 : ℝ) ^ 2 ≤ 2 * (((site.1 : ℝ) + 1) ^ 2 - 1) := by
    have hExpand : 2 * (((site.1 : ℝ) + 1) ^ 2 - 1) - (site.1 : ℝ) ^ 2 =
        (site.1 : ℝ) ^ 2 + 4 * (site.1 : ℝ) := by ring
    linarith [sq_nonneg (site.1 : ℝ)]
  calc
    (site.1 : ℝ) = Real.sqrt ((site.1 : ℝ) ^ 2) := (Real.sqrt_sq hIdx).symm
    _ ≤ Real.sqrt (2 * (((site.1 : ℝ) + 1) ^ 2 - 1)) := Real.sqrt_le_sqrt hSqLe

-- Each radial shell contributes at most `32 * (1 + shell)^{-3}` to the fourth-power slot sum.
private lemma slot_shell_sum_le (shell : ℕ) :
    ∑ _l ∈ (Finset.univ : Finset (Fin (16 * (shell + 2)))), ((1 + (shell : ℝ)) ^ 4)⁻¹ ≤
      32 * ((1 + (shell : ℝ)) ^ 3)⁻¹ := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNe : 1 + (shell : ℝ) ≠ 0 := by positivity
  have hPow : (1 + (shell : ℝ)) * ((1 + (shell : ℝ)) ^ 4)⁻¹ = ((1 + (shell : ℝ)) ^ 3)⁻¹ := by
    rw [show (1 + (shell : ℝ)) ^ 4 = (1 + (shell : ℝ)) * (1 + (shell : ℝ)) ^ 3 by ring,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ hNe, one_mul]
  have hCard : ((16 * (shell + 2) : ℕ) : ℝ) ≤ 32 * (1 + (shell : ℝ)) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) shell]
  calc
    ((16 * (shell + 2) : ℕ) : ℝ) * ((1 + (shell : ℝ)) ^ 4)⁻¹
        ≤ (32 * (1 + (shell : ℝ))) * ((1 + (shell : ℝ)) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = 32 * ((1 + (shell : ℝ)) ^ 3)⁻¹ := by rw [mul_assoc, hPow]

-- Fourth-power decay in the shell index is summable over all frame slots.
private lemma summable_slot_fst_decay :
    Summable fun site : Slot => ((1 + (site.1 : ℝ)) ^ 4)⁻¹ := by
  have hNat : Summable fun i : ℕ => ((1 + (i : ℝ)) ^ 3)⁻¹ := by
    have h3 : Summable fun n : ℕ => ((n : ℝ) ^ 3)⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by decide)
    refine (h3.comp_injective Nat.succ_injective).congr fun i => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
  have hBound : ∀ s : Finset Slot,
      ∑ site ∈ s, ((1 + (site.1 : ℝ)) ^ 4)⁻¹ ≤ 32 * ∑' i : ℕ, ((1 + (i : ℝ)) ^ 3)⁻¹ := by
    intro s
    let bound : ℕ := (s.image Sigma.fst).sup id + 1
    let box : Finset Slot :=
      (Finset.range bound).sigma fun i : ℕ => (Finset.univ : Finset (Fin (16 * (i + 2))))
    have hSub : s ⊆ box := by
      intro site hSite
      dsimp only [box]
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem Sigma.fst hSite))
    calc
      ∑ site ∈ s, ((1 + (site.1 : ℝ)) ^ 4)⁻¹
          ≤ ∑ site ∈ box, ((1 + (site.1 : ℝ)) ^ 4)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity
      _ = ∑ i ∈ Finset.range bound,
            ∑ _l ∈ (Finset.univ : Finset (Fin (16 * (i + 2)))), ((1 + (i : ℝ)) ^ 4)⁻¹ :=
            Finset.sum_sigma _ _ _
      _ ≤ ∑ i ∈ Finset.range bound, 32 * ((1 + (i : ℝ)) ^ 3)⁻¹ :=
            Finset.sum_le_sum fun i _ => slot_shell_sum_le i
      _ = 32 * ∑ i ∈ Finset.range bound, ((1 + (i : ℝ)) ^ 3)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ 32 * ∑' i : ℕ, ((1 + (i : ℝ)) ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (hNat.sum_le_tsum (Finset.range bound) fun _ _ => by positivity) (by norm_num)
  exact summable_of_sum_le (fun _ => by positivity) hBound

-- Fourth-power spatial decay is summable over all frame slots.
private lemma summable_slot_decay (center : ℂ) :
    Summable fun site : Slot => ((1 + ‖center - site.center‖) ^ 4)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun site => ?_)
    (summable_slot_fst_decay.mul_left ((1 + ‖center‖) ^ 4))
  have hTri : 1 + (site.1 : ℝ) ≤ (1 + ‖center‖) * (1 + ‖center - site.center‖) := by
    have hFst : (site.1 : ℝ) ≤ ‖site.center‖ := slot_fst_le_norm_center site
    have hDist : ‖site.center‖ ≤ ‖center‖ + ‖center - site.center‖ := by
      have h := norm_sub_le center (center - site.center)
      simpa [sub_sub_cancel] using h
    nlinarith [norm_nonneg center, norm_nonneg (center - site.center)]
  have hPow : (1 + (site.1 : ℝ)) ^ 4 ≤
      ((1 + ‖center‖) * (1 + ‖center - site.center‖)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hTri 4
  have hInv : (((1 + ‖center‖) * (1 + ‖center - site.center‖)) ^ 4)⁻¹ ≤
      ((1 + (site.1 : ℝ)) ^ 4)⁻¹ := inv_anti₀ (by positivity) hPow
  have hMul := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ (1 + ‖center‖) ^ 4)
  have hNe : (1 + ‖center‖) ^ 4 ≠ 0 := by positivity
  have hLhs : (1 + ‖center‖) ^ 4 * (((1 + ‖center‖) * (1 + ‖center - site.center‖)) ^ 4)⁻¹ =
      ((1 + ‖center - site.center‖) ^ 4)⁻¹ := by
    rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ hNe, one_mul]
  rwa [hLhs] at hMul

section RealLinearMaps

variable {𝔅 : Type} [CStarAlgebra 𝔅]

-- Real scalar multiplication in a complex C*-algebra agrees with complex scalar multiplication.
private lemma real_smul_eq_complex_smul (scalar : ℝ) (elem : 𝔅) :
    scalar • elem = (scalar : ℂ) • elem := by
  have hOne : scalar • (1 : ℂ) = (scalar : ℂ) := by simp [Complex.real_smul]
  rw [← hOne, smul_assoc, one_smul]

-- The skew-adjoint block `x ↦ star fixed * x - star x * fixed` is a continuous real-linear map.
private noncomputable def skewMap (fixed : 𝔅) : 𝔅 →L[ℝ] 𝔅 :=
  { toLinearMap :=
      { toFun := fun elem => star fixed * elem - star elem * fixed
        map_add' := fun first second => by
          simp only [mul_add, add_mul, star_add]
          abel
        map_smul' := fun scalar elem => by
          simp only [RingHom.id_apply, real_smul_eq_complex_smul, star_smul,
            Complex.star_def, Complex.conj_ofReal, mul_smul_comm, smul_mul_assoc, smul_sub] }
    cont := (continuous_const.mul continuous_id).sub (continuous_star.mul continuous_const) }

-- Evaluation formula for `skewMap`.
private lemma skewMap_apply (fixed elem : 𝔅) :
    skewMap fixed elem = star fixed * elem - star elem * fixed := rfl

-- Complex scalar multiplication viewed as a continuous real-linear map.
private noncomputable def complexSmulMap (scalar : ℂ) : 𝔅 →L[ℝ] 𝔅 :=
  { toLinearMap :=
      { toFun := fun elem => scalar • elem
        map_add' := fun first second => smul_add scalar first second
        map_smul' := fun realScalar elem => by
          simp only [RingHom.id_apply, real_smul_eq_complex_smul]
          rw [smul_smul, smul_smul, mul_comm] }
    cont := continuous_id.const_smul scalar }

-- Evaluation formula for `complexSmulMap`.
private lemma complexSmulMap_apply (scalar : ℂ) (elem : 𝔅) :
    complexSmulMap scalar elem = scalar • elem := rfl

-- Left multiplication by a fixed element as a continuous real-linear map.
private noncomputable def leftMulMap (factor : 𝔅) : 𝔅 →L[ℝ] 𝔅 :=
  { toLinearMap :=
      { toFun := fun elem => factor * elem
        map_add' := fun first second => mul_add factor first second
        map_smul' := fun realScalar elem => by
          simp only [RingHom.id_apply, real_smul_eq_complex_smul, mul_smul_comm] }
    cont := continuous_const.mul continuous_id }

-- Evaluation formula for `leftMulMap`.
private lemma leftMulMap_apply (factor elem : 𝔅) :
    leftMulMap factor elem = factor * elem := rfl

-- Right multiplication by a fixed element as a continuous real-linear map.
private noncomputable def rightMulMap (factor : 𝔅) : 𝔅 →L[ℝ] 𝔅 :=
  { toLinearMap :=
      { toFun := fun elem => elem * factor
        map_add' := fun first second => add_mul first second factor
        map_smul' := fun realScalar elem => by
          simp only [RingHom.id_apply, real_smul_eq_complex_smul, smul_mul_assoc] }
    cont := continuous_id.mul continuous_const }

-- Evaluation formula for `rightMulMap`.
private lemma rightMulMap_apply (factor elem : 𝔅) :
    rightMulMap factor elem = elem * factor := rfl

end RealLinearMaps

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

-- For each slot mode, `a * a*` is an idempotent element of the C*-algebra.
private lemma slot_mode_proj_idem (site : Slot) :
    (F.a site * star (F.a site)) * (F.a site * star (F.a site)) = F.a site * star (F.a site) := by
  set mode : 𝔅 := F.a site
  have hSquare : mode * mode = 0 := by
    have hDouble : (2 : ℂ) • (mode * mode) = 0 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      exact F.anti site site
    have hTwoNe : (2 : ℂ) ≠ 0 := by norm_num
    calc
      mode * mode = (1 : ℂ) • (mode * mode) := (one_smul ℂ _).symm
      _ = ((2 : ℂ)⁻¹ * (2 : ℂ)) • (mode * mode) := by rw [inv_mul_cancel₀ hTwoNe]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (mode * mode)) := by rw [mul_smul]
      _ = 0 := by rw [hDouble, smul_zero]
  have hCar : mode * star mode + star mode * mode = 1 := by
    have hRaw := F.car site site
    rwa [if_pos rfl] at hRaw
  have hTriple : mode * star mode * mode = mode := by
    calc
      mode * star mode * mode = mode * mode * star mode + mode * star mode * mode := by
        rw [hSquare, zero_mul, zero_add]
      _ = mode * (mode * star mode + star mode * mode) := by simp only [mul_add, mul_assoc]
      _ = mode := by rw [hCar, mul_one]
  calc
    (mode * star mode) * (mode * star mode) = (mode * star mode * mode) * star mode := by
      simp only [mul_assoc]
    _ = mode * star mode := by rw [hTriple]

-- Each slot fermion annihilation operator has norm at most one.
private lemma norm_a_le_one (site : Slot) : ‖F.a site‖ ≤ 1 := by
  set mode : 𝔅 := F.a site
  have hIdem : (mode * star mode) * (mode * star mode) = mode * star mode :=
    F.slot_mode_proj_idem site
  have hStarProj : star (mode * star mode) = mode * star mode := by
    rw [star_mul, star_star]
  have hNormProj : ‖mode * star mode‖ * ‖mode * star mode‖ = ‖mode * star mode‖ := by
    calc
      ‖mode * star mode‖ * ‖mode * star mode‖ =
          ‖star (mode * star mode) * (mode * star mode)‖ := by
        simp only [CStarRing.norm_star_mul_self, sq]
      _ = ‖mode * star mode‖ := by rw [hStarProj, hIdem]
  have hProjLe : ‖mode * star mode‖ ≤ 1 := by
    by_contra hGt
    push_neg at hGt
    nlinarith [norm_nonneg (mode * star mode)]
  have hNormMode : ‖mode‖ * ‖mode‖ = ‖mode * star mode‖ := by
    calc
      ‖mode‖ * ‖mode‖ = ‖star mode‖ * ‖star mode‖ := by rw [norm_star]
      _ = ‖star (star mode) * star mode‖ := by simp only [CStarRing.norm_star_mul_self, sq]
      _ = ‖mode * star mode‖ := by rw [star_star]
  by_contra hGt
  push_neg at hGt
  nlinarith [norm_nonneg mode]

-- The centered Toeplitz field for orbital `orbitalIndex` at `center` with symbol `symbol`.
private noncomputable def centeredField (η : ℝ → ℝ) (symbol : ℂ → ℝ)
    (orbitalIndex : ℕ) (center : ℂ) : 𝔅 :=
  F.field η (toeplitz (fun point => symbol point - symbol center)
    (magTrans center (fockBargmann orbitalIndex)))

-- Scaling a fixed slot mode by a complex scalar is a continuous real-linear map.
private noncomputable def smulAtomMap (site : Slot) : ℂ →L[ℝ] 𝔅 :=
  { toLinearMap :=
      { toFun := fun coeff => coeff • F.a site
        map_add' := fun first second => add_smul first second (F.a site)
        map_smul' := fun realScalar coeff => by
          rw [RingHom.id_apply, Complex.real_smul, real_smul_eq_complex_smul, smul_smul] }
    cont := continuous_id.smul continuous_const }

-- Evaluation formula for `smulAtomMap`.
private lemma smulAtomMap_apply (site : Slot) (coeff : ℂ) :
    F.smulAtomMap site coeff = coeff • F.a site := rfl

-- Continuous real-linear dependence of the current on the zeroth centered Toeplitz field.
private noncomputable def currentMap0 (η : ℝ → ℝ) (lam : ℝ) (φ : ℂ → ℝ) (center : ℂ) :
    𝔅 →L[ℝ] 𝔅 :=
  (complexSmulMap Complex.I).comp
    (((complexSmulMap ((1 / Real.pi : ℝ) : ℂ)).comp
        ((skewMap (F.pairField η center)).comp
          (leftMulMap (F.field η (magTrans center (fockBargmann 1)))))) +
      (complexSmulMap ((lam / (2 * Real.pi) * φ center : ℝ) : ℂ)).comp
        (skewMap (F.field η (magTrans center (fockBargmann 0)))))

-- Continuous real-linear dependence of the current on the first centered Toeplitz field.
private noncomputable def currentMap1 (η : ℝ → ℝ) (center : ℂ) : 𝔅 →L[ℝ] 𝔅 :=
  (complexSmulMap Complex.I).comp
    ((complexSmulMap ((1 / Real.pi : ℝ) : ℂ)).comp
      ((skewMap (F.pairField η center)).comp
        (rightMulMap (F.field η (magTrans center (fockBargmann 0))))))

-- The current decomposes as the sum of two continuous real-linear maps on the centered fields.
private lemma current_eq_currentMap_add (η : ℝ → ℝ) (lam : ℝ) (φ symbol : ℂ → ℝ) (center : ℂ) :
    F.current η lam φ symbol center =
      F.currentMap0 η lam φ center (F.centeredField η symbol 0 center) +
        F.currentMap1 η center (F.centeredField η symbol 1 center) := by
  rw [current, pairFieldComm, coherentState_eq_magTrans]
  simp only [currentMap0, currentMap1, centeredField,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    complexSmulMap_apply, skewMap_apply, leftMulMap_apply, rightMulMap_apply,
    mul_add, add_mul, star_add, smul_add, smul_sub]
  abel

include hη

-- The operator norm of an LLL field is at most the `L²` norm of its test function.
private lemma norm_field_le_sqrt_braket {wave : ℂ → ℂ} (hWave : IsLLL wave) :
    ‖F.field η wave‖ ≤ Real.sqrt (braket wave wave).re := by
  have hEq : ‖F.field η wave‖ = Real.sqrt (braket wave wave).re := by
    rw [← F.norm_field hη hWave, Real.sqrt_sq (norm_nonneg _)]
  exact hEq.le

-- Pointwise convergence of tame symbols implies norm convergence of centered Toeplitz fields.
private lemma tendsto_centeredField {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hf : ∀ n, Tame (f n)) (hg : Tame g)
    (hConv : ∀ point, Tendsto (fun n => f n point) atTop (𝓝 (g point)))
    (orbitalIndex : ℕ) (center : ℂ) :
    Tendsto (fun n => F.centeredField η (f n) orbitalIndex center) atTop
      (𝓝 (F.centeredField η g orbitalIndex center)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hBound : ∀ n : ℕ,
      ‖F.centeredField η (f n) orbitalIndex center - F.centeredField η g orbitalIndex center‖ ≤
        Real.sqrt (∫ point,
          ‖((f n point - f n center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point -
            ((g point - g center : ℝ) : ℂ) *
              magTrans center (fockBargmann orbitalIndex) point‖ ^ 2) := by
    intro n
    have hFMem := memLp_centered_magTrans (hf n) orbitalIndex center
    have hGMem := memLp_centered_magTrans hg orbitalIndex center
    have hDiffMem := hFMem.sub hGMem
    have hSub :
        F.centeredField η (f n) orbitalIndex center - F.centeredField η g orbitalIndex center =
          F.field η (bergProj fun point =>
            ((f n point - f n center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point -
              ((g point - g center : ℝ) : ℂ) *
                magTrans center (fockBargmann orbitalIndex) point) :=
      (F.field_bergProj_sub hη hFMem hGMem).symm
    rw [hSub]
    exact (F.norm_field_le_sqrt_braket hη (isLLL_bergProj hDiffMem)).trans
      (sqrt_braket_bergProj_le hDiffMem)
  have hSqrt : Tendsto (fun n => Real.sqrt (∫ point,
      ‖((f n point - f n center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point -
        ((g point - g center : ℝ) : ℂ) * magTrans center (fockBargmann orbitalIndex) point‖ ^ 2))
      atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_sq_norm_centered_diff hf hg hConv orbitalIndex center)
    simp only [Function.comp_def, Real.sqrt_zero] at h0
    exact h0
  exact squeeze_zero (fun _ => norm_nonneg _) hBound hSqrt

-- The centered half-plane field is integrable in the threshold on `(0, L]`.
private lemma integrableOn_centeredField_cutIm (limit : ℝ) (orbitalIndex : ℕ) (center : ℂ) :
    IntegrableOn (fun threshold => F.centeredField η (cutIm threshold) orbitalIndex center)
      (Set.Ioc (0 : ℝ) limit) volume := by
  have hMeas : AEStronglyMeasurable
      (fun threshold => F.centeredField η (cutIm threshold) orbitalIndex center)
      (volume.restrict (Set.Ioc (0 : ℝ) limit)) :=
    (F.stronglyMeasurable_centered_field_current hη measurable_cutIm_uncurry tame_cutIm
      measurable_const orbitalIndex).aestronglyMeasurable
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) limit)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hPhiLp : MemLp (magTrans center (fockBargmann orbitalIndex)) 2 volume :=
    (isLLL_magTrans (isLLL_fockBargmann orbitalIndex) center).2
  refine (integrable_const
    (Real.sqrt (∫ point, ‖magTrans center (fockBargmann orbitalIndex) point‖ ^ 2))).mono'
    hMeas (Filter.Eventually.of_forall fun threshold => ?_)
  have hCenteredLp := memLp_centered_magTrans (tame_cutIm threshold) orbitalIndex center
  have hFieldLe : ‖F.centeredField η (cutIm threshold) orbitalIndex center‖ ≤
      Real.sqrt (∫ point,
        ‖((cutIm threshold point - cutIm threshold center : ℝ) : ℂ) *
          magTrans center (fockBargmann orbitalIndex) point‖ ^ 2) :=
    (F.norm_field_le_sqrt_braket hη
      (toeplitz_magTrans_lll hη (tame_cutIm threshold) orbitalIndex center)).trans
      (sqrt_braket_bergProj_le hCenteredLp)
  have hIntLe :
      ∫ point,
          ‖((cutIm threshold point - cutIm threshold center : ℝ) : ℂ) *
            magTrans center (fockBargmann orbitalIndex) point‖ ^ 2 ≤
        ∫ point, ‖magTrans center (fockBargmann orbitalIndex) point‖ ^ 2 := by
    refine integral_mono (integrable_sq_norm hCenteredLp) (integrable_sq_norm hPhiLp) fun point => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hAbs := abs_cutIm_sub_le_one threshold point center
    have hNonneg := norm_nonneg (magTrans center (fockBargmann orbitalIndex) point)
    have hMul : |cutIm threshold point - cutIm threshold center| *
        ‖magTrans center (fockBargmann orbitalIndex) point‖ ≤
          ‖magTrans center (fockBargmann orbitalIndex) point‖ := by nlinarith
    have hMulNonneg : 0 ≤ |cutIm threshold point - cutIm threshold center| *
        ‖magTrans center (fockBargmann orbitalIndex) point‖ := by positivity
    nlinarith
  exact hFieldLe.trans (Real.sqrt_le_sqrt hIntLe)

-- The integrated norms of the slot summands for centered half-plane fields are summable.
private lemma summable_integral_norm_cutIm_slot {limit : ℝ} (hLimit : 0 ≤ limit)
    (orbitalIndex : ℕ) (center : ℂ) :
    Summable fun site : Slot =>
      ∫ threshold in Set.Ioc (0 : ℝ) limit,
        ‖braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
          (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) • F.a site‖ := by
  obtain ⟨bound, hBoundPos, hDecay⟩ := cutIm_coeff_decay hη orbitalIndex center
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) limit)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun site => ?_) (((summable_slot_decay center).mul_left bound).mul_left limit)
  have hTermInt : Integrable (fun threshold =>
      braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
        (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) • F.a site)
      (volume.restrict (Set.Ioc (0 : ℝ) limit)) :=
    (F.smulAtomMap site).integrable_comp
      (integrableOn_cutIm_coeff hη limit orbitalIndex center site)
  have hIntLe :
      ∫ threshold in Set.Ioc (0 : ℝ) limit,
          ‖braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
            (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) • F.a site‖ ≤
        ∫ _ in Set.Ioc (0 : ℝ) limit, bound * ((1 + ‖center - site.center‖) ^ 4)⁻¹ := by
    refine integral_mono hTermInt.norm (integrable_const _) fun threshold => ?_
    rw [norm_smul]
    calc
      ‖braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
          (magTrans center (fockBargmann orbitalIndex))) (atomFn η site)‖ * ‖F.a site‖
          ≤ (bound * ((1 + ‖center - site.center‖) ^ 4)⁻¹) * 1 :=
          mul_le_mul (hDecay threshold site) (F.norm_a_le_one site) (norm_nonneg _) (by positivity)
      _ = bound * ((1 + ‖center - site.center‖) ^ 4)⁻¹ := mul_one _
  have hEval :
      (∫ _ in Set.Ioc (0 : ℝ) limit, bound * ((1 + ‖center - site.center‖) ^ 4)⁻¹) =
        limit * (bound * ((1 + ‖center - site.center‖) ^ 4)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hLimit, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  exact hIntLe.trans_eq hEval

-- Integrating the centered half-plane Toeplitz field over `(0, L]` gives the centered clamp field.
private lemma integral_centeredField_cutIm {limit : ℝ} (hLimit : 0 ≤ limit)
    (orbitalIndex : ℕ) (center : ℂ) :
    ∫ threshold in Set.Ioc (0 : ℝ) limit,
        F.centeredField η (cutIm threshold) orbitalIndex center =
      F.centeredField η (clampIm limit) orbitalIndex center := by
  have hTermInt : ∀ site : Slot,
      Integrable (fun threshold =>
        braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
          (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) • F.a site)
        (volume.restrict (Set.Ioc (0 : ℝ) limit)) := fun site =>
    (F.smulAtomMap site).integrable_comp
      (integrableOn_cutIm_coeff hη limit orbitalIndex center site)
  have hSwap := (hasSum_integral_of_summable_integral_norm hTermInt
    (F.summable_integral_norm_cutIm_slot hη hLimit orbitalIndex center)).tsum_eq.symm
  have hFieldEq : ∀ threshold : ℝ,
      F.centeredField η (cutIm threshold) orbitalIndex center =
        ∑' site : Slot,
          braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
            (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) • F.a site :=
    fun _ => rfl
  simp_rw [hFieldEq]
  rw [hSwap]
  have hTermEval : ∀ site : Slot,
      ∫ threshold in Set.Ioc (0 : ℝ) limit,
          braket (toeplitz (fun point => cutIm threshold point - cutIm threshold center)
            (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) • F.a site =
        braket (toeplitz (fun point => clampIm limit point - clampIm limit center)
          (magTrans center (fockBargmann orbitalIndex))) (atomFn η site) • F.a site := by
    intro site
    have hComp := (F.smulAtomMap site).integral_comp_comm
      (integrableOn_cutIm_coeff hη limit orbitalIndex center site)
    simpa only [smulAtomMap_apply, integral_braket_cutIm_Ioc hη hLimit orbitalIndex center site]
      using hComp
  simp_rw [hTermEval]
  rfl

/-- Continuity in the symbol: pointwise convergence of the symbols is enough. -/
theorem tendsto_current (lam : ℝ) (φ : ℂ → ℝ) {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hf : ∀ n, Tame (f n))
    (hg : Tame g) (h : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w))) (z : ℂ) :
    Tendsto (fun n => F.current η lam φ (f n) z) atTop (𝓝 (F.current η lam φ g z)) := by
  simp_rw [F.current_eq_currentMap_add η lam φ _ z]
  have hZero := ((F.currentMap0 η lam φ z).continuous.continuousAt.tendsto).comp
    (F.tendsto_centeredField hη hf hg h 0 z)
  have hOne := ((F.currentMap1 η z).continuous.continuousAt.tendsto).comp
    (F.tendsto_centeredField hη hf hg h 1 z)
  exact hZero.add hOne

/-- The average of the currents of the half planes `{x₂ ≥ b}` over `b ∈ [0, L]` is the current of the
clamp. -/
theorem integral_current_cutIm (lam : ℝ) (φ : ℂ → ℝ) {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    ∫ b in (0 : ℝ)..L, F.current η lam φ (cutIm b) z = F.current η lam φ (clampIm L) z := by
  rw [intervalIntegral.integral_of_le hL]
  have hInt0 := F.integrableOn_centeredField_cutIm hη L 0 z
  have hInt1 := F.integrableOn_centeredField_cutIm hη L 1 z
  simp_rw [F.current_eq_currentMap_add η lam φ _ z]
  rw [integral_add ((F.currentMap0 η lam φ z).integrable_comp hInt0)
      ((F.currentMap1 η z).integrable_comp hInt1),
    (F.currentMap0 η lam φ z).integral_comp_comm hInt0,
    (F.currentMap1 η z).integral_comp_comm hInt1,
    F.integral_centeredField_cutIm hη hL 0 z,
    F.integral_centeredField_cutIm hη hL 1 z]

end SlotFermions

end LaughlinFQHE.Plane
