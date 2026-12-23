/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-! # The resolvent `(1 + G)^{-1}` of the positive generator of a unitary group -/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped InnerProductSpace Topology
open MeasureTheory

/-- The orbit derivative determines the generator value uniquely. -/
private lemma generator_value_unique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H) {vector first second : H}
    (hfirst : HasDerivAt (fun time => unitary time vector) (Complex.I • first) 0)
    (hsecond : HasDerivAt (fun time => unitary time vector) (Complex.I • second) 0) :
    first = second := by
  have hscaled :=
    congrArg (fun value : H => (-Complex.I) • value) (hfirst.unique hsecond)
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using hscaled

/-- Positivity makes a solution of the resolvent equation unique. -/
private lemma resolvent_preimage_unique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (positive : ∀ vector generator : H,
      HasDerivAt (fun time => unitary time vector) (Complex.I • generator) 0 →
        0 ≤ (⟪vector, generator⟫_ℂ).re)
    {input first second : H}
    (hfirst : HasDerivAt (fun time => unitary time first)
      (Complex.I • (input - first)) 0)
    (hsecond : HasDerivAt (fun time => unitary time second)
      (Complex.I • (input - second)) 0) :
    first = second := by
  have hvalue :
      Complex.I • (input - first) - Complex.I • (input - second) =
        Complex.I • (-(first - second)) := by
    module
  have horbit :
      (fun time => unitary time (first - second)) =
        (fun time => unitary time first) - (fun time => unitary time second) := by
    funext time
    simp only [Pi.sub_apply, map_sub]
  have hdifference :
      HasDerivAt (fun time => unitary time (first - second))
        (Complex.I • (-(first - second))) 0 := by
    rw [horbit, ← hvalue]
    exact hfirst.sub hsecond
  have hnonpos : (⟪first - second, first - second⟫_ℂ).re ≤ 0 := by
    have hnonneg := positive (first - second) (-(first - second)) hdifference
    simpa only [inner_neg_right, Complex.neg_re, neg_nonneg] using hnonneg
  have hreal : (⟪first - second, first - second⟫_ℂ).re = 0 :=
    le_antisymm hnonpos (inner_self_nonneg (𝕜 := ℂ))
  have hinner : ⟪first - second, first - second⟫_ℂ = 0 := by
    apply Complex.ext
    · simpa using hreal
    · simp [pow_two, Complex.mul_im]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

/-- Applying a group element preserves a generator pair. -/
private lemma generator_commutes
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (compose : ∀ first second vector,
      unitary (first + second) vector = unitary first (unitary second vector))
    (time : ℝ) {vector generator : H}
    (hderiv : HasDerivAt (fun parameter => unitary parameter vector)
      (Complex.I • generator) 0) :
    HasDerivAt (fun parameter => unitary parameter (unitary time vector))
      (Complex.I • unitary time generator) 0 := by
  let shiftOperator : H →L[ℝ] H :=
    (unitary time).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hmapped :
      HasDerivAt (fun parameter => unitary time (unitary parameter vector))
        (Complex.I • unitary time generator) 0 := by
    have hchain := shiftOperator.hasFDerivAt.comp_hasDerivAt 0 hderiv
    change HasDerivAt (fun parameter => unitary time (unitary parameter vector))
      (unitary time (Complex.I • generator)) 0 at hchain
    simpa only [map_smul] using hchain
  have hcommutes :
      (fun parameter => unitary parameter (unitary time vector)) =
        (fun parameter => unitary time (unitary parameter vector)) := by
    funext parameter
    rw [← compose parameter time vector, ← compose time parameter vector,
      add_comm parameter time]
  rw [hcommutes]
  exact hmapped

/-- Differentiating preservation of the inner product makes the generator symmetric. -/
private lemma generator_symmetric
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (at_zero : ∀ vector, unitary 0 vector = vector)
    {firstVector firstGenerator secondVector secondGenerator : H}
    (hfirst : HasDerivAt (fun time => unitary time firstVector)
      (Complex.I • firstGenerator) 0)
    (hsecond : HasDerivAt (fun time => unitary time secondVector)
      (Complex.I • secondGenerator) 0) :
    ⟪firstGenerator, secondVector⟫_ℂ =
      ⟪firstVector, secondGenerator⟫_ℂ := by
  have hinner := hfirst.inner ℂ hsecond
  have hconstant :
      (fun time : ℝ => ⟪unitary time firstVector, unitary time secondVector⟫_ℂ) =
        (fun _ : ℝ => ⟪firstVector, secondVector⟫_ℂ) := by
    funext time
    exact (unitary time).inner_map_map firstVector secondVector
  have hzero :
      ⟪firstVector, Complex.I • secondGenerator⟫_ℂ +
        ⟪Complex.I • firstGenerator, secondVector⟫_ℂ = 0 := by
    have hconstantDeriv :
        HasDerivAt
          (fun time : ℝ => ⟪unitary time firstVector, unitary time secondVector⟫_ℂ)
          0 0 := by
      rw [hconstant]
      exact hasDerivAt_const 0 _
    simpa only [at_zero] using hinner.unique hconstantDeriv
  have hfactor :
      Complex.I * (⟪firstVector, secondGenerator⟫_ℂ -
        ⟪firstGenerator, secondVector⟫_ℂ) = 0 := by
    calc
      _ = ⟪firstVector, Complex.I • secondGenerator⟫_ℂ +
          ⟪Complex.I • firstGenerator, secondVector⟫_ℂ := by
        simp [inner_smul_right, inner_smul_left, mul_sub, sub_eq_add_neg] <;> ring
      _ = 0 := hzero
  exact
    (sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left Complex.I_ne_zero)).symm

/-- The generator equation forces the resolvent to be symmetric in the inner product. -/
private lemma resolvent_inner_symmetric
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (at_zero : ∀ vector, unitary 0 vector = vector)
    {operator : H →L[ℂ] H}
    (hderiv : ∀ vector, HasDerivAt (fun time => unitary time (operator vector))
      (Complex.I • (vector - operator vector)) 0) :
    ∀ first second, ⟪operator first, second⟫_ℂ =
      ⟪first, operator second⟫_ℂ := by
  intro first second
  have hsym :=
    generator_symmetric unitary at_zero (hderiv first) (hderiv second)
  have hcancel :
      ⟪first, operator second⟫_ℂ - ⟪operator first, operator second⟫_ℂ =
        ⟪operator first, second⟫_ℂ - ⟪operator first, operator second⟫_ℂ := by
    simpa only [inner_sub_left, inner_sub_right] using hsym
  have hresult := congrArg
    (fun value : ℂ => value + ⟪operator first, operator second⟫_ℂ) hcancel
  simpa only [sub_add_cancel] using hresult.symm

/-- The generator equation and positivity imply positivity of the resolvent. -/
private lemma resolvent_nonnegative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (positive : ∀ vector generator : H,
      HasDerivAt (fun time => unitary time vector) (Complex.I • generator) 0 →
        0 ≤ (⟪vector, generator⟫_ℂ).re)
    {operator : H →L[ℂ] H}
    (hderiv : ∀ vector, HasDerivAt (fun time => unitary time (operator vector))
      (Complex.I • (vector - operator vector)) 0) :
    ∀ vector, 0 ≤ (⟪vector, operator vector⟫_ℂ).re := by
  intro vector
  have hpositive :=
    positive (operator vector) (vector - operator vector) (hderiv vector)
  have hself : 0 ≤ (⟪operator vector, operator vector⟫_ℂ).re :=
    inner_self_nonneg (𝕜 := ℂ)
  have hreal :
      (⟪vector, operator vector⟫_ℂ).re =
        (⟪operator vector, vector⟫_ℂ).re := by
    first
    | simpa only [Complex.conj_re] using
        congrArg Complex.re (inner_conj_symm vector (operator vector))
    | simpa only [Complex.conj_re] using
        (congrArg Complex.re (inner_conj_symm vector (operator vector))).symm
  rw [inner_sub_right, Complex.sub_re] at hpositive
  rw [hreal]
  linarith

/-- The generator equation alone implies injectivity of the resolvent. -/
private lemma resolvent_injective
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    {operator : H →L[ℂ] H}
    (hderiv : ∀ vector, HasDerivAt (fun time => unitary time (operator vector))
      (Complex.I • (vector - operator vector)) 0) :
    Function.Injective operator := by
  intro first second hequal
  have hvalues : first - operator first = second - operator second := by
    apply generator_value_unique unitary (hderiv first)
    simpa only [hequal] using hderiv second
  calc
    first = (first - operator first) + operator first :=
      (sub_add_cancel first (operator first)).symm
    _ = (second - operator second) + operator second := by rw [hvalues, hequal]
    _ = second := sub_add_cancel second (operator second)

/-- Every solution of the resolvent equation has norm at most that of its input. -/
private lemma resolvent_preimage_norm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (positive : ∀ vector generator : H,
      HasDerivAt (fun time => unitary time vector) (Complex.I • generator) 0 →
        0 ≤ (⟪vector, generator⟫_ℂ).re)
    {input vector : H}
    (hderiv : HasDerivAt (fun time => unitary time vector)
      (Complex.I • (input - vector)) 0) :
    ‖vector‖ ≤ ‖input‖ := by
  have hpositive := positive vector (input - vector) hderiv
  rw [inner_sub_right, Complex.sub_re] at hpositive
  have hself : (⟪vector, vector⟫_ℂ).re = ‖vector‖ ^ 2 := by
    first
    | exact inner_self_eq_norm_sq (𝕜 := ℂ) vector
    | exact inner_self_eq_norm_sq (𝕜 := ℂ)
  rw [hself] at hpositive
  have hproduct : ‖vector‖ * ‖vector‖ ≤ ‖vector‖ * ‖input‖ := by
    have hupper : (⟪vector, input⟫_ℂ).re ≤ ‖vector‖ * ‖input‖ :=
      re_inner_le_norm (𝕜 := ℂ) vector input
    nlinarith
  by_cases hnorm : 0 < ‖vector‖
  · by_contra hnot
    have hpositiveProduct : 0 < ‖vector‖ * (‖vector‖ - ‖input‖) :=
      mul_pos hnorm (sub_pos.mpr (lt_of_not_ge hnot))
    nlinarith
  · have hzero : ‖vector‖ = 0 :=
      le_antisymm (le_of_not_gt hnorm) (norm_nonneg vector)
    simpa only [hzero] using norm_nonneg input

/-- Adding two resolvent preimages gives a preimage of the sum. -/
private lemma resolvent_preimage_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    {firstInput secondInput firstVector secondVector : H}
    (hfirst : HasDerivAt (fun time => unitary time firstVector)
      (Complex.I • (firstInput - firstVector)) 0)
    (hsecond : HasDerivAt (fun time => unitary time secondVector)
      (Complex.I • (secondInput - secondVector)) 0) :
    HasDerivAt (fun time => unitary time (firstVector + secondVector))
      (Complex.I • ((firstInput + secondInput) - (firstVector + secondVector))) 0 := by
  have horbit :
      (fun time => unitary time (firstVector + secondVector)) =
        (fun time => unitary time firstVector) +
          (fun time => unitary time secondVector) := by
    funext time
    simp only [Pi.add_apply, map_add]
  have hvalue :
      Complex.I • ((firstInput + secondInput) - (firstVector + secondVector)) =
        Complex.I • (firstInput - firstVector) +
          Complex.I • (secondInput - secondVector) := by
    module
  rw [horbit, hvalue]
  exact hfirst.add hsecond

/-- Scaling a resolvent preimage gives a preimage of the scaled input. -/
private lemma resolvent_preimage_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H) (scalar : ℂ)
    {input vector : H}
    (hderiv : HasDerivAt (fun time => unitary time vector)
      (Complex.I • (input - vector)) 0) :
    HasDerivAt (fun time => unitary time (scalar • vector))
      (Complex.I • (scalar • input - scalar • vector)) 0 := by
  have horbit :
      (fun time => unitary time (scalar • vector)) =
        (fun time => scalar • unitary time vector) := by
    funext time
    exact map_smul (unitary time) scalar vector
  have hvalue :
      Complex.I • (scalar • input - scalar • vector) =
        scalar • (Complex.I • (input - vector)) := by
    module
  rw [horbit, hvalue]
  exact hderiv.const_smul scalar

/-- The pointwise resolvent estimate bounds the continuous operator norm. -/
private lemma resolvent_norm_le_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (positive : ∀ vector generator : H,
      HasDerivAt (fun time => unitary time vector) (Complex.I • generator) 0 →
        0 ≤ (⟪vector, generator⟫_ℂ).re)
    {operator : H →L[ℂ] H}
    (hderiv : ∀ vector, HasDerivAt (fun time => unitary time (operator vector))
      (Complex.I • (vector - operator vector)) 0) :
    ‖operator‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro vector
  simpa only [one_mul] using
    resolvent_preimage_norm_le unitary positive (hderiv vector)

/-- Inner-product symmetry identifies the resolvent with its adjoint. -/
private lemma resolvent_self_adjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (at_zero : ∀ vector, unitary 0 vector = vector)
    {operator : H →L[ℂ] H}
    (hderiv : ∀ vector, HasDerivAt (fun time => unitary time (operator vector))
      (Complex.I • (vector - operator vector)) 0) :
    IsSelfAdjoint operator := by
  have hsym := resolvent_inner_symmetric unitary at_zero hderiv
  change ContinuousLinearMap.adjoint operator = operator
  ext vector
  have hzero :
      ⟪ContinuousLinearMap.adjoint operator vector - operator vector,
        ContinuousLinearMap.adjoint operator vector - operator vector⟫_ℂ = 0 := by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hsym, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Unique pointwise solutions assemble into a continuous complex-linear operator. -/
private lemma exists_linear_resolvent_of_solvable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (positive : ∀ vector generator : H,
      HasDerivAt (fun time => unitary time vector) (Complex.I • generator) 0 →
        0 ≤ (⟪vector, generator⟫_ℂ).re)
    (solvable : ∀ input : H, ∃ vector : H,
      HasDerivAt (fun time => unitary time vector)
        (Complex.I • (input - vector)) 0) :
    ∃ operator : H →L[ℂ] H,
      ∀ vector, HasDerivAt (fun time => unitary time (operator vector))
        (Complex.I • (vector - operator vector)) 0 := by
  classical
  choose solution hsolution using solvable
  let linearOperator : H →ₗ[ℂ] H :=
    { toFun := solution
      map_add' := by
        intro first second
        apply resolvent_preimage_unique unitary positive (hsolution (first + second))
        exact resolvent_preimage_add unitary (hsolution first) (hsolution second)
      map_smul' := by
        intro scalar vector
        apply resolvent_preimage_unique unitary positive (hsolution (scalar • vector))
        exact resolvent_preimage_smul unitary scalar (hsolution vector) }
  have hbound : ∀ vector, ‖linearOperator vector‖ ≤ (1 : ℝ) * ‖vector‖ := by
    intro vector
    change ‖solution vector‖ ≤ (1 : ℝ) * ‖vector‖
    simpa only [one_mul] using
      resolvent_preimage_norm_le unitary positive (hsolution vector)
  exact ⟨linearOperator.mkContinuous 1 hbound, hsolution⟩

/-- Exponential damping makes every strongly continuous unitary orbit integrable on a tail. -/
private lemma laplace_orbit_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (strongly_continuous : ∀ vector, Continuous fun time => unitary time vector)
    (vector : H) (lower : ℝ) :
    IntegrableOn (fun time : ℝ => Real.exp (-time) • unitary time vector)
      (Set.Ioi lower) := by
  have hcontinuous :
      Continuous (fun time : ℝ => Real.exp (-time) • unitary time vector) :=
    (Real.continuous_exp.comp continuous_id.neg).smul (strongly_continuous vector)
  have hmajorant :
      Integrable (fun time : ℝ => Real.exp (-time) * ‖vector‖)
        (volume.restrict (Set.Ioi lower)) :=
    (integrableOn_exp_neg_Ioi lower).mul_const ‖vector‖
  refine hmajorant.mono' hcontinuous.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun time => by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- The one-sided Laplace integral is bounded by the norm of its input. -/
private lemma laplace_orbit_norm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H) (vector : H) :
    ‖∫ time in Set.Ioi (0 : ℝ), Real.exp (-time) • unitary time vector‖ ≤
      ‖vector‖ := by
  calc
    _ ≤ ∫ time in Set.Ioi (0 : ℝ),
        ‖Real.exp (-time) • unitary time vector‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ time in Set.Ioi (0 : ℝ), Real.exp (-time) * ‖vector‖ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun time => by
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ = ‖vector‖ := by
      rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

/-- Translating a half-line integral translates its lower endpoint. -/
private lemma integral_Ioi_translate
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (integrand : ℝ → H) (shift : ℝ) :
    (∫ time in Set.Ioi (0 : ℝ), integrand (time + shift)) =
      ∫ time in Set.Ioi shift, integrand time := by
  calc
    _ = ∫ time : ℝ,
        (Set.Ioi (0 : ℝ)).indicator
          (fun parameter => integrand (parameter + shift)) time :=
      (integral_indicator measurableSet_Ioi).symm
    _ = ∫ time : ℝ, (Set.Ioi shift).indicator integrand (time + shift) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun time => by
        change (Set.Ioi (0 : ℝ)).indicator
            (fun parameter => integrand (parameter + shift)) time =
          (Set.Ioi shift).indicator integrand (time + shift)
        have hmem :
            time + shift ∈ Set.Ioi shift ↔ time ∈ Set.Ioi (0 : ℝ) := by
          simp only [Set.mem_Ioi]
          constructor <;> intro htime <;> linarith
        by_cases htime : time ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem htime, Set.indicator_of_mem (hmem.mpr htime)]
        · rw [Set.indicator_of_notMem htime,
            Set.indicator_of_notMem (fun h => htime (hmem.mp h))]
    _ = ∫ time : ℝ, (Set.Ioi shift).indicator integrand time :=
      integral_add_right_eq_self _ shift
    _ = _ := integral_indicator measurableSet_Ioi

/-- A Laplace tail differs from the initial tail by an interval integral. -/
private lemma laplace_orbit_tail_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (strongly_continuous : ∀ vector, Continuous fun time => unitary time vector)
    (vector : H) (upper : ℝ) :
    (∫ time in Set.Ioi upper, Real.exp (-time) • unitary time vector) =
      (∫ time in Set.Ioi (0 : ℝ), Real.exp (-time) • unitary time vector) -
        ∫ time in (0 : ℝ)..upper, Real.exp (-time) • unitary time vector := by
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi'
    (laplace_orbit_integrable unitary strongly_continuous vector 0)
    (laplace_orbit_integrable unitary strongly_continuous vector upper)
  apply eq_sub_iff_add_eq.mpr
  rw [← hsplit]
  abel

/-- The derivative of the Laplace tail at zero is minus its input. -/
private lemma laplace_orbit_tail_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (at_zero : ∀ vector, unitary 0 vector = vector)
    (strongly_continuous : ∀ vector, Continuous fun time => unitary time vector)
    (vector : H) :
    HasDerivAt
      (fun lower : ℝ =>
        ∫ time in Set.Ioi lower, Real.exp (-time) • unitary time vector)
      (-vector) 0 := by
  let integrand : ℝ → H := fun time => Real.exp (-time) • unitary time vector
  have hcontinuous : Continuous integrand :=
    (Real.continuous_exp.comp continuous_id.neg).smul (strongly_continuous vector)
  have hmeas : StronglyMeasurableAtFilter integrand (𝓝 (0 : ℝ)) :=
    hcontinuous.stronglyMeasurableAtFilter volume (𝓝 (0 : ℝ))
  have hprimitive :
      HasDerivAt (fun upper : ℝ => ∫ time in (0 : ℝ)..upper, integrand time)
        vector 0 := by
    simpa only [integrand, neg_zero, Real.exp_zero, at_zero, one_smul] using
      (intervalIntegral.integral_hasDerivAt_right
        (hcontinuous.intervalIntegrable 0 0) hmeas hcontinuous.continuousAt)
  have htail :
      HasDerivAt
        (fun upper : ℝ =>
          (∫ time in Set.Ioi (0 : ℝ), integrand time) -
            ∫ time in (0 : ℝ)..upper, integrand time)
        (-vector) 0 := by
    have hdifference := (hasDerivAt_const (0 : ℝ)
      (∫ time in Set.Ioi (0 : ℝ), integrand time)).sub hprimitive
    change HasDerivAt
      (fun upper : ℝ => (∫ time in Set.Ioi (0 : ℝ), integrand time) -
        ∫ time in (0 : ℝ)..upper, integrand time) _ 0 at hdifference
    simpa only [zero_sub] using hdifference
  convert htail using 1
  funext upper
  exact laplace_orbit_tail_eq unitary strongly_continuous vector upper

/-- Acting on a Laplace integral shifts the tail and multiplies it by an exponential. -/
private lemma laplace_orbit_shift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (compose : ∀ first second vector,
      unitary (first + second) vector = unitary first (unitary second vector))
    (strongly_continuous : ∀ vector, Continuous fun time => unitary time vector)
    (vector : H) (shift : ℝ) :
    unitary shift (∫ time in Set.Ioi (0 : ℝ), Real.exp (-time) • unitary time vector) =
      Real.exp shift •
        (∫ time in Set.Ioi shift, Real.exp (-time) • unitary time vector) := by
  let shiftOperator : H →L[ℝ] H :=
    (unitary shift).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let integrand : ℝ → H := fun time => Real.exp (-time) • unitary time vector
  change shiftOperator (∫ time in Set.Ioi (0 : ℝ), integrand time) =
    Real.exp shift • (∫ time in Set.Ioi shift, integrand time)
  calc
    _ = ∫ time in Set.Ioi (0 : ℝ), shiftOperator (integrand time) :=
      (shiftOperator.integral_comp_comm
        (laplace_orbit_integrable unitary strongly_continuous vector 0)).symm
    _ = ∫ time in Set.Ioi (0 : ℝ), Real.exp shift • integrand (time + shift) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun time => by
        have hexp : Real.exp shift * Real.exp (-(time + shift)) = Real.exp (-time) := by
          rw [← Real.exp_add]
          congr 1
          ring
        dsimp only [integrand]
        rw [map_smul, smul_smul, hexp]
        change Real.exp (-time) • unitary shift (unitary time vector) =
          Real.exp (-time) • unitary (time + shift) vector
        rw [← compose shift time vector, add_comm shift time]
    _ = Real.exp shift •
        (∫ time in Set.Ioi (0 : ℝ), integrand (time + shift)) :=
      integral_smul _ _
    _ = _ := by rw [integral_Ioi_translate]

/-- The Laplace integral lies in the generator domain with the expected derivative. -/
private lemma laplace_orbit_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (at_zero : ∀ vector, unitary 0 vector = vector)
    (compose : ∀ first second vector,
      unitary (first + second) vector = unitary first (unitary second vector))
    (strongly_continuous : ∀ vector, Continuous fun time => unitary time vector)
    (vector : H) :
    HasDerivAt
      (fun shift => unitary shift
        (∫ time in Set.Ioi (0 : ℝ), Real.exp (-time) • unitary time vector))
      ((∫ time in Set.Ioi (0 : ℝ), Real.exp (-time) • unitary time vector) - vector)
      0 := by
  have hexp : HasDerivAt Real.exp (1 : ℝ) 0 := by
    simpa using Real.hasDerivAt_exp (0 : ℝ)
  have htail :=
    laplace_orbit_tail_hasDerivAt unitary at_zero strongly_continuous vector
  have hmodel :
      HasDerivAt
        (fun upper : ℝ => Real.exp upper •
          (∫ time in Set.Ioi upper, Real.exp (-time) • unitary time vector))
        ((∫ time in Set.Ioi (0 : ℝ), Real.exp (-time) • unitary time vector) - vector)
        0 := by
    have hproduct := hexp.smul htail
    change HasDerivAt
      (fun upper : ℝ => Real.exp upper •
        (∫ time in Set.Ioi upper, Real.exp (-time) • unitary time vector))
      _ 0 at hproduct
    simpa only [Real.exp_zero, one_smul, sub_eq_add_neg, add_comm] using hproduct
  convert hmodel using 1
  funext shift
  exact laplace_orbit_shift unitary compose strongly_continuous vector shift

/-- The Laplace integrals assemble into a contractive continuous complex-linear operator. -/
private lemma exists_laplace_operator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (at_zero : ∀ vector, unitary 0 vector = vector)
    (compose : ∀ first second vector,
      unitary (first + second) vector = unitary first (unitary second vector))
    (strongly_continuous : ∀ vector, Continuous fun time => unitary time vector) :
    ∃ operator : H →L[ℂ] H, ‖operator‖ ≤ 1 ∧
      ∀ vector, HasDerivAt (fun time => unitary time (operator vector))
        (operator vector - vector) 0 := by
  let linearOperator : H →ₗ[ℂ] H :=
    { toFun := fun vector =>
        ∫ time in Set.Ioi (0 : ℝ), Real.exp (-time) • unitary time vector
      map_add' := by
        intro first second
        simp_rw [map_add, smul_add]
        exact integral_add
          (laplace_orbit_integrable unitary strongly_continuous first 0)
          (laplace_orbit_integrable unitary strongly_continuous second 0)
      map_smul' := by
        intro scalar vector
        have horbit :
            (fun time : ℝ => Real.exp (-time) • unitary time (scalar • vector)) =
              (fun time : ℝ => scalar • (Real.exp (-time) • unitary time vector)) := by
          funext time
          rw [map_smul, smul_comm]
        change (∫ time in Set.Ioi (0 : ℝ),
          Real.exp (-time) • unitary time (scalar • vector)) =
            scalar • (∫ time in Set.Ioi (0 : ℝ),
              Real.exp (-time) • unitary time vector)
        rw [horbit, integral_smul] }
  have hbound : ∀ vector, ‖linearOperator vector‖ ≤ (1 : ℝ) * ‖vector‖ := by
    intro vector
    change ‖∫ time in Set.Ioi (0 : ℝ),
      Real.exp (-time) • unitary time vector‖ ≤ (1 : ℝ) * ‖vector‖
    simpa only [one_mul] using laplace_orbit_norm_le unitary vector
  refine ⟨linearOperator.mkContinuous 1 hbound, ?_, ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one hbound
  · intro vector
    exact laplace_orbit_hasDerivAt unitary at_zero compose strongly_continuous vector

/-- Preservation of the orbit norm gives the real quadratic identity for a Laplace preimage. -/
private lemma laplace_inner_re
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (at_zero : ∀ vector, unitary 0 vector = vector)
    {input vector : H}
    (hderiv : HasDerivAt (fun time => unitary time vector) (vector - input) 0) :
    (⟪vector, input⟫_ℂ).re = ‖vector‖ ^ 2 := by
  have hinner := hderiv.inner ℂ hderiv
  have hconstant :
      (fun time : ℝ => ⟪unitary time vector, unitary time vector⟫_ℂ) =
        (fun _ : ℝ => ⟪vector, vector⟫_ℂ) := by
    funext time
    exact (unitary time).inner_map_map vector vector
  have hzero : ⟪vector, vector - input⟫_ℂ + ⟪vector - input, vector⟫_ℂ = 0 := by
    have hconstantDeriv :
        HasDerivAt (fun time : ℝ => ⟪unitary time vector, unitary time vector⟫_ℂ)
          0 0 := by
      rw [hconstant]
      exact hasDerivAt_const 0 _
    simpa only [at_zero] using hinner.unique hconstantDeriv
  have hreal : (⟪input, vector⟫_ℂ).re = (⟪vector, input⟫_ℂ).re := by
    have hconj := congrArg Complex.re (inner_conj_symm input vector)
    simp only [Complex.conj_re] at hconj
    linarith
  have hself : (⟪vector, vector⟫_ℂ).re = ‖vector‖ ^ 2 := by
    first
    | exact inner_self_eq_norm_sq (𝕜 := ℂ) vector
    | exact inner_self_eq_norm_sq (𝕜 := ℂ)
  have hrealzero := congrArg Complex.re hzero
  simp only [inner_sub_right, inner_sub_left, Complex.add_re, Complex.sub_re,
    Complex.zero_re, hreal, hself] at hrealzero
  linarith

/-- Positivity of the generator fixes the sign of the Laplace quadratic form's imaginary part. -/
private lemma laplace_inner_im_nonnegative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (positive : ∀ vector generator : H,
      HasDerivAt (fun time => unitary time vector) (Complex.I • generator) 0 →
        0 ≤ (⟪vector, generator⟫_ℂ).re)
    {input vector : H}
    (hderiv : HasDerivAt (fun time => unitary time vector) (vector - input) 0) :
    0 ≤ (⟪input, vector⟫_ℂ).im := by
  have hgenerator :
      HasDerivAt (fun time => unitary time vector)
        (Complex.I • (Complex.I • (input - vector))) 0 := by
    simpa only [smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub] using hderiv
  have hpositive := positive vector (Complex.I • (input - vector)) hgenerator
  have hself : (⟪vector, vector⟫_ℂ).im = 0 := by
    have hconj := congrArg Complex.im (inner_conj_symm vector vector)
    simp only [Complex.conj_im] at hconj
    linarith
  have hcross : (⟪vector, input⟫_ℂ).im + (⟪input, vector⟫_ℂ).im = 0 := by
    have hconj := congrArg Complex.im (inner_conj_symm input vector)
    simp only [Complex.conj_im] at hconj
    linarith
  simp only [inner_smul_right, inner_sub_right, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, Complex.sub_im, hself,
    sub_zero] at hpositive
  linarith

/-- The scalar used to rotate the Laplace equation into a contraction equation. -/
private noncomputable def laplace_rotation_coefficient : ℂ :=
  ⟨1 / 2, -(1 / 2)⟩

/-- The real Laplace identity gives an exact formula for the rotated operator's norm. -/
private lemma rotated_laplace_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (laplace : H →L[ℂ] H)
    (real_identity : ∀ vector, (⟪laplace vector, vector⟫_ℂ).re = ‖laplace vector‖ ^ 2)
    (vector : H) :
    ‖laplace_rotation_coefficient • vector + Complex.I • laplace vector‖ ^ 2 =
      ‖vector‖ ^ 2 / 2 - (⟪vector, laplace vector⟫_ℂ).im := by
  have hreal : (⟪vector, laplace vector⟫_ℂ).re = ‖laplace vector‖ ^ 2 := by
    have hconj := congrArg Complex.re (inner_conj_symm vector (laplace vector))
    simp only [Complex.conj_re] at hconj
    linarith [real_identity vector]
  have hcross :
      (⟪laplace vector, vector⟫_ℂ).im =
        -(⟪vector, laplace vector⟫_ℂ).im := by
    have hconj := congrArg Complex.im (inner_conj_symm vector (laplace vector))
    simp only [Complex.conj_im] at hconj
    linarith
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  norm_num [laplace_rotation_coefficient, hreal, real_identity, hcross,
    inner_self_eq_norm_sq] <;>
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- The imaginary Laplace inequality makes the rotated operator a strict contraction. -/
private lemma rotated_laplace_contraction_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (laplace : H →L[ℂ] H)
    (real_identity : ∀ vector, (⟪laplace vector, vector⟫_ℂ).re = ‖laplace vector‖ ^ 2)
    (imag_nonnegative : ∀ vector, 0 ≤ (⟪vector, laplace vector⟫_ℂ).im)
    (vector : H) :
    ‖laplace_rotation_coefficient • vector + Complex.I • laplace vector‖ ≤
      (3 / 4 : ℝ) * ‖vector‖ := by
  have hidentity := rotated_laplace_norm_sq laplace real_identity vector
  have hsquare :
      ‖laplace_rotation_coefficient • vector + Complex.I • laplace vector‖ ^ 2 ≤
        ((3 / 4 : ℝ) * ‖vector‖) ^ 2 := by
    nlinarith [imag_nonnegative vector, sq_nonneg ‖vector‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsquare

/-- The rotated resolvent equation factors as the identity minus the contraction. -/
private lemma rotated_laplace_factor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (laplace : H →L[ℂ] H) (vector : H) :
    vector - (laplace_rotation_coefficient • vector + Complex.I • laplace vector) =
      laplace_rotation_coefficient •
        (Complex.I • vector + (1 - Complex.I) • laplace vector) := by
  have hfirst :
      laplace_rotation_coefficient * Complex.I = 1 - laplace_rotation_coefficient := by
    apply Complex.ext <;>
      norm_num [laplace_rotation_coefficient, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im]
  have hsecond :
      laplace_rotation_coefficient * (1 - Complex.I) = -Complex.I := by
    apply Complex.ext <;>
      norm_num [laplace_rotation_coefficient, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im]
  simp only [smul_add, smul_smul, hfirst, hsecond]
  module

/-- The Laplace quadratic identities make the rotated bounded operator surjective. -/
private lemma rotated_laplace_surjective
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (laplace : H →L[ℂ] H)
    (real_identity : ∀ vector, (⟪laplace vector, vector⟫_ℂ).re = ‖laplace vector‖ ^ 2)
    (imag_nonnegative : ∀ vector, 0 ≤ (⟪vector, laplace vector⟫_ℂ).im) :
    Function.Surjective
      (fun vector : H => Complex.I • vector + (1 - Complex.I) • laplace vector) := by
  let contraction : H →L[ℂ] H :=
    laplace_rotation_coefficient • ContinuousLinearMap.id ℂ H + Complex.I • laplace
  have hnorm : ‖contraction‖ ≤ (3 / 4 : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro vector
    exact rotated_laplace_contraction_bound laplace real_identity imag_nonnegative vector
  have hunit : IsUnit (1 - contraction) :=
    isUnit_one_sub_of_norm_lt_one (lt_of_le_of_lt hnorm (by norm_num))
  intro input
  let source : H :=
    (↑(hunit.unit⁻¹) : H →L[ℂ] H) (laplace_rotation_coefficient • input)
  have hsource :
      (1 - contraction) source = laplace_rotation_coefficient • input := by
    change ((1 - contraction) * (↑(hunit.unit⁻¹) : H →L[ℂ] H))
      (laplace_rotation_coefficient • input) = _
    exact congrArg
      (fun operator : H →L[ℂ] H => operator (laplace_rotation_coefficient • input))
      hunit.mul_val_inv
  have hscaled :
      laplace_rotation_coefficient •
          (Complex.I • source + (1 - Complex.I) • laplace source) =
        laplace_rotation_coefficient • input := by
    rw [← rotated_laplace_factor laplace source]
    exact hsource
  refine ⟨source, ?_⟩
  have hinverse : (1 + Complex.I) * laplace_rotation_coefficient = 1 := by
    apply Complex.ext <;>
      norm_num [laplace_rotation_coefficient, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im]
  have hcancel := congrArg (fun vector : H => (1 + Complex.I) • vector) hscaled
  simpa only [smul_smul, hinverse, one_smul] using hcancel

/-- The remaining analytic step is pointwise solvability of the resolvent equation. -/
private lemma exists_resolvent_preimage
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (at_zero : ∀ vector, unitary 0 vector = vector)
    (compose : ∀ first second vector,
      unitary (first + second) vector = unitary first (unitary second vector))
    (strongly_continuous : ∀ vector, Continuous fun time => unitary time vector)
    (positive : ∀ vector generator : H,
      HasDerivAt (fun time => unitary time vector) (Complex.I • generator) 0 →
        0 ≤ (⟪vector, generator⟫_ℂ).re) :
    ∀ input : H, ∃ vector : H,
      HasDerivAt (fun time => unitary time vector)
        (Complex.I • (input - vector)) 0 := by
  intro input
  obtain ⟨laplace, _hlaplace_norm, hlaplace_deriv⟩ :=
    exists_laplace_operator unitary at_zero compose strongly_continuous
  have hreal : ∀ vector, (⟪laplace vector, vector⟫_ℂ).re = ‖laplace vector‖ ^ 2 := by
    intro vector
    exact laplace_inner_re unitary at_zero (hlaplace_deriv vector)
  have himag : ∀ vector, 0 ≤ (⟪vector, laplace vector⟫_ℂ).im := by
    intro vector
    exact laplace_inner_im_nonnegative unitary positive (hlaplace_deriv vector)
  obtain ⟨source, hsource⟩ := rotated_laplace_surjective laplace hreal himag input
  refine ⟨laplace source, ?_⟩
  have hvalue :
      Complex.I • (input - laplace source) = laplace source - source := by
    rw [← hsource]
    simp only [smul_sub, smul_add, smul_smul, mul_sub, mul_one, Complex.I_mul_I]
    module
  rw [hvalue]
  exact hlaplace_deriv source

/-- The remaining analytic construction supplies a contractive self-adjoint right inverse. -/
private lemma exists_resolvent_core
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (unitary : ℝ → H ≃ₗᵢ[ℂ] H)
    (at_zero : ∀ vector, unitary 0 vector = vector)
    (compose : ∀ first second vector,
      unitary (first + second) vector = unitary first (unitary second vector))
    (strongly_continuous : ∀ vector, Continuous fun time => unitary time vector)
    (positive : ∀ vector generator : H,
      HasDerivAt (fun time => unitary time vector) (Complex.I • generator) 0 →
        0 ≤ (⟪vector, generator⟫_ℂ).re) :
    ∃ operator : H →L[ℂ] H, IsSelfAdjoint operator ∧ ‖operator‖ ≤ 1 ∧
      ∀ vector, HasDerivAt (fun time => unitary time (operator vector))
        (Complex.I • (vector - operator vector)) 0 := by
  obtain ⟨operator, hderiv⟩ :=
    exists_linear_resolvent_of_solvable unitary positive
      (exists_resolvent_preimage unitary at_zero compose strongly_continuous positive)
  exact ⟨operator, resolvent_self_adjoint unitary at_zero hderiv,
    resolvent_norm_le_one unitary positive hderiv, hderiv⟩

/-- Let `U_t = e^{itG}` be a strongly continuous unitary group whose generator is positive as a
quadratic form. Then `R = (1 + G)^{-1}` is a bounded self-adjoint operator with `0 ≤ R ≤ 1`, it is
injective, commutes with `U`, maps into the domain of `G` with `G R ξ = ξ - R ξ`, and
`R (ξ + G ξ) = ξ` on the domain. The relation `ζ = G ξ` is written as
`HasDerivAt (fun t => U t ξ) (i ζ) 0`. -/
theorem exists_resolvent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : ℝ → H ≃ₗᵢ[ℂ] H) (h0 : ∀ ξ, U 0 ξ = ξ)
    (hadd : ∀ s t ξ, U (s + t) ξ = U s (U t ξ)) (hcont : ∀ ξ, Continuous fun t => U t ξ)
    (hpos : ∀ ξ ζ : H, HasDerivAt (fun t => U t ξ) (Complex.I • ζ) 0 → 0 ≤ (⟪ξ, ζ⟫_ℂ).re) :
    ∃ R : H →L[ℂ] H, IsSelfAdjoint R ∧ (∀ ξ, 0 ≤ (⟪ξ, R ξ⟫_ℂ).re) ∧ ‖R‖ ≤ 1 ∧
      Function.Injective R ∧ (∀ t ξ, U t (R ξ) = R (U t ξ)) ∧
      (∀ ξ, HasDerivAt (fun t => U t (R ξ)) (Complex.I • (ξ - R ξ)) 0) ∧
      ∀ ξ ζ : H, HasDerivAt (fun t => U t ξ) (Complex.I • ζ) 0 → R (ξ + ζ) = ξ := by
  obtain ⟨resolvent, hself, hnorm, hderiv⟩ :=
    exists_resolvent_core U h0 hadd hcont hpos
  refine ⟨resolvent, hself, resolvent_nonnegative U hpos hderiv, hnorm,
    resolvent_injective U hderiv, ?_, hderiv, ?_⟩
  · intro time vector
    apply resolvent_preimage_unique U hpos (input := U time vector)
    · simpa only [map_sub] using generator_commutes U hadd time (hderiv vector)
    · exact hderiv _
  · intro vector generator hgenerator
    apply resolvent_preimage_unique U hpos (input := vector + generator)
    · exact hderiv _
    · simpa only [add_sub_cancel_left] using hgenerator

end LaughlinFQHE.Abstract
