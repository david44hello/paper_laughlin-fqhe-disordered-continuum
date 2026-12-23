/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-! # The propagator of a time-dependent self-adjoint generator in a C*-algebra -/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped NNReal

/-- The evolution equation makes the derivative of `solution * star solution` vanish. -/
private lemma propagator_mul_star_hasDerivAt_zero {𝔅 : Type*} [CStarAlgebra 𝔅]
    {generator solution : ℝ → 𝔅}
    (hselfAdjoint : ∀ time, IsSelfAdjoint (generator time))
    (hderivative : ∀ time,
      HasDerivAt solution (Complex.I • (solution time * generator time)) time)
    (time : ℝ) :
    HasDerivAt (fun parameter => solution parameter * star (solution parameter)) 0 time := by
  have hgenerator : star (generator time) = generator time := hselfAdjoint time
  simpa [star_smul, star_mul, hgenerator, mul_assoc, smul_mul_assoc, mul_smul_comm]
    using! (hderivative time).mul (hderivative time).star

/-- A solution initially equal to one satisfies the right-unitary identity everywhere. -/
private lemma propagator_mul_star_eq_one {𝔅 : Type*} [CStarAlgebra 𝔅]
    {generator solution : ℝ → 𝔅}
    (hselfAdjoint : ∀ time, IsSelfAdjoint (generator time))
    (hinitial : solution 0 = 1)
    (hderivative : ∀ time,
      HasDerivAt solution (Complex.I • (solution time * generator time)) time)
    (time : ℝ) :
    solution time * star (solution time) = 1 := by
  have hproduct : ∀ parameter : ℝ,
      HasDerivAt (fun argument => solution argument * star (solution argument)) 0 parameter :=
    fun parameter =>
      propagator_mul_star_hasDerivAt_zero hselfAdjoint hderivative parameter
  have hconstant :
      solution time * star (solution time) = solution 0 * star (solution 0) :=
    is_const_of_deriv_eq_zero
      (fun parameter => (hproduct parameter).differentiableAt)
      (fun parameter => (hproduct parameter).deriv) time 0
  simpa [hinitial] using hconstant

/-- The opposite product satisfies the commutator evolution equation. -/
private lemma propagator_star_mul_hasDerivAt {𝔅 : Type*} [CStarAlgebra 𝔅]
    {generator solution : ℝ → 𝔅}
    (hselfAdjoint : ∀ time, IsSelfAdjoint (generator time))
    (hderivative : ∀ time,
      HasDerivAt solution (Complex.I • (solution time * generator time)) time)
    (time : ℝ) :
    HasDerivAt (fun parameter => star (solution parameter) * solution parameter)
      (Complex.I •
        ((star (solution time) * solution time) * generator time -
          generator time * (star (solution time) * solution time))) time := by
  have hgenerator : star (generator time) = generator time := hselfAdjoint time
  simpa [star_smul, star_mul, hgenerator, mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, sub_eq_add_neg, add_comm]
    using! (hderivative time).star.mul (hderivative time)

/-- A bounded generator gives a uniform Lipschitz bound for its commutator field. -/
private lemma propagator_commutator_lipschitzOnWith {𝔅 : Type*} [CStarAlgebra 𝔅]
    (element : 𝔅) (bound : ℝ≥0) (hbound : ‖element‖ ≤ (bound : ℝ)) :
    LipschitzOnWith (2 * bound)
      (fun value : 𝔅 => Complex.I • (value * element - element * value))
      Set.univ := by
  apply LipschitzOnWith.of_dist_le_mul
  intro first _ second _
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  have halgebra :
      (first * element - element * first) - (second * element - element * second) =
        (first - second) * element - element * (first - second) := by
    noncomm_ring
  rw [halgebra]
  calc
    ‖(first - second) * element - element * (first - second)‖
        ≤ ‖(first - second) * element‖ + ‖element * (first - second)‖ :=
      norm_sub_le _ _
    _ ≤ ‖first - second‖ * ‖element‖ + ‖element‖ * ‖first - second‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖first - second‖ * (bound : ℝ) + (bound : ℝ) * ‖first - second‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
    _ = (↑(2 * bound) : ℝ) * ‖first - second‖ := by
      push_cast
      ring

/-- ODE uniqueness gives the left-unitary identity on an interval with bounded generator. -/
private lemma propagator_star_mul_eq_one_on {𝔅 : Type*} [CStarAlgebra 𝔅]
    {generator solution : ℝ → 𝔅}
    (hselfAdjoint : ∀ time, IsSelfAdjoint (generator time))
    (hinitial : solution 0 = 1)
    (hderivative : ∀ time,
      HasDerivAt solution (Complex.I • (solution time * generator time)) time)
    (lower upper : ℝ) (hzero : (0 : ℝ) ∈ Set.Ioo lower upper)
    (bound : ℝ≥0)
    (hbound : ∀ time ∈ Set.Ioo lower upper, ‖generator time‖ ≤ (bound : ℝ)) :
    Set.EqOn (fun time => star (solution time) * solution time)
      (fun _ => (1 : 𝔅)) (Set.Icc lower upper) := by
  let vectorField : ℝ → 𝔅 → 𝔅 :=
    fun time value => Complex.I • (value * generator time - generator time * value)
  have hproduct : ∀ time,
      HasDerivAt (fun parameter => star (solution parameter) * solution parameter)
        (vectorField time (star (solution time) * solution time)) time :=
    fun time => propagator_star_mul_hasDerivAt hselfAdjoint hderivative time
  have hproductContinuous : Continuous (fun time => star (solution time) * solution time) :=
    continuous_iff_continuousAt.mpr (fun time => (hproduct time).continuousAt)
  refine ODE_solution_unique_of_mem_Icc
    (v := vectorField) (s := fun _ => Set.univ) (K := 2 * bound)
    (fun time htime =>
      propagator_commutator_lipschitzOnWith (generator time) bound (hbound time htime))
    hzero hproductContinuous.continuousOn (fun time _ => hproduct time)
    (fun _ _ => Set.mem_univ _) continuous_const.continuousOn ?_
    (fun _ _ => Set.mem_univ _) ?_
  · intro time _
    simpa [vectorField] using! (hasDerivAt_const time (1 : 𝔅))
  · simp [hinitial]

/-- Compactness supplies the bounds needed to obtain the left-unitary identity everywhere. -/
private lemma propagator_star_mul_eq_one {𝔅 : Type*} [CStarAlgebra 𝔅]
    {generator solution : ℝ → 𝔅}
    (hcontinuous : Continuous generator)
    (hselfAdjoint : ∀ time, IsSelfAdjoint (generator time))
    (hinitial : solution 0 = 1)
    (hderivative : ∀ time,
      HasDerivAt solution (Complex.I • (solution time * generator time)) time)
    (time : ℝ) :
    star (solution time) * solution time = 1 := by
  let radius : ℝ := |time| + 1
  have hradius : 0 < radius := by
    dsimp [radius]
    positivity
  obtain ⟨bound, hbound⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-radius) radius)).exists_bound_of_continuousOn
      hcontinuous.continuousOn
  let nonnegativeBound : ℝ≥0 := ⟨max (bound : ℝ) 0, le_max_right _ _⟩
  have hbound' : ∀ parameter ∈ Set.Ioo (-radius) radius,
      ‖generator parameter‖ ≤ (nonnegativeBound : ℝ) := by
    intro parameter hparameter
    exact (hbound parameter ⟨le_of_lt hparameter.1, le_of_lt hparameter.2⟩).trans
      (le_max_left (bound : ℝ) 0)
  have hzero : (0 : ℝ) ∈ Set.Ioo (-radius) radius := by
    constructor <;> linarith
  have htime : time ∈ Set.Icc (-radius) radius := by
    have hlower := neg_abs_le time
    have hupper := le_abs_self time
    constructor <;> dsimp [radius] <;> linarith
  exact (propagator_star_mul_eq_one_on hselfAdjoint hinitial hderivative
    (-radius) radius hzero nonnegativeBound hbound') htime

/-- Right multiplication gives a Lipschitz vector field in any complex normed algebra. -/
private lemma propagator_right_lipschitzOnWith {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType]
    (element : AlgebraType) (bound : ℝ≥0) (hbound : ‖element‖ ≤ (bound : ℝ)) :
    LipschitzOnWith bound
      (fun value : AlgebraType => Complex.I • (value * element)) Set.univ := by
  apply LipschitzOnWith.of_dist_le_mul
  intro first _ second _
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_I, one_mul,
    ← sub_mul]
  calc
    ‖(first - second) * element‖ ≤ ‖first - second‖ * ‖element‖ := norm_mul_le _ _
    _ ≤ ‖first - second‖ * (bound : ℝ) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = (bound : ℝ) * ‖first - second‖ := mul_comm _ _

/-- A continuous generator is bounded on an interval containing zero and any given time. -/
private lemma propagator_bounded_interval {ValueType : Type*} [NormedAddCommGroup ValueType]
    {generator : ℝ → ValueType} (hcontinuous : Continuous generator) (time : ℝ) :
    ∃ lower upper : ℝ, (0 : ℝ) ∈ Set.Ioo lower upper ∧
      time ∈ Set.Icc lower upper ∧
      ∃ bound : ℝ≥0,
        ∀ parameter ∈ Set.Ioo lower upper, ‖generator parameter‖ ≤ (bound : ℝ) := by
  let radius : ℝ := |time| + 1
  have hradius : 0 < radius := by
    dsimp [radius]
    positivity
  obtain ⟨bound, hbound⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-radius) radius)).exists_bound_of_continuousOn
      hcontinuous.continuousOn
  let nonnegativeBound : ℝ≥0 := ⟨max (bound : ℝ) 0, le_max_right _ _⟩
  refine ⟨-radius, radius, ?_, ?_, nonnegativeBound, ?_⟩
  · constructor <;> linarith
  · have hlower := neg_abs_le time
    have hupper := le_abs_self time
    constructor <;> dsimp [radius] <;> linarith
  · intro parameter hparameter
    exact (hbound parameter ⟨le_of_lt hparameter.1, le_of_lt hparameter.2⟩).trans
      (le_max_left (bound : ℝ) 0)

/-- Solutions with the same initial value agree on any interval with bounded generator. -/
private lemma propagator_solution_unique_on {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType]
    {generator firstSolution secondSolution : ℝ → AlgebraType}
    (hfirst : ∀ time, HasDerivAt firstSolution
      (Complex.I • (firstSolution time * generator time)) time)
    (hsecond : ∀ time, HasDerivAt secondSolution
      (Complex.I • (secondSolution time * generator time)) time)
    (hinitial : firstSolution 0 = secondSolution 0)
    (lower upper : ℝ) (hzero : (0 : ℝ) ∈ Set.Ioo lower upper)
    (bound : ℝ≥0)
    (hbound : ∀ time ∈ Set.Ioo lower upper, ‖generator time‖ ≤ (bound : ℝ)) :
    Set.EqOn firstSolution secondSolution (Set.Icc lower upper) := by
  exact ODE_solution_unique_of_mem_Icc
    (v := fun time value => Complex.I • (value * generator time))
    (s := fun _ => Set.univ) (K := bound)
    (fun time htime =>
      propagator_right_lipschitzOnWith (generator time) bound (hbound time htime))
    hzero
    (continuous_iff_continuousAt.mpr (fun time => (hfirst time).continuousAt)).continuousOn
    (fun time _ => hfirst time) (fun _ _ => Set.mem_univ _)
    (continuous_iff_continuousAt.mpr (fun time => (hsecond time).continuousAt)).continuousOn
    (fun time _ => hsecond time) (fun _ _ => Set.mem_univ _) hinitial

/-- Compactness extends uniqueness to the whole real line without self-adjointness. -/
private lemma propagator_solution_unique {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType]
    {generator firstSolution secondSolution : ℝ → AlgebraType}
    (hcontinuous : Continuous generator)
    (hfirst : ∀ time, HasDerivAt firstSolution
      (Complex.I • (firstSolution time * generator time)) time)
    (hsecond : ∀ time, HasDerivAt secondSolution
      (Complex.I • (secondSolution time * generator time)) time)
    (hinitial : firstSolution 0 = secondSolution 0) (time : ℝ) :
    firstSolution time = secondSolution time := by
  obtain ⟨lower, upper, hzero, htime, bound, hbound⟩ :=
    propagator_bounded_interval hcontinuous time
  exact (propagator_solution_unique_on hfirst hsecond hinitial
    lower upper hzero bound hbound) htime

/-- The homogeneous terms of the time-ordered integral series. -/
private noncomputable def propagatorTerm {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType]
    (generator : ℝ → AlgebraType) : ℕ → ℝ → AlgebraType
  | 0 => fun _ => 1
  | order + 1 => fun time =>
      ∫ parameter in (0 : ℝ)..time,
        Complex.I • (propagatorTerm generator order parameter * generator parameter)

/-- Every homogeneous term is continuous. -/
private lemma propagatorTerm_continuous {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (hcontinuous : Continuous generator) (order : ℕ) :
    Continuous (propagatorTerm generator order) := by
  induction order with
  | zero =>
      change Continuous (fun _ : ℝ => (1 : AlgebraType))
      exact continuous_const
  | succ order hinduction =>
      have hintegrand : Continuous (fun parameter =>
          Complex.I • (propagatorTerm generator order parameter * generator parameter)) :=
        continuous_const.smul (hinduction.mul hcontinuous)
      change Continuous (fun time =>
        ∫ parameter in (0 : ℝ)..time,
          Complex.I • (propagatorTerm generator order parameter * generator parameter))
      exact continuous_iff_continuousAt.mpr fun time =>
        (intervalIntegral.integral_hasDerivAt_right
          (hintegrand.intervalIntegrable 0 time)
          (hintegrand.stronglyMeasurableAtFilter MeasureTheory.volume (nhds time))
          hintegrand.continuousAt).continuousAt

/-- Differentiating a positive-order term removes its outermost integral. -/
private lemma propagatorTerm_succ_hasDerivAt {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (hcontinuous : Continuous generator)
    (order : ℕ) (time : ℝ) :
    HasDerivAt (propagatorTerm generator (order + 1))
      (Complex.I • (propagatorTerm generator order time * generator time)) time := by
  have hintegrand : Continuous (fun parameter =>
      Complex.I • (propagatorTerm generator order parameter * generator parameter)) :=
    continuous_const.smul ((propagatorTerm_continuous hcontinuous order).mul hcontinuous)
  change HasDerivAt
    (fun upper => ∫ parameter in (0 : ℝ)..upper,
      Complex.I • (propagatorTerm generator order parameter * generator parameter))
    (Complex.I • (propagatorTerm generator order time * generator time)) time
  exact intervalIntegral.integral_hasDerivAt_right
    (hintegrand.intervalIntegrable 0 time)
    (hintegrand.stronglyMeasurableAtFilter MeasureTheory.volume (nhds time))
    hintegrand.continuousAt

/-- Compactness gives a nonnegative norm bound on a symmetric closed interval. -/
private lemma propagator_generator_bound {ValueType : Type*} [NormedAddCommGroup ValueType]
    {generator : ℝ → ValueType} (hcontinuous : Continuous generator) (radius : ℝ) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ parameter, |parameter| ≤ radius → ‖generator parameter‖ ≤ bound := by
  obtain ⟨bound, hbound⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-radius) radius)).exists_bound_of_continuousOn
      hcontinuous.continuousOn
  refine ⟨max bound 0, le_max_right _ _, ?_⟩
  intro parameter hparameter
  exact (hbound parameter (abs_le.mp hparameter)).trans (le_max_left _ _)

/-- Points between zero and a time have no larger absolute value than that time. -/
private lemma propagator_abs_le_of_mem_uIcc {time parameter : ℝ}
    (hparameter : parameter ∈ Set.uIcc (0 : ℝ) time) :
    |parameter| ≤ |time| := by
  apply abs_le.mpr
  constructor
  · exact (le_min (neg_nonpos.mpr (abs_nonneg time)) (neg_abs_le time)).trans
      hparameter.1
  · exact hparameter.2.trans (max_le (abs_nonneg time) (le_abs_self time))

/-- A normalized power is an antiderivative of the preceding power. -/
private lemma propagator_pow_primitive_hasDerivAt (order : ℕ) (parameter : ℝ) :
    HasDerivAt
      (fun argument : ℝ => argument ^ (order + 1) / ((order : ℝ) + 1))
      (parameter ^ order) parameter := by
  have hdenominator : (order : ℝ) + 1 ≠ 0 := by positivity
  have hderivative :=
    ((hasDerivAt_id parameter).pow (order + 1)).div_const ((order : ℝ) + 1)
  have hcoefficient :
      ((order : ℝ) + 1) * parameter ^ order / ((order : ℝ) + 1) =
        parameter ^ order := by
    field_simp [hdenominator] <;> ring
  simpa only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one,
    hcoefficient] using! hderivative

/-- Absolute powers have the same unsigned integral on either side of zero. -/
private lemma propagator_integral_abs_pow (order : ℕ) (time : ℝ) :
    (∫ parameter in Set.uIoc (0 : ℝ) time, |parameter| ^ order) =
      |time| ^ (order + 1) / ((order : ℝ) + 1) := by
  have hcontinuous : Continuous (fun parameter : ℝ => |parameter| ^ order) :=
    continuous_id.abs.pow order
  by_cases htime : 0 ≤ time
  · have hderivative : ∀ parameter ∈ Set.uIcc (0 : ℝ) time,
        HasDerivAt
          (fun argument : ℝ => argument ^ (order + 1) / ((order : ℝ) + 1))
          (|parameter| ^ order) parameter := by
      intro parameter hparameter
      rw [Set.uIcc_of_le htime] at hparameter
      simpa only [abs_of_nonneg hparameter.1] using
        propagator_pow_primitive_hasDerivAt order parameter
    have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
      hderivative (hcontinuous.intervalIntegrable 0 time)
    rw [intervalIntegral.integral_of_le htime] at hintegral
    simpa [Set.uIoc_of_le htime, abs_of_nonneg htime] using hintegral
  · have htime' : time ≤ 0 := le_of_not_ge htime
    have hderivative : ∀ parameter ∈ Set.uIcc time (0 : ℝ),
        HasDerivAt
          (fun argument : ℝ => -((-argument) ^ (order + 1) / ((order : ℝ) + 1)))
          (|parameter| ^ order) parameter := by
      intro parameter hparameter
      rw [Set.uIcc_of_le htime'] at hparameter
      have hnegative :=
        ((propagator_pow_primitive_hasDerivAt order (-parameter)).comp parameter
          (hasDerivAt_id parameter).neg).neg
      simpa [Function.comp_def, abs_of_nonpos hparameter.2] using! hnegative
    have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
      hderivative (hcontinuous.intervalIntegrable time 0)
    rw [intervalIntegral.integral_of_le htime'] at hintegral
    simpa [Set.uIoc_of_ge htime', abs_of_nonpos htime'] using hintegral

/-- An absolute-power majorant integrates to the next absolute power in either direction. -/
private lemma propagator_integral_pow_bound {ValueType : Type*}
    [NormedAddCommGroup ValueType] [NormedSpace ℝ ValueType] [CompleteSpace ValueType]
    {integrand : ℝ → ValueType} (coefficient : ℝ) (order : ℕ) (time : ℝ)
    (hbound : ∀ parameter ∈ Set.uIcc (0 : ℝ) time,
      ‖integrand parameter‖ ≤ coefficient * |parameter| ^ order) :
    ‖∫ parameter in (0 : ℝ)..time, integrand parameter‖ ≤
      coefficient * |time| ^ (order + 1) / ((order : ℝ) + 1) := by
  have hcontinuous : Continuous (fun parameter : ℝ => coefficient * |parameter| ^ order) :=
    continuous_const.mul (continuous_id.abs.pow order)
  have hintegrable : MeasureTheory.IntegrableOn
      (fun parameter : ℝ => coefficient * |parameter| ^ order)
      (Set.uIoc (0 : ℝ) time) MeasureTheory.volume :=
    intervalIntegrable_iff.mp (hcontinuous.intervalIntegrable 0 time)
  calc
    ‖∫ parameter in (0 : ℝ)..time, integrand parameter‖ =
        ‖∫ parameter in Set.uIoc (0 : ℝ) time, integrand parameter‖ :=
      intervalIntegral.norm_intervalIntegral_eq _ _ _ _
    _ ≤ ∫ parameter in Set.uIoc (0 : ℝ) time,
        coefficient * |parameter| ^ order := by
      apply MeasureTheory.norm_integral_le_of_norm_le hintegrable
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc]
        with parameter hparameter
      exact hbound parameter ⟨hparameter.1.le, hparameter.2⟩
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, propagator_integral_abs_pow]
      ring

/-- The factorial recurrence identifies the coefficient after one more integration. -/
private lemma propagator_factorial_step (coefficient bound magnitude : ℝ) (order : ℕ) :
    (coefficient * bound ^ (order + 1) / (order.factorial : ℝ)) *
        magnitude ^ (order + 1) / ((order : ℝ) + 1) =
      coefficient * (bound * magnitude) ^ (order + 1) /
        ((order + 1).factorial : ℝ) := by
  have hfactorial : (order.factorial : ℝ) ≠ 0 := by positivity
  have hsuccessor : (order : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
  field_simp [hfactorial, hsuccessor] <;> ring

/-- Iterated integration gives factorial decay, including for negative times. -/
private lemma propagatorTerm_norm_le {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (hcontinuous : Continuous generator)
    (radius bound : ℝ) (hradius : 0 ≤ radius) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ parameter, |parameter| ≤ radius → ‖generator parameter‖ ≤ bound)
    (order : ℕ) (time : ℝ) (htime : |time| ≤ radius) :
    ‖propagatorTerm generator order time‖ ≤
      ‖(1 : AlgebraType)‖ * (bound * |time|) ^ order / (order.factorial : ℝ) := by
  induction order generalizing time with
  | zero => simp [propagatorTerm]
  | succ order hinduction =>
      change ‖∫ parameter in (0 : ℝ)..time,
        Complex.I • (propagatorTerm generator order parameter * generator parameter)‖ ≤ _
      calc
        _ ≤ (‖(1 : AlgebraType)‖ * bound ^ (order + 1) / (order.factorial : ℝ)) *
            |time| ^ (order + 1) / ((order : ℝ) + 1) := by
          apply propagator_integral_pow_bound
          intro parameter hparameter
          have hparameterBound : |parameter| ≤ radius :=
            (propagator_abs_le_of_mem_uIcc hparameter).trans htime
          rw [norm_smul, Complex.norm_I, one_mul]
          calc
            ‖propagatorTerm generator order parameter * generator parameter‖ ≤
                ‖propagatorTerm generator order parameter‖ * ‖generator parameter‖ :=
              norm_mul_le _ _
            _ ≤ (‖(1 : AlgebraType)‖ * (bound * |parameter|) ^ order /
                (order.factorial : ℝ)) * bound :=
              mul_le_mul (hinduction parameter hparameterBound)
                (hbound parameter hparameterBound) (norm_nonneg _) (by positivity)
            _ = _ := by
              rw [mul_pow, pow_succ]
              ring
        _ = _ := propagator_factorial_step ‖(1 : AlgebraType)‖ bound |time| order

/-- The factorial estimate has a uniform version on each symmetric closed interval. -/
private lemma propagatorTerm_norm_le_uniform {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (hcontinuous : Continuous generator)
    (radius bound : ℝ) (hradius : 0 ≤ radius) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ parameter, |parameter| ≤ radius → ‖generator parameter‖ ≤ bound)
    (order : ℕ) (time : ℝ) (htime : |time| ≤ radius) :
    ‖propagatorTerm generator order time‖ ≤
      ‖(1 : AlgebraType)‖ * (bound * radius) ^ order / (order.factorial : ℝ) := by
  calc
    ‖propagatorTerm generator order time‖ ≤
        ‖(1 : AlgebraType)‖ * (bound * |time|) ^ order / (order.factorial : ℝ) :=
      propagatorTerm_norm_le hcontinuous radius bound hradius hboundNonnegative
        hbound order time htime
    _ ≤ ‖(1 : AlgebraType)‖ * (bound * radius) ^ order / (order.factorial : ℝ) := by
      gcongr <;> first | assumption | positivity

/-- The homogeneous series is summable wherever a compact-interval bound is available. -/
private lemma propagatorTerm_summable {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (hcontinuous : Continuous generator)
    (radius bound : ℝ) (hradius : 0 ≤ radius) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ parameter, |parameter| ≤ radius → ‖generator parameter‖ ≤ bound)
    (time : ℝ) (htime : |time| ≤ radius) :
    Summable (fun order => propagatorTerm generator order time) := by
  have hmajorant : Summable (fun order : ℕ =>
      ‖(1 : AlgebraType)‖ * ((bound * radius) ^ order / (order.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (bound * radius)).mul_left _
  apply hmajorant.of_norm_bounded
  intro order
  simpa only [mul_div_assoc] using
    propagatorTerm_norm_le_uniform hcontinuous radius bound hradius hboundNonnegative
      hbound order time htime

/-- The derivatives of the positive-order terms have a summable uniform majorant. -/
private lemma propagatorTerm_derivative_bound {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (hcontinuous : Continuous generator)
    (radius bound : ℝ) (hradius : 0 ≤ radius) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ parameter, |parameter| ≤ radius → ‖generator parameter‖ ≤ bound)
    (order : ℕ) (time : ℝ) (htime : |time| ≤ radius) :
    ‖Complex.I • (propagatorTerm generator order time * generator time)‖ ≤
      (‖(1 : AlgebraType)‖ * bound) *
        ((bound * radius) ^ order / (order.factorial : ℝ)) := by
  rw [norm_smul, Complex.norm_I, one_mul]
  calc
    ‖propagatorTerm generator order time * generator time‖ ≤
        ‖propagatorTerm generator order time‖ * ‖generator time‖ :=
      norm_mul_le _ _
    _ ≤ (‖(1 : AlgebraType)‖ * (bound * radius) ^ order /
        (order.factorial : ℝ)) * bound :=
      mul_le_mul
        (propagatorTerm_norm_le_uniform hcontinuous radius bound hradius
          hboundNonnegative hbound order time htime)
        (hbound time htime) (norm_nonneg _) (by positivity)
    _ = (‖(1 : AlgebraType)‖ * bound) *
        ((bound * radius) ^ order / (order.factorial : ℝ)) := by ring

/-- Locally uniform derivative summation differentiates the positive-order series. -/
private lemma propagatorSeries_tail_hasDerivAt {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (hcontinuous : Continuous generator)
    (radius bound : ℝ) (hradius : 0 < radius) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ parameter, |parameter| ≤ radius → ‖generator parameter‖ ≤ bound)
    (time : ℝ) (htime : time ∈ Set.Ioo (-radius) radius) :
    HasDerivAt (fun parameter => ∑' order, propagatorTerm generator (order + 1) parameter)
      (∑' order, Complex.I •
        (propagatorTerm generator order time * generator time)) time := by
  have hmajorant : Summable (fun order : ℕ =>
      (‖(1 : AlgebraType)‖ * bound) *
        ((bound * radius) ^ order / (order.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (bound * radius)).mul_left _
  refine hasDerivAt_tsum_of_isPreconnected hmajorant isOpen_Ioo
    (convex_Ioo (-radius) radius).isPreconnected
    (fun order parameter _ => propagatorTerm_succ_hasDerivAt hcontinuous order parameter)
    ?_ (show (0 : ℝ) ∈ Set.Ioo (-radius) radius from ⟨by linarith, hradius⟩)
    ?_ htime
  · intro order parameter hparameter
    exact propagatorTerm_derivative_bound hcontinuous radius bound hradius.le
      hboundNonnegative hbound order parameter
      (abs_le.mpr ⟨hparameter.1.le, hparameter.2.le⟩)
  · simpa [propagatorTerm] using
      (summable_zero : Summable (fun _ : ℕ => (0 : AlgebraType)))

/-- Summing the derivative terms gives right multiplication of the entire series. -/
private lemma propagatorTerm_tsum_derivative {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (time : ℝ)
    (hterms : Summable (fun order => propagatorTerm generator order time)) :
    (∑' order, Complex.I • (propagatorTerm generator order time * generator time)) =
      Complex.I •
        ((1 + ∑' order, propagatorTerm generator (order + 1) time) * generator time) := by
  let multiplier : AlgebraType →L[ℂ] AlgebraType :=
    { toFun := fun value => Complex.I • (value * generator time)
      map_add' := by
        intro first second
        simp only [add_mul, smul_add]
      map_smul' := by
        intro scalar value
        simp only [smul_mul_assoc]
        exact smul_comm _ _ _
      cont := continuous_const.smul (continuous_id.mul continuous_const) }
  have hsplit : (∑' order, propagatorTerm generator order time) =
      1 + ∑' order, propagatorTerm generator (order + 1) time := by
    simpa [propagatorTerm, Nat.add_comm] using
      (hterms.sum_add_tsum_nat_add 1).symm
  calc
    (∑' order, Complex.I • (propagatorTerm generator order time * generator time)) =
        multiplier (∑' order, propagatorTerm generator order time) :=
      (multiplier.map_tsum hterms).symm
    _ = _ := congrArg multiplier hsplit

/-- The time-ordered series solves the evolution equation at every real time. -/
private lemma propagatorSeries_hasDerivAt {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (hcontinuous : Continuous generator) (time : ℝ) :
    HasDerivAt
      (fun parameter => 1 + ∑' order, propagatorTerm generator (order + 1) parameter)
      (Complex.I •
        ((1 + ∑' order, propagatorTerm generator (order + 1) time) * generator time))
      time := by
  let radius : ℝ := |time| + 1
  have hradius : 0 < radius := by
    dsimp [radius]
    positivity
  obtain ⟨bound, hboundNonnegative, hbound⟩ :=
    propagator_generator_bound hcontinuous radius
  have htime : time ∈ Set.Ioo (-radius) radius := by
    have hlower := neg_abs_le time
    have hupper := le_abs_self time
    constructor <;> dsimp [radius] <;> linarith
  have htail := propagatorSeries_tail_hasDerivAt hcontinuous radius bound hradius
    hboundNonnegative hbound time htime
  have hterms := propagatorTerm_summable hcontinuous radius bound hradius.le
    hboundNonnegative hbound time (abs_le.mpr ⟨htime.1.le, htime.2.le⟩)
  have hidentity := propagatorTerm_tsum_derivative time hterms
  rw [← hidentity]
  exact htail.const_add (1 : AlgebraType)

/-- The remaining analytic construction requires no star operation or invariance assertion. -/
private lemma exists_propagator_banach_solution {AlgebraType : Type*}
    [NormedRing AlgebraType] [NormedAlgebra ℂ AlgebraType] [CompleteSpace AlgebraType]
    {generator : ℝ → AlgebraType} (hcontinuous : Continuous generator) :
    ∃ solution : ℝ → AlgebraType, solution 0 = 1 ∧
      ∀ time, HasDerivAt solution (Complex.I • (solution time * generator time)) time := by
  refine ⟨fun time => 1 + ∑' order, propagatorTerm generator (order + 1) time, ?_, ?_⟩
  · simp [propagatorTerm]
  · intro time
    exact propagatorSeries_hasDerivAt hcontinuous time

/-- The remaining analytic problem is existence with closed-subalgebra invariance. -/
private lemma exists_propagator_solution {𝔅 : Type*} [CStarAlgebra 𝔅]
    {generator : ℝ → 𝔅} (hcontinuous : Continuous generator) :
    ∃ solution : ℝ → 𝔅, solution 0 = 1 ∧
      (∀ time,
        HasDerivAt solution (Complex.I • (solution time * generator time)) time) ∧
      ∀ subalgebra : StarSubalgebra ℂ 𝔅,
        IsClosed (subalgebra : Set 𝔅) →
        (∀ time, generator time ∈ subalgebra) →
        ∀ time, solution time ∈ subalgebra := by
  obtain ⟨solution, hinitial, hderivative⟩ :=
    exists_propagator_banach_solution hcontinuous
  refine ⟨solution, hinitial, hderivative, ?_⟩
  intro subalgebra hclosed hcontains time
  letI : CompleteSpace subalgebra := hclosed.completeSpace_coe
  let restrictedGenerator : ℝ → subalgebra :=
    fun parameter => ⟨generator parameter, hcontains parameter⟩
  have hrestrictedContinuous : Continuous restrictedGenerator :=
    hcontinuous.subtype_mk _
  obtain ⟨restrictedSolution, hrestrictedInitial, hrestrictedDerivative⟩ :=
    exists_propagator_banach_solution hrestrictedContinuous
  let inclusion : subalgebra →L[ℂ] 𝔅 :=
    subalgebra.toSubalgebra.toSubmodule.subtypeL
  have hlifted : ∀ parameter,
      HasDerivAt (fun argument => (restrictedSolution argument : 𝔅))
        (Complex.I • ((restrictedSolution parameter : 𝔅) * generator parameter))
        parameter := by
    intro parameter
    change HasDerivAt (inclusion ∘ restrictedSolution)
      (inclusion (Complex.I •
        (restrictedSolution parameter * restrictedGenerator parameter))) parameter
    exact (inclusion.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt parameter
      (hrestrictedDerivative parameter)
  have hrestrictedInitial' : (restrictedSolution 0 : 𝔅) = 1 := by
    exact congrArg (fun element : subalgebra => (element : 𝔅)) hrestrictedInitial
  have hequal := propagator_solution_unique hcontinuous hderivative hlifted
    (hinitial.trans hrestrictedInitial'.symm) time
  rw [hequal]
  exact (restrictedSolution time).property

/-- Remaining analytic construction, with the right-unitary identity omitted from its conclusion. -/
private lemma exists_propagator_core {𝔅 : Type*} [CStarAlgebra 𝔅]
    {generator : ℝ → 𝔅} (hcontinuous : Continuous generator)
    (hselfAdjoint : ∀ time, IsSelfAdjoint (generator time)) :
    ∃ solution : ℝ → 𝔅, solution 0 = 1 ∧
      (∀ time, star (solution time) * solution time = 1) ∧
      (∀ time,
        HasDerivAt solution (Complex.I • (solution time * generator time)) time) ∧
      ∀ subalgebra : StarSubalgebra ℂ 𝔅,
        IsClosed (subalgebra : Set 𝔅) →
        (∀ time, generator time ∈ subalgebra) →
        ∀ time, solution time ∈ subalgebra := by
  obtain ⟨solution, hinitial, hderivative, hsubalgebra⟩ :=
    exists_propagator_solution hcontinuous
  refine ⟨solution, hinitial, ?_, hderivative, hsubalgebra⟩
  intro time
  exact propagator_star_mul_eq_one hcontinuous hselfAdjoint hinitial hderivative time

/-- For a norm-continuous family `K(s)` of self-adjoint elements there is a differentiable family of
unitaries with `U(0) = 1` and `U'(s) = i U(s) K(s)`. It lies in every closed *-subalgebra that contains
all the `K(s)`. -/
theorem exists_propagator {𝔅 : Type*} [CStarAlgebra 𝔅] {K : ℝ → 𝔅} (hc : Continuous K)
    (hs : ∀ s, IsSelfAdjoint (K s)) :
    ∃ U : ℝ → 𝔅, U 0 = 1 ∧ (∀ s, U s ∈ unitary 𝔅) ∧
      (∀ s, HasDerivAt U (Complex.I • (U s * K s)) s) ∧
      ∀ S : StarSubalgebra ℂ 𝔅, IsClosed (S : Set 𝔅) → (∀ s, K s ∈ S) → ∀ s, U s ∈ S := by
  obtain ⟨solution, hinitial, hleft, hderivative, hsubalgebra⟩ :=
    exists_propagator_core hc hs
  refine ⟨solution, hinitial, ?_, hderivative, hsubalgebra⟩
  intro time
  have hleftTime : star (solution time) * solution time = 1 := hleft time
  have hrightTime : solution time * star (solution time) = 1 :=
    propagator_mul_star_eq_one hs hinitial hderivative time
  constructor <;> assumption

end LaughlinFQHE.Abstract
