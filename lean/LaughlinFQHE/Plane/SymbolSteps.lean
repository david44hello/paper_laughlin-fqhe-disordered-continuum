/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Symbol

/-! # The two steps keep the class of symbols -/

@[expose] public section

namespace LaughlinFQHE.Plane

/-- Consecutive nonnegative arguments have square roots at distance at most one. -/
private lemma sqrt_add_one_gap (value : ℝ) (hvalue : 0 ≤ value) :
    |Real.sqrt (value + 1) - Real.sqrt value| ≤ 1 := by
  have base_nonneg := Real.sqrt_nonneg value
  have next_nonneg := Real.sqrt_nonneg (value + 1)
  have base_square := Real.sq_sqrt hvalue
  have next_square := Real.sq_sqrt (show 0 ≤ value + 1 by linarith)
  have monotone : Real.sqrt value ≤ Real.sqrt (value + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr monotone)]
  by_contra gap_failure
  have strict_gap :
      0 < Real.sqrt (value + 1) - (Real.sqrt value + 1) := by
    linarith
  have product_positive := mul_pos strict_gap
    (show 0 < Real.sqrt (value + 1) + (Real.sqrt value + 1) by linarith)
  nlinarith

/-- A natural-number shift changes a nonnegative square root by at most the shift. -/
private lemma sqrt_add_nat_gap (value : ℝ) (hvalue : 0 ≤ value) (offset : ℕ) :
    |Real.sqrt (value + (offset : ℝ)) - Real.sqrt value| ≤ (offset : ℝ) := by
  induction offset with
  | zero => simp
  | succ offset inductionHypothesis =>
      have shifted_gap :
          |Real.sqrt (value + ((offset + 1 : ℕ) : ℝ)) -
            Real.sqrt (value + (offset : ℝ))| ≤ 1 := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          (sqrt_add_one_gap (value + (offset : ℝ)) (by positivity))
      calc
        |Real.sqrt (value + ((offset + 1 : ℕ) : ℝ)) - Real.sqrt value| ≤
            |Real.sqrt (value + ((offset + 1 : ℕ) : ℝ)) -
              Real.sqrt (value + (offset : ℝ))| +
            |Real.sqrt (value + (offset : ℝ)) - Real.sqrt value| :=
          abs_sub_le _ _ _
        _ ≤ 1 + (offset : ℝ) := add_le_add shifted_gap inductionHypothesis
        _ = ((offset + 1 : ℕ) : ℝ) := by
          push_cast
          ring

/-- Moving a point by at most one enlarges its window radius by at most one. -/
private lemma window_shift_bound {left right center radius : ℝ}
    (gap : |left - right| ≤ 1) (window : |right - center| ≤ radius) :
    |left - center| ≤ radius + 1 := by
  calc
    |left - center| ≤ |left - right| + |right - center| := abs_sub_le _ _ _
    _ ≤ 1 + radius := add_le_add gap window
    _ = radius + 1 := add_comm _ _

/-- The lowering step enlarges the support radius by at most one. -/
private lemma lowerStep_support
    {supportRadius : ℝ} {differenceConstants : ℕ → ℝ}
    {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (symbol : IsSymbol supportRadius differenceConstants windowNumber sequence)
    (flux : ℝ) (index : ℕ)
    (step_nonzero : lowerStep flux windowNumber sequence index ≠ 0) :
    |Real.sqrt (1 + (index : ℝ)) - windowNumber| ≤ supportRadius + 1 := by
  by_cases current_zero : sequence index = 0
  · have index_nonzero : index ≠ 0 := by
      intro index_zero
      subst index
      simp [lowerStep, current_zero] at step_nonzero
    have previous_nonzero : sequence (index - 1) ≠ 0 := by
      intro previous_zero
      apply step_nonzero
      simp [lowerStep, index_nonzero, current_zero, previous_zero]
    have predecessor_cast :
        ((index - 1 : ℕ) : ℝ) + 1 = (index : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ index by omega))
    have previous_radicand :
        1 + ((index - 1 : ℕ) : ℝ) = (index : ℝ) := by
      linarith
    have previous_window :
        |Real.sqrt (index : ℝ) - windowNumber| ≤ supportRadius := by
      simpa only [previous_radicand] using
        (symbol.supp (index - 1) previous_nonzero)
    have gap :
        |Real.sqrt (1 + (index : ℝ)) - Real.sqrt (index : ℝ)| ≤ 1 := by
      simpa only [add_comm (index : ℝ) 1] using
        (sqrt_add_one_gap (index : ℝ) (Nat.cast_nonneg index))
    exact window_shift_bound gap previous_window
  · exact (symbol.supp index current_zero).trans (by linarith)

/-- The raising step enlarges the support radius by at most one. -/
private lemma raiseStep_support
    {supportRadius : ℝ} {differenceConstants : ℕ → ℝ}
    {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (symbol : IsSymbol supportRadius differenceConstants windowNumber sequence)
    (flux : ℝ) (index : ℕ)
    (step_nonzero : raiseStep flux windowNumber sequence index ≠ 0) :
    |Real.sqrt (1 + (index : ℝ)) - windowNumber| ≤ supportRadius + 1 := by
  by_cases current_zero : sequence index = 0
  · have next_nonzero : sequence (index + 1) ≠ 0 := by
      intro next_zero
      apply step_nonzero
      simp [raiseStep, current_zero, next_zero]
    have gap :
        |Real.sqrt (1 + (index : ℝ)) -
          Real.sqrt (1 + ((index + 1 : ℕ) : ℝ))| ≤ 1 := by
      rw [abs_sub_comm]
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        (sqrt_add_one_gap (1 + (index : ℝ)) (by positivity))
    exact window_shift_bound gap (symbol.supp (index + 1) next_nonzero)
  · exact (symbol.supp index current_zero).trans (by linarith)

/-- Every iterated forward difference of the zero sequence vanishes. -/
private lemma iterate_fwdDiff_zero (order : ℕ) :
    (fwdDiff 1)^[order] (fun _ : ℕ => (0 : ℝ)) = (fun _ => 0) := by
  induction order with
  | zero => rfl
  | succ order inductionHypothesis =>
      rw [Function.iterate_succ_apply', inductionHypothesis]
      funext index
      change (0 : ℝ) - 0 = 0
      exact sub_self 0

/-- An iterated forward difference vanishes when its entire finite stencil vanishes. -/
private lemma iterate_fwdDiff_eq_zero_of_vanish
    (sequence : ℕ → ℝ) (order index : ℕ)
    (vanishes : ∀ offset : ℕ, offset ≤ order → sequence (index + offset) = 0) :
    (fwdDiff 1)^[order] sequence index = 0 := by
  induction order generalizing index with
  | zero =>
      simpa using vanishes 0 (by omega)
  | succ order inductionHypothesis =>
      rw [Function.iterate_succ_apply']
      change (fwdDiff 1)^[order] sequence (index + 1) -
        (fwdDiff 1)^[order] sequence index = 0
      have current_zero : (fwdDiff 1)^[order] sequence index = 0 := by
        apply inductionHypothesis index
        intro offset offset_le
        exact vanishes offset (by omega)
      have next_zero : (fwdDiff 1)^[order] sequence (index + 1) = 0 := by
        apply inductionHypothesis (index + 1)
        intro offset offset_le
        have value_zero := vanishes (offset + 1) (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using value_zero
      rw [next_zero, current_zero, sub_self]

/-- A nonzero iterated forward difference has a nonzero value in its finite stencil. -/
private lemma iterate_fwdDiff_active_index
    (sequence : ℕ → ℝ) (order index : ℕ)
    (difference_nonzero : (fwdDiff 1)^[order] sequence index ≠ 0) :
    ∃ offset : ℕ, offset ≤ order ∧ sequence (index + offset) ≠ 0 := by
  classical
  by_contra no_active_index
  apply difference_nonzero
  apply iterate_fwdDiff_eq_zero_of_vanish sequence order index
  intro offset offset_le
  by_contra value_nonzero
  exact no_active_index ⟨offset, offset_le, value_nonzero⟩

/-- Taking forward differences enlarges a square-root support window by at most the order. -/
private lemma iterate_fwdDiff_window_support
    {supportRadius : ℝ} {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (support_bound : ∀ index, sequence index ≠ 0 →
      |Real.sqrt (1 + (index : ℝ)) - windowNumber| ≤ supportRadius)
    (order index : ℕ)
    (difference_nonzero : (fwdDiff 1)^[order] sequence index ≠ 0) :
    |Real.sqrt (1 + (index : ℝ)) - windowNumber| ≤
      supportRadius + (order : ℝ) := by
  obtain ⟨offset, offset_le, value_nonzero⟩ :=
    iterate_fwdDiff_active_index sequence order index difference_nonzero
  have root_gap :
      |Real.sqrt (1 + (index : ℝ)) -
        Real.sqrt (1 + ((index + offset : ℕ) : ℝ))| ≤ (offset : ℝ) := by
    rw [abs_sub_comm]
    simpa only [Nat.cast_add, add_assoc] using
      (sqrt_add_nat_gap (1 + (index : ℝ)) (by positivity) offset)
  have offset_real_le : (offset : ℝ) ≤ (order : ℝ) := by
    exact_mod_cast offset_le
  calc
    |Real.sqrt (1 + (index : ℝ)) - windowNumber| ≤
        |Real.sqrt (1 + (index : ℝ)) -
          Real.sqrt (1 + ((index + offset : ℕ) : ℝ))| +
        |Real.sqrt (1 + ((index + offset : ℕ) : ℝ)) - windowNumber| :=
      abs_sub_le _ _ _
    _ ≤ (offset : ℝ) + supportRadius :=
      add_le_add root_gap (support_bound (index + offset) value_nonzero)
    _ ≤ supportRadius + (order : ℝ) := by linarith

/-- A uniform bound grows by at most a factor of two under each forward difference. -/
private lemma iterate_fwdDiff_abs_bound
    (sequence : ℕ → ℝ) (bound : ℝ)
    (sequence_bound : ∀ index, |sequence index| ≤ bound) (order : ℕ) :
    ∀ index, |(fwdDiff 1)^[order] sequence index| ≤ (2 : ℝ) ^ order * bound := by
  induction order with
  | zero =>
      intro index
      simpa using sequence_bound index
  | succ order inductionHypothesis =>
      intro index
      rw [Function.iterate_succ_apply']
      change |(fwdDiff 1)^[order] sequence (index + 1) -
        (fwdDiff 1)^[order] sequence index| ≤ (2 : ℝ) ^ (order + 1) * bound
      calc
        |(fwdDiff 1)^[order] sequence (index + 1) -
            (fwdDiff 1)^[order] sequence index| ≤
            |(fwdDiff 1)^[order] sequence (index + 1)| +
              |(fwdDiff 1)^[order] sequence index| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le ((fwdDiff 1)^[order] sequence (index + 1))
              0 ((fwdDiff 1)^[order] sequence index))
        _ ≤ (2 : ℝ) ^ order * bound + (2 : ℝ) ^ order * bound :=
          add_le_add (inductionHypothesis (index + 1)) (inductionHypothesis index)
        _ = (2 : ℝ) ^ (order + 1) * bound := by
          rw [pow_succ]
          ring

/-- The zero sequence is a symbol with zero difference constants. -/
private lemma zero_isSymbol (supportRadius : ℝ) (windowNumber : ℕ) :
    IsSymbol supportRadius (fun _ => 0) windowNumber (fun _ => 0) := by
  constructor
  · intro index nonzero
    exact (nonzero rfl).elim
  · intro order index
    rw [iterate_fwdDiff_zero]
    simp

/-- A negative support radius forces a symbol to vanish identically. -/
private lemma symbol_eq_zero_of_neg
    {supportRadius : ℝ} {differenceConstants : ℕ → ℝ}
    {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (radius_negative : supportRadius < 0)
    (symbol : IsSymbol supportRadius differenceConstants windowNumber sequence) :
    sequence = (fun _ => 0) := by
  funext index
  by_contra nonzero
  have support_bound := symbol.supp index nonzero
  have absolute_nonneg :=
    abs_nonneg (Real.sqrt (1 + (index : ℝ)) - (windowNumber : ℝ))
  linarith

/-- The lowering step annihilates the zero sequence. -/
private lemma lowerStep_zero (flux : ℝ) (windowNumber : ℕ) :
    lowerStep flux windowNumber (fun _ : ℕ => (0 : ℝ)) = (fun _ => 0) := by
  funext index
  simp [lowerStep]

/-- The raising step annihilates the zero sequence. -/
private lemma raiseStep_zero (flux : ℝ) (windowNumber : ℕ) :
    raiseStep flux windowNumber (fun _ : ℕ => (0 : ℝ)) = (fun _ => 0) := by
  funext index
  simp [raiseStep]

/-- The zeroth symbol estimate gives a nonnegative uniform bound on its values. -/
private lemma symbol_value_bound
    {supportRadius : ℝ} {differenceConstants : ℕ → ℝ}
    {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (symbol : IsSymbol supportRadius differenceConstants windowNumber sequence)
    (index : ℕ) :
    |sequence index| ≤ |differenceConstants 0| := by
  have value_bound : |sequence index| ≤ differenceConstants 0 := by
    simpa using symbol.diff 0 index
  exact value_bound.trans (le_abs_self _)

/-- An active symbol index lies below the square of the enlarged window radius. -/
private lemma symbol_index_sq_bound
    {supportRadius : ℝ} {differenceConstants : ℕ → ℝ}
    {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (symbol : IsSymbol supportRadius differenceConstants windowNumber sequence)
    (index : ℕ) (value_nonzero : sequence index ≠ 0) :
    (index : ℝ) + 1 ≤ ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 := by
  have root_bound :
      Real.sqrt (1 + (index : ℝ)) ≤
        (windowNumber : ℝ) + (supportRadius + 2) := by
    have support_upper := (abs_le.mp (symbol.supp index value_nonzero)).2
    linarith
  have square_bound :=
    mul_self_le_mul_self (Real.sqrt_nonneg (1 + (index : ℝ))) root_bound
  have root_square := Real.sq_sqrt (show 0 ≤ 1 + (index : ℝ) by positivity)
  nlinarith

/-- An upper bound by a nonnegative square bounds the square root. -/
private lemma sqrt_le_radius
    {radius value : ℝ} (radius_nonneg : 0 ≤ radius)
    (value_bound : value ≤ radius ^ 2) :
    Real.sqrt value ≤ radius := by
  calc
    Real.sqrt value ≤ Real.sqrt (radius ^ 2) := Real.sqrt_le_sqrt value_bound
    _ = radius := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg radius_nonneg]

/-- The northern-window hypothesis keeps every relevant denominator above one half. -/
private lemma northern_denominator_bound
    {radius flux offset : ℝ}
    (flux_nonneg : 0 ≤ flux)
    (northern : flux * radius ^ 2 ≤ 1 / 2)
    (offset_bound : offset ≤ radius ^ 2) :
    (1 / 2 : ℝ) ≤ 1 - flux * offset := by
  have product_bound := mul_le_mul_of_nonneg_left offset_bound flux_nonneg
  linarith

/-- A square root divided by a northern denominator's square root is at most twice the radius. -/
private lemma sqrt_ratio_bound
    {radius flux numerator offset : ℝ}
    (radius_nonneg : 0 ≤ radius) (flux_nonneg : 0 ≤ flux)
    (northern : flux * radius ^ 2 ≤ 1 / 2)
    (numerator_bound : numerator ≤ radius ^ 2)
    (offset_bound : offset ≤ radius ^ 2) :
    |Real.sqrt numerator / Real.sqrt (1 - flux * offset)| ≤ 2 * radius := by
  have denominator_bound :=
    northern_denominator_bound flux_nonneg northern offset_bound
  have root_lower : (1 / 2 : ℝ) ≤ Real.sqrt (1 - flux * offset) := by
    calc
      (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
        norm_num
      _ ≤ Real.sqrt (1 - flux * offset) := Real.sqrt_le_sqrt (by nlinarith)
  have denominator_positive : 0 < Real.sqrt (1 - flux * offset) := by linarith
  rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply (div_le_iff₀ denominator_positive).2
  have root_bound := sqrt_le_radius radius_nonneg numerator_bound
  have scaled_lower := mul_le_mul_of_nonneg_left root_lower
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) radius_nonneg)
  nlinarith

/-- Taking the square root of a northern quotient also gives a twice-radius bound. -/
private lemma sqrt_quotient_bound
    {radius flux numerator offset : ℝ}
    (radius_nonneg : 0 ≤ radius) (flux_nonneg : 0 ≤ flux)
    (northern : flux * radius ^ 2 ≤ 1 / 2)
    (numerator_bound : numerator ≤ radius ^ 2)
    (offset_bound : offset ≤ radius ^ 2) :
    |Real.sqrt (numerator / (1 - flux * offset))| ≤ 2 * radius := by
  have denominator_bound :=
    northern_denominator_bound flux_nonneg northern offset_bound
  have denominator_positive : 0 < 1 - flux * offset := by linarith
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply sqrt_le_radius (mul_nonneg (by norm_num) radius_nonneg)
  apply (div_le_iff₀ denominator_positive).2
  have scaled_lower := mul_le_mul_of_nonneg_left denominator_bound
    (sq_nonneg (2 * radius))
  nlinarith [sq_nonneg radius]

/-- The two square-root factors in the raising coefficient have product at most the radius. -/
private lemma sqrt_product_bound
    {radius flux numerator offset : ℝ}
    (radius_nonneg : 0 ≤ radius) (flux_nonneg : 0 ≤ flux)
    (numerator_bound : numerator ≤ radius ^ 2)
    (offset_nonneg : 0 ≤ offset) :
    |Real.sqrt numerator * Real.sqrt (1 - flux * offset)| ≤ radius := by
  have first_bound := sqrt_le_radius radius_nonneg numerator_bound
  have second_bound : Real.sqrt (1 - flux * offset) ≤ 1 := by
    calc
      Real.sqrt (1 - flux * offset) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg flux_nonneg offset_nonneg])
      _ = 1 := by norm_num
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc
    Real.sqrt numerator * Real.sqrt (1 - flux * offset) ≤ radius * 1 :=
      mul_le_mul first_bound second_bound (Real.sqrt_nonneg _) radius_nonneg
    _ = radius := mul_one _

/-- The centered raising coefficient is bounded even if its radicand is negative. -/
private lemma sqrt_damped_bound
    {radius flux numerator : ℝ}
    (radius_nonneg : 0 ≤ radius) (flux_nonneg : 0 ≤ flux)
    (numerator_bound : numerator ≤ radius ^ 2) :
    |Real.sqrt (numerator * (1 - flux * numerator))| ≤ radius := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply sqrt_le_radius radius_nonneg
  have damping_nonneg := mul_nonneg flux_nonneg (sq_nonneg numerator)
  nlinarith

/-- The center index is nonnegative and lies below the enlarged radius squared. -/
private lemma step_center_range
    {supportRadius : ℝ} {windowNumber : ℕ}
    (radius_nonneg : 0 ≤ supportRadius) (window_positive : 1 ≤ windowNumber) :
    0 ≤ (windowNumber : ℝ) ^ 2 - 1 ∧
      (windowNumber : ℝ) ^ 2 - 1 ≤
        ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 := by
  have window_ge_one : (1 : ℝ) ≤ windowNumber := by exact_mod_cast window_positive
  have lower_square :=
    mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) window_ge_one
  have upper_square := mul_self_le_mul_self (Nat.cast_nonneg windowNumber)
    (show (windowNumber : ℝ) ≤ (windowNumber : ℝ) + (supportRadius + 2) by
      linarith)
  constructor <;> nlinarith

/-- A coefficient bound is only needed where the value being multiplied is nonzero. -/
private lemma active_product_abs_bound
    {coefficient value coefficientBound valueBound : ℝ}
    (coefficientBound_nonneg : 0 ≤ coefficientBound)
    (value_bound : |value| ≤ valueBound)
    (coefficient_bound : value ≠ 0 → |coefficient| ≤ coefficientBound) :
    |coefficient * value| ≤ coefficientBound * valueBound := by
  by_cases value_zero : value = 0
  · rw [value_zero, mul_zero, abs_zero]
    exact mul_nonneg coefficientBound_nonneg ((abs_nonneg value).trans value_bound)
  · rw [abs_mul]
    exact mul_le_mul (coefficient_bound value_zero) value_bound
      (abs_nonneg value) coefficientBound_nonneg

/-- The triangle inequality bounds the absolute value of a difference by a sum. -/
private lemma abs_sub_le_sum (left right : ℝ) :
    |left - right| ≤ |left| + |right| := by
  simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le left 0 right)

/-- The uncentered lowering term has a coarse bound linear in the window radius. -/
private lemma lowerStep_first_bound
    {supportRadius : ℝ} {differenceConstants : ℕ → ℝ}
    {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (radius_nonneg : 0 ≤ supportRadius) (flux : ℝ) (flux_nonneg : 0 ≤ flux)
    (northern : flux * ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 ≤ 1 / 2)
    (symbol : IsSymbol supportRadius differenceConstants windowNumber sequence)
    (index : ℕ) :
    |(if index = 0 then 0 else
      Real.sqrt index * (sequence (index - 1) /
        Real.sqrt (1 - flux * ((index : ℝ) - 1))))| ≤
      2 * ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| := by
  have enlarged_nonneg : 0 ≤ (windowNumber : ℝ) + (supportRadius + 2) := by
    positivity
  by_cases index_zero : index = 0
  · simp only [ite_eq_left index_zero, abs_zero]
    positivity
  · rw [ite_eq_right index_zero]
    have coefficient_bound : sequence (index - 1) ≠ 0 →
        |Real.sqrt (index : ℝ) / Real.sqrt (1 - flux * ((index : ℝ) - 1))| ≤
          2 * ((windowNumber : ℝ) + (supportRadius + 2)) := by
      intro previous_nonzero
      have previous_bound := symbol_index_sq_bound symbol (index - 1) previous_nonzero
      have predecessor_cast :
          ((index - 1 : ℕ) : ℝ) + 1 = (index : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ index by omega))
      have index_bound :
          (index : ℝ) ≤ ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 := by
        linarith
      exact sqrt_ratio_bound enlarged_nonneg flux_nonneg northern index_bound
        (by linarith)
    have weighted_bound := active_product_abs_bound
      (show 0 ≤ 2 * ((windowNumber : ℝ) + (supportRadius + 2)) by positivity)
      (symbol_value_bound symbol (index - 1)) coefficient_bound
    calc
      |Real.sqrt (index : ℝ) * (sequence (index - 1) /
          Real.sqrt (1 - flux * ((index : ℝ) - 1)))| =
          |(Real.sqrt (index : ℝ) / Real.sqrt (1 - flux * ((index : ℝ) - 1))) *
            sequence (index - 1)| := by congr 1; ring
      _ ≤ _ := weighted_bound

/-- The centered lowering coefficient is bounded by twice the enlarged window radius. -/
private lemma lowerStep_center_bound
    {supportRadius : ℝ} {windowNumber : ℕ}
    (radius_nonneg : 0 ≤ supportRadius) (window_positive : 1 ≤ windowNumber)
    (flux : ℝ) (flux_nonneg : 0 ≤ flux)
    (northern : flux * ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 ≤ 1 / 2) :
    |Real.sqrt (((windowNumber : ℝ) ^ 2 - 1) /
      (1 - flux * ((windowNumber : ℝ) ^ 2 - 1)))| ≤
        2 * ((windowNumber : ℝ) + (supportRadius + 2)) := by
  have center_range := step_center_range radius_nonneg window_positive
  exact sqrt_quotient_bound (by positivity) flux_nonneg northern
    center_range.2 center_range.2

/-- The lowering step has a coarse global bound linear in the window radius. -/
private lemma lowerStep_abs_bound
    {supportRadius : ℝ} {differenceConstants : ℕ → ℝ}
    {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (radius_nonneg : 0 ≤ supportRadius) (window_positive : 1 ≤ windowNumber)
    (flux : ℝ) (flux_nonneg : 0 ≤ flux)
    (northern : flux * ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 ≤ 1 / 2)
    (symbol : IsSymbol supportRadius differenceConstants windowNumber sequence)
    (index : ℕ) :
    |lowerStep flux windowNumber sequence index| ≤
      4 * ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| := by
  have first_bound :=
    lowerStep_first_bound radius_nonneg flux flux_nonneg northern symbol index
  have center_bound :
      |Real.sqrt (((windowNumber : ℝ) ^ 2 - 1) /
        (1 - flux * ((windowNumber : ℝ) ^ 2 - 1))) * sequence index| ≤
          2 * ((windowNumber : ℝ) + (supportRadius + 2)) *
            |differenceConstants 0| := by
    rw [abs_mul]
    exact mul_le_mul
      (lowerStep_center_bound radius_nonneg window_positive flux flux_nonneg northern)
      (symbol_value_bound symbol index) (abs_nonneg _) (by positivity)
  calc
    |lowerStep flux windowNumber sequence index| ≤
        |(if index = 0 then 0 else
          Real.sqrt index * (sequence (index - 1) /
            Real.sqrt (1 - flux * ((index : ℝ) - 1))))| +
        |Real.sqrt (((windowNumber : ℝ) ^ 2 - 1) /
          (1 - flux * ((windowNumber : ℝ) ^ 2 - 1))) * sequence index| :=
      abs_sub_le_sum _ _
    _ ≤ 2 * ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| +
        2 * ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| :=
      add_le_add first_bound center_bound
    _ = _ := by ring

/-- The uncentered raising term is bounded by the enlarged radius times the zeroth constant. -/
private lemma raiseStep_first_bound
    {supportRadius : ℝ} {differenceConstants : ℕ → ℝ}
    {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (radius_nonneg : 0 ≤ supportRadius) (flux : ℝ) (flux_nonneg : 0 ≤ flux)
    (symbol : IsSymbol supportRadius differenceConstants windowNumber sequence)
    (index : ℕ) :
    |Real.sqrt ((index : ℝ) + 1) * Real.sqrt (1 - flux * index) *
      sequence (index + 1)| ≤
        ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| := by
  have enlarged_nonneg : 0 ≤ (windowNumber : ℝ) + (supportRadius + 2) := by
    positivity
  have coefficient_bound : sequence (index + 1) ≠ 0 →
      |Real.sqrt ((index : ℝ) + 1) * Real.sqrt (1 - flux * index)| ≤
        (windowNumber : ℝ) + (supportRadius + 2) := by
    intro next_nonzero
    have next_bound := symbol_index_sq_bound symbol (index + 1) next_nonzero
    simp only [Nat.cast_add, Nat.cast_one] at next_bound
    have numerator_bound :
        (index : ℝ) + 1 ≤ ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 := by
      linarith
    exact sqrt_product_bound enlarged_nonneg flux_nonneg numerator_bound
      (Nat.cast_nonneg index)
  exact active_product_abs_bound enlarged_nonneg
    (symbol_value_bound symbol (index + 1)) coefficient_bound

/-- The centered raising coefficient is bounded by the enlarged window radius. -/
private lemma raiseStep_center_bound
    {supportRadius : ℝ} {windowNumber : ℕ}
    (radius_nonneg : 0 ≤ supportRadius) (window_positive : 1 ≤ windowNumber)
    (flux : ℝ) (flux_nonneg : 0 ≤ flux) :
    |Real.sqrt (((windowNumber : ℝ) ^ 2 - 1) *
      (1 - flux * ((windowNumber : ℝ) ^ 2 - 1)))| ≤
        (windowNumber : ℝ) + (supportRadius + 2) := by
  have center_range := step_center_range radius_nonneg window_positive
  exact sqrt_damped_bound (by positivity) flux_nonneg center_range.2

/-- The raising step has the same coarse global bound as the lowering step. -/
private lemma raiseStep_abs_bound
    {supportRadius : ℝ} {differenceConstants : ℕ → ℝ}
    {windowNumber : ℕ} {sequence : ℕ → ℝ}
    (radius_nonneg : 0 ≤ supportRadius) (window_positive : 1 ≤ windowNumber)
    (flux : ℝ) (flux_nonneg : 0 ≤ flux)
    (symbol : IsSymbol supportRadius differenceConstants windowNumber sequence)
    (index : ℕ) :
    |raiseStep flux windowNumber sequence index| ≤
      4 * ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| := by
  have first_bound := raiseStep_first_bound radius_nonneg flux flux_nonneg symbol index
  have center_bound :
      |Real.sqrt (((windowNumber : ℝ) ^ 2 - 1) *
        (1 - flux * ((windowNumber : ℝ) ^ 2 - 1))) * sequence index| ≤
          ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| := by
    rw [abs_mul]
    exact mul_le_mul
      (raiseStep_center_bound radius_nonneg window_positive flux flux_nonneg)
      (symbol_value_bound symbol index) (abs_nonneg _) (by positivity)
  have product_nonneg :
      0 ≤ ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| := by
    positivity
  calc
    |raiseStep flux windowNumber sequence index| ≤
        |Real.sqrt ((index : ℝ) + 1) * Real.sqrt (1 - flux * index) *
          sequence (index + 1)| +
        |Real.sqrt (((windowNumber : ℝ) ^ 2 - 1) *
          (1 - flux * ((windowNumber : ℝ) ^ 2 - 1))) * sequence index| :=
      abs_sub_le_sum _ _
    _ ≤ ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| +
        ((windowNumber : ℝ) + (supportRadius + 2)) * |differenceConstants 0| :=
      add_le_add first_bound center_bound
    _ ≤ _ := by nlinarith

/-- A bound for bounded window numbers can be rewritten with the required reciprocal power. -/
private lemma reciprocal_power_transfer
    {windowNumber : ℕ} {ceiling baseBound value : ℝ}
    (window_positive : 1 ≤ windowNumber)
    (window_le : (windowNumber : ℝ) ≤ ceiling)
    (base_nonneg : 0 ≤ baseBound) (order : ℕ)
    (value_bound : value ≤ baseBound) :
    value ≤ baseBound * ceiling ^ order / (windowNumber : ℝ) ^ order := by
  have window_real_positive : 0 < (windowNumber : ℝ) := by
    exact_mod_cast (show 0 < windowNumber by omega)
  have power_nonneg : 0 ≤ (windowNumber : ℝ) ^ order :=
    pow_nonneg (Nat.cast_nonneg windowNumber) order
  have power_bound : (windowNumber : ℝ) ^ order ≤ ceiling ^ order := by
    gcongr
  apply (le_div_iff₀ (pow_pos window_real_positive order)).2
  exact (mul_le_mul_of_nonneg_right value_bound power_nonneg).trans
    (mul_le_mul_of_nonneg_left power_bound base_nonneg)

/-- All difference orders are controlled uniformly when the window number has a fixed ceiling. -/
private lemma bounded_window_step_difference_bound
    (supportRadius : ℝ) (differenceConstants : ℕ → ℝ)
    (radius_nonneg : 0 ≤ supportRadius) (order : ℕ)
    (ceiling : ℝ) (ceiling_nonneg : 0 ≤ ceiling) :
    ∃ bound : ℝ, ∀ (windowNumber : ℕ) (flux : ℝ)
      (sequence : ℕ → ℝ) (index : ℕ),
      1 ≤ windowNumber → (windowNumber : ℝ) ≤ ceiling → 0 ≤ flux →
      flux * ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 ≤ 1 / 2 →
      IsSymbol supportRadius differenceConstants windowNumber sequence →
      |(fwdDiff 1)^[order] (lowerStep flux windowNumber sequence) index| ≤
          bound / (windowNumber : ℝ) ^ order ∧
      |(fwdDiff 1)^[order] (raiseStep flux windowNumber sequence) index| ≤
          bound / (windowNumber : ℝ) ^ order := by
  let baseBound : ℝ := 4 * (ceiling + (supportRadius + 2)) * |differenceConstants 0|
  refine ⟨(2 : ℝ) ^ order * baseBound * ceiling ^ order, ?_⟩
  intro windowNumber flux sequence index window_positive window_le flux_nonneg northern symbol
  have base_nonneg : 0 ≤ baseBound := by
    dsimp [baseBound]
    positivity
  have lower_bound : ∀ position, |lowerStep flux windowNumber sequence position| ≤
      baseBound := by
    intro position
    refine (lowerStep_abs_bound radius_nonneg window_positive flux flux_nonneg
      northern symbol position).trans ?_
    dsimp [baseBound]
    gcongr
  have upper_bound : ∀ position, |raiseStep flux windowNumber sequence position| ≤
      baseBound := by
    intro position
    refine (raiseStep_abs_bound radius_nonneg window_positive flux flux_nonneg
      symbol position).trans ?_
    dsimp [baseBound]
    gcongr
  have combined_nonneg : 0 ≤ (2 : ℝ) ^ order * baseBound := by positivity
  constructor
  · exact reciprocal_power_transfer window_positive window_le combined_nonneg order
      (iterate_fwdDiff_abs_bound _ baseBound lower_bound order index)
  · exact reciprocal_power_transfer window_positive window_le combined_nonneg order
      (iterate_fwdDiff_abs_bound _ baseBound upper_bound order index)

/-- Taking differences commutes with translating a sequence by one index. -/
private lemma iterate_fwdDiff_shift_one
    (sequence : ℕ → ℝ) (order index : ℕ) :
    (fwdDiff 1)^[order] (fun position => sequence (position + 1)) index =
      (fwdDiff 1)^[order] sequence (index + 1) := by
  exact fwdDiff_iter_comp_add 1 sequence 1 order index

/-- Differencing a sequence first adds one to the total difference order. -/
private lemma iterate_fwdDiff_after
    (sequence : ℕ → ℝ) (order index : ℕ) :
    (fwdDiff 1)^[order] (fwdDiff 1 sequence) index =
      (fwdDiff 1)^[order + 1] sequence index := by
  rw [Function.iterate_succ_apply]

/-- The discrete product rule reduces the next order to two products of lower order. -/
private lemma iterate_fwdDiff_product_succ
    (left right : ℕ → ℝ) (order index : ℕ) :
    (fwdDiff 1)^[order + 1] (fun position => left position * right position) index =
      (fwdDiff 1)^[order]
        (fun position => left (position + 1) * fwdDiff 1 right position) index +
      (fwdDiff 1)^[order]
        (fun position => fwdDiff 1 left position * right position) index := by
  have product_rule :
      fwdDiff 1 (fun position => left position * right position) =
        (fun position => left (position + 1) * fwdDiff 1 right position) +
        (fun position => fwdDiff 1 left position * right position) := by
    funext position
    change left (position + 1) * right (position + 1) - left position * right position =
      left (position + 1) * (right (position + 1) - right position) +
        (left (position + 1) - left position) * right position
    ring
  rw [Function.iterate_succ_apply, product_rule]
  simpa only [Pi.add_apply] using congrFun
    (fwdDiff_iter_add 1
      (fun position => left (position + 1) * fwdDiff 1 right position)
      (fun position => fwdDiff 1 left position * right position) order) index

/-- A local difference bound controls precisely the triangular stencil needed for products. -/
private def LocalDifferenceBound
    (sequence : ℕ → ℝ) (scale bound : ℝ) (order index : ℕ) : Prop :=
  ∀ level offset : ℕ, level + offset ≤ order →
    |(fwdDiff 1)^[level] sequence (index + offset)| ≤ bound / scale ^ level

/-- Translating consumes one position in the triangular difference stencil. -/
private lemma localDifferenceBound_shift
    {sequence : ℕ → ℝ} {scale bound : ℝ} {order index : ℕ}
    (estimate : LocalDifferenceBound sequence scale bound (order + 1) index) :
    LocalDifferenceBound (fun position => sequence (position + 1))
      scale bound order index := by
  intro level offset total_le
  rw [iterate_fwdDiff_shift_one]
  simpa only [Nat.add_assoc] using
    (estimate level (offset + 1) (by omega))

/-- Differencing consumes one order and divides the local bound by the scale. -/
private lemma localDifferenceBound_difference
    {sequence : ℕ → ℝ} {scale bound : ℝ} {order index : ℕ}
    (estimate : LocalDifferenceBound sequence scale bound (order + 1) index) :
    LocalDifferenceBound (fwdDiff 1 sequence) scale (bound / scale) order index := by
  intro level offset total_le
  rw [iterate_fwdDiff_after]
  calc
    |(fwdDiff 1)^[level + 1] sequence (index + offset)| ≤
        bound / scale ^ (level + 1) :=
      estimate (level + 1) offset (by omega)
    _ = (bound / scale) / scale ^ level := by
      simp only [div_div, pow_succ']

/-- A local difference bound remains valid after reducing its maximum order by one. -/
private lemma localDifferenceBound_restrict
    {sequence : ℕ → ℝ} {scale bound : ℝ} {order index : ℕ}
    (estimate : LocalDifferenceBound sequence scale bound (order + 1) index) :
    LocalDifferenceBound sequence scale bound order index := by
  intro level offset total_le
  exact estimate level offset (by omega)

/-- The two branches of the discrete product rule have the same combined scale. -/
private lemma two_scaled_product_bounds
    {scale leftBound rightBound leftValue rightValue : ℝ} (order : ℕ)
    (left_estimate :
      |leftValue| ≤ (2 : ℝ) ^ order * leftBound * (rightBound / scale) / scale ^ order)
    (right_estimate :
      |rightValue| ≤ (2 : ℝ) ^ order * (leftBound / scale) * rightBound / scale ^ order) :
    |leftValue + rightValue| ≤
      (2 : ℝ) ^ (order + 1) * leftBound * rightBound / scale ^ (order + 1) := by
  calc
    |leftValue + rightValue| ≤ |leftValue| + |rightValue| := by
      simpa only [sub_neg_eq_add, abs_neg] using
        (abs_sub_le_sum leftValue (-rightValue))
    _ ≤ (2 : ℝ) ^ order * leftBound * (rightBound / scale) / scale ^ order +
        (2 : ℝ) ^ order * (leftBound / scale) * rightBound / scale ^ order :=
      add_le_add left_estimate right_estimate
    _ = (2 : ℝ) ^ (order + 1) * leftBound * rightBound / scale ^ (order + 1) := by
      simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
      ring

/-- Local scaled bounds for both factors imply a scaled bound for their product difference. -/
private lemma localDifferenceBound_product_value
    (scale : ℝ) (scale_positive : 0 < scale) (order : ℕ) :
    ∀ (left right : ℕ → ℝ) (index : ℕ) (leftBound rightBound : ℝ),
      0 ≤ leftBound → 0 ≤ rightBound →
      LocalDifferenceBound left scale leftBound order index →
      LocalDifferenceBound right scale rightBound order index →
      |(fwdDiff 1)^[order] (fun position => left position * right position) index| ≤
        (2 : ℝ) ^ order * leftBound * rightBound / scale ^ order := by
  induction order with
  | zero =>
      intro left right index leftBound rightBound left_nonneg right_nonneg
        leftEstimate rightEstimate
      have left_value : |left index| ≤ leftBound := by
        simpa using leftEstimate 0 0 (by omega)
      have right_value : |right index| ≤ rightBound := by
        simpa using rightEstimate 0 0 (by omega)
      simpa [abs_mul] using
        (mul_le_mul left_value right_value (abs_nonneg _) left_nonneg)
  | succ order inductionHypothesis =>
      intro left right index leftBound rightBound left_nonneg right_nonneg
        leftEstimate rightEstimate
      have first := inductionHypothesis
        (fun position => left (position + 1)) (fwdDiff 1 right)
        index leftBound (rightBound / scale)
        left_nonneg (div_nonneg right_nonneg (le_of_lt scale_positive))
        (localDifferenceBound_shift leftEstimate)
        (localDifferenceBound_difference rightEstimate)
      have second := inductionHypothesis
        (fwdDiff 1 left) right index (leftBound / scale) rightBound
        (div_nonneg left_nonneg (le_of_lt scale_positive)) right_nonneg
        (localDifferenceBound_difference leftEstimate)
        (localDifferenceBound_restrict rightEstimate)
      rw [iterate_fwdDiff_product_succ]
      exact two_scaled_product_bounds order first second

/-- An iterated forward difference depends only on the values in its finite stencil. -/
private lemma iterate_fwdDiff_congr {left right : ℕ → ℝ} (order : ℕ) :
    ∀ index : ℕ, (∀ offset ≤ order, left (index + offset) = right (index + offset)) →
      (fwdDiff 1)^[order] left index = (fwdDiff 1)^[order] right index := by
  induction order with
  | zero =>
      intro index agree
      simpa using agree 0 le_rfl
  | succ order inductionHypothesis =>
      intro index agree
      have next_agree : ∀ offset ≤ order,
          left (index + 1 + offset) = right (index + 1 + offset) := by
        intro offset offset_le
        have shifted := agree (offset + 1) (by omega)
        rwa [show index + (offset + 1) = index + 1 + offset by omega] at shifted
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change (fwdDiff 1)^[order] left (index + 1) - (fwdDiff 1)^[order] left index =
        (fwdDiff 1)^[order] right (index + 1) - (fwdDiff 1)^[order] right index
      rw [inductionHypothesis index (fun offset offset_le => agree offset (by omega)),
        inductionHypothesis (index + 1) next_agree]

/-- A local difference bound passes to a sequence with the same values on the stencil. -/
private lemma localDifferenceBound_congr
    {left right : ℕ → ℝ} {scale bound : ℝ} {order index : ℕ}
    (agree : ∀ offset ≤ order, left (index + offset) = right (index + offset))
    (estimate : LocalDifferenceBound left scale bound order index) :
    LocalDifferenceBound right scale bound order index := by
  intro level offset total_le
  rw [← iterate_fwdDiff_congr (left := left) level (index + offset) (fun position position_le => by
    rw [Nat.add_assoc]
    exact agree (offset + position) (by omega))]
  exact estimate level offset total_le

/-- Value bounds and a bound for the first difference give a bound of one order more. -/
private lemma localDifferenceBound_succ
    {sequence : ℕ → ℝ} {scale bound : ℝ} {order index : ℕ}
    (value_bound : ∀ offset ≤ order + 1, |sequence (index + offset)| ≤ bound)
    (estimate : LocalDifferenceBound (fwdDiff 1 sequence) scale (bound / scale) order index) :
    LocalDifferenceBound sequence scale bound (order + 1) index := by
  intro level offset total_le
  cases level with
  | zero => simpa using value_bound offset (by omega)
  | succ level =>
      have step := estimate level offset (by omega)
      rwa [iterate_fwdDiff_after, div_div, ← pow_succ'] at step

/-- The constant of a local difference bound may be enlarged. -/
private lemma localDifferenceBound_mono
    {sequence : ℕ → ℝ} {scale bound larger : ℝ} {order index : ℕ}
    (scale_positive : 0 < scale) (bound_le : bound ≤ larger)
    (estimate : LocalDifferenceBound sequence scale bound order index) :
    LocalDifferenceBound sequence scale larger order index := by
  intro level offset total_le
  exact (estimate level offset total_le).trans
    (div_le_div_of_nonneg_right bound_le (pow_pos scale_positive level).le)

/-- Local difference bounds multiply, at the cost of a power of two. -/
private lemma localDifferenceBound_mul
    {left right : ℕ → ℝ} {scale leftBound rightBound : ℝ} {order index : ℕ}
    (scale_positive : 0 < scale) (left_nonneg : 0 ≤ leftBound) (right_nonneg : 0 ≤ rightBound)
    (leftEstimate : LocalDifferenceBound left scale leftBound order index)
    (rightEstimate : LocalDifferenceBound right scale rightBound order index) :
    LocalDifferenceBound (fun position => left position * right position) scale
      ((2 : ℝ) ^ order * leftBound * rightBound) order index := by
  intro level offset total_le
  refine (localDifferenceBound_product_value scale scale_positive level left right
    (index + offset) leftBound rightBound left_nonneg right_nonneg ?_ ?_).trans ?_
  · intro innerLevel innerOffset inner_le
    rw [Nat.add_assoc]
    exact leftEstimate innerLevel (offset + innerOffset) (by omega)
  · intro innerLevel innerOffset inner_le
    rw [Nat.add_assoc]
    exact rightEstimate innerLevel (offset + innerOffset) (by omega)
  · have power_le : (2 : ℝ) ^ level ≤ 2 ^ order :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr

/-- Local difference bounds add. -/
private lemma localDifferenceBound_add
    {left right : ℕ → ℝ} {scale leftBound rightBound : ℝ} {order index : ℕ}
    (leftEstimate : LocalDifferenceBound left scale leftBound order index)
    (rightEstimate : LocalDifferenceBound right scale rightBound order index) :
    LocalDifferenceBound (fun position => left position + right position) scale
      (leftBound + rightBound) order index := by
  intro level offset total_le
  have split : (fwdDiff 1)^[level] (fun position => left position + right position)
      (index + offset) = (fwdDiff 1)^[level] left (index + offset) +
        (fwdDiff 1)^[level] right (index + offset) :=
    congrFun (fwdDiff_iter_add 1 left right level) (index + offset)
  rw [split, add_div]
  exact (abs_add_le _ _).trans
    (add_le_add (leftEstimate level offset total_le) (rightEstimate level offset total_le))

/-- A constant sequence satisfies every local difference bound above its absolute value. -/
private lemma localDifferenceBound_const
    {value scale bound : ℝ} (scale_positive : 0 < scale) (value_bound : |value| ≤ bound)
    (order index : ℕ) :
    LocalDifferenceBound (fun _ => value) scale bound order index := by
  intro level offset _
  cases level with
  | zero => simpa using value_bound
  | succ level =>
      have bound_nonneg : 0 ≤ bound := (abs_nonneg value).trans value_bound
      rw [Function.iterate_succ_apply, fwdDiff_const, iterate_fwdDiff_zero, abs_zero]
      positivity

/-- An affine sequence with small slope satisfies a local difference bound. -/
private lemma localDifferenceBound_affine
    {intercept slope scale bound : ℝ} {order index : ℕ} (scale_positive : 0 < scale)
    (slope_bound : |slope| ≤ bound / scale)
    (value_bound : ∀ offset ≤ order, |intercept + slope * ((index + offset : ℕ) : ℝ)| ≤ bound) :
    LocalDifferenceBound (fun position => intercept + slope * (position : ℝ))
      scale bound order index := by
  cases order with
  | zero =>
      intro level offset total_le
      obtain rfl : level = 0 := by omega
      simpa using value_bound offset (by omega)
  | succ order =>
      refine localDifferenceBound_succ value_bound ?_
      have slope_eq : fwdDiff 1 (fun position : ℕ => intercept + slope * (position : ℝ)) =
          fun _ => slope := by
        funext position
        change intercept + slope * ((position + 1 : ℕ) : ℝ) -
          (intercept + slope * (position : ℝ)) = slope
        push_cast
        ring
      rw [slope_eq]
      exact localDifferenceBound_const scale_positive slope_bound order index

/-- Changing the sign keeps a local difference bound. -/
private lemma localDifferenceBound_neg
    {sequence : ℕ → ℝ} {scale bound : ℝ} {order index : ℕ}
    (estimate : LocalDifferenceBound sequence scale bound order index) :
    LocalDifferenceBound (fun position => -sequence position) scale bound order index := by
  intro level offset total_le
  have flip := congrFun (fwdDiff_iter_const_smul (h := 1) (-1 : ℝ) sequence level)
    (index + offset)
  have shape : ((-1 : ℝ) • sequence) = fun position => -sequence position := by
    funext position
    simp
  rw [shape] at flip
  rw [flip, Pi.smul_apply, smul_eq_mul, neg_one_mul, abs_neg]
  exact estimate level offset total_le

/-- The reciprocal of a sequence that stays away from zero keeps a local difference bound. -/
private lemma localDifferenceBound_inv
    {lower : ℝ} (lower_positive : 0 < lower) {bound : ℝ} (bound_nonneg : 0 ≤ bound)
    (order : ℕ) :
    ∃ newBound : ℝ, 0 ≤ newBound ∧ ∀ (sequence : ℕ → ℝ) (scale : ℝ) (index : ℕ), 0 < scale →
      LocalDifferenceBound sequence scale bound order index →
      (∀ offset ≤ order, lower ≤ sequence (index + offset)) →
      LocalDifferenceBound (fun position => (sequence position)⁻¹) scale newBound order index := by
  induction order with
  | zero =>
      refine ⟨lower⁻¹, by positivity, ?_⟩
      intro sequence scale index _ _ lower_bound level offset total_le
      obtain rfl : level = 0 := by omega
      have value_lower := lower_bound offset (by omega)
      have value_positive := lower_positive.trans_le value_lower
      simp only [Function.iterate_zero, id_eq, pow_zero, div_one]
      rw [abs_of_pos (inv_pos.mpr value_positive)]
      exact inv_anti₀ lower_positive value_lower
  | succ order inductionHypothesis =>
      obtain ⟨oldBound, old_nonneg, oldEstimate⟩ := inductionHypothesis
      refine ⟨max lower⁻¹ ((2 : ℝ) ^ order * bound * ((2 : ℝ) ^ order * oldBound * oldBound)),
        le_max_of_le_left (by positivity), ?_⟩
      intro sequence scale index scale_positive estimate lower_bound
      have value_positive : ∀ offset ≤ order + 1, 0 < sequence (index + offset) :=
        fun offset offset_le => lower_positive.trans_le (lower_bound offset offset_le)
      refine localDifferenceBound_succ ?_ ?_
      · intro offset offset_le
        rw [abs_of_pos (inv_pos.mpr (value_positive offset offset_le))]
        exact (inv_anti₀ lower_positive (lower_bound offset offset_le)).trans (le_max_left _ _)
      · have here := oldEstimate sequence scale index scale_positive
          (localDifferenceBound_restrict estimate)
          (fun offset offset_le => lower_bound offset (by omega))
        have next := oldEstimate (fun position => sequence (position + 1)) scale index
          scale_positive (localDifferenceBound_shift estimate)
          (fun offset offset_le => lower_bound (offset + 1) (by omega))
        have negative : LocalDifferenceBound (fun position => -(fwdDiff 1 sequence position))
            scale (bound / scale) order index :=
          localDifferenceBound_neg (localDifferenceBound_difference estimate)
        have product := localDifferenceBound_mul scale_positive (by positivity) (by positivity)
          negative (localDifferenceBound_mul scale_positive old_nonneg old_nonneg next here)
        refine localDifferenceBound_congr ?_ (localDifferenceBound_mono scale_positive ?_ product)
        · intro offset offset_le
          have here_nonzero := (value_positive offset (by omega)).ne'
          have next_nonzero := (value_positive (offset + 1) (by omega)).ne'
          rw [← Nat.add_assoc] at next_nonzero
          change -(sequence (index + offset + 1) - sequence (index + offset)) *
            ((sequence (index + offset + 1))⁻¹ * (sequence (index + offset))⁻¹) =
              (sequence (index + offset + 1))⁻¹ - (sequence (index + offset))⁻¹
          field_simp
          ring
        · calc
            (2 : ℝ) ^ order * (bound / scale) * ((2 : ℝ) ^ order * oldBound * oldBound) =
                (2 : ℝ) ^ order * bound * ((2 : ℝ) ^ order * oldBound * oldBound) / scale := by
              ring
            _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) scale_positive.le

/-- The square root of a sequence that stays away from zero keeps a local difference bound. -/
private lemma localDifferenceBound_sqrt
    {lower : ℝ} (lower_positive : 0 < lower) {bound : ℝ} (bound_nonneg : 0 ≤ bound)
    (order : ℕ) :
    ∃ newBound : ℝ, 0 ≤ newBound ∧ ∀ (sequence : ℕ → ℝ) (scale : ℝ) (index : ℕ), 0 < scale →
      LocalDifferenceBound sequence scale bound order index →
      (∀ offset ≤ order, lower ≤ sequence (index + offset)) →
      LocalDifferenceBound (fun position => Real.sqrt (sequence position))
        scale newBound order index := by
  induction order with
  | zero =>
      refine ⟨Real.sqrt bound, Real.sqrt_nonneg _, ?_⟩
      intro sequence scale index _ estimate _ level offset total_le
      obtain rfl : level = 0 := by omega
      have value_bound : |sequence (index + offset)| ≤ bound := by
        simpa using estimate 0 offset (by omega)
      simp only [Function.iterate_zero, id_eq, pow_zero, div_one]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans value_bound)
  | succ order inductionHypothesis =>
      obtain ⟨oldBound, old_nonneg, oldEstimate⟩ := inductionHypothesis
      obtain ⟨invBound, inv_nonneg, invEstimate⟩ := localDifferenceBound_inv
        (Real.sqrt_pos.mpr lower_positive) (add_nonneg old_nonneg old_nonneg) order
      refine ⟨max (Real.sqrt bound) ((2 : ℝ) ^ order * bound * invBound),
        le_max_of_le_left (Real.sqrt_nonneg _), ?_⟩
      intro sequence scale index scale_positive estimate lower_bound
      have value_positive : ∀ offset ≤ order + 1, 0 < sequence (index + offset) :=
        fun offset offset_le => lower_positive.trans_le (lower_bound offset offset_le)
      refine localDifferenceBound_succ ?_ ?_
      · intro offset offset_le
        have value_bound : |sequence (index + offset)| ≤ bound := by
          simpa using estimate 0 offset (by omega)
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_sqrt ((le_abs_self _).trans value_bound)).trans (le_max_left _ _)
      · have here := oldEstimate sequence scale index scale_positive
          (localDifferenceBound_restrict estimate)
          (fun offset offset_le => lower_bound offset (by omega))
        have next := oldEstimate (fun position => sequence (position + 1)) scale index
          scale_positive (localDifferenceBound_shift estimate)
          (fun offset offset_le => lower_bound (offset + 1) (by omega))
        have inverse := invEstimate _ scale index scale_positive
          (localDifferenceBound_add next here) (fun offset offset_le =>
            (Real.sqrt_le_sqrt (lower_bound offset (by omega))).trans
              (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
        have product := localDifferenceBound_mul scale_positive (by positivity) inv_nonneg
          (localDifferenceBound_difference estimate) inverse
        refine localDifferenceBound_congr ?_ (localDifferenceBound_mono scale_positive ?_ product)
        · intro offset offset_le
          have here_positive := value_positive offset (by omega)
          have next_positive := value_positive (offset + 1) (by omega)
          rw [← Nat.add_assoc] at next_positive
          have here_square := Real.sq_sqrt here_positive.le
          have next_square := Real.sq_sqrt next_positive.le
          have sum_positive := add_pos (Real.sqrt_pos.mpr next_positive)
            (Real.sqrt_pos.mpr here_positive)
          change (sequence (index + offset + 1) - sequence (index + offset)) *
            (Real.sqrt (sequence (index + offset + 1)) + Real.sqrt (sequence (index + offset)))⁻¹ =
              Real.sqrt (sequence (index + offset + 1)) - Real.sqrt (sequence (index + offset))
          rw [← div_eq_mul_inv, div_eq_iff sum_positive.ne']
          linear_combination here_square - next_square
        · calc
            (2 : ℝ) ^ order * (bound / scale) * invBound =
                (2 : ℝ) ^ order * bound * invBound / scale := by ring
            _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) scale_positive.le

/-- A stencil near a large window stays in a fixed range around the square of the window number. -/
private lemma large_window_range
    {radius window : ℝ} {order position anchor : ℕ}
    (order_le : (order : ℝ) + 1 ≤ radius) (window_large : 4 * radius + 8 < window)
    (localized : |Real.sqrt (1 + (anchor : ℝ)) - window| ≤ radius)
    (anchor_le : anchor ≤ position + 1) (position_le : position ≤ anchor + order) :
    window ^ 2 / 2 ≤ (position : ℝ) + 1 ∧ (position : ℝ) + 1 ≤ 25 / 16 * window ^ 2 ∧
      |(position : ℝ) + 1 - window ^ 2| ≤ 3 * radius * window := by
  have order_nonneg : (0 : ℝ) ≤ order := Nat.cast_nonneg order
  have anchor_real : (anchor : ℝ) ≤ position + 1 := by exact_mod_cast anchor_le
  have position_real : (position : ℝ) ≤ anchor + order := by exact_mod_cast position_le
  have root_square := Real.sq_sqrt (show 0 ≤ 1 + (anchor : ℝ) by positivity)
  obtain ⟨root_lower, root_upper⟩ := abs_le.mp localized
  set root := Real.sqrt (1 + (anchor : ℝ))
  have square_lower : (window - radius) ^ 2 ≤ root ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have square_upper : root ^ 2 ≤ (window + radius) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have cross : radius * (4 * radius + 8) ≤ radius * window :=
    mul_le_mul_of_nonneg_left window_large.le (by linarith)
  have window_square : (4 * radius + 8) * window ≤ window * window :=
    mul_le_mul_of_nonneg_right window_large.le (by linarith)
  refine ⟨by nlinarith, by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Square roots of numbers of size `window ^ 2` are Lipschitz with constant `4 / window`. -/
private lemma sqrt_sub_sqrt_bound
    {window left right gap : ℝ} (window_positive : 0 < window)
    (left_lower : window ^ 2 / 16 ≤ left) (right_nonneg : 0 ≤ right)
    (gap_bound : |left - right| ≤ gap * window) :
    |Real.sqrt left - Real.sqrt right| ≤ 4 * gap := by
  have left_nonneg : 0 ≤ left := le_trans (by positivity) left_lower
  have root_lower : window / 4 ≤ Real.sqrt left :=
    Real.le_sqrt_of_sq_le (by linarith [show (window / 4) ^ 2 = window ^ 2 / 16 by ring])
  have right_root := Real.sqrt_nonneg right
  have factor : |Real.sqrt left - Real.sqrt right| * (Real.sqrt left + Real.sqrt right) =
      |left - right| := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt left + Real.sqrt right by linarith), ← abs_mul]
    congr 1
    linear_combination Real.sq_sqrt left_nonneg - Real.sq_sqrt right_nonneg
  have scaled : |Real.sqrt left - Real.sqrt right| * (window / 4) ≤ gap * window :=
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans (factor.le.trans gap_bound)
  have cancel : |Real.sqrt left - Real.sqrt right| * window ≤ 4 * gap * window := by linarith
  exact le_of_mul_le_mul_right cancel window_positive

/-- Near a large window the damping factor `1 - flux * position` lies between `1/5` and `1`. -/
private lemma damping_range
    {window flux position : ℝ} (flux_nonneg : 0 ≤ flux) (northern : flux * window ^ 2 ≤ 1 / 2)
    (position_nonneg : 0 ≤ position) (upper : position + 1 ≤ 25 / 16 * window ^ 2) :
    1 / 5 ≤ 1 - flux * position ∧ 1 - flux * position ≤ 1 := by
  have product_nonneg := mul_nonneg flux_nonneg position_nonneg
  have product_upper := mul_le_mul_of_nonneg_left
    (show position ≤ 25 / 16 * window ^ 2 by linarith) flux_nonneg
  constructor <;> nlinarith

/-- Near a large window both step coefficients differ from their centers by a bounded amount. -/
private lemma step_coefficient_center_bound
    {radius window flux position : ℝ} (radius_ge : 1 ≤ radius) (window_ge : 1 ≤ window)
    (flux_nonneg : 0 ≤ flux) (northern : flux * window ^ 2 ≤ 1 / 2)
    (position_nonneg : 0 ≤ position) (lower : window ^ 2 / 2 ≤ position + 1)
    (upper : position + 1 ≤ 25 / 16 * window ^ 2)
    (near : |position + 1 - window ^ 2| ≤ 3 * radius * window) :
    |Real.sqrt ((position + 1) / (1 - flux * position)) -
        Real.sqrt ((window ^ 2 - 1) / (1 - flux * (window ^ 2 - 1)))| ≤ 200 * radius ∧
      |Real.sqrt ((position + 1) * (1 - flux * position)) -
        Real.sqrt ((window ^ 2 - 1) * (1 - flux * (window ^ 2 - 1)))| ≤ 200 * radius := by
  obtain ⟨damping_lower, damping_upper⟩ :=
    damping_range flux_nonneg northern position_nonneg upper
  have center_nonneg : 0 ≤ window ^ 2 - 1 := by nlinarith
  have window_square : 1 ≤ window ^ 2 := by linarith
  have scale_ge : 1 ≤ radius * window := one_le_mul_of_one_le_of_one_le radius_ge window_ge
  have center_product_nonneg := mul_nonneg flux_nonneg center_nonneg
  have center_product_upper : flux * (window ^ 2 - 1) ≤ 1 / 2 := by nlinarith
  have position_product_nonneg := mul_nonneg flux_nonneg position_nonneg
  obtain ⟨near_lower, near_upper⟩ := abs_le.mp near
  set center := window ^ 2 - 1 with center_def
  have center_damping : 1 / 2 ≤ 1 - flux * center := by linarith
  have difference_bound : |position + 1 - center| ≤ 4 * (radius * window) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · have gap : |(position + 1) / (1 - flux * position) - center / (1 - flux * center)| ≤
        50 * radius * window := by
      have combined : (position + 1) / (1 - flux * position) - center / (1 - flux * center) =
          (position + 1 - center - flux * center) /
            ((1 - flux * position) * (1 - flux * center)) := by
        have first_nonzero : 1 - flux * position ≠ 0 := by linarith
        have second_nonzero : 1 - flux * center ≠ 0 := by linarith
        rw [div_sub_div _ _ first_nonzero second_nonzero]
        congr 1
        ring
      have denominator_lower :
          1 / 10 ≤ (1 - flux * position) * (1 - flux * center) := by nlinarith
      have numerator_bound :
          |position + 1 - center - flux * center| ≤ 5 * (radius * window) := by
        obtain ⟨first, second⟩ := abs_le.mp difference_bound
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [combined, abs_div, abs_of_pos (show
        0 < (1 - flux * position) * (1 - flux * center) by linarith),
        div_le_iff₀ (by linarith)]
      nlinarith
    have result := sqrt_sub_sqrt_bound (by linarith : 0 < window) (by
      rw [le_div_iff₀ (by linarith)]
      nlinarith) (div_nonneg center_nonneg (by linarith)) gap
    linarith
  · have gap : |(position + 1) * (1 - flux * position) - center * (1 - flux * center)| ≤
        50 * radius * window := by
      have combined : (position + 1) * (1 - flux * position) - center * (1 - flux * center) =
          (position + 1 - center) * (1 - (flux * position + flux * center)) + flux * center := by
        ring
      have factor_bound : |1 - (flux * position + flux * center)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have product_bound :
          |(position + 1 - center) * (1 - (flux * position + flux * center))| ≤
            4 * (radius * window) * 1 := by
        rw [abs_mul]
        exact mul_le_mul difference_bound factor_bound (abs_nonneg _) (by linarith)
      rw [combined]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg center_product_nonneg]
      linarith
    have result := sqrt_sub_sqrt_bound (by linarith : 0 < window) (by nlinarith)
      (mul_nonneg center_nonneg (by linarith)) gap
    linarith

/-- Near a large window both step coefficients have differences on the scale `window ^ 2`. -/
private lemma step_coefficient_difference_bound (order : ℕ) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ (window flux : ℝ) (index : ℕ), 1 ≤ window → 0 ≤ flux →
      flux * window ^ 2 ≤ 1 / 2 →
      (∀ offset ≤ order, window ^ 2 / 2 ≤ ((index + offset : ℕ) : ℝ) + 1 ∧
        ((index + offset : ℕ) : ℝ) + 1 ≤ 25 / 16 * window ^ 2) →
      LocalDifferenceBound (fun position =>
        Real.sqrt (((position : ℝ) + 1) / (1 - flux * (position : ℝ))))
          (window ^ 2) (bound * window) order index ∧
      LocalDifferenceBound (fun position =>
        Real.sqrt (((position : ℝ) + 1) * (1 - flux * (position : ℝ))))
          (window ^ 2) (bound * window) order index := by
  obtain ⟨invBound, inv_nonneg, invEstimate⟩ := localDifferenceBound_inv
    (show (0 : ℝ) < 1 / 5 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) order
  obtain ⟨lowerBound, lower_nonneg, lowerEstimate⟩ := localDifferenceBound_sqrt
    (show (0 : ℝ) < 1 / 10 by norm_num)
    (show (0 : ℝ) ≤ (2 : ℝ) ^ order * 2 * invBound by positivity) order
  obtain ⟨raiseBound, raise_nonneg, raiseEstimate⟩ := localDifferenceBound_sqrt
    (show (0 : ℝ) < 1 / 10 by norm_num)
    (show (0 : ℝ) ≤ (2 : ℝ) ^ order * 2 * 1 by positivity) order
  refine ⟨(2 : ℝ) ^ order * (lowerBound + raiseBound), by positivity, ?_⟩
  intro window flux index window_ge flux_nonneg northern range
  have window_positive : 0 < window := by linarith
  have scale_positive : 0 < window ^ 2 := by positivity
  have indexEstimate : LocalDifferenceBound
      (fun position => 1 / window ^ 2 + 1 / window ^ 2 * (position : ℝ))
      (window ^ 2) 2 order index := by
    refine localDifferenceBound_affine scale_positive ?_ ?_
    · rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by norm_num) scale_positive.le
    · intro offset offset_le
      have upper := (range offset offset_le).2
      rw [show 1 / window ^ 2 + 1 / window ^ 2 * ((index + offset : ℕ) : ℝ) =
        (((index + offset : ℕ) : ℝ) + 1) / window ^ 2 by ring,
        abs_of_nonneg (by positivity), div_le_iff₀ scale_positive]
      linarith
  have dampingEstimate : LocalDifferenceBound
      (fun position => 1 + -flux * (position : ℝ)) (window ^ 2) 1 order index := by
    refine localDifferenceBound_affine scale_positive ?_ ?_
    · rw [abs_neg, abs_of_nonneg flux_nonneg, le_div_iff₀ scale_positive]
      linarith
    · intro offset offset_le
      have damping := damping_range flux_nonneg northern
        (Nat.cast_nonneg (index + offset)) (range offset offset_le).2
      rw [neg_mul, ← sub_eq_add_neg, abs_of_nonneg (by linarith)]
      exact damping.2
  have damping_lower : ∀ offset ≤ order,
      1 / 5 ≤ 1 + -flux * ((index + offset : ℕ) : ℝ) := by
    intro offset offset_le
    rw [neg_mul, ← sub_eq_add_neg]
    exact (damping_range flux_nonneg northern
      (Nat.cast_nonneg (index + offset)) (range offset offset_le).2).1
  have index_lower : ∀ offset ≤ order,
      1 / 2 ≤ 1 / window ^ 2 + 1 / window ^ 2 * ((index + offset : ℕ) : ℝ) := by
    intro offset offset_le
    rw [show 1 / window ^ 2 + 1 / window ^ 2 * ((index + offset : ℕ) : ℝ) =
      (((index + offset : ℕ) : ℝ) + 1) / window ^ 2 by ring, le_div_iff₀ scale_positive]
    linarith [(range offset offset_le).1]
  have windowEstimate : LocalDifferenceBound (fun _ => window) (window ^ 2) window order index :=
    localDifferenceBound_const scale_positive (abs_of_pos window_positive).le order index
  have pull_out : ∀ value : ℝ, window * Real.sqrt (value / window ^ 2) = Real.sqrt value := by
    intro value
    rw [Real.sqrt_div' _ scale_positive.le, Real.sqrt_sq window_positive.le,
      mul_div_cancel₀ _ window_positive.ne']
  constructor
  · have rooted := lowerEstimate _ (window ^ 2) index scale_positive
      (localDifferenceBound_mul scale_positive (by norm_num) inv_nonneg indexEstimate
        (invEstimate _ (window ^ 2) index scale_positive dampingEstimate damping_lower)) (by
          intro offset offset_le
          have damping := damping_range flux_nonneg northern
            (Nat.cast_nonneg (index + offset)) (range offset offset_le).2
          have inverse_lower : 1 ≤ (1 + -flux * ((index + offset : ℕ) : ℝ))⁻¹ :=
            (one_le_inv₀ (by linarith [damping_lower offset offset_le])).mpr (by linarith)
          nlinarith [index_lower offset offset_le])
    refine localDifferenceBound_congr ?_ (localDifferenceBound_mono scale_positive ?_
      (localDifferenceBound_mul scale_positive window_positive.le lower_nonneg
        windowEstimate rooted))
    · intro offset _
      refine Eq.trans ?_ (pull_out _)
      congr 2
      rw [neg_mul, ← sub_eq_add_neg]
      ring
    · have extra : 0 ≤ (2 : ℝ) ^ order * raiseBound * window := by positivity
      linarith
  · have rooted := raiseEstimate _ (window ^ 2) index scale_positive
      (localDifferenceBound_mul scale_positive (by norm_num) (by norm_num) indexEstimate
        dampingEstimate) (by
          intro offset offset_le
          nlinarith [index_lower offset offset_le, damping_lower offset offset_le])
    refine localDifferenceBound_congr ?_ (localDifferenceBound_mono scale_positive ?_
      (localDifferenceBound_mul scale_positive window_positive.le raise_nonneg
        windowEstimate rooted))
    · intro offset _
      refine Eq.trans ?_ (pull_out _)
      congr 2
      ring
    · have extra : 0 ≤ (2 : ℝ) ^ order * lowerBound * window := by positivity
      linarith

/-- A coefficient with differences on the scale `window ^ 2` and bounded distance from its center
turns the difference and the value of a symbol into bounded local differences. -/
private lemma coefficient_times_symbol_bounds
    {window center coefficientBound centerBound symbolBound : ℝ}
    {coefficient sequence : ℕ → ℝ} {order index : ℕ} (window_ge : 1 ≤ window)
    (coefficient_nonneg : 0 ≤ coefficientBound) (center_nonneg : 0 ≤ centerBound)
    (symbol_nonneg : 0 ≤ symbolBound)
    (coefficientEstimate : LocalDifferenceBound coefficient (window ^ 2)
      (coefficientBound * window) order index)
    (center_bound : ∀ offset ≤ order, |coefficient (index + offset) - center| ≤ centerBound)
    (symbolEstimate : ∀ level ≤ order + 1, ∀ position,
      |(fwdDiff 1)^[level] sequence position| ≤ symbolBound / window ^ level) :
    LocalDifferenceBound (fun position => coefficient position * fwdDiff 1 sequence position)
        window ((2 : ℝ) ^ order * coefficientBound * symbolBound) order index ∧
      ∀ start : ℕ, LocalDifferenceBound
        (fun position => (coefficient position - center) * sequence (position + start))
        window ((2 : ℝ) ^ order * (coefficientBound + centerBound) * symbolBound) order index := by
  have window_positive : 0 < window := by linarith
  constructor
  · have coarse : LocalDifferenceBound coefficient window (coefficientBound * window)
        order index := by
      intro level offset total_le
      refine (coefficientEstimate level offset total_le).trans ?_
      have power_le : window ^ level ≤ (window ^ 2) ^ level :=
        pow_le_pow_left₀ window_positive.le (by nlinarith) level
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) power_le
    have difference : LocalDifferenceBound (fwdDiff 1 sequence) window (symbolBound / window)
        order index := by
      intro level offset total_le
      rw [iterate_fwdDiff_after, div_div, ← pow_succ']
      exact symbolEstimate (level + 1) (by omega) _
    refine localDifferenceBound_mono window_positive (le_of_eq ?_)
      (localDifferenceBound_mul window_positive (by positivity) (by positivity)
        coarse difference)
    field_simp
  · intro start
    have centered : LocalDifferenceBound (fun position => coefficient position - center)
        window (coefficientBound + centerBound) order index := by
      intro level offset total_le
      cases level with
      | zero =>
          simp only [Function.iterate_zero, id_eq, pow_zero, div_one]
          linarith [center_bound offset (by omega)]
      | succ level =>
          have same : fwdDiff 1 (fun position => coefficient position - center) =
              fwdDiff 1 coefficient := by
            funext position
            change coefficient (position + 1) - center - (coefficient position - center) =
              coefficient (position + 1) - coefficient position
            ring
          rw [Function.iterate_succ_apply, same, ← Function.iterate_succ_apply]
          refine (coefficientEstimate (level + 1) offset total_le).trans ?_
          have power_ge : window ≤ window ^ (level + 1) :=
            le_self_pow₀ window_ge (Nat.succ_ne_zero level)
          have power_positive : 0 < window ^ (level + 1) := by positivity
          rw [← pow_mul, mul_comm 2 (level + 1), pow_mul, sq,
            div_le_div_iff₀ (by positivity) power_positive]
          have grow := mul_le_mul_of_nonneg_left power_ge
            (mul_nonneg coefficient_nonneg power_positive.le)
          have extra : 0 ≤ centerBound * (window ^ (level + 1) * window ^ (level + 1)) := by
            positivity
          linarith
    have shifted : LocalDifferenceBound (fun position => sequence (position + start))
        window symbolBound order index := by
      intro level offset total_le
      rw [fwdDiff_iter_comp_add 1 sequence start level (index + offset)]
      exact symbolEstimate level (by omega) _
    exact localDifferenceBound_mul window_positive (by positivity) symbol_nonneg centered shifted

/-- For large window numbers the cancellation gives the step bound near the window. -/
private lemma large_window_local_step_difference_bound
    (supportRadius : ℝ) (differenceConstants : ℕ → ℝ)
    (radius_nonneg : 0 ≤ supportRadius) (order : ℕ) :
    ∃ bound : ℝ, ∀ (windowNumber : ℕ) (flux : ℝ)
      (sequence : ℕ → ℝ) (index : ℕ),
      1 ≤ windowNumber →
      4 * (supportRadius + (order : ℝ) + 3) < (windowNumber : ℝ) →
      0 ≤ flux →
      flux * ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 ≤ 1 / 2 →
      IsSymbol supportRadius differenceConstants windowNumber sequence →
      |Real.sqrt (1 + (index : ℝ)) - windowNumber| ≤
        supportRadius + 1 + (order : ℝ) →
      |(fwdDiff 1)^[order] (lowerStep flux windowNumber sequence) index| ≤
          bound / (windowNumber : ℝ) ^ order ∧
      |(fwdDiff 1)^[order] (raiseStep flux windowNumber sequence) index| ≤
          bound / (windowNumber : ℝ) ^ order := by
  obtain ⟨coefficientBound, coefficient_nonneg, coefficientEstimate⟩ :=
    step_coefficient_difference_bound order
  set radius : ℝ := supportRadius + 1 + (order : ℝ) with radius_def
  set symbolBound : ℝ := ∑ level ∈ Finset.range (order + 2), |differenceConstants level|
    with symbolBound_def
  have order_nonneg : (0 : ℝ) ≤ order := Nat.cast_nonneg order
  have radius_ge : 1 ≤ radius := by linarith
  have symbol_nonneg : 0 ≤ symbolBound := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(2 : ℝ) ^ order * (coefficientBound + 200 * radius) * symbolBound +
    (2 : ℝ) ^ order * coefficientBound * symbolBound, ?_⟩
  intro windowNumber flux sequence index _ window_large flux_nonneg northern symbol localized
  have window_gap : 4 * radius + 8 < (windowNumber : ℝ) := by linarith
  have window_ge : (1 : ℝ) ≤ windowNumber := by linarith
  have northern_center : flux * (windowNumber : ℝ) ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      flux_nonneg).trans northern
  have symbolEstimate : ∀ level ≤ order + 1, ∀ position,
      |(fwdDiff 1)^[level] sequence position| ≤ symbolBound / (windowNumber : ℝ) ^ level := by
    intro level level_le position
    refine (symbol.diff level position).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self _).trans (Finset.single_le_sum
      (f := fun level => |differenceConstants level|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))
  have range : ∀ start : ℕ, index ≤ start + 1 → start ≤ index → ∀ offset ≤ order,
      (windowNumber : ℝ) ^ 2 / 2 ≤ ((start + offset : ℕ) : ℝ) + 1 ∧
      ((start + offset : ℕ) : ℝ) + 1 ≤ 25 / 16 * (windowNumber : ℝ) ^ 2 ∧
      |((start + offset : ℕ) : ℝ) + 1 - (windowNumber : ℝ) ^ 2| ≤
        3 * radius * (windowNumber : ℝ) := by
    intro start index_le start_le offset offset_le
    exact large_window_range (order := order) (by linarith) window_gap localized
      (by omega) (by omega)
  have index_positive : index ≠ 0 := by
    rintro rfl
    have lower_end := (abs_le.mp localized).1
    simp only [Nat.cast_zero, add_zero, Real.sqrt_one] at lower_end
    linarith
  obtain ⟨previous, rfl⟩ := Nat.exists_eq_succ_of_ne_zero index_positive
  constructor
  · have lower_range := range previous (by omega) (by omega)
    have pieces := coefficient_times_symbol_bounds window_ge coefficient_nonneg
      (show 0 ≤ 200 * radius by linarith) symbol_nonneg
      (coefficientEstimate windowNumber flux previous window_ge flux_nonneg northern_center
        (fun offset offset_le => ⟨(lower_range offset offset_le).1,
          (lower_range offset offset_le).2.1⟩)).1
      (fun offset offset_le => (step_coefficient_center_bound radius_ge window_ge flux_nonneg
        northern_center (Nat.cast_nonneg _) (lower_range offset offset_le).1
        (lower_range offset offset_le).2.1 (lower_range offset offset_le).2.2).1) symbolEstimate
    have total := localDifferenceBound_add (pieces.2 1) (localDifferenceBound_neg pieces.1)
      order 0 (by omega)
    have rewritten : (fun position => lowerStep flux windowNumber sequence (position + 1)) =
        fun position : ℕ => (Real.sqrt (((position : ℝ) + 1) / (1 - flux * (position : ℝ))) -
          Real.sqrt (((windowNumber : ℝ) ^ 2 - 1) /
            (1 - flux * ((windowNumber : ℝ) ^ 2 - 1)))) * sequence (position + 1) +
          -(Real.sqrt (((position : ℝ) + 1) / (1 - flux * (position : ℝ))) *
            fwdDiff 1 sequence position) := by
      funext position
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ (position : ℝ) + 1)]
      simp only [lowerStep, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, fwdDiff]
      ring
    rw [Nat.succ_eq_add_one, ← iterate_fwdDiff_shift_one, rewritten]
    exact total
  · have raise_range := range (previous + 1) (by omega) (by omega)
    have pieces := coefficient_times_symbol_bounds window_ge coefficient_nonneg
      (show 0 ≤ 200 * radius by linarith) symbol_nonneg
      (coefficientEstimate windowNumber flux (previous + 1) window_ge flux_nonneg northern_center
        (fun offset offset_le => ⟨(raise_range offset offset_le).1,
          (raise_range offset offset_le).2.1⟩)).2
      (fun offset offset_le => (step_coefficient_center_bound radius_ge window_ge flux_nonneg
        northern_center (Nat.cast_nonneg _) (raise_range offset offset_le).1
        (raise_range offset offset_le).2.1 (raise_range offset offset_le).2.2).2) symbolEstimate
    have total := localDifferenceBound_add (pieces.2 0) pieces.1 order 0 (by omega)
    have rewritten : raiseStep flux windowNumber sequence =
        fun position : ℕ => (Real.sqrt (((position : ℝ) + 1) * (1 - flux * (position : ℝ))) -
          Real.sqrt (((windowNumber : ℝ) ^ 2 - 1) *
            (1 - flux * ((windowNumber : ℝ) ^ 2 - 1)))) * sequence (position + 0) +
          Real.sqrt (((position : ℝ) + 1) * (1 - flux * (position : ℝ))) *
            fwdDiff 1 sequence position := by
      funext position
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (position : ℝ) + 1)]
      simp only [raiseStep, fwdDiff, Nat.add_zero]
      ring
    rw [rewritten]
    exact total

/-- Cancellation gives uniform bounds for large window numbers. -/
private lemma large_window_step_difference_bound
    (supportRadius : ℝ) (differenceConstants : ℕ → ℝ)
    (radius_nonneg : 0 ≤ supportRadius) (order : ℕ) :
    ∃ bound : ℝ, ∀ (windowNumber : ℕ) (flux : ℝ)
      (sequence : ℕ → ℝ) (index : ℕ),
      1 ≤ windowNumber →
      4 * (supportRadius + (order : ℝ) + 3) < (windowNumber : ℝ) →
      0 ≤ flux →
      flux * ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 ≤ 1 / 2 →
      IsSymbol supportRadius differenceConstants windowNumber sequence →
      |(fwdDiff 1)^[order] (lowerStep flux windowNumber sequence) index| ≤
          bound / (windowNumber : ℝ) ^ order ∧
      |(fwdDiff 1)^[order] (raiseStep flux windowNumber sequence) index| ≤
          bound / (windowNumber : ℝ) ^ order := by
  obtain ⟨localBound, localEstimate⟩ :=
    large_window_local_step_difference_bound
      supportRadius differenceConstants radius_nonneg order
  refine ⟨max localBound 0, ?_⟩
  intro windowNumber flux sequence index window_positive window_large flux_nonneg northern symbol
  have denominator_nonneg : 0 ≤ (windowNumber : ℝ) ^ order := by positivity
  have bound_le :
      localBound / (windowNumber : ℝ) ^ order ≤
        max localBound 0 / (windowNumber : ℝ) ^ order :=
    div_le_div_of_nonneg_right (le_max_left _ _) denominator_nonneg
  by_cases localized :
      |Real.sqrt (1 + (index : ℝ)) - windowNumber| ≤
        supportRadius + 1 + (order : ℝ)
  · have estimates := localEstimate windowNumber flux sequence index window_positive
      window_large flux_nonneg northern symbol localized
    exact ⟨estimates.1.trans bound_le, estimates.2.trans bound_le⟩
  · have lower_zero :
        (fwdDiff 1)^[order] (lowerStep flux windowNumber sequence) index = 0 := by
      by_contra difference_nonzero
      exact localized (iterate_fwdDiff_window_support
        (lowerStep_support symbol flux) order index difference_nonzero)
    have raise_zero :
        (fwdDiff 1)^[order] (raiseStep flux windowNumber sequence) index = 0 := by
      by_contra difference_nonzero
      exact localized (iterate_fwdDiff_window_support
        (raiseStep_support symbol flux) order index difference_nonzero)
    have bound_nonneg :
        0 ≤ max localBound 0 / (windowNumber : ℝ) ^ order :=
      div_nonneg (le_max_right _ _) denominator_nonneg
    rw [lower_zero, raise_zero]
    simpa only [abs_zero] using And.intro bound_nonneg bound_nonneg

/-- Bounded and large window estimates combine to control each difference order. -/
private lemma step_difference_bound
    (supportRadius : ℝ) (differenceConstants : ℕ → ℝ)
    (radius_nonneg : 0 ≤ supportRadius) (order : ℕ) :
    ∃ bound : ℝ, ∀ (windowNumber : ℕ) (flux : ℝ)
      (sequence : ℕ → ℝ) (index : ℕ),
      1 ≤ windowNumber → 0 ≤ flux →
      flux * ((windowNumber : ℝ) + (supportRadius + 2)) ^ 2 ≤ 1 / 2 →
      IsSymbol supportRadius differenceConstants windowNumber sequence →
      |(fwdDiff 1)^[order] (lowerStep flux windowNumber sequence) index| ≤
          bound / (windowNumber : ℝ) ^ order ∧
      |(fwdDiff 1)^[order] (raiseStep flux windowNumber sequence) index| ≤
          bound / (windowNumber : ℝ) ^ order := by
  let ceiling : ℝ := 4 * (supportRadius + (order : ℝ) + 3)
  have ceiling_nonneg : 0 ≤ ceiling := by
    dsimp [ceiling]
    positivity
  obtain ⟨smallBound, smallEstimate⟩ :=
    bounded_window_step_difference_bound supportRadius differenceConstants
      radius_nonneg order ceiling ceiling_nonneg
  obtain ⟨largeBound, largeEstimate⟩ :=
    large_window_step_difference_bound supportRadius differenceConstants radius_nonneg order
  refine ⟨max smallBound largeBound, ?_⟩
  intro windowNumber flux sequence index window_positive flux_nonneg northern symbol
  have denominator_nonneg : 0 ≤ (windowNumber : ℝ) ^ order :=
    pow_nonneg (Nat.cast_nonneg windowNumber) order
  by_cases window_le : (windowNumber : ℝ) ≤ ceiling
  · have estimates := smallEstimate windowNumber flux sequence index
      window_positive window_le flux_nonneg northern symbol
    exact ⟨estimates.1.trans (div_le_div_of_nonneg_right
        (le_max_left _ _) denominator_nonneg),
      estimates.2.trans (div_le_div_of_nonneg_right
        (le_max_left _ _) denominator_nonneg)⟩
  · have estimates := largeEstimate windowNumber flux sequence index
      window_positive (lt_of_not_ge window_le) flux_nonneg northern symbol
    exact ⟨estimates.1.trans (div_le_div_of_nonneg_right
        (le_max_right _ _) denominator_nonneg),
      estimates.2.trans (div_le_div_of_nonneg_right
        (le_max_right _ _) denominator_nonneg)⟩

/-- Lowering and raising keep the class of symbols, with constants that depend neither on `k` nor on
the inverse flux `ε`, as long as the window stays in the northern half. -/
theorem IsSymbol.steps (A : ℝ) (C : ℕ → ℝ) : ∃ (A' : ℝ) (C' : ℕ → ℝ), A ≤ A' ∧
    ∀ (k : ℕ) (ε : ℝ) (f : ℕ → ℝ), 1 ≤ k → 0 ≤ ε → ε * ((k : ℝ) + A') ^ 2 ≤ 1 / 2 →
      IsSymbol A C k f →
      IsSymbol A' C' k (lowerStep ε k f) ∧ IsSymbol A' C' k (raiseStep ε k f) := by
  classical
  by_cases radius_nonneg : 0 ≤ A
  · choose newConstants newBounds using
      (fun order : ℕ => step_difference_bound A C radius_nonneg order)
    refine ⟨A + 2, newConstants, by linarith, ?_⟩
    intro k ε f window_positive flux_nonneg northern symbol
    constructor
    · refine ⟨?_, ?_⟩
      · intro index step_nonzero
        exact (lowerStep_support symbol ε index step_nonzero).trans (by linarith)
      · intro order index
        exact (newBounds order k ε f index
          window_positive flux_nonneg northern symbol).1
    · refine ⟨?_, ?_⟩
      · intro index step_nonzero
        exact (raiseStep_support symbol ε index step_nonzero).trans (by linarith)
      · intro order index
        exact (newBounds order k ε f index
          window_positive flux_nonneg northern symbol).2
  · refine ⟨0, (fun _ => 0), le_of_lt (lt_of_not_ge radius_nonneg), ?_⟩
    intro k ε f window_positive flux_nonneg northern symbol
    have sequence_zero :=
      symbol_eq_zero_of_neg (lt_of_not_ge radius_nonneg) symbol
    subst f
    constructor
    · rw [lowerStep_zero]
      exact zero_isSymbol 0 k
    · rw [raiseStep_zero]
      exact zero_isSymbol 0 k

end LaughlinFQHE.Plane
