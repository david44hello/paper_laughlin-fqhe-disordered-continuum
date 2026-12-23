/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Sphere.Resolution

/-! # The flux limit of the coordinates of a rotated orbital -/

@[expose] public section

namespace LaughlinFQHE.Plane

open Filter Topology

/-- A nonnegative square root is determined by its square. -/
private lemma sqrt_eq_of_sq {radicand candidate : ℝ}
    (candidate_nonneg : 0 ≤ candidate) (candidate_sq : candidate ^ 2 = radicand) :
    Real.sqrt radicand = candidate := by
  have radicand_nonneg : 0 ≤ radicand := by
    rw [← candidate_sq]
    exact sq_nonneg candidate
  have root_nonneg := Real.sqrt_nonneg radicand
  have product_zero :
      (Real.sqrt radicand - candidate) * (Real.sqrt radicand + candidate) = 0 := by
    nlinarith [Real.sq_sqrt radicand_nonneg]
  rcases mul_eq_zero.mp product_zero with equal_root | opposite_root
  · linarith
  · linarith

/-- Square roots commute with natural powers of nonnegative real numbers. -/
private lemma sqrt_nat_pow (radicand : ℝ) (radicand_nonneg : 0 ≤ radicand)
    (exponent : ℕ) :
    Real.sqrt (radicand ^ exponent) = Real.sqrt radicand ^ exponent := by
  apply sqrt_eq_of_sq (pow_nonneg (Real.sqrt_nonneg radicand) exponent)
  rw [← pow_mul, Nat.mul_comm exponent 2, pow_mul,
    Real.sq_sqrt radicand_nonneg]

/-- The normalized binomial square root separates into a quotient of square roots. -/
private lemma sqrt_div_nat_pow (numerator denominator : ℝ)
    (numerator_nonneg : 0 ≤ numerator) (denominator_nonneg : 0 ≤ denominator)
    (exponent : ℕ) :
    Real.sqrt (numerator / denominator ^ exponent) =
      Real.sqrt numerator / Real.sqrt denominator ^ exponent := by
  apply sqrt_eq_of_sq
    (div_nonneg (Real.sqrt_nonneg numerator)
      (pow_nonneg (Real.sqrt_nonneg denominator) exponent))
  rw [div_pow, ← pow_mul, Nat.mul_comm exponent 2, pow_mul,
    Real.sq_sqrt numerator_nonneg, Real.sq_sqrt denominator_nonneg]

/-- The denominator in the spherical chart splits into its two square-root factors. -/
private lemma sqrt_two_mul (parameter : ℝ) (parameter_nonneg : 0 ≤ parameter) :
    Real.sqrt (2 * parameter) = Real.sqrt 2 * Real.sqrt parameter := by
  apply sqrt_eq_of_sq
    (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg parameter))
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt parameter_nonneg]

/-- A fixed real numerator divided by the natural flux tends to zero. -/
private lemma tendsto_div_nat (numerator : ℝ) :
    Tendsto (fun flux : ℕ => numerator / (flux : ℝ)) atTop (𝓝 0) := by
  exact
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => numerator) atTop (𝓝 numerator)).div_atTop
      tendsto_natCast_atTop_atTop

/-- The real base of the spherical radial factor tends to one. -/
private lemma tendsto_one_sub_div_nat (parameter : ℝ) :
    Tendsto (fun flux : ℕ => 1 - parameter / (flux : ℝ)) atTop (𝓝 1) := by
  simpa only [sub_zero] using
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_div_nat parameter)

/-- The real base of the spherical radial factor is eventually positive. -/
private lemma eventually_pos_one_sub_div_nat (parameter : ℝ) :
    ∀ᶠ flux : ℕ in atTop, 0 < 1 - parameter / (flux : ℝ) := by
  exact (tendsto_one_sub_div_nat parameter).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))

/-- The binomial recurrence gives a recurrence for the flux-normalized coefficients. -/
private lemma choose_normalized_step (flux index : ℕ)
    (flux_pos : 0 < flux) (index_le : index ≤ flux) :
    (flux.choose (index + 1) : ℝ) / (flux : ℝ) ^ (index + 1) =
      ((flux.choose index : ℝ) / (flux : ℝ) ^ index) *
        (1 - (index : ℝ) / (flux : ℝ)) / ((index : ℝ) + 1) := by
  have choose_identity :
      flux.choose (index + 1) * (index + 1) =
        flux.choose index * (flux - index) := by
    first
    | exact?
    | symm
      exact?
  have cast_identity := congrArg (fun value : ℕ => (value : ℝ)) choose_identity
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub index_le] at cast_identity
  have index_succ_ne : (index : ℝ) + 1 ≠ 0 := by positivity
  have flux_ne : (flux : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt flux_pos)
  rw [(eq_div_iff index_succ_ne).2 cast_identity, pow_succ]
  field_simp [flux_ne, index_succ_ne]
  <;> ring

/-- A fixed-degree binomial coefficient divided by the corresponding flux power converges. -/
private lemma tendsto_choose_normalized (index : ℕ) :
    Tendsto (fun flux : ℕ => (flux.choose index : ℝ) / (flux : ℝ) ^ index)
      atTop (𝓝 (1 / (index.factorial : ℝ))) := by
  induction index with
  | zero =>
      simpa using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  | succ index induction_hypothesis =>
      have factor_limit := tendsto_one_sub_div_nat (index : ℝ)
      have product_limit :=
        (induction_hypothesis.mul factor_limit).div_const ((index : ℝ) + 1)
      have limit_identity :
          (1 / (index.factorial : ℝ) * 1) / ((index : ℝ) + 1) =
            1 / ((index + 1).factorial : ℝ) := by
        simp [Nat.factorial_succ, div_eq_mul_inv, mul_comm]
      rw [limit_identity] at product_limit
      refine product_limit.congr' ?_
      filter_upwards [eventually_ge_atTop (index + 1)] with flux flux_large
      have flux_pos : 0 < flux := by omega
      have index_le : index ≤ flux := by omega
      first
      | exact choose_normalized_step flux index flux_pos index_le
      | exact (choose_normalized_step flux index flux_pos index_le).symm

/-- Continuity of the square root gives the normalized binomial amplitude limit. -/
private lemma tendsto_sqrt_choose_normalized (index : ℕ) :
    Tendsto
      (fun flux : ℕ => Real.sqrt ((flux.choose index : ℝ) / (flux : ℝ) ^ index))
      atTop (𝓝 (1 / Real.sqrt (index.factorial : ℝ))) := by
  have root_limit :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_choose_normalized index)
  simpa only [Function.comp_def, one_div, Real.sqrt_inv] using root_limit

/-- Removing a fixed number of powers does not change the exponential radial limit. -/
private lemma tendsto_sub_div_nat_pow (parameter : ℝ) (index : ℕ) :
    Tendsto (fun flux : ℕ => (1 - parameter / (flux : ℝ)) ^ (flux - index))
      atTop (𝓝 (Real.exp (-parameter))) := by
  have full_limit :
      Tendsto (fun flux : ℕ => (1 - parameter / (flux : ℝ)) ^ flux)
        atTop (𝓝 (Real.exp (-parameter))) := by
    first
    | simpa only [neg_div, sub_eq_add_neg] using
        Real.tendsto_one_add_div_pow_exp (-parameter)
    | exact?
  have fixed_limit :
      Tendsto (fun flux : ℕ => (1 - parameter / (flux : ℝ)) ^ index)
        atTop (𝓝 1) := by
    simpa only [one_pow] using (tendsto_one_sub_div_nat parameter).pow index
  have quotient_limit :=
    full_limit.div fixed_limit (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at quotient_limit
  refine quotient_limit.congr' ?_
  filter_upwards [eventually_ge_atTop index,
    eventually_pos_one_sub_div_nat parameter] with flux index_le base_pos
  have power_identity :
      (1 - parameter / (flux : ℝ)) ^ (flux - index) =
        (1 - parameter / (flux : ℝ)) ^ flux /
          (1 - parameter / (flux : ℝ)) ^ index := by
    apply (eq_div_iff (pow_ne_zero index (ne_of_gt base_pos))).2
    rw [← pow_add, Nat.sub_add_cancel index_le]
  first
  | exact power_identity
  | exact power_identity.symm

/-- The positive square root of an exponential halves its exponent. -/
private lemma sqrt_exp_neg_half (parameter : ℝ) :
    Real.sqrt (Real.exp (-parameter)) = Real.exp (-parameter / 2) := by
  apply sqrt_eq_of_sq (le_of_lt (Real.exp_pos _))
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- The spherical radial amplitude converges to the planar Gaussian amplitude. -/
private lemma tendsto_sqrt_sub_div_nat_pow (parameter : ℝ) (index : ℕ) :
    Tendsto
      (fun flux : ℕ => Real.sqrt (1 - parameter / (flux : ℝ)) ^ (flux - index))
      atTop (𝓝 (Real.exp (-parameter / 2))) := by
  have root_limit :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_sub_div_nat_pow parameter index)
  rw [sqrt_exp_neg_half] at root_limit
  refine root_limit.congr' ?_
  filter_upwards [eventually_pos_one_sub_div_nat parameter] with flux base_pos
  first
  | exact sqrt_nat_pow _ base_pos.le _
  | exact (sqrt_nat_pow _ base_pos.le _).symm

/-- For positive flux the coherent coefficient separates into normalized real factors. -/
private lemma coherentVec_factorization (flux index : ℕ) (point : ℂ)
    (flux_pos : 0 < flux) :
    Sphere.coherentVec flux point index =
      ((Real.sqrt ((flux.choose index : ℝ) / (flux : ℝ) ^ index) *
        Real.sqrt (1 - (‖point‖ ^ 2 / 2) / (flux : ℝ)) ^ (flux - index) : ℝ) : ℂ) *
        (starRingEnd ℂ point / (Real.sqrt 2 : ℂ)) ^ index := by
  have flux_nonneg : (0 : ℝ) ≤ (flux : ℝ) := Nat.cast_nonneg flux
  have sqrt_flux_ne : (Real.sqrt (flux : ℝ) : ℂ) ≠ 0 := by
    have positive : (0 : ℝ) < (flux : ℝ) := by exact_mod_cast flux_pos
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 positive))
  have sqrt_two_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast
      (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  rw [sqrt_div_nat_pow _ _ (Nat.cast_nonneg _) flux_nonneg index]
  unfold Sphere.coherentVec
  rw [sqrt_two_mul (flux : ℝ) flux_nonneg]
  rw [div_mul_eq_div_div]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    div_pow, mul_pow]
  field_simp [sqrt_flux_ne, sqrt_two_ne]
  <;> ring

/-- The limiting separated factors agree with the defined planar coherent coefficient. -/
private lemma coherentCoeff_factorization (point : ℂ) (index : ℕ) :
    (((1 / Real.sqrt (index.factorial : ℝ)) *
      Real.exp (-(‖point‖ ^ 2 / 2) / 2) : ℝ) : ℂ) *
        (starRingEnd ℂ point / (Real.sqrt 2 : ℂ)) ^ index =
      coherentCoeff point index := by
  have norm_identity : Complex.normSq point = ‖point‖ ^ 2 := by
    first
    | exact?
    | symm
      exact?
  have exponent_identity :
      -(‖point‖ ^ 2 / 2) / 2 = -(Complex.normSq point / 4) := by
    rw [norm_identity]
    ring
  rw [exponent_identity]
  unfold coherentCoeff
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg]
  push_cast
  ring

/-- The flux limit `binom(q,j)^{1/2} s^{q-j} t̄^j → (z̄/√2)^j/√(j!) e^{-|z|²/4}`, for `q → ∞`. -/
theorem tendsto_coherentVec (z : ℂ) (j : ℕ) :
    Tendsto (fun q : ℕ => Sphere.coherentVec q z j) atTop (𝓝 (coherentCoeff z j)) := by
  have amplitude_limit :=
    (tendsto_sqrt_choose_normalized j).mul
      (tendsto_sqrt_sub_div_nat_pow (‖z‖ ^ 2 / 2) j)
  have complex_limit :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp amplitude_limit).mul_const
      ((starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ j)
  rw [coherentCoeff_factorization z j] at complex_limit
  refine complex_limit.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with flux flux_large
  have flux_pos : 0 < flux := by omega
  first
  | exact coherentVec_factorization flux j z flux_pos
  | exact (coherentVec_factorization flux j z flux_pos).symm

end LaughlinFQHE.Plane
