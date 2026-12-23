/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-! # The orbitals of the sphere are orthonormal in the Lambert chart -/

@[expose] public section

namespace LaughlinFQHE.Sphere

open MeasureTheory
open scoped ComplexConjugate

/-- Every orbital is continuous on the whole chart plane. -/
private lemma continuous_orbitalFn (q : ℕ) (orbital : Orbital q) :
    Continuous (orbitalFn q orbital) := by
  unfold orbitalFn
  fun_prop

/-- Products occurring in the orbital inner products are continuous. -/
private lemma continuous_orbitalProduct
    (q : ℕ) (first second : Orbital q) :
    Continuous (fun z : ℂ =>
      conj (orbitalFn q first z) * orbitalFn q second z) := by
  exact (continuous_orbitalFn q first).star.mul
    (continuous_orbitalFn q second)

/-- Multiplication by a unit complex number gives the orbital its expected phase. -/
private lemma orbitalFn_mul_unit
    (q : ℕ) (orbital : Orbital q) (rotation z : ℂ)
    (hrotation : ‖rotation‖ = 1) :
    orbitalFn q orbital (rotation * z) =
      rotation ^ orbital.val * orbitalFn q orbital z := by
  unfold orbitalFn
  rw [norm_mul, hrotation, one_mul, mul_div_assoc, mul_pow]
  ring

/-- The orbital product transforms by the difference of its two phases. -/
private lemma orbitalProduct_mul_unit
    (q : ℕ) (first second : Orbital q) (rotation z : ℂ)
    (hrotation : ‖rotation‖ = 1) :
    conj (orbitalFn q first (rotation * z)) *
        orbitalFn q second (rotation * z) =
      (conj rotation ^ first.val * rotation ^ second.val) *
        (conj (orbitalFn q first z) * orbitalFn q second z) := by
  rw [orbitalFn_mul_unit q first rotation z hrotation,
    orbitalFn_mul_unit q second rotation z hrotation]
  simp only [map_mul, map_pow]
  ring

/-- Squaring a natural power of a nonnegative square root removes the square root. -/
private lemma sqrt_pow_sq {value : ℝ} (hvalue : 0 ≤ value) (exponent : ℕ) :
    (Real.sqrt value ^ exponent) ^ 2 = value ^ exponent := by
  rw [← pow_mul, Nat.mul_comm exponent 2, pow_mul, Real.sq_sqrt hvalue]

/-- The second radial weight is nonnegative inside the Lambert disk. -/
private lemma lambert_weight_nonneg
    (q : ℕ) (hq : 1 ≤ q) (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :
    0 ≤ 1 - ‖z‖ ^ 2 / (2 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have hnorm : ‖z‖ < Real.sqrt (2 * (q : ℝ)) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  apply sub_nonneg.mpr
  apply (div_le_one (show (0 : ℝ) < 2 * (q : ℝ) by positivity)).2
  calc
    ‖z‖ ^ 2 ≤ (Real.sqrt (2 * (q : ℝ))) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg z) (Real.sqrt_nonneg _)).2 hnorm.le
    _ = 2 * (q : ℝ) := Real.sq_sqrt (by positivity)

/-- The squared norm of an orbital is its normalized binomial radial weight. -/
private lemma norm_orbitalFn_sq
    (q : ℕ) (hq : 1 ≤ q) (orbital : Orbital q) (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :
    ‖orbitalFn q orbital z‖ ^ 2 =
      (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) *
        (q.choose orbital.val : ℝ)) *
      ((‖z‖ ^ 2 / (2 * (q : ℝ))) ^ orbital.val *
        (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (q - orbital.val)) := by
  have hnormalization :
      0 ≤ ((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) *
        (q.choose orbital.val : ℝ) := by
    positivity
  have hradial := lambert_weight_nonneg q hq z hz
  have hreal :
      0 ≤ Real.sqrt (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) *
          (q.choose orbital.val : ℝ)) *
        Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (q - orbital.val) := by
    positivity
  have hquotient :
      ((‖z‖ / Real.sqrt (2 * (q : ℝ))) ^ orbital.val) ^ 2 =
        (‖z‖ ^ 2 / (2 * (q : ℝ))) ^ orbital.val := by
    rw [← pow_mul, Nat.mul_comm orbital.val 2, pow_mul, div_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity)]
  unfold orbitalFn
  rw [norm_mul, norm_pow, norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg hreal, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow, mul_pow, Real.sq_sqrt hnormalization,
    sqrt_pow_sq hradial, hquotient]
  ring

/-- A complex number times its conjugate is the real squared norm. -/
private lemma complex_conj_mul_self_norm_sq (value : ℂ) :
    conj value * value = ((‖value‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re]
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg value),
      Complex.normSq_apply]
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

/-- Every positive order has a primitive complex root of unity of norm one. -/
private lemma exists_unit_primitiveRoot (order : ℕ) (horder : order ≠ 0) :
    ∃ rotation : ℂ, ‖rotation‖ = 1 ∧ IsPrimitiveRoot rotation order := by
  let angle : ℝ := 2 * Real.pi / (order : ℝ)
  refine ⟨Complex.exp ((angle : ℂ) * Complex.I), ?_, ?_⟩
  · rw [Complex.norm_exp]
    simp [Complex.mul_re]
  · have hangle :
        (angle : ℂ) * Complex.I =
          2 * (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / (order : ℂ)) := by
      dsimp [angle]
      push_cast
      ring
    rw [hangle]
    simpa only [Int.cast_one] using
      (Complex.isPrimitiveRoot_exp_of_isCoprime 1 order horder
        (show IsCoprime (1 : ℤ) (order : ℤ) from ⟨1, 0, by ring⟩))

/-- A primitive rotation gives distinct orbitals a nontrivial relative phase. -/
private lemma orbital_phase_ne_one
    (q : ℕ) (first second : Orbital q) (rotation : ℂ)
    (hrotation : ‖rotation‖ = 1)
    (hprimitive : IsPrimitiveRoot rotation (q + 1))
    (hne : first ≠ second) :
    conj rotation ^ first.val * rotation ^ second.val ≠ 1 := by
  have hconjugate :
      conj rotation ^ first.val * rotation ^ first.val = 1 := by
    calc
      _ = conj (rotation ^ first.val) * rotation ^ first.val := by
        rw [map_pow]
      _ = ((‖rotation ^ first.val‖ ^ 2 : ℝ) : ℂ) :=
        complex_conj_mul_self_norm_sq _
      _ = 1 := by simp [norm_pow, hrotation]
  have hnonzero : conj rotation ^ first.val ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hconjugate
    exact zero_ne_one hconjugate
  intro hphase
  have hpowers : rotation ^ first.val = rotation ^ second.val :=
    mul_left_cancel₀ hnonzero (hconjugate.trans hphase.symm)
  exact hne (Fin.ext (hprimitive.pow_inj first.isLt second.isLt hpowers))

/-- Multiplication by a unit complex number is a real linear isometric equivalence. -/
private def unitRotation (rotation : ℂ) (hrotation : ‖rotation‖ = 1) :
    ℂ ≃ₗᵢ[ℝ] ℂ := by
  have hunit : conj rotation * rotation = 1 := by
    simpa only [hrotation, one_pow, Complex.ofReal_one] using
      complex_conj_mul_self_norm_sq rotation
  exact
    { toFun := fun value => rotation * value
      invFun := fun value => conj rotation * value
      left_inv := by
        intro value
        change conj rotation * (rotation * value) = value
        rw [← mul_assoc, hunit, one_mul]
      right_inv := by
        intro value
        change rotation * (conj rotation * value) = value
        rw [← mul_assoc, mul_comm rotation (conj rotation), hunit, one_mul]
      map_add' := fun left right => mul_add rotation left right
      map_smul' := by
        intro scalar value
        change rotation * (scalar • value) = scalar • (rotation * value)
        simp only [Algebra.smul_def]
        ring
      norm_map' := by
        intro value
        change ‖rotation * value‖ = ‖value‖
        rw [norm_mul, hrotation, one_mul] }

/-- Rotation by a unit complex number preserves integration over a centered disk. -/
private lemma disk_integral_mul_unit
    (radius : ℝ) (rotation : ℂ) (hrotation : ‖rotation‖ = 1)
    (integrand : ℂ → ℂ) :
    (∫ z in Metric.ball (0 : ℂ) radius, integrand (rotation * z)) =
      ∫ z in Metric.ball (0 : ℂ) radius, integrand z := by
  let rotationEquiv := unitRotation rotation hrotation
  have hpreimage :
      rotationEquiv ⁻¹' Metric.ball (0 : ℂ) radius =
        Metric.ball (0 : ℂ) radius := by
    ext value
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      rotationEquiv.norm_map]
  have hpreserves : MeasurePreserving rotationEquiv
      (volume : Measure ℂ) (volume : Measure ℂ) :=
    rotationEquiv.measurePreserving
  have hrestricted := hpreserves.restrict_preimage
    (Metric.isOpen_ball.measurableSet :
      MeasurableSet (Metric.ball (0 : ℂ) radius))
  rw [hpreimage] at hrestricted
  exact hrestricted.integral_comp
    rotationEquiv.toHomeomorph.measurableEmbedding integrand

/-- The factorial expression satisfies the elementary polynomial Beta recurrence. -/
private lemma beta_factorial_step (degree complement : ℕ) :
    ((degree.factorial : ℝ) * (complement.factorial : ℝ)) /
        ((degree + complement + 1).factorial : ℝ) -
      (((degree + 1).factorial : ℝ) * (complement.factorial : ℝ)) /
        ((degree + 1 + complement + 1).factorial : ℝ) =
      ((degree.factorial : ℝ) * ((complement + 1).factorial : ℝ)) /
        ((degree + (complement + 1) + 1).factorial : ℝ) := by
  have hfactorial : ((degree + complement + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (degree + complement + 1)
  have htotal : (degree : ℝ) + (complement : ℝ) + 1 + 1 ≠ 0 := by
    positivity
  rw [show degree + 1 + complement + 1 = (degree + complement + 1) + 1 by omega,
    show degree + (complement + 1) + 1 = (degree + complement + 1) + 1 by omega,
    Nat.factorial_succ (degree + complement + 1),
    Nat.factorial_succ degree, Nat.factorial_succ complement]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hfactorial, htotal] <;> ring

/-- A monomial integral supplies the initial polynomial Beta moment. -/
private lemma beta_polynomial_integral_zero (degree : ℕ) :
    (∫ parameter in (0 : ℝ)..1,
      parameter ^ degree * (1 - parameter) ^ (0 : ℕ)) =
      ((degree.factorial : ℝ) * ((0 : ℕ).factorial : ℝ)) /
        ((degree + 0 + 1).factorial : ℝ) := by
  have hfactorial : (degree.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero degree
  have hdegree : (degree : ℝ) + 1 ≠ 0 := by positivity
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.add_zero]
  rw [integral_pow, Nat.factorial_succ]
  simp only [one_pow, zero_pow (show degree + 1 ≠ 0 by omega), sub_zero,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hfactorial, hdegree] <;> ring

/-- Polynomial Beta moments follow by subtracting two moments of lower complement degree. -/
private lemma beta_polynomial_integral (degree complement : ℕ) :
    (∫ parameter in (0 : ℝ)..1,
      parameter ^ degree * (1 - parameter) ^ complement) =
      ((degree.factorial : ℝ) * (complement.factorial : ℝ)) /
        ((degree + complement + 1).factorial : ℝ) := by
  induction complement generalizing degree with
  | zero => exact beta_polynomial_integral_zero degree
  | succ complement inductionHypothesis =>
      have hleft : IntervalIntegrable
          (fun parameter : ℝ => parameter ^ degree * (1 - parameter) ^ complement)
          volume 0 1 :=
        (by fun_prop : Continuous (fun parameter : ℝ =>
          parameter ^ degree * (1 - parameter) ^ complement)).intervalIntegrable _ _
      have hright : IntervalIntegrable
          (fun parameter : ℝ => parameter ^ (degree + 1) * (1 - parameter) ^ complement)
          volume 0 1 :=
        (by fun_prop : Continuous (fun parameter : ℝ =>
          parameter ^ (degree + 1) * (1 - parameter) ^ complement)).intervalIntegrable _ _
      calc
        _ = ∫ parameter in (0 : ℝ)..1,
            parameter ^ degree * (1 - parameter) ^ complement -
              parameter ^ (degree + 1) * (1 - parameter) ^ complement := by
          congr 1
          funext parameter
          simp only [pow_succ]
          ring
        _ = ((degree.factorial : ℝ) * (complement.factorial : ℝ)) /
              ((degree + complement + 1).factorial : ℝ) -
            (((degree + 1).factorial : ℝ) * (complement.factorial : ℝ)) /
              ((degree + 1 + complement + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_sub hleft hright,
            inductionHypothesis degree, inductionHypothesis (degree + 1)]
        _ = _ := beta_factorial_step degree complement

/-- A radial monomial integral is evaluated directly using the integral of a natural power. -/
private lemma lambert_radial_monomial_integral
    (q : ℕ) (hq : 1 ≤ q) (degree : ℕ) :
    (∫ radius in (0 : ℝ)..Real.sqrt (2 * (q : ℝ)),
      radius * (radius ^ 2 / (2 * (q : ℝ))) ^ degree) =
      (q : ℝ) / ((degree : ℝ) + 1) := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have hscale : 2 * (q : ℝ) ≠ 0 := by positivity
  have hpower : (2 * (q : ℝ)) ^ degree ≠ 0 := pow_ne_zero _ hscale
  have hdegree : (degree : ℝ) + 1 ≠ 0 := by positivity
  have htwodegree : 2 * (degree : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hintegrand :
      (fun radius : ℝ => radius * (radius ^ 2 / (2 * (q : ℝ))) ^ degree) =
        (fun radius : ℝ =>
          (1 / (2 * (q : ℝ)) ^ degree) * radius ^ (2 * degree + 1)) := by
    funext radius
    rw [div_pow, pow_succ radius (2 * degree), pow_mul]
    ring
  have hradius :
      Real.sqrt (2 * (q : ℝ)) ^ (2 * degree + 1 + 1) =
        (2 * (q : ℝ)) ^ (degree + 1) := by
    rw [show 2 * degree + 1 + 1 = 2 * (degree + 1) by omega,
      pow_mul, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity)]
  rw [hintegrand, intervalIntegral.integral_const_mul, integral_pow, hradius]
  simp only [zero_pow (show 2 * degree + 1 + 1 ≠ 0 by omega), sub_zero,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  rw [pow_succ]
  field_simp [hpower, hdegree, htwodegree] <;> ring

/-- The squared-radius substitution for polynomial weights follows by a polynomial recurrence. -/
private lemma lambert_radial_interval_changeVariables
    (q : ℕ) (hq : 1 ≤ q) (degree complement : ℕ) :
    (∫ radius in (0 : ℝ)..Real.sqrt (2 * (q : ℝ)),
      radius * ((radius ^ 2 / (2 * (q : ℝ))) ^ degree *
        (1 - radius ^ 2 / (2 * (q : ℝ))) ^ complement)) =
      (q : ℝ) * ∫ parameter in (0 : ℝ)..1,
        parameter ^ degree * (1 - parameter) ^ complement := by
  induction complement generalizing degree with
  | zero =>
      simp only [pow_zero, mul_one]
      rw [lambert_radial_monomial_integral q hq degree, integral_pow]
      simp only [one_pow, zero_pow (show degree + 1 ≠ 0 by omega),
        sub_zero, Nat.cast_add, Nat.cast_one]
      ring
  | succ complement inductionHypothesis =>
      have hintegrable (power : ℕ) : IntervalIntegrable
          (fun radius : ℝ => radius * ((radius ^ 2 / (2 * (q : ℝ))) ^ power *
            (1 - radius ^ 2 / (2 * (q : ℝ))) ^ complement))
          volume 0 (Real.sqrt (2 * (q : ℝ))) := by
        exact (by fun_prop : Continuous (fun radius : ℝ =>
          radius * ((radius ^ 2 / (2 * (q : ℝ))) ^ power *
            (1 - radius ^ 2 / (2 * (q : ℝ))) ^ complement))).intervalIntegrable _ _
      calc
        _ = (∫ radius in (0 : ℝ)..Real.sqrt (2 * (q : ℝ)),
              radius * ((radius ^ 2 / (2 * (q : ℝ))) ^ degree *
                (1 - radius ^ 2 / (2 * (q : ℝ))) ^ complement)) -
            (∫ radius in (0 : ℝ)..Real.sqrt (2 * (q : ℝ)),
              radius * ((radius ^ 2 / (2 * (q : ℝ))) ^ (degree + 1) *
                (1 - radius ^ 2 / (2 * (q : ℝ))) ^ complement)) := by
          rw [← intervalIntegral.integral_sub (hintegrable degree)
            (hintegrable (degree + 1))]
          congr 1
          funext radius
          simp only [pow_succ]
          ring
        _ = _ := by
          rw [inductionHypothesis degree, inductionHypothesis (degree + 1),
            ← mul_sub, beta_polynomial_integral, beta_polynomial_integral,
            beta_polynomial_integral, beta_factorial_step]

/-- The binomial normalization cancels the factorial value of the radial Beta integral. -/
private lemma orbital_beta_normalization
    (q : ℕ) (hq : 1 ≤ q) (orbital : Orbital q) :
    (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) *
        (q.choose orbital.val : ℝ)) *
      (2 * Real.pi * (q : ℝ) *
        ((orbital.val.factorial : ℝ) *
          ((q - orbital.val).factorial : ℝ)) /
        ((q + 1).factorial : ℝ)) = 1 := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have hdenominator : 2 * Real.pi * (q : ℝ) ≠ 0 := by
    positivity
  have hfactorial : ((q + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (q + 1)
  have hchoose :
      (q.choose orbital.val : ℝ) * (orbital.val.factorial : ℝ) *
        ((q - orbital.val).factorial : ℝ) = (q.factorial : ℝ) := by
    exact_mod_cast
      Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ orbital.isLt)
  have hsuccessor :
      ((q + 1).factorial : ℝ) = ((q : ℝ) + 1) * (q.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ q
  calc
    _ = (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) *
          (2 * Real.pi * (q : ℝ))) *
        ((q.choose orbital.val : ℝ) * (orbital.val.factorial : ℝ) *
          ((q - orbital.val).factorial : ℝ)) /
        ((q + 1).factorial : ℝ) := by ring
    _ = (((q : ℝ) + 1) * (q.factorial : ℝ)) /
        ((q + 1).factorial : ℝ) := by
      rw [div_mul_cancel₀ _ hdenominator, hchoose]
    _ = 1 := by
      rw [← hsuccessor, div_self hfactorial]

/-- The real volume of the complex unit disk is π. -/
private lemma complex_volume_unitBall :
    (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) = Real.pi := by
  have hvolume :
      volume (Metric.ball (0 : ℂ) 1) = ENNReal.ofReal Real.pi := by
    simpa using
      (InnerProductSpace.volume_ball_of_dim_even (E := ℂ) (k := 1)
        (by simpa using Complex.finrank_real_complex) (0 : ℂ) (1 : ℝ))
  rw [Measure.real, hvolume, ENNReal.toReal_ofReal Real.pi_nonneg]

/-- Truncating a radial weight on the positive axis gives an interval integral. -/
private lemma radial_truncation_integral
    (radius : ℝ) (hradius : 0 ≤ radius) (weight : ℝ → ℂ) :
    (∫ radial in Set.Ioi (0 : ℝ),
      radial • (Set.Iio radius).indicator weight radial) =
      ∫ radial in (0 : ℝ)..radius, radial • weight radial := by
  rw [intervalIntegral.integral_of_le hradius,
    ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have hne_ae : ∀ᵐ radial : ℝ ∂(volume : Measure ℝ), radial ≠ radius := by
    simp [ae_iff]
  filter_upwards [hne_ae] with radial hne
  by_cases hpositive : 0 < radial
  · by_cases hless : radial < radius
    · simp [Set.indicator, hpositive, hless, hless.le]
    · have hnle : ¬ radial ≤ radius := by
        intro hle
        exact hne (le_antisymm hle (le_of_not_gt hless))
      simp [Set.indicator, hpositive, hless, hnle]
  · simp [Set.indicator, hpositive]

/-- Radial Haar integration specializes to integration over a complex disk. -/
private lemma complex_disk_integral_radial
    (radius : ℝ) (hradius : 0 ≤ radius) (weight : ℝ → ℂ) :
    (∫ z in Metric.ball (0 : ℂ) radius, weight ‖z‖) =
      (2 : ℕ) • Real.pi •
        (∫ radial in (0 : ℝ)..radius, radial • weight radial) := by
  let truncated : ℝ → ℂ := (Set.Iio radius).indicator weight
  have hcut :
      (∫ z in Metric.ball (0 : ℂ) radius, weight ‖z‖) =
        ∫ z : ℂ, truncated ‖z‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simp [truncated, Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [hcut, integral_fun_norm_addHaar (volume : Measure ℂ) truncated]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one,
    complex_volume_unitBall]
  exact congrArg
    (fun value : ℂ => (2 : ℕ) • Real.pi • value)
    (radial_truncation_integral radius hradius weight)

/-- Polar coordinates express the disk moment as a one-dimensional radial integral. -/
private lemma lambert_radial_moment_polar
    (q : ℕ) (hq : 1 ≤ q) (degree complement : ℕ) :
    (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      (((‖z‖ ^ 2 / (2 * (q : ℝ))) ^ degree *
        (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ complement : ℝ) : ℂ)) =
      ((2 * Real.pi *
        (∫ radius in (0 : ℝ)..Real.sqrt (2 * (q : ℝ)),
          radius * ((radius ^ 2 / (2 * (q : ℝ))) ^ degree *
            (1 - radius ^ 2 / (2 * (q : ℝ))) ^ complement)) : ℝ) : ℂ) := by
  let radialWeight : ℝ → ℝ := fun radius =>
    (radius ^ 2 / (2 * (q : ℝ))) ^ degree *
      (1 - radius ^ 2 / (2 * (q : ℝ))) ^ complement
  have hradial :
      (∫ radius in (0 : ℝ)..Real.sqrt (2 * (q : ℝ)),
        radius • (radialWeight radius : ℂ)) =
        ((∫ radius in (0 : ℝ)..Real.sqrt (2 * (q : ℝ)),
          radius * radialWeight radius : ℝ) : ℂ) := by
    calc
      _ = ∫ radius in (0 : ℝ)..Real.sqrt (2 * (q : ℝ)),
          (radius * radialWeight radius) • (1 : ℂ) := by
        congr 1
        funext radius
        simp only [Complex.real_smul, Complex.ofReal_mul, mul_one]
      _ = _ := by
        rw [intervalIntegral.integral_smul_const]
        simp only [Complex.real_smul, mul_one]
  change (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
    (radialWeight ‖z‖ : ℂ)) = _
  rw [complex_disk_integral_radial (Real.sqrt (2 * (q : ℝ)))
    (Real.sqrt_nonneg _) (fun radius => (radialWeight radius : ℂ)), hradial]
  simp only [two_smul, Complex.real_smul]
  dsimp [radialWeight]
  push_cast
  ring

/-- Polar coordinates and the squared-radius substitution reduce disk moments to interval moments. -/
private lemma lambert_radial_moment_changeVariables
    (q : ℕ) (hq : 1 ≤ q) (degree complement : ℕ) :
    (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      (((‖z‖ ^ 2 / (2 * (q : ℝ))) ^ degree *
        (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ complement : ℝ) : ℂ)) =
      ((2 * Real.pi * (q : ℝ) *
        (∫ parameter in (0 : ℝ)..1,
          parameter ^ degree * (1 - parameter) ^ complement) : ℝ) : ℂ) := by
  rw [lambert_radial_moment_polar q hq degree complement,
    lambert_radial_interval_changeVariables q hq degree complement]
  push_cast
  ring

/-- Polar coordinates and the Beta integral evaluate the polynomial radial weight. -/
private lemma orbital_radial_integral
    (q : ℕ) (hq : 1 ≤ q) (orbital : Orbital q) :
    (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      (((‖z‖ ^ 2 / (2 * (q : ℝ))) ^ orbital.val *
        (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (q - orbital.val) : ℝ) : ℂ)) =
      ((2 * Real.pi * (q : ℝ) *
        ((orbital.val.factorial : ℝ) *
          ((q - orbital.val).factorial : ℝ)) /
        ((q + 1).factorial : ℝ) : ℝ) : ℂ) := by
  rw [lambert_radial_moment_changeVariables q hq orbital.val (q - orbital.val),
    beta_polynomial_integral,
    show orbital.val + (q - orbital.val) + 1 = q + 1 by omega]
  push_cast
  ring

/-- Distinct orbitals have zero inner product on the Lambert disk. -/
private lemma orbital_inner_integral_offDiagonal
    (q : ℕ) (hq : 1 ≤ q) (first second : Orbital q)
    (hne : first ≠ second) :
    (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      conj (orbitalFn q first z) * orbitalFn q second z) = 0 := by
  obtain ⟨rotation, hrotation, hprimitive⟩ :=
    exists_unit_primitiveRoot (q + 1) (by omega)
  have hinvariance := disk_integral_mul_unit
    (Real.sqrt (2 * (q : ℝ))) rotation hrotation
    (fun z => conj (orbitalFn q first z) * orbitalFn q second z)
  simp_rw [orbitalProduct_mul_unit q first second rotation _ hrotation] at hinvariance
  rw [integral_const_mul] at hinvariance
  have hzero :
      (conj rotation ^ first.val * rotation ^ second.val - 1) *
        (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
          conj (orbitalFn q first z) * orbitalFn q second z) = 0 := by
    rw [sub_mul, one_mul, hinvariance, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left
    (sub_ne_zero.mpr
      (orbital_phase_ne_one q first second rotation hrotation hprimitive hne))

/-- Each orbital has unit squared norm on the Lambert disk. -/
private lemma orbital_inner_integral_diagonal
    (q : ℕ) (hq : 1 ≤ q) (orbital : Orbital q) :
    (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      conj (orbitalFn q orbital z) * orbitalFn q orbital z) = 1 := by
  calc
    _ = ((((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) *
          (q.choose orbital.val : ℝ) : ℝ) : ℂ) *
        (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
          (((‖z‖ ^ 2 / (2 * (q : ℝ))) ^ orbital.val *
            (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (q - orbital.val) : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro z hz
      dsimp only
      rw [complex_conj_mul_self_norm_sq, norm_orbitalFn_sq q hq orbital z hz]
      push_cast
      ring
    _ = 1 := by
      rw [orbital_radial_integral q hq orbital]
      exact_mod_cast orbital_beta_normalization q hq orbital

/-- `T_q(1) = 1`: the functions `e_0, ..., e_q` are orthonormal on the disk of radius `√(2q)`. -/
theorem toeplitz_one (q : ℕ) (hq : 1 ≤ q) : toeplitz q (fun _ => 1) = 1 := by
  classical
  ext first second
  by_cases heq : first = second
  · subst second
    simpa [toeplitz, Matrix.one_apply] using
      orbital_inner_integral_diagonal q hq first
  · simpa [toeplitz, Matrix.one_apply, heq] using
      orbital_inner_integral_offDiagonal q hq first second heq

end LaughlinFQHE.Sphere
