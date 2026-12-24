/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Sphere.Resolution
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-! # The flux limit of the coordinates of a rotated orbital -/

@[expose] public section

namespace LaughlinFQHE.Plane

open Filter Topology

/-- The first excited magnetic-translation coefficient has an explicit two-term formula. -/
private lemma magTransMatrixElem_one_closed (coordinate : ℂ) (index : ℕ) :
    magTransMatrixElem 1 index coordinate =
      Complex.exp (-((Complex.normSq coordinate : ℝ) / 4 : ℂ)) *
        (Real.sqrt (index.factorial : ℝ) : ℂ) *
        ((index : ℂ) *
            (starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ (index - 1) -
          (coordinate / (Real.sqrt 2 : ℂ)) *
            (starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ index) /
        (index.factorial : ℂ) := by
  cases index with
  | zero =>
      simp [magTransMatrixElem, Finset.sum_range_succ, neg_div]
  | succ previous =>
      have hmin : min 1 (previous + 1) = 1 := by omega
      have hfactorial : (previous.factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero previous
      have hfactorialSucc : ((previous + 1).factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (previous + 1)
      simp only [magTransMatrixElem, hmin, Finset.sum_range_succ,
        Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self,
        Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, pow_zero, pow_one,
        Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one, zero_add]
      simp only [neg_div]
      generalize (starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) = raising
      generalize (coordinate / (Real.sqrt 2 : ℂ)) = lowering
      field_simp [hfactorial, hfactorialSucc] <;>
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, Nat.cast_succ] <;>
        ring

/-- The squared radial chart coordinate tends to one. -/
private lemma tendsto_chart_base (mass : ℝ) :
    Tendsto (fun flux : ℕ => 1 - mass / (flux : ℝ)) atTop (𝓝 1) := by
  have hdivision :
      Tendsto (fun flux : ℕ => mass / (flux : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub hdivision :
      Tendsto (fun flux : ℕ => 1 - mass / (flux : ℝ)) atTop
        (𝓝 ((1 : ℝ) - 0)))

/-- The radial chart coordinate itself tends to one. -/
private lemma tendsto_chart_sqrt (mass : ℝ) :
    Tendsto (fun flux : ℕ => Real.sqrt (1 - mass / (flux : ℝ)))
      atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.sqrt_one] using
    Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_chart_base mass)

/-- Nonnegative bases allow a natural power to pass through the square root. -/
private lemma sqrt_power_identity (base : ℝ) (hbase : 0 ≤ base) (power : ℕ) :
    Real.sqrt base ^ power = Real.sqrt (base ^ power) := by
  have hsquare : (Real.sqrt base ^ power) ^ 2 = base ^ power := by
    rw [← pow_mul, Nat.mul_comm power 2, pow_mul, Real.sq_sqrt hbase]
  calc
    Real.sqrt base ^ power =
        Real.sqrt ((Real.sqrt base ^ power) ^ 2) :=
      (Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg base) power)).symm
    _ = Real.sqrt (base ^ power) := congrArg Real.sqrt hsquare

/-- The full radial power has the Gaussian limit. -/
private lemma tendsto_chart_full_power (mass : ℝ) :
    Tendsto (fun flux : ℕ => Real.sqrt (1 - mass / (flux : ℝ)) ^ flux)
      atTop (𝓝 (Real.exp (-mass / 2))) := by
  have hraw :
      Tendsto (fun flux : ℕ => (1 - mass / (flux : ℝ)) ^ flux)
        atTop (𝓝 (Real.exp (-mass))) := by
    simpa only [neg_div, sub_eq_add_neg] using
      Real.tendsto_one_add_div_pow_exp (-mass)
  have hlimit :
      Tendsto
        (fun flux : ℕ => Real.sqrt ((1 - mass / (flux : ℝ)) ^ flux))
        atTop (𝓝 (Real.sqrt (Real.exp (-mass)))) := by
    simpa only [Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hraw
  have hrootlimit :
      Real.sqrt (Real.exp (-mass)) = Real.exp (-mass / 2) := by
    have hsquare : Real.exp (-mass / 2) ^ 2 = Real.exp (-mass) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [← hsquare, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  rw [hrootlimit] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [
    (tendsto_chart_base mass).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with flux hpositive
  exact (sqrt_power_identity _ hpositive.le flux).symm

/-- Fixed shifts of the exponent preserve a power limit when the bases tend to one. -/
private lemma tendsto_power_shift (sequence : ℕ → ℝ) (limit : ℝ)
    (hsequence : Tendsto sequence atTop (𝓝 1))
    (hpowers : Tendsto (fun flux => sequence flux ^ flux) atTop (𝓝 limit))
    (removed added : ℕ) :
    Tendsto (fun flux => sequence flux ^ (flux - removed + added))
      atTop (𝓝 limit) := by
  have hcombined :
      Tendsto
        (fun flux => sequence flux ^ flux / sequence flux ^ removed *
          sequence flux ^ added)
        atTop (𝓝 limit) := by
    simpa only [one_pow, div_one, mul_one, Pi.div_apply] using
      (hpowers.div (hsequence.pow removed) (by norm_num)).mul
        (hsequence.pow added)
  refine hcombined.congr' ?_
  filter_upwards [eventually_ge_atTop removed,
    hsequence.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with flux hflux hpositive
  have hdivision :
      sequence flux ^ flux / sequence flux ^ removed =
        sequence flux ^ (flux - removed) := by
    apply (div_eq_iff (pow_ne_zero _ (ne_of_gt hpositive))).2
    rw [← pow_add, Nat.sub_add_cancel hflux]
  rw [hdivision, ← pow_add]

/-- All fixed shifts of the radial exponent have the same Gaussian limit. -/
private lemma tendsto_chart_power_shifted (mass : ℝ) (removed added : ℕ) :
    Tendsto
      (fun flux : ℕ =>
        Real.sqrt (1 - mass / (flux : ℝ)) ^ (flux - removed + added))
      atTop (𝓝 (Real.exp (-mass / 2))) := by
  exact tendsto_power_shift
    (fun flux : ℕ => Real.sqrt (1 - mass / (flux : ℝ)))
    (Real.exp (-mass / 2))
    (tendsto_chart_sqrt mass) (tendsto_chart_full_power mass) removed added

/-- The complex radial factors appearing in the excited coefficients converge. -/
private lemma tendsto_radial_power (coordinate : ℂ) (removed added : ℕ) :
    Tendsto
      (fun flux : ℕ =>
        (Real.sqrt (1 - ‖coordinate‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) ^
          (flux - removed + added))
      atTop (𝓝 (Complex.exp (-((Complex.normSq coordinate : ℝ) / 4 : ℂ)))) := by
  have hreal :=
    tendsto_chart_power_shifted (‖coordinate‖ ^ 2 / 2) removed added
  have hquarter :
      -(‖coordinate‖ ^ 2 / 2) / 2 =
        -(Complex.normSq coordinate / 4) := by
    rw [← Complex.sq_norm]
    ring
  rw [hquarter] at hreal
  simp only [div_div] at hreal
  have hcomplex := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  simpa [Function.comp_def, Complex.ofReal_exp] using hcomplex

/-- The normalized binomial coefficient tends to the reciprocal factorial. -/
private lemma tendsto_choose_div_power (index : ℕ) :
    Tendsto
      (fun flux : ℕ => (flux.choose index : ℝ) / (flux : ℝ) ^ index)
      atTop (𝓝 (1 / (index.factorial : ℝ))) := by
  have hproduct :
      Tendsto (fun flux : ℕ => (flux : ℝ) * (1 / (flux : ℝ)))
        atTop (𝓝 (1 : ℝ)) := by
    refine
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with flux hflux
    have hnonzero : (flux : ℝ) ≠ 0 := by
      exact_mod_cast (show flux ≠ 0 by omega)
    simp [hnonzero]
  have hchoose :=
    ProbabilityTheory.tendsto_choose_mul_pow_atTop
      (p := fun flux : ℕ => 1 / (flux : ℝ)) (r := 1) index hproduct
  simpa only [one_pow, one_div, one_mul, inv_pow, div_eq_mul_inv] using hchoose

/-- The square root of a reciprocal factorial has the required normalization. -/
private lemma sqrt_reciprocal_factorial (index : ℕ) :
    Real.sqrt (1 / (index.factorial : ℝ)) =
      Real.sqrt (index.factorial : ℝ) / (index.factorial : ℝ) := by
  have hfactorial : (index.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero index
  have hpositive : (0 : ℝ) < (index.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos index
  have hsqrt : Real.sqrt (index.factorial : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hpositive)
  rw [Real.sqrt_div (show (0 : ℝ) ≤ 1 by norm_num), Real.sqrt_one]
  apply (div_eq_div_iff hsqrt hfactorial).2
  simpa only [one_mul, pow_two] using (Real.sq_sqrt hpositive.le).symm

/-- The complex square-root binomial normalization converges. -/
private lemma tendsto_binomial_sqrt (index : ℕ) :
    Tendsto
      (fun flux : ℕ =>
        (Real.sqrt ((flux.choose index : ℝ) / (flux : ℝ) ^ index) : ℂ))
      atTop
      (𝓝 ((Real.sqrt (index.factorial : ℝ) : ℂ) / (index.factorial : ℂ))) := by
  have hreal :
      Tendsto
        (fun flux : ℕ =>
          Real.sqrt ((flux.choose index : ℝ) / (flux : ℝ) ^ index))
        atTop (𝓝 (Real.sqrt (1 / (index.factorial : ℝ)))) := by
    simpa only [Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_choose_div_power index)
  rw [sqrt_reciprocal_factorial index] at hreal
  have hcomplex := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  simpa [Function.comp_def] using hcomplex

/-- Removing a fixed number from the flux does not change its asymptotic ratio. -/
private lemma tendsto_flux_fraction (index : ℕ) :
    Tendsto
      (fun flux : ℕ => ((flux : ℂ) - (index : ℂ)) / (flux : ℂ))
      atTop (𝓝 1) := by
  have hcomplex :
      Tendsto (fun flux : ℕ => 1 - (index : ℂ) / (flux : ℂ))
        atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_chart_base (index : ℝ))
  refine hcomplex.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with flux hflux
  have hnonzero : (flux : ℂ) ≠ 0 := by
    exact_mod_cast (show flux ≠ 0 by omega)
  field_simp [hnonzero] <;> ring

/-- The scalar normalization of the zeroth excited coefficient cancels exactly. -/
private lemma excited_zero_scale (flux : ℕ) (hflux : 1 ≤ flux) :
    Real.sqrt (1 / (flux : ℝ)) * (flux : ℝ) /
        Real.sqrt (2 * (flux : ℝ)) =
      1 / Real.sqrt 2 := by
  have hfluxReal : 0 < (flux : ℝ) := by
    exact_mod_cast (show 0 < flux by omega)
  have hdenominator : Real.sqrt (2 * (flux : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have htwo : Real.sqrt 2 ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsquare :
      (Real.sqrt (1 / (flux : ℝ)) * (flux : ℝ) * Real.sqrt 2) ^ 2 =
        Real.sqrt (2 * (flux : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow,
      Real.sq_sqrt (show 0 ≤ 1 / (flux : ℝ) by positivity),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show 0 ≤ 2 * (flux : ℝ) by positivity)]
    field_simp [ne_of_gt hfluxReal] <;> ring
  have hproduct :
      Real.sqrt (1 / (flux : ℝ)) * (flux : ℝ) * Real.sqrt 2 =
        Real.sqrt (2 * (flux : ℝ)) := by
    have hroots := congrArg Real.sqrt hsquare
    rw [Real.sqrt_sq
        (show 0 ≤ Real.sqrt (1 / (flux : ℝ)) * (flux : ℝ) * Real.sqrt 2
          by positivity),
      Real.sqrt_sq (Real.sqrt_nonneg (2 * (flux : ℝ)))] at hroots
    exact hroots
  exact (div_eq_div_iff hdenominator htwo).2
    (by simpa only [one_mul] using hproduct)

/-- The zeroth excited coefficient is a single radial-power term for positive flux. -/
private lemma excitedVec_zero_index (coordinate : ℂ) (flux : ℕ)
    (hflux : 1 ≤ flux) :
    Sphere.excitedVec flux coordinate 0 =
      -(coordinate / (Real.sqrt 2 : ℂ)) *
        (Real.sqrt (1 - ‖coordinate‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) ^
          (flux - 1) := by
  have hscale :
      (Real.sqrt (1 / (flux : ℝ)) : ℂ) * (flux : ℂ) /
          (Real.sqrt (2 * (flux : ℝ)) : ℂ) =
        1 / (Real.sqrt 2 : ℂ) := by
    exact_mod_cast excited_zero_scale flux hflux
  simp only [Sphere.excitedVec, Nat.choose_zero_right, Nat.cast_one,
    Nat.cast_zero, Nat.sub_zero, zero_mul, zero_sub, sub_zero,
    pow_zero, mul_one]
  linear_combination
    -coordinate *
      (Real.sqrt (1 - ‖coordinate‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) ^
        (flux - 1) * hscale

/-- Moving a fixed power into the denominator changes the square-root normalization. -/
private lemma sqrt_div_power_scale (coefficient base : ℝ)
    (hcoefficient : 0 ≤ coefficient) (hbase : 0 < base) (power : ℕ) :
    Real.sqrt (coefficient / base) =
      Real.sqrt (coefficient / base ^ (power + 1)) * Real.sqrt base ^ power := by
  have hroot : Real.sqrt base ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hbase)
  rw [Real.sqrt_div hcoefficient, Real.sqrt_div hcoefficient,
    ← sqrt_power_identity base hbase.le (power + 1), pow_succ]
  field_simp [hroot] <;> ring

/-- Cancelling the chart's square-root flux factors gives the normalized two terms. -/
private lemma excited_scale_algebra
    (weight radial lowering raising fluxValue degree rootTwo rootFlux : ℂ)
    (power firstExponent secondExponent : ℕ)
    (hroot : rootFlux ^ 2 = fluxValue)
    (hrootFlux : rootFlux ≠ 0) (hrootTwo : rootTwo ≠ 0) :
    (weight * rootFlux ^ power) *
        (degree * radial ^ firstExponent *
            (raising / (rootTwo * rootFlux)) ^ power -
          (fluxValue - degree) * (lowering / (rootTwo * rootFlux)) *
            radial ^ secondExponent *
            (raising / (rootTwo * rootFlux)) ^ (power + 1)) =
      weight *
        (degree * radial ^ firstExponent * (raising / rootTwo) ^ power -
          ((fluxValue - degree) / fluxValue) * (lowering / rootTwo) *
            radial ^ secondExponent * (raising / rootTwo) ^ (power + 1)) := by
  simp only [← hroot, div_pow, mul_pow, pow_succ]
  field_simp [hrootFlux, hrootTwo] <;> ring

/-- Positive-index coefficients can be expressed using normalized binomial factors. -/
private lemma excitedVec_succ_normalized (coordinate : ℂ) (previous flux : ℕ)
    (hflux : 1 ≤ flux) :
    Sphere.excitedVec flux coordinate (previous + 1) =
      (Real.sqrt
          ((flux.choose (previous + 1) : ℝ) / (flux : ℝ) ^ (previous + 1)) : ℂ) *
        (((previous + 1 : ℕ) : ℂ) *
            (Real.sqrt (1 - ‖coordinate‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) ^
              (flux - (previous + 1) + 1) *
            (starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ previous -
          (((flux : ℂ) - ((previous + 1 : ℕ) : ℂ)) / (flux : ℂ)) *
            (coordinate / (Real.sqrt 2 : ℂ)) *
            (Real.sqrt (1 - ‖coordinate‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) ^
              (flux - (previous + 2)) *
            (starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ (previous + 1)) := by
  have hpositive : (0 : ℝ) < (flux : ℝ) := by
    exact_mod_cast (show 0 < flux by omega)
  have hscale :
      (Real.sqrt ((flux.choose (previous + 1) : ℝ) / (flux : ℝ)) : ℂ) =
        (Real.sqrt
            ((flux.choose (previous + 1) : ℝ) / (flux : ℝ) ^ (previous + 1)) : ℂ) *
          (Real.sqrt (flux : ℝ) : ℂ) ^ previous := by
    exact_mod_cast sqrt_div_power_scale
      (flux.choose (previous + 1) : ℝ) (flux : ℝ)
      (by positivity) hpositive previous
  have hdenominator :
      (Real.sqrt (2 * (flux : ℝ)) : ℂ) =
        (Real.sqrt 2 : ℂ) * (Real.sqrt (flux : ℝ) : ℂ) := by
    exact_mod_cast
      (Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num) (flux : ℝ))
  simp only [Sphere.excitedVec, Nat.add_sub_cancel, Nat.sub_sub,
    hscale, hdenominator]
  apply excited_scale_algebra
  · exact_mod_cast (Real.sq_sqrt hpositive.le)
  · exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hpositive))
  · exact_mod_cast
      (ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)))

/-- The limiting two terms factor into the closed magnetic-translation expression. -/
private lemma excited_limit_algebra
    (gaussian weight denominator degree lowering raising : ℂ) (power : ℕ) :
    weight / denominator *
        (degree * gaussian * raising ^ power -
          lowering * gaussian * raising ^ (power + 1)) =
      gaussian * weight *
        (degree * raising ^ power - lowering * raising ^ (power + 1)) /
        denominator := by
  ring

/-- The normalized positive-index expression has the required Gaussian limit. -/
private lemma tendsto_excitedVec_succ_explicit (coordinate : ℂ) (previous : ℕ) :
    Tendsto
      (fun flux : ℕ => Sphere.excitedVec flux coordinate (previous + 1)) atTop
      (𝓝 (Complex.exp (-((Complex.normSq coordinate : ℝ) / 4 : ℂ)) *
        (Real.sqrt ((previous + 1).factorial : ℝ) : ℂ) *
        (((previous + 1 : ℕ) : ℂ) *
            (starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ previous -
          (coordinate / (Real.sqrt 2 : ℂ)) *
            (starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ (previous + 1)) /
        ((previous + 1).factorial : ℂ))) := by
  have hfirst :=
    ((tendsto_radial_power coordinate (previous + 1) 1).const_mul
      ((previous + 1 : ℕ) : ℂ)).mul_const
        ((starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ previous)
  have hsecond :=
    (((tendsto_flux_fraction (previous + 1)).mul_const
      (coordinate / (Real.sqrt 2 : ℂ))).mul
        (tendsto_radial_power coordinate (previous + 2) 0)).mul_const
          ((starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ (previous + 1))
  have hlimit :=
    (tendsto_binomial_sqrt (previous + 1)).mul (hfirst.sub hsecond)
  simp only [Nat.add_zero, one_mul, Pi.div_apply, Pi.mul_apply,
    Pi.sub_apply] at hlimit
  rw [excited_limit_algebra] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with flux hflux
  exact (excitedVec_succ_normalized coordinate previous flux hflux).symm

/-- The remaining analytic limit is stated without a finite sum in its target. -/
private lemma tendsto_excitedVec_explicit (coordinate : ℂ) (index : ℕ) :
    Tendsto (fun flux : ℕ => Sphere.excitedVec flux coordinate index) atTop
      (𝓝 (Complex.exp (-((Complex.normSq coordinate : ℝ) / 4 : ℂ)) *
        (Real.sqrt (index.factorial : ℝ) : ℂ) *
        ((index : ℂ) *
            (starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ (index - 1) -
          (coordinate / (Real.sqrt 2 : ℂ)) *
            (starRingEnd ℂ coordinate / (Real.sqrt 2 : ℂ)) ^ index) /
        (index.factorial : ℂ))) := by
  cases index with
  | zero =>
      have hradial := tendsto_radial_power coordinate 1 0
      have hlimit :
          Tendsto (fun flux : ℕ => Sphere.excitedVec flux coordinate 0) atTop
            (𝓝 (-(coordinate / (Real.sqrt 2 : ℂ)) *
              Complex.exp (-((Complex.normSq coordinate : ℝ) / 4 : ℂ)))) := by
        refine (hradial.const_mul (-(coordinate / (Real.sqrt 2 : ℂ)))).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with flux hflux
        simp only [Nat.add_zero, excitedVec_zero_index coordinate flux hflux]
      simpa [mul_comm] using hlimit
  | succ previous =>
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
        tendsto_excitedVec_succ_explicit coordinate previous

/-- The flux limit `U(g_z) e_1` tends to `W_z ϕ_1` in every coordinate, for `q → ∞`. -/
theorem tendsto_excitedVec (z : ℂ) (j : ℕ) :
    Tendsto (fun q : ℕ => Sphere.excitedVec q z j) atTop (𝓝 (magTransMatrixElem 1 j z)) := by
  rw [magTransMatrixElem_one_closed z j]
  exact tendsto_excitedVec_explicit z j

end LaughlinFQHE.Plane
