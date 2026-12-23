/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Bergman
public import LaughlinFQHE.Plane.CohRules
public import LaughlinFQHE.Defs.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # The particle number of a disk -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- The weight `χ̂_R(j) = ∫_0^{R²/2} m^j e^{-m}/j! dm` of the orbital `ϕ_j` in the disk of radius `R`. -/
noncomputable def diskWeight (R : ℝ) (j : ℕ) : ℝ :=
  1 - Real.exp (-(R ^ 2 / 2)) * ∑ i ∈ Finset.range (j + 1), (R ^ 2 / 2) ^ i / (i.factorial : ℝ)

-- Every Fock-Bargmann basis function belongs to `H_LLL`.
private lemma isLLL_fock (j : ℕ) : IsLLL (fockBargmann j) :=
  ⟨⟨fun z => z ^ j / (fockNorm j : ℂ), (differentiable_pow j).div_const _, fockBargmann_eq j⟩,
    memLp_fockBargmann j⟩

-- Every coherent state belongs to `H_LLL`.
private lemma isLLL_coh (z : ℂ) : IsLLL (coherentState z) := by
  rw [coherentState_eq_magTrans]
  exact (isLLL_fock 0).magTrans z

-- The zero function belongs to `H_LLL`.
private lemma isLLL_zero : IsLLL (fun _ => (0 : ℂ)) :=
  ⟨⟨fun _ => 0, differentiable_const 0, fun _ => by simp⟩, MemLp.zero⟩

-- Scaling an `H_LLL` function by a complex constant stays in `H_LLL`.
private lemma isLLL_const_mul (scalar : ℂ) {wave : ℂ → ℂ} (hwave : IsLLL wave) :
    IsLLL (fun z => scalar * wave z) := by
  rcases hwave with ⟨⟨entire, hentire, hEq⟩, hMem⟩
  exact ⟨⟨fun z => scalar * entire z, hentire.const_mul scalar,
    fun z => by dsimp only; rw [hEq z, mul_assoc]⟩, hMem.const_mul scalar⟩

-- Two `H_LLL` functions with the same Fock-Bargmann coefficients are equal.
private lemma eq_of_braket_fock {first second : ℂ → ℂ} (hfirst : IsLLL first)
    (hsecond : IsLLL second)
    (hcoeff : ∀ index, braket (fockBargmann index) first = braket (fockBargmann index) second) :
    first = second := by
  funext point
  have h1 := hasSum_fock hfirst point
  have h2 := hasSum_fock hsecond point
  simp_rw [hcoeff] at h1
  exact h1.unique h2

-- The norm-ball `{z : ℂ | ‖z‖ ≤ R}` coincides with `Metric.closedBall 0 R`.
private lemma diskSet_eq_closedBall (R : ℝ) :
    {z : ℂ | ‖z‖ ≤ R} = Metric.closedBall (0 : ℂ) R := by
  ext point
  simp [Metric.mem_closedBall, dist_zero_right]

-- The closed disk `{z : ℂ | ‖z‖ ≤ R}` is measurable.
private lemma measurableSet_disk (R : ℝ) : MeasurableSet {z : ℂ | ‖z‖ ≤ R} := by
  rw [diskSet_eq_closedBall]
  exact measurableSet_closedBall

-- The closed disk `{z : ℂ | ‖z‖ ≤ R}` has finite Lebesgue measure.
private lemma measure_disk_lt_top (R : ℝ) : volume {z : ℂ | ‖z‖ ≤ R} < ⊤ := by
  rw [diskSet_eq_closedBall]
  exact measure_closedBall_lt_top

-- Multiplying by `diskFn R` is the same as taking the indicator on the closed disk.
private lemma diskFn_mul_eq_indicator (R : ℝ) (wave : ℂ → ℂ) :
    (fun w => (diskFn R w : ℂ) * wave w) = Set.indicator {z : ℂ | ‖z‖ ≤ R} wave := by
  funext point
  by_cases hpoint : ‖point‖ ≤ R <;> simp [diskFn, Set.indicator, hpoint]

-- Cutting off a Fock-Bargmann orbital to a disk stays in `L²`.
private lemma memLp_disk_mul_fock (R : ℝ) (j : ℕ) :
    MemLp (fun w => (diskFn R w : ℂ) * fockBargmann j w) 2 volume := by
  rw [diskFn_mul_eq_indicator]
  exact (memLp_fockBargmann j).indicator (measurableSet_disk R).nullMeasurableSet

-- The squared normalization constant of `fockBargmann j`.
private lemma fockNorm_mul_self (j : ℕ) :
    fockNorm j * fockNorm j = 2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ) :=
  Real.mul_self_sqrt (by positivity)

-- Parametric form `1 - e^{-m} ∑_{k ≤ j} m^k / k!` of the disk weight.
private noncomputable def diskWeightParam (j : ℕ) (param : ℝ) : ℝ :=
  1 - Real.exp (-param) * ∑ k ∈ Finset.range (j + 1), param ^ k / (k.factorial : ℝ)

-- The parametric disk weight vanishes at zero.
private lemma diskWeightParam_zero (j : ℕ) : diskWeightParam j 0 = 0 := by
  unfold diskWeightParam
  have hsum : ∑ k ∈ Finset.range (j + 1), (0 : ℝ) ^ k / (k.factorial : ℝ) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
  rw [hsum]
  simp

-- Differentiating the truncated exponential series shifts its upper index by one.
private lemma hasDerivAt_expPartialSum (j : ℕ) (param : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (j + 1), t ^ k / (k.factorial : ℝ))
      (∑ k ∈ Finset.range j, param ^ k / (k.factorial : ℝ)) param := by
  induction j with
  | zero =>
    simpa using hasDerivAt_const param (1 : ℝ)
  | succ j ih =>
    have hterm : HasDerivAt (fun t : ℝ => t ^ (j + 1) / ((j + 1).factorial : ℝ))
        (param ^ j / (j.factorial : ℝ)) param := by
      have h1 := (hasDerivAt_pow (j + 1) param).div_const (((j + 1).factorial : ℝ))
      convert h1 using 1
      rw [Nat.factorial_succ]
      push_cast
      have hne1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hne1, hne2]
    have hsum := ih.add hterm
    convert hsum using 1
    · funext t
      simp only [Pi.add_apply, Finset.sum_range_succ]
    · exact Finset.sum_range_succ (fun k => param ^ k / (k.factorial : ℝ)) j

-- The derivative of `diskWeightParam j` is the gamma density `e^{-m} m^j / j!`.
private lemma hasDerivAt_diskWeightParam (j : ℕ) (param : ℝ) :
    HasDerivAt (diskWeightParam j) (Real.exp (-param) * (param ^ j / (j.factorial : ℝ))) param := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-param)) param := by
    have h1 := (hasDerivAt_neg param).exp
    convert h1 using 1
    ring
  have hsub := (hexp.mul (hasDerivAt_expPartialSum j param)).const_sub 1
  convert hsub using 1
  · funext t
    simp only [diskWeightParam, Pi.mul_apply]
  · rw [Finset.sum_range_succ]
    ring

-- Expresses `diskWeight R j` as the gamma integral on `[0, R²/2]`.
private lemma diskWeight_eq_integral_param (R : ℝ) (j : ℕ) :
    diskWeight R j =
      ∫ param in (0 : ℝ)..(R ^ 2 / 2), Real.exp (-param) * (param ^ j / (j.factorial : ℝ)) := by
  have hcont : Continuous fun param : ℝ => Real.exp (-param) * (param ^ j / (j.factorial : ℝ)) :=
    (Real.continuous_exp.comp continuous_neg).mul ((continuous_pow j).div_const _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun param _ => hasDerivAt_diskWeightParam j param) (hcont.intervalIntegrable 0 (R ^ 2 / 2))
  rw [hftc, diskWeightParam_zero, sub_zero]
  rfl

-- Expresses `diskWeight R j` as the radial integral on `[0, R]`.
private lemma diskWeight_eq_radial_integral (R : ℝ) (j : ℕ) :
    diskWeight R j =
      ∫ radius in (0 : ℝ)..R,
        radius ^ (2 * j + 1) * Real.exp (-(radius ^ 2 / 2)) /
          ((2 : ℝ) ^ j * (j.factorial : ℝ)) := by
  have hderiv : ∀ radius : ℝ,
      HasDerivAt (fun t : ℝ => diskWeightParam j (t ^ 2 / 2))
        (radius ^ (2 * j + 1) * Real.exp (-(radius ^ 2 / 2)) /
          ((2 : ℝ) ^ j * (j.factorial : ℝ))) radius := by
    intro radius
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) radius radius := by
      have h1 := (hasDerivAt_pow 2 radius).div_const (2 : ℝ)
      convert h1 using 1
      push_cast
      ring
    have hcomp := (hasDerivAt_diskWeightParam j (radius ^ 2 / 2)).comp radius hsq
    convert hcomp using 1
    · funext t
      rfl
    · rw [pow_succ, pow_mul, div_pow]
      ring
  have hcont : Continuous fun radius : ℝ =>
      radius ^ (2 * j + 1) * Real.exp (-(radius ^ 2 / 2)) /
        ((2 : ℝ) ^ j * (j.factorial : ℝ)) :=
    ((continuous_pow (2 * j + 1)).mul
      (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg)).div_const _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun radius _ => hderiv radius) (hcont.intervalIntegrable 0 R)
  rw [hftc]
  have hzero : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
  rw [hzero, diskWeightParam_zero, sub_zero]
  rfl

-- Evaluates `conj z ^ i * z ^ j` in polar coordinates.
private lemma polar_pow_product (i j : ℕ) (radius angle : ℝ) :
    conj ((radius : ℂ) * Complex.exp ((angle : ℂ) * Complex.I)) ^ i *
        ((radius : ℂ) * Complex.exp ((angle : ℂ) * Complex.I)) ^ j =
      (radius : ℂ) ^ (i + j) *
        Complex.exp ((((j : ℂ) - (i : ℂ)) * Complex.I) * (angle : ℂ)) := by
  have hconj : conj ((radius : ℂ) * Complex.exp ((angle : ℂ) * Complex.I)) =
      (radius : ℂ) * Complex.exp (-((angle : ℂ) * Complex.I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_I]
  rw [hconj, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  calc ((radius : ℂ) ^ i * Complex.exp ((i : ℂ) * -((angle : ℂ) * Complex.I))) *
        ((radius : ℂ) ^ j * Complex.exp ((j : ℂ) * ((angle : ℂ) * Complex.I)))
      = (radius : ℂ) ^ (i + j) *
          (Complex.exp ((i : ℂ) * -((angle : ℂ) * Complex.I)) *
            Complex.exp ((j : ℂ) * ((angle : ℂ) * Complex.I))) := by rw [pow_add]; ring
    _ = (radius : ℂ) ^ (i + j) *
          Complex.exp ((((j : ℂ) - (i : ℂ)) * Complex.I) * (angle : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; ring

-- Evaluates the product of two orbitals at a polar point `r e^{iθ}` with `r > 0`.
private lemma polar_fock_product (i j : ℕ) {radius angle : ℝ} (hradius : 0 < radius) :
    (radius : ℂ) *
        (conj (fockBargmann i ((radius : ℂ) * Complex.exp ((angle : ℂ) * Complex.I))) *
          fockBargmann j ((radius : ℂ) * Complex.exp ((angle : ℂ) * Complex.I))) =
      ((radius ^ (i + j + 1) * Real.exp (-(radius ^ 2 / 2)) /
          (fockNorm i * fockNorm j) : ℝ) : ℂ) *
        Complex.exp ((((j : ℂ) - (i : ℂ)) * Complex.I) * (angle : ℂ)) := by
  set z : ℂ := (radius : ℂ) * Complex.exp ((angle : ℂ) * Complex.I)
  have hnorm : ‖z‖ = radius := by
    rw [show z = (radius : ℂ) * Complex.exp ((angle : ℂ) * Complex.I) from rfl,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hradius.le, Complex.norm_exp]
    simp
  have hgauss : conj (Complex.exp (-((radius ^ 2 / 4 : ℝ) : ℂ))) *
      Complex.exp (-((radius ^ 2 / 4 : ℝ) : ℂ)) = (Real.exp (-(radius ^ 2 / 2)) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2; ring
  rw [fockBargmann_eq i z, fockBargmann_eq j z, hnorm]
  calc (radius : ℂ) * (conj ((z ^ i / (fockNorm i : ℂ)) * Complex.exp (-((radius ^ 2 / 4 : ℝ) : ℂ))) *
          ((z ^ j / (fockNorm j : ℂ)) * Complex.exp (-((radius ^ 2 / 4 : ℝ) : ℂ))))
      = (radius : ℂ) * ((conj z ^ i * z ^ j) / ((fockNorm i : ℂ) * (fockNorm j : ℂ)) *
          (conj (Complex.exp (-((radius ^ 2 / 4 : ℝ) : ℂ))) *
            Complex.exp (-((radius ^ 2 / 4 : ℝ) : ℂ)))) := by
        simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal]; ring
    _ = (radius : ℂ) * (((radius : ℂ) ^ (i + j) *
          Complex.exp ((((j : ℂ) - (i : ℂ)) * Complex.I) * (angle : ℂ))) /
          ((fockNorm i : ℂ) * (fockNorm j : ℂ)) * (Real.exp (-(radius ^ 2 / 2)) : ℂ)) := by
        rw [polar_pow_product i j radius angle, hgauss]
    _ = ((radius ^ (i + j + 1) * Real.exp (-(radius ^ 2 / 2)) /
          (fockNorm i * fockNorm j) : ℝ) : ℂ) *
          Complex.exp ((((j : ℂ) - (i : ℂ)) * Complex.I) * (angle : ℂ)) := by
        push_cast; rw [pow_succ]; ring

-- Rewrites the disk orbital integrand in polar coordinates as a separated radial-angular product.
private lemma polar_integrand_eq (R : ℝ) (i j : ℕ) {point : ℝ × ℝ} {z : ℂ}
    (hpoint : point ∈ polarCoord.target)
    (hz : z = (point.1 : ℂ) * Complex.exp ((point.2 : ℂ) * Complex.I)) :
    point.1 • Set.indicator {w : ℂ | ‖w‖ ≤ R}
        (fun w => conj (fockBargmann i w) * fockBargmann j w) z =
      (if point.1 ≤ R then
        ((point.1 ^ (i + j + 1) * Real.exp (-(point.1 ^ 2 / 2)) /
          (fockNorm i * fockNorm j) : ℝ) : ℂ)
      else 0) * Complex.exp ((((j : ℂ) - (i : ℂ)) * Complex.I) * (point.2 : ℂ)) := by
  rw [polarCoord_target] at hpoint
  have hradius : 0 < point.1 := hpoint.1
  rw [hz]
  have hnorm : ‖(point.1 : ℂ) * Complex.exp ((point.2 : ℂ) * Complex.I)‖ = point.1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hradius.le, Complex.norm_exp]
    simp
  by_cases hle : point.1 ≤ R
  · have hmem : (point.1 : ℂ) * Complex.exp ((point.2 : ℂ) * Complex.I) ∈ {w : ℂ | ‖w‖ ≤ R} := by
      change ‖(point.1 : ℂ) * Complex.exp ((point.2 : ℂ) * Complex.I)‖ ≤ R
      rw [hnorm]
      exact hle
    rw [Set.indicator_of_mem hmem, if_pos hle, Complex.real_smul]
    exact polar_fock_product i j hradius
  · have hnmem :
        (point.1 : ℂ) * Complex.exp ((point.2 : ℂ) * Complex.I) ∉ {w : ℂ | ‖w‖ ≤ R} := by
      change ¬ ‖(point.1 : ℂ) * Complex.exp ((point.2 : ℂ) * Complex.I)‖ ≤ R
      rw [hnorm]
      exact hle
    simp only [Set.indicator, if_neg hnmem, if_neg hle, smul_zero, zero_mul]

-- The cosine of a nonzero integer multiple of the angle integrates to zero on `[-π, π]`.
private lemma integral_cos_int_mul {freq : ℤ} (hfreq : freq ≠ 0) :
    ∫ angle in (-Real.pi)..Real.pi, Real.cos ((freq : ℝ) * angle) = 0 := by
  have hne : (freq : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hfreq
  have hderiv : ∀ angle : ℝ,
      HasDerivAt (fun t : ℝ => Real.sin ((freq : ℝ) * t) / (freq : ℝ))
        (Real.cos ((freq : ℝ) * angle)) angle := by
    intro angle
    have h1 := ((hasDerivAt_id angle).const_mul (freq : ℝ)).sin.div_const (freq : ℝ)
    convert h1 using 1
    · funext t
      simp only [id_eq]
    · simp only [id_eq, mul_one]
      rw [mul_div_cancel_right₀ _ hne]
  have hcont : Continuous fun angle : ℝ => Real.cos ((freq : ℝ) * angle) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun angle _ => hderiv angle)
    (hcont.intervalIntegrable _ _)]
  have hpos : Real.sin ((freq : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi freq
  have hneg : Real.sin ((freq : ℝ) * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, hpos, neg_zero]
  rw [hpos, hneg]
  ring

-- The sine of a nonzero integer multiple of the angle integrates to zero on `[-π, π]`.
private lemma integral_sin_int_mul {freq : ℤ} (hfreq : freq ≠ 0) :
    ∫ angle in (-Real.pi)..Real.pi, Real.sin ((freq : ℝ) * angle) = 0 := by
  have hne : (freq : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hfreq
  have hderiv : ∀ angle : ℝ,
      HasDerivAt (fun t : ℝ => -(Real.cos ((freq : ℝ) * t) / (freq : ℝ)))
        (Real.sin ((freq : ℝ) * angle)) angle := by
    intro angle
    have h1 := (((hasDerivAt_id angle).const_mul (freq : ℝ)).cos.div_const (freq : ℝ)).neg
    convert h1 using 1
    · funext t
      simp only [Pi.neg_apply, id_eq]
    · simp only [id_eq, mul_one, neg_mul, neg_div, neg_neg]
      rw [mul_div_cancel_right₀ _ hne]
  have hcont : Continuous fun angle : ℝ => Real.sin ((freq : ℝ) * angle) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun angle _ => hderiv angle)
    (hcont.intervalIntegrable _ _)]
  rw [mul_neg, Real.cos_neg]
  ring

-- Integrates the angular exponential over `(-π, π)`.
private lemma integral_exp_Ioo_neg_pi_pi (i j : ℕ) :
    ∫ angle in Set.Ioo (-Real.pi) Real.pi,
      Complex.exp ((((j : ℂ) - (i : ℂ)) * Complex.I) * (angle : ℂ)) =
    if i = j then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, zero_mul, Complex.exp_zero, if_pos rfl,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · rw [if_neg hij]
    set freq : ℤ := (j : ℤ) - (i : ℤ)
    have hfreq : freq ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hij)
    have hsplit : (fun angle : ℝ =>
        Complex.exp ((((j : ℂ) - (i : ℂ)) * Complex.I) * (angle : ℂ))) =
        fun angle : ℝ =>
          ((Real.cos ((freq : ℝ) * angle) : ℝ) : ℂ) +
            ((Real.sin ((freq : ℝ) * angle) : ℝ) : ℂ) * Complex.I := by
      funext angle
      have harg : (((j : ℂ) - (i : ℂ)) * Complex.I) * (angle : ℂ) =
          (((freq : ℝ) * angle : ℝ) : ℂ) * Complex.I := by
        simp only [freq]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcosCont : Continuous fun angle : ℝ => ((Real.cos ((freq : ℝ) * angle) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hsinCont : Continuous fun angle : ℝ =>
        ((Real.sin ((freq : ℝ) * angle) : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul continuous_const
    rw [hsplit,
      intervalIntegral.integral_add (hcosCont.intervalIntegrable _ _)
        (hsinCont.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le hle, integral_complex_ofReal,
      ← intervalIntegral.integral_of_le hle, integral_cos_int_mul hfreq,
      intervalIntegral.integral_of_le hle, integral_complex_ofReal,
      ← intervalIntegral.integral_of_le hle, integral_sin_int_mul hfreq]
    simp

-- Evaluates the diagonal radial integral in polar coordinates to `diskWeight R j`.
private lemma radial_integral_eq {R : ℝ} (hR : 0 < R) (j : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ) *
      (∫ radius in Set.Ioi (0 : ℝ),
        if radius ≤ R then
          ((radius ^ (j + j + 1) * Real.exp (-(radius ^ 2 / 2)) /
            (fockNorm j * fockNorm j) : ℝ) : ℂ)
        else 0) =
      (diskWeight R j : ℂ) := by
  have hind : (fun radius : ℝ =>
      if radius ≤ R then
        ((radius ^ (j + j + 1) * Real.exp (-(radius ^ 2 / 2)) /
          (fockNorm j * fockNorm j) : ℝ) : ℂ)
      else 0) =
      (Set.Iic R).indicator fun radius : ℝ =>
        ((radius ^ (j + j + 1) * Real.exp (-(radius ^ 2 / 2)) /
          (fockNorm j * fockNorm j) : ℝ) : ℂ) := by
    funext radius
    simp [Set.indicator]
  rw [hind, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, ← integral_const_mul]
  have hfn : ∀ radius : ℝ, ((2 * Real.pi : ℝ) : ℂ) *
      ((radius ^ (j + j + 1) * Real.exp (-(radius ^ 2 / 2)) /
        (fockNorm j * fockNorm j) : ℝ) : ℂ) =
      ((radius ^ (2 * j + 1) * Real.exp (-(radius ^ 2 / 2)) /
        ((2 : ℝ) ^ j * (j.factorial : ℝ)) : ℝ) : ℂ) := by
    intro radius
    rw [← Complex.ofReal_mul, fockNorm_mul_self]
    congr 1
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hden : (2 : ℝ) ^ j * (j.factorial : ℝ) ≠ 0 := by positivity
    rw [show j + j = 2 * j by omega]
    field_simp [hpi, hden]
  simp_rw [hfn]
  rw [integral_complex_ofReal, ← intervalIntegral.integral_of_le hR.le,
    ← diskWeight_eq_radial_integral R j]

-- Evaluates the disk inner product of two Fock-Bargmann basis orbitals.
private lemma integral_disk_fock_fock {R : ℝ} (hR : 0 < R) (i j : ℕ) :
    ∫ z in {w : ℂ | ‖w‖ ≤ R}, conj (fockBargmann i z) * fockBargmann j z =
      if i = j then (diskWeight R j : ℂ) else 0 := by
  rw [← integral_indicator (measurableSet_disk R), ← Complex.integral_comp_polarCoord_symm]
  have hmeas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  rw [setIntegral_congr_fun hmeas fun point hpoint => polar_integrand_eq R i j hpoint (by
    apply Complex.ext <;>
      (simp [polarCoord_symm_apply, circleMap, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]; try ring))]
  rw [polarCoord_target, Measure.volume_eq_prod]
  let radial : ℝ → ℂ := fun radius =>
    if radius ≤ R then
      ((radius ^ (i + j + 1) * Real.exp (-(radius ^ 2 / 2)) /
        (fockNorm i * fockNorm j) : ℝ) : ℂ)
    else 0
  let angular : ℝ → ℂ := fun angle =>
    Complex.exp ((((j : ℂ) - (i : ℂ)) * Complex.I) * (angle : ℂ))
  have hprod :
      (∫ point : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        radial point.1 * angular point.2 ∂(volume.prod volume)) =
      (∫ radius in Set.Ioi (0 : ℝ), radial radius) *
        (∫ angle in Set.Ioo (-Real.pi) Real.pi, angular angle) :=
    setIntegral_prod_mul (f := radial) (g := angular)
      (s := Set.Ioi (0 : ℝ)) (t := Set.Ioo (-Real.pi) Real.pi)
  refine hprod.trans ?_
  dsimp only [radial, angular]
  rw [integral_exp_Ioo_neg_pi_pi i j]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, mul_comm]
    exact radial_integral_eq hR i
  · rw [if_neg hij, if_neg hij, mul_zero]

/-- `Π 1_{B_R} Π ϕ_j = χ̂_R(j) ϕ_j`. -/
theorem toeplitz_disk {R : ℝ} (hR : 0 < R) (j : ℕ) :
    toeplitz (diskFn R) (fockBargmann j) = fun z => (diskWeight R j : ℂ) * fockBargmann j z := by
  have hmem : MemLp (fun w => (diskFn R w : ℂ) * fockBargmann j w) 2 volume :=
    memLp_disk_mul_fock R j
  refine eq_of_braket_fock (isLLL_bergProj hmem) (isLLL_const_mul _ (isLLL_fock j)) fun i => ?_
  rw [toeplitz, braket_bergProj (isLLL_fock i) hmem]
  have hleft : braket (fockBargmann i) (fun w => (diskFn R w : ℂ) * fockBargmann j w) =
      if i = j then (diskWeight R j : ℂ) else 0 := by
    unfold braket
    have hfn : (fun z => conj (fockBargmann i z) * ((diskFn R z : ℂ) * fockBargmann j z)) =
        Set.indicator {w : ℂ | ‖w‖ ≤ R}
          (fun z => conj (fockBargmann i z) * fockBargmann j z) := by
      funext z
      by_cases hz : ‖z‖ ≤ R <;> simp [diskFn, Set.indicator, hz]
    rw [hfn, integral_indicator (measurableSet_disk R), integral_disk_fock_fock hR i j]
  have hright : braket (fockBargmann i) (fun z => (diskWeight R j : ℂ) * fockBargmann j z) =
      if i = j then (diskWeight R j : ℂ) else 0 := by
    unfold braket
    have hfn : (fun z => conj (fockBargmann i z) * ((diskWeight R j : ℂ) * fockBargmann j z)) =
        fun z => (diskWeight R j : ℂ) * (conj (fockBargmann i z) * fockBargmann j z) := by
      funext z; ring
    rw [hfn, integral_const_mul]
    change (diskWeight R j : ℂ) * braket (fockBargmann i) (fockBargmann j) = _
    rw [braket_fock_fock i j]
    split_ifs <;> simp
  rw [hleft, hright]

-- Bounds `diskWeight R j` by a summable exponential series term.
private lemma diskWeight_le_mul_pow_div_fact (R : ℝ) (j : ℕ) :
    diskWeight R j ≤ (R ^ 2 / 2) * ((R ^ 2 / 2) ^ j / (j.factorial : ℝ)) := by
  rw [diskWeight_eq_integral_param R j]
  have hcont : Continuous fun param : ℝ => Real.exp (-param) * (param ^ j / (j.factorial : ℝ)) :=
    (Real.continuous_exp.comp continuous_neg).mul ((continuous_pow j).div_const _)
  have hmono :
      (∫ param in (0 : ℝ)..(R ^ 2 / 2), Real.exp (-param) * (param ^ j / (j.factorial : ℝ))) ≤
        ∫ _param in (0 : ℝ)..(R ^ 2 / 2), (R ^ 2 / 2) ^ j / (j.factorial : ℝ) :=
    intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ R ^ 2 / 2)
      (hcont.intervalIntegrable 0 (R ^ 2 / 2)) intervalIntegrable_const fun param hparam => by
        have hp : 0 ≤ param := hparam.1
        have hexp : Real.exp (-param) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hpow : param ^ j / (j.factorial : ℝ) ≤ (R ^ 2 / 2) ^ j / (j.factorial : ℝ) := by
          have h1 : param ^ j ≤ (R ^ 2 / 2) ^ j := pow_le_pow_left₀ hp hparam.2 j
          exact div_le_div_of_nonneg_right h1 (by positivity)
        calc Real.exp (-param) * (param ^ j / (j.factorial : ℝ))
            ≤ 1 * ((R ^ 2 / 2) ^ j / (j.factorial : ℝ)) :=
              mul_le_mul hexp hpow (by positivity) zero_le_one
          _ = (R ^ 2 / 2) ^ j / (j.factorial : ℝ) := one_mul _
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact hmono

/-- The weights lie in `[0, 1]` and are summable. -/
theorem diskWeight_bounds {R : ℝ} (hR : 0 < R) : (∀ j, 0 ≤ diskWeight R j ∧ diskWeight R j ≤ 1) ∧
    Summable (diskWeight R) := by
  have hbound : ∀ j, 0 ≤ diskWeight R j ∧ diskWeight R j ≤ 1 := by
    intro j
    constructor
    · rw [diskWeight_eq_integral_param R j]
      exact intervalIntegral.integral_nonneg (by positivity) fun param hparam => by
        have hp : 0 ≤ param := hparam.1
        positivity
    · unfold diskWeight
      have hnonneg : 0 ≤ Real.exp (-(R ^ 2 / 2)) *
          ∑ i ∈ Finset.range (j + 1), (R ^ 2 / 2) ^ i / (i.factorial : ℝ) :=
        mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
      linarith
  refine ⟨hbound, Summable.of_nonneg_of_le (fun j => (hbound j).1)
    (fun j => diskWeight_le_mul_pow_div_fact R j)
    ((Real.summable_pow_div_factorial (R ^ 2 / 2)).mul_left (R ^ 2 / 2))⟩

/-- `Π 1_{B_R} Π` has absolutely summable rows. -/
theorem rowSummable_disk {R : ℝ} (hR : 0 < R) : RowSummable (toeplitz (diskFn R)) := by
  have hEq : (fun j : ℕ =>
      Real.sqrt (braket (toeplitz (diskFn R) (fockBargmann j))
        (toeplitz (diskFn R) (fockBargmann j))).re) = diskWeight R := by
    funext j
    rw [toeplitz_disk hR j]
    have hbr : braket (fun z => (diskWeight R j : ℂ) * fockBargmann j z)
        (fun z => (diskWeight R j : ℂ) * fockBargmann j z) =
        ((diskWeight R j * diskWeight R j : ℝ) : ℂ) := by
      unfold braket
      have hfn : (fun z => conj ((diskWeight R j : ℂ) * fockBargmann j z) *
          ((diskWeight R j : ℂ) * fockBargmann j z)) =
          fun z => ((diskWeight R j * diskWeight R j : ℝ) : ℂ) *
            (conj (fockBargmann j z) * fockBargmann j z) := by
        funext z
        simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      rw [hfn, integral_const_mul]
      change ((diskWeight R j * diskWeight R j : ℝ) : ℂ) *
        braket (fockBargmann j) (fockBargmann j) = _
      rw [braket_fock_fock, if_pos rfl, mul_one]
    rw [hbr, Complex.ofReal_re, Real.sqrt_mul_self ((diskWeight_bounds hR).1 j).1]
  rw [RowSummable, hEq]
  exact (diskWeight_bounds hR).2

-- The identity operator on `H_LLL` satisfies `IsLLLOp id id 1`.
private lemma isLLLOp_id : IsLLLOp (id : (ℂ → ℂ) → ℂ → ℂ) id 1 where
  lll _ hu := hu
  lll' _ hu := hu
  adj _ _ _ _ := rfl
  nonneg := zero_le_one
  bound _ _ := by simp
  bound' _ _ := by simp

-- Rewrites each coherent-state coefficient as `√(2π) ϕ_j(z)`.
private lemma conj_braket_fock_coh (j : ℕ) (z : ℂ) :
    conj (braket (fockBargmann j) (coherentState z)) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fockBargmann j z := by
  rw [conj_braket, braket_coherentState (isLLL_fock j) z]

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
include hη

-- The annihilation field of the zero function is zero.
private lemma field_zero : F.field η (fun _ => (0 : ℂ)) = 0 := by
  simp [SlotFermions.field, braket]

-- The annihilation field is conjugate-linear in scalar multiplication.
private lemma field_const_mul_lll (scalar : ℂ) {wave : ℂ → ℂ} (hwave : IsLLL wave) :
    F.field η (fun z => scalar * wave z) = conj scalar • F.field η wave := by
  have h := F.field_sub_sum hη isLLL_zero (fun _ => hwave) {0} (fun _ => -scalar)
  have hfn : (fun z => (0 : ℂ) - ∑ _j ∈ ({0} : Finset ℕ), (-scalar) * wave z) =
      fun z => scalar * wave z := by
    funext z
    simp
  rw [hfn, F.field_zero hη] at h
  simpa using h

-- The frame coefficients of a fixed orbital vanish outside finitely many slots.
private lemma braket_fock_atomFn_eq_zero (j : ℕ) {slot : Slot} (hslot : j + 4 ≤ slot.1) :
    braket (fockBargmann j) (atomFn η slot) = 0 := by
  have hsqrt : Real.sqrt (1 + (j : ℝ)) ≤ 1 + (j : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hnum : (j : ℝ) + 5 ≤ (slot.num : ℝ) := by
    change (j : ℝ) + 5 ≤ ((slot.1 + 1 : ℕ) : ℝ)
    push_cast
    have hcast : (j : ℝ) + 4 ≤ (slot.1 : ℝ) := by exact_mod_cast hslot
    linarith
  have hdist : 2 ≤ |Real.sqrt (1 + (j : ℝ)) - (slot.num : ℝ)| :=
    le_abs.mpr (Or.inr (by linarith))
  have hwin : window η slot.num j = 0 := window_eq_zero hη hdist
  have hbr := braket_atomFn hη slot (isLLL_fock j)
  have hsum : (∑' k : ℕ, (window η slot.num k : ℂ) *
      Complex.exp (Complex.I * (k * slot.angle : ℝ)) *
      braket (fockBargmann k) (fockBargmann j)) = 0 := by
    rw [tsum_eq_single j]
    · simp [hwin]
    · intro k hk
      rw [braket_fock_fock k j, if_neg hk, mul_zero]
  rw [hsum, mul_zero] at hbr
  rw [← conj_braket, hbr, map_zero]

-- The gauge action multiplies an orbital field by the phase `e^{-iθ}`.
private lemma gauge_field_fock (angle : ℝ) (j : ℕ) :
    F.gauge angle (F.field η (fockBargmann j)) =
      Complex.exp (-(angle : ℂ) * Complex.I) • F.field η (fockBargmann j) := by
  let support : Finset Slot :=
    (Finset.range (j + 4)).sigma fun i => (Finset.univ : Finset (Fin (16 * (i + 2))))
  have hfield : F.field η (fockBargmann j) =
      ∑ slot ∈ support, braket (fockBargmann j) (atomFn η slot) • F.a slot := by
    refine tsum_eq_sum fun slot hslot => ?_
    have hge : j + 4 ≤ slot.1 := by
      by_contra hlt
      exact hslot (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hlt),
        Finset.mem_univ _⟩)
    rw [braket_fock_atomFn_eq_zero hη j hge, zero_smul]
  rw [hfield, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun slot _ => ?_
  rw [map_smul, F.gauge_apply angle slot, smul_comm]

-- Every orbital occupation operator `c*(ϕ_j) c(ϕ_j)` is gauge-invariant.
private lemma neutral_star_mul_fock (j : ℕ) :
    F.IsNeutral (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := by
  intro angle
  rw [map_mul, map_star, F.gauge_field_fock hη angle j, star_smul, smul_mul_smul_comm]
  have hphase : star (Complex.exp (-(angle : ℂ) * Complex.I)) *
      Complex.exp (-(angle : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hexp : conj (-(angle : ℂ) * Complex.I) + -(angle : ℂ) * Complex.I = 0 := by
      simp [Complex.conj_I]
    rw [hexp, Complex.exp_zero]
  rw [hphase, one_smul]

-- Rewrites each summand of `diskNumber R` in terms of `diskWeight R j`.
private lemma diskNumber_term_eq {R : ℝ} (hR : 0 < R) (j : ℕ) :
    star (F.field η (toeplitz (diskFn R) (fockBargmann j))) * F.field η (fockBargmann j) =
      (diskWeight R j : ℂ) • (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := by
  rw [toeplitz_disk hR j, F.field_const_mul_lll hη _ (isLLL_fock j), Complex.conj_ofReal,
    star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc]

-- The weighted orbital occupation series converges absolutely in norm.
private lemma summable_diskNumber_terms {R : ℝ} (hR : 0 < R) :
    Summable fun j => (diskWeight R j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (diskWeight_bounds hR).2)
  intro j
  have hw : 0 ≤ diskWeight R j := ((diskWeight_bounds hR).1 j).1
  have horb : ‖F.field η (fockBargmann j)‖ ≤ 1 := F.norm_orb_le hη j
  calc ‖(diskWeight R j : ℂ) •
          (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))‖
      = ‖(diskWeight R j : ℂ)‖ *
          ‖star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)‖ := norm_smul _ _
    _ ≤ diskWeight R j *
          (‖star (F.field η (fockBargmann j))‖ * ‖F.field η (fockBargmann j)‖) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hw
    _ ≤ diskWeight R j * (1 * 1) := by
        rw [norm_star]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul horb horb (norm_nonneg _) zero_le_one) hw
    _ = diskWeight R j := by ring

/-- `N_{B_R} = ∑_j χ̂_R(j) c*(ϕ_j) c(ϕ_j)`, a sum that converges absolutely. It is a neutral element of `A_LLL`. -/
theorem hasSum_diskNumber {R : ℝ} (hR : 0 < R) :
    HasSum (fun j => (diskWeight R j : ℂ) • (star (F.field η (fockBargmann j)) *
      F.field η (fockBargmann j))) (F.diskNumber η R) ∧
      F.diskNumber η R ∈ F.lllAlgebra η ∧ F.IsNeutral (F.diskNumber η R) := by
  have hsum : HasSum (fun j => (diskWeight R j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) (F.diskNumber η R) := by
    have hEq : F.diskNumber η R = ∑' j, (diskWeight R j : ℂ) •
        (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := by
      unfold diskNumber secondQuant
      simp_rw [F.diskNumber_term_eq hη hR]
    rw [hEq]
    exact (F.summable_diskNumber_terms hη hR).hasSum
  have hterm : ∀ j, ((diskWeight R j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) ∈ F.neutralAlgebra η := by
    intro j
    have hocc : star (F.field η (fockBargmann j)) * F.field η (fockBargmann j) ∈
        F.neutralAlgebra η :=
      ⟨mul_mem (star_mem (F.orb_mem (η := η) j)) (F.orb_mem (η := η) j),
        F.neutral_star_mul_fock hη j⟩
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem _ _) hocc
  have hmem : F.diskNumber η R ∈ F.neutralAlgebra η :=
    (isClosed_neutralAlgebra F η).mem_of_tendsto hsum
      (Eventually.of_forall fun indices => sum_mem fun j _ => hterm j)
  exact ⟨hsum, hmem.1, hmem.2⟩

omit hη in
-- The `N`-th Fock-Bargmann truncation of the coherent-state field `c(k_z)`.
private noncomputable def cohPartial (η : ℝ → ℝ) (N : ℕ) (z : ℂ) : 𝔅 :=
  ∑ j ∈ Finset.range N,
    conj (braket (fockBargmann j) (coherentState z)) • F.field η (fockBargmann j)

-- Expands the truncated coherent-state density into a finite double sum over orbitals.
private lemma star_cohPartial_mul (N : ℕ) (z : ℂ) :
    star (F.cohPartial η N z) * F.cohPartial η N z =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (((2 * Real.pi : ℝ) : ℂ) * (conj (fockBargmann i z) * fockBargmann j z)) •
          (star (F.field η (fockBargmann i)) * F.field η (fockBargmann j)) := by
  have hpar : F.cohPartial η N z = ∑ j ∈ Finset.range N,
      (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fockBargmann j z) • F.field η (fockBargmann j) := by
    unfold cohPartial
    simp_rw [conj_braket_fock_coh]
  rw [hpar, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_smul, smul_mul_smul_comm]
  congr 1
  rw [Complex.star_def, map_mul, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * conj (fockBargmann i z) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fockBargmann j z)
      = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          (conj (fockBargmann i z) * fockBargmann j z) := by ring
    _ = ((2 * Real.pi : ℝ) : ℂ) * (conj (fockBargmann i z) * fockBargmann j z) := by rw [hsq]

-- Each pair term in the truncated coherent-state density is integrable on the closed disk.
private lemma integrableOn_disk_pair (R : ℝ) (i j : ℕ) :
    IntegrableOn (fun z =>
      (((2 * Real.pi : ℝ) : ℂ) * (conj (fockBargmann i z) * fockBargmann j z)) •
        (star (F.field η (fockBargmann i)) * F.field η (fockBargmann j)))
      {z : ℂ | ‖z‖ ≤ R} :=
  (((integrable_conj_mul (memLp_fockBargmann i) (memLp_fockBargmann j)).const_mul
    ((2 * Real.pi : ℝ) : ℂ)).smul_const
    (star (F.field η (fockBargmann i)) * F.field η (fockBargmann j))).integrableOn

-- Each truncated coherent-state density is continuous on `ℂ`.
private lemma continuous_star_cohPartial_mul (N : ℕ) :
    Continuous fun z => star (F.cohPartial η N z) * F.cohPartial η N z := by
  have hcont : Continuous fun z => F.cohPartial η N z := by
    have hfn : (fun z => F.cohPartial η N z) = fun z => ∑ j ∈ Finset.range N,
        (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fockBargmann j z) •
          F.field η (fockBargmann j) := by
      funext z
      unfold cohPartial
      simp_rw [conj_braket_fock_coh]
    rw [hfn]
    exact continuous_finset_sum _ fun j _ =>
      (continuous_const.mul (isLLL_fock j).continuous).smul continuous_const
  exact (continuous_star.comp hcont).mul hcont

-- The truncated coherent-state densities are uniformly bounded in norm by `4`.
private lemma norm_star_cohPartial_mul_le (N : ℕ) (z : ℂ) :
    ‖star (F.cohPartial η N z) * F.cohPartial η N z‖ ≤ 4 := by
  have hsub := F.norm_field_sub_partial_le hη (isLLL_coh z) (Finset.range N)
  change ‖F.field η (coherentState z) - F.cohPartial η N z‖ ≤ ‖F.field η (coherentState z)‖ at hsub
  have hcoh := F.norm_field_coherentState_le hη z
  have hpar : ‖F.cohPartial η N z‖ ≤ 2 := by
    have htri : ‖F.cohPartial η N z‖ ≤
        ‖F.field η (coherentState z)‖ + ‖F.field η (coherentState z) - F.cohPartial η N z‖ := by
      calc ‖F.cohPartial η N z‖
          = ‖F.field η (coherentState z) -
              (F.field η (coherentState z) - F.cohPartial η N z)‖ := by abel_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  calc ‖star (F.cohPartial η N z) * F.cohPartial η N z‖
      ≤ ‖star (F.cohPartial η N z)‖ * ‖F.cohPartial η N z‖ := norm_mul_le _ _
    _ ≤ 2 * 2 := by rw [norm_star]; exact mul_le_mul hpar hpar (norm_nonneg _) (by positivity)
    _ = 4 := by norm_num

-- The truncated coherent-state density converges pointwise to the full density.
private lemma tendsto_star_cohPartial_mul (z : ℂ) :
    Tendsto (fun N : ℕ => star (F.cohPartial η N z) * F.cohPartial η N z) atTop
      (𝓝 (star (F.field η (coherentState z)) * F.field η (coherentState z))) := by
  have ht : Tendsto (fun N : ℕ => F.cohPartial η N z) atTop (𝓝 (F.field η (coherentState z))) :=
    (F.hasSum_field_op hη isLLLOp_id (isLLL_coh z)).tendsto_sum_nat
  exact ((continuous_star.tendsto _).comp ht).mul ht

-- Evaluates the disk integral of the truncated coherent-state density.
private lemma integral_cohPartial_eq {R : ℝ} (hR : 0 < R) (N : ℕ) :
    ((2 * Real.pi)⁻¹ : ℝ) • ∫ z in {w : ℂ | ‖w‖ ≤ R},
        star (F.cohPartial η N z) * F.cohPartial η N z =
      ∑ j ∈ Finset.range N, (diskWeight R j : ℂ) •
        (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := by
  simp_rw [F.star_cohPartial_mul hη N]
  rw [integral_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => F.integrableOn_disk_pair hη R i j]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ fun j _ => F.integrableOn_disk_pair hη R i j]
  have hinner : ∑ j ∈ Finset.range N,
      ∫ z in {w : ℂ | ‖w‖ ≤ R},
        (((2 * Real.pi : ℝ) : ℂ) * (conj (fockBargmann i z) * fockBargmann j z)) •
          (star (F.field η (fockBargmann i)) * F.field η (fockBargmann j)) =
      (((2 * Real.pi : ℝ) : ℂ) * (diskWeight R i : ℂ)) •
        (star (F.field η (fockBargmann i)) * F.field η (fockBargmann i)) := by
    rw [Finset.sum_eq_single i]
    · rw [integral_smul_const, integral_const_mul, integral_disk_fock_fock hR i i, if_pos rfl]
    · intro j _ hji
      rw [integral_smul_const, integral_const_mul, integral_disk_fock_fock hR i j,
        if_neg hji.symm, mul_zero, zero_smul]
    · intro hni
      exact absurd hi hni
  rw [hinner, ← smul_assoc, Complex.real_smul, Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne')]

-- The coherent-state density `c*(k_z) c(k_z)` is integrable on every closed disk.
private lemma integrableOn_disk_cohState (R : ℝ) :
    IntegrableOn (fun z => star (F.field η (coherentState z)) * F.field η (coherentState z))
      {z : ℂ | ‖z‖ ≤ R} := by
  haveI : IsFiniteMeasure (volume.restrict {z : ℂ | ‖z‖ ≤ R}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_disk_lt_top R⟩
  have hsm : StronglyMeasurable fun z => F.field η (coherentState z) :=
    F.stronglyMeasurable_field_op hη isLLLOp_id
  refine (integrable_const (1 : ℝ)).mono'
    ((continuous_star.comp_stronglyMeasurable hsm).mul hsm).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have hle := F.norm_field_coherentState_le hη z
  calc ‖star (F.field η (coherentState z)) * F.field η (coherentState z)‖
      ≤ ‖star (F.field η (coherentState z))‖ * ‖F.field η (coherentState z)‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := by rw [norm_star]; exact mul_le_mul hle hle (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `N_{B_R} = (2π)⁻¹ ∫_{|z| ≤ R} c*(k_z) c(k_z) d²z`. -/
theorem diskNumber_eq_integral {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z => star (F.field η (coherentState z)) * F.field η (coherentState z))
      {z : ℂ | ‖z‖ ≤ R} ∧
    F.diskNumber η R = ((2 * Real.pi)⁻¹ : ℝ) • ∫ z in {z : ℂ | ‖z‖ ≤ R},
      star (F.field η (coherentState z)) * F.field η (coherentState z) := by
  refine ⟨F.integrableOn_disk_cohState hη R, ?_⟩
  haveI : IsFiniteMeasure (volume.restrict {z : ℂ | ‖z‖ ≤ R}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_disk_lt_top R⟩
  have hdom : Tendsto (fun N : ℕ => ∫ z in {w : ℂ | ‖w‖ ≤ R},
      star (F.cohPartial η N z) * F.cohPartial η N z) atTop
      (𝓝 (∫ z in {w : ℂ | ‖w‖ ≤ R},
        star (F.field η (coherentState z)) * F.field η (coherentState z))) :=
    tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
      (fun N => (F.continuous_star_cohPartial_mul hη N).aestronglyMeasurable)
      (integrable_const (4 : ℝ))
      (fun N => Eventually.of_forall fun z => F.norm_star_cohPartial_mul_le hη N z)
      (Eventually.of_forall fun z => F.tendsto_star_cohPartial_mul hη z)
  have hlim1 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (diskWeight R j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) atTop
      (𝓝 (((2 * Real.pi)⁻¹ : ℝ) • ∫ z in {w : ℂ | ‖w‖ ≤ R},
        star (F.field η (coherentState z)) * F.field η (coherentState z))) := by
    have hsmul := hdom.const_smul ((2 * Real.pi)⁻¹ : ℝ)
    simpa only [F.integral_cohPartial_eq hη hR] using hsmul
  have hlim2 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (diskWeight R j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) atTop
      (𝓝 (F.diskNumber η R)) :=
    (F.hasSum_diskNumber hη hR).1.tendsto_sum_nat
  exact tendsto_nhds_unique hlim2 hlim1

end SlotFermions

end LaughlinFQHE.Plane
