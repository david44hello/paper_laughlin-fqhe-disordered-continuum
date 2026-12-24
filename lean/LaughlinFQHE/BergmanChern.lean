/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import LaughlinFQHE.Core

/-!
# Bergman Chern Commutator, Staggered-Box Geometry, and Ramp Splitting

Unconditional proofs of Proposition 4.2 (`+2π i * bergmanChernTrace = +1` via exact 4D Gaussian
integration), support, distance, and ramp estimates from Lemmas 4.1, 4.6, and 4.8
(Eqs. (4.13), (4.18)--(4.19)), and the uniform 2D corner lattice sum bound used in Theorem 4.10.
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators
open MeasureTheory

private lemma bergman_three_point (x a b : ℂ) :
    bergmanKernel x (x + a) * bergmanKernel (x + a) (x + b) * bergmanKernel (x + b) x =
      (1 / ((2 * Real.pi : ℂ) ^ 3)) *
        Complex.exp (-((((Complex.normSq a + Complex.normSq b -
          (a.re * b.re + a.im * b.im)) / 2 : ℝ) : ℂ)) -
          (Complex.I / 2) * ((a.re * b.im - a.im * b.re : ℝ) : ℂ)) := by
  unfold bergmanKernel
  have h1 :
      (1 / (2 * Real.pi : ℂ)) * Complex.exp (-((((Complex.normSq x + Complex.normSq (x + a) : ℝ) : ℂ) -
          2 * x * starRingEnd ℂ (x + a)) / 4)) *
      ((1 / (2 * Real.pi : ℂ)) * Complex.exp (-((((Complex.normSq (x + a) + Complex.normSq (x + b) : ℝ) : ℂ) -
          2 * (x + a) * starRingEnd ℂ (x + b)) / 4))) *
      ((1 / (2 * Real.pi : ℂ)) * Complex.exp (-((((Complex.normSq (x + b) + Complex.normSq x : ℝ) : ℂ) -
          2 * (x + b) * starRingEnd ℂ x) / 4))) =
      (1 / ((2 * Real.pi : ℂ) ^ 3)) *
        Complex.exp (-((((Complex.normSq x + Complex.normSq (x + a) : ℝ) : ℂ) -
            2 * x * starRingEnd ℂ (x + a)) / 4) +
          -((((Complex.normSq (x + a) + Complex.normSq (x + b) : ℝ) : ℂ) -
            2 * (x + a) * starRingEnd ℂ (x + b)) / 4) +
          -((((Complex.normSq (x + b) + Complex.normSq x : ℝ) : ℂ) -
            2 * (x + b) * starRingEnd ℂ x) / 4)) := by
    rw [Complex.exp_add, Complex.exp_add]
    ring
  rw [h1]
  congr 2
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

private lemma step_shift_integral (t : ℝ) :
    ∫ s : ℝ, ((if 0 ≤ s + t then (1 : ℝ) else 0) - (if 0 ≤ s then (1 : ℝ) else 0)) = t := by
  by_cases ht : 0 ≤ t
  · have hfun :
        (fun s : ℝ => (if 0 ≤ s + t then (1 : ℝ) else 0) - (if 0 ≤ s then (1 : ℝ) else 0)) =
        Set.indicator (Set.Ico (-t) 0) (fun _ => (1 : ℝ)) := by
      funext s
      by_cases h1 : -t ≤ s
      · by_cases h2 : s < 0
        · have hmem : s ∈ Set.Ico (-t) 0 := ⟨h1, h2⟩
          rw [Set.indicator_of_mem hmem]
          have ha : 0 ≤ s + t := by linarith
          have hb : ¬ (0 ≤ s) := by linarith
          simp [ha, hb]
        · have hmem : s ∉ Set.Ico (-t) 0 := fun h => h2 h.2
          rw [Set.indicator_of_notMem hmem]
          have ha : 0 ≤ s + t := by linarith
          have hb : 0 ≤ s := by linarith
          simp [ha, hb]
      · have hmem : s ∉ Set.Ico (-t) 0 := fun h => h1 h.1
        rw [Set.indicator_of_notMem hmem]
        have ha : ¬ (0 ≤ s + t) := by linarith
        have hb : ¬ (0 ≤ s) := by linarith
        simp [ha, hb]
    rw [hfun, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ico_of_le (by linarith)]
    ring
  · push Not at ht
    have hfun :
        (fun s : ℝ => (if 0 ≤ s + t then (1 : ℝ) else 0) - (if 0 ≤ s then (1 : ℝ) else 0)) =
        Set.indicator (Set.Ico 0 (-t)) (fun _ => (-1 : ℝ)) := by
      funext s
      by_cases h1 : 0 ≤ s
      · by_cases h2 : s < -t
        · have hmem : s ∈ Set.Ico 0 (-t) := ⟨h1, h2⟩
          rw [Set.indicator_of_mem hmem]
          have ha : ¬ (0 ≤ s + t) := by linarith
          simp [ha, h1]
        · have hmem : s ∉ Set.Ico 0 (-t) := fun h => h2 h.2
          rw [Set.indicator_of_notMem hmem]
          have ha : 0 ≤ s + t := by linarith
          simp [ha, h1]
      · have hmem : s ∉ Set.Ico 0 (-t) := fun h => h1 h.1
        rw [Set.indicator_of_notMem hmem]
        have ha : ¬ (0 ≤ s + t) := by linarith
        simp [ha, h1]
    rw [hfun, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le (by linarith)]
    ring

private lemma bergmanChern_inner_eval (lam : ℝ) (a : ℝ × ℝ) :
    (∫ b : ℝ × ℝ,
      Complex.exp (-((((a.1 ^ 2 + a.2 ^ 2 + b.1 ^ 2 + b.2 ^ 2 -
        (a.1 * b.1 + a.2 * b.2)) / 2 : ℝ) : ℂ)) -
        Complex.I * (lam : ℂ) * ((a.1 * b.2 - a.2 * b.1 : ℝ) : ℂ))) =
    (2 * Real.pi : ℂ) *
      Complex.exp (-((((3 + 4 * lam ^ 2) / 8 : ℝ) : ℂ) * ((a.1 ^ 2 + a.2 ^ 2 : ℝ) : ℂ))) := by
  set c₁ : ℂ := ((a.1 / 2 : ℝ) : ℂ) + Complex.I * (lam : ℂ) * (a.2 : ℂ)
  set c₂ : ℂ := ((a.2 / 2 : ℝ) : ℂ) - Complex.I * (lam : ℂ) * (a.1 : ℂ)
  set K : ℂ := Complex.exp (-(((a.1 ^ 2 + a.2 ^ 2) / 2 : ℝ) : ℂ))
  have hpoint : ∀ b : ℝ × ℝ,
      Complex.exp (-((((a.1 ^ 2 + a.2 ^ 2 + b.1 ^ 2 + b.2 ^ 2 -
        (a.1 * b.1 + a.2 * b.2)) / 2 : ℝ) : ℂ)) -
        Complex.I * (lam : ℂ) * ((a.1 * b.2 - a.2 * b.1 : ℝ) : ℂ)) =
      K * (Complex.exp (-(1 / 2 : ℂ) * (b.1 : ℂ) ^ 2 + c₁ * (b.1 : ℂ) + 0) *
        Complex.exp (-(1 / 2 : ℂ) * (b.2 : ℂ) ^ 2 + c₂ * (b.2 : ℂ) + 0)) := by
    intro b
    simp only [K, c₁, c₂]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hpoint, integral_const_mul]
  have hb_re : (-(1 / 2 : ℂ)).re < 0 := by norm_num
  have hint1 : Integrable (fun x : ℝ => Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + c₁ * (x : ℂ) + 0)) :=
    integrable_cexp_quadratic' hb_re c₁ 0
  have hint2 : Integrable (fun y : ℝ => Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2 + c₂ * (y : ℂ) + 0)) :=
    integrable_cexp_quadratic' hb_re c₂ 0
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ (hint1.mul_prod hint2)]
  simp_rw [integral_const_mul, integral_mul_const]
  rw [integral_cexp_quadratic hb_re c₁ 0, integral_cexp_quadratic hb_re c₂ 0]
  have h2pi_pow :
      ((Real.pi : ℂ) / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ) *
        ((Real.pi : ℂ) / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ) = (2 * Real.pi : ℂ) := by
    have hdiv : (Real.pi : ℂ) / -(-(1 / 2 : ℂ)) = (2 * Real.pi : ℂ) := by ring
    rw [hdiv, ← Complex.cpow_add _ _ (by
      exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity))]
    norm_num
  calc
    K * (((Real.pi : ℂ) / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (0 - c₁ ^ 2 / (4 * -(1 / 2 : ℂ))) *
        (((Real.pi : ℂ) / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (0 - c₂ ^ 2 / (4 * -(1 / 2 : ℂ)))))
      = (((Real.pi : ℂ) / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ) *
          ((Real.pi : ℂ) / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ)) *
        (K * Complex.exp ((0 - c₁ ^ 2 / (4 * -(1 / 2 : ℂ))) +
          (0 - c₂ ^ 2 / (4 * -(1 / 2 : ℂ))))) := by
        rw [Complex.exp_add]
        ring
    _ = (2 * Real.pi : ℂ) *
        Complex.exp (-((((3 + 4 * lam ^ 2) / 8 : ℝ) : ℂ) * ((a.1 ^ 2 + a.2 ^ 2 : ℝ) : ℂ))) := by
        rw [h2pi_pow]
        congr 1
        simp only [K, c₁, c₂]
        rw [← Complex.exp_add]
        congr 1
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast
        ring_nf
        rw [hI2]
        ring

private lemma bergmanChernGen_eval (lam : ℝ) :
    bergmanChernGen lam = ((2 / (Real.pi * (3 + 4 * lam ^ 2)) : ℝ) : ℂ) := by
  unfold bergmanChernGen
  simp_rw [bergmanChern_inner_eval lam, integral_const_mul]
  set β : ℂ := -(((3 + 4 * lam ^ 2) / 8 : ℝ) : ℂ)
  have hβ_re : β.re < 0 := by
    simp only [β, Complex.neg_re, Complex.ofReal_re]
    have : 0 < 3 + 4 * lam ^ 2 := by positivity
    linarith
  have hfac : ∀ a : ℝ × ℝ,
      Complex.exp (-((((3 + 4 * lam ^ 2) / 8 : ℝ) : ℂ) * ((a.1 ^ 2 + a.2 ^ 2 : ℝ) : ℂ))) =
      Complex.exp (β * (a.1 : ℂ) ^ 2 + 0 * (a.1 : ℂ) + 0) *
      Complex.exp (β * (a.2 : ℂ) ^ 2 + 0 * (a.2 : ℂ) + 0) := by
    intro a
    simp only [β]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hfac]
  have hint := integrable_cexp_quadratic' hβ_re 0 0
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ (hint.mul_prod hint)]
  simp_rw [integral_const_mul, integral_mul_const]
  rw [integral_cexp_quadratic hβ_re 0 0]
  have hpos : 0 < 3 + 4 * lam ^ 2 := by positivity
  have hne : ((8 * Real.pi / (3 + 4 * lam ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (8 * Real.pi / (3 + 4 * lam ^ 2) : ℝ) ≠ 0 by positivity)
  have hdiv : (Real.pi : ℂ) / -β = ((8 * Real.pi / (3 + 4 * lam ^ 2) : ℝ) : ℂ) := by
    simp only [β, neg_neg]
    push_cast
    have hden : (3 + 4 * (lam : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp [hden]
  rw [hdiv]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, Complex.exp_zero, mul_one]
  have hpow :
      (((8 * Real.pi / (3 + 4 * lam ^ 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        (((8 * Real.pi / (3 + 4 * lam ^ 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((8 * Real.pi / (3 + 4 * lam ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hne]
    norm_num
  rw [hpow]
  have hpine : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : (3 + 4 * (lam : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp [hpine, hden]
  ring

private lemma bergmanChernGen_hasDerivAt :
    HasDerivAt bergmanChernGen ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) (1 / 2) := by
  have heq : bergmanChernGen = fun lam : ℝ => ((2 / (Real.pi * (3 + 4 * lam ^ 2)) : ℝ) : ℂ) :=
    funext bergmanChernGen_eval
  rw [heq]
  have hd_inner : HasDerivAt (fun lam : ℝ => Real.pi * (3 + 4 * lam ^ 2))
      (Real.pi * (8 * (1 / 2 : ℝ))) (1 / 2) := by
    have h1 : HasDerivAt (fun lam : ℝ => lam ^ 2) (2 * (1 / 2 : ℝ) ^ (2 - 1)) (1 / 2) :=
      hasDerivAt_pow 2 (1 / 2)
    have h2 : HasDerivAt (fun lam : ℝ => 3 + 4 * lam ^ 2) (4 * (2 * (1 / 2 : ℝ) ^ (2 - 1))) (1 / 2) :=
      (h1.const_mul 4).const_add 3
    convert h2.const_mul Real.pi using 1
    ring
  have hd_real : HasDerivAt (fun lam : ℝ => 2 / (Real.pi * (3 + 4 * lam ^ 2)))
      (-(1 / (2 * Real.pi))) (1 / 2) := by
    have hne : Real.pi * (3 + 4 * (1 / 2 : ℝ) ^ 2) ≠ 0 := by positivity
    have hq := (hasDerivAt_const (1 / 2 : ℝ) (2 : ℝ)).div hd_inner hne
    convert hq using 1
    field_simp [Real.pi_ne_zero]
    ring
  exact hd_real.ofReal_comp

private lemma integrable_4d_gauss_dom :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      8 * Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 8)) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
  have h2 : Integrable (fun a : ℝ × ℝ =>
      Real.exp (-(1 / 8 : ℝ) * a.1 ^ 2) * Real.exp (-(1 / 8 : ℝ) * a.2 ^ 2)) :=
    h1.mul_prod h1
  have h4 := (h2.mul_prod h2).const_mul 8
  refine h4.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [← Real.exp_add]
  congr 2
  ring

private lemma quad_form_ge_quarter (a b : ℝ × ℝ) :
    (a.1 ^ 2 + a.2 ^ 2 + b.1 ^ 2 + b.2 ^ 2 - (a.1 * b.1 + a.2 * b.2)) / 2 ≥
      (a.1 ^ 2 + a.2 ^ 2 + b.1 ^ 2 + b.2 ^ 2) / 4 := by
  nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]

private lemma bergmanChern_integrand_dom (lam : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    ‖Complex.exp (-((((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
        (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2 : ℝ) : ℂ)) -
        Complex.I * (lam : ℂ) * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ)) *
        (-Complex.I * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ))‖ ≤
      8 * Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 8) := by
  set R : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
  have hR : 0 ≤ R := by positivity
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_exp]
  have hre :
      (-((((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
        (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2 : ℝ) : ℂ)) -
        Complex.I * (lam : ℂ) * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ)).re =
      -((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
        (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2) := by
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    have h0 : (Complex.I * (lam : ℂ) * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ)).re = 0 := by
      rw [mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    rw [h0, sub_zero]
  rw [hre]
  have hq : -((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
      (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2) ≤ -R / 4 := by
    linarith [quad_form_ge_quarter p.1 p.2]
  have habs : ‖p.1.1 * p.2.2 - p.1.2 * p.2.1‖ ≤ R := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (p.1.1 - p.2.2), sq_nonneg (p.1.1 + p.2.2),
      sq_nonneg (p.1.2 - p.2.1), sq_nonneg (p.1.2 + p.2.1)]
  have hexp_le : Real.exp (-(R / 8)) * R ≤ 8 := by
    have h1 : R / 8 + 1 ≤ Real.exp (R / 8) := by linarith [Real.add_one_le_exp (R / 8)]
    have h2 : R ≤ 8 * Real.exp (R / 8) := by linarith
    have hpos : 0 < Real.exp (R / 8) := Real.exp_pos _
    rw [Real.exp_neg]
    calc
      (Real.exp (R / 8))⁻¹ * R ≤ (Real.exp (R / 8))⁻¹ * (8 * Real.exp (R / 8)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
      _ = 8 := by field_simp [hpos.ne']
  have hexp_split : Real.exp (-R / 4) = Real.exp (-(R / 8)) * Real.exp (-R / 8) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
        (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2)) * ‖p.1.1 * p.2.2 - p.1.2 * p.2.1‖
      ≤ Real.exp (-R / 4) * R :=
        mul_le_mul (Real.exp_le_exp.mpr hq) habs (norm_nonneg _) (Real.exp_pos _).le
    _ = (Real.exp (-(R / 8)) * R) * Real.exp (-R / 8) := by rw [hexp_split]; ring
    _ ≤ 8 * Real.exp (-R / 8) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le

private lemma bergmanChernTrace_eval :
    bergmanChernTrace = -(Complex.I / (2 * (Real.pi : ℂ))) := by
  let F : ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun lam p =>
    Complex.exp (-((((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
      (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2 : ℝ) : ℂ)) -
      Complex.I * (lam : ℂ) * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ))
  let F' : ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun lam p =>
    F lam p * (-Complex.I * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ))
  let bound : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    8 * Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 8)
  have hF_int : ∀ lam : ℝ, Integrable (F lam) := by
    intro lam
    refine integrable_4d_gauss_dom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    simp only [F, Complex.norm_exp]
    have hre :
        (-((((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
          (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2 : ℝ) : ℂ)) -
          Complex.I * (lam : ℂ) * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ)).re =
        -((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
          (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2) := by
      rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
      have h0 : (Complex.I * (lam : ℂ) * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ)).re = 0 := by
        rw [mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
      rw [h0, sub_zero]
    rw [hre]
    have hR : 0 ≤ p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
    have hq : -((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
        (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2) ≤
        -(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 8 := by
      linarith [quad_form_ge_quarter p.1 p.2]
    calc
      Real.exp (-((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
          (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2))
        ≤ Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 8) :=
          Real.exp_le_exp.mpr hq
      _ ≤ 8 * Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 8) := by
          linarith [Real.exp_pos (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 8)]
  have hF'_int : Integrable (F' (1 / 2)) := by
    refine integrable_4d_gauss_dom.mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p => bergmanChern_integrand_dom (1 / 2) p)
  have hd_prod : HasDerivAt (fun lam : ℝ => ∫ p : (ℝ × ℝ) × (ℝ × ℝ), F lam p)
      (∫ p : (ℝ × ℝ) × (ℝ × ℝ), F' (1 / 2) p) (1 / 2) := by
    have hmeas : ∀ᶠ lam in nhds (1 / 2 : ℝ), AEStronglyMeasurable (F lam) volume :=
      Filter.Eventually.of_forall fun lam => (hF_int lam).aestronglyMeasurable
    have hbound : ∀ᵐ p ∂(volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))),
        ∀ lam ∈ Metric.ball (1 / 2 : ℝ) 1, ‖F' lam p‖ ≤ bound p :=
      Filter.Eventually.of_forall fun p lam _ => bergmanChern_integrand_dom lam p
    have hdiff : ∀ᵐ p ∂(volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))),
        ∀ lam ∈ Metric.ball (1 / 2 : ℝ) 1, HasDerivAt (fun x => F x p) (F' lam p) lam := by
      refine Filter.Eventually.of_forall fun p lam _ => ?_
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) lam :=
        Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ =>
          -((((p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 -
            (p.1.1 * p.2.1 + p.1.2 * p.2.2)) / 2 : ℝ) : ℂ)) -
            Complex.I * (x : ℂ) * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ))
          (-Complex.I * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ)) lam := by
        have hlin : HasDerivAt (fun x : ℝ =>
            Complex.I * (x : ℂ) * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ))
            (Complex.I * 1 * ((p.1.1 * p.2.2 - p.1.2 * p.2.1 : ℝ) : ℂ)) lam :=
          (h1.const_mul Complex.I).mul_const _
        convert (hasDerivAt_const lam _).sub hlin using 1
        ring
      exact h2.cexp
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ one_pos)
      hmeas (hF_int (1 / 2)) hF'_int.aestronglyMeasurable hbound integrable_4d_gauss_dom hdiff).2
  have hgen_eq : bergmanChernGen =
      fun lam : ℝ => (1 / ((2 * Real.pi : ℂ) ^ 3)) * ∫ p : (ℝ × ℝ) × (ℝ × ℝ), F lam p := by
    funext lam
    unfold bergmanChernGen
    congr 1
    rw [show (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) = volume.prod volume from rfl,
      integral_prod _ (hF_int lam)]
  have hd_gen2 : HasDerivAt bergmanChernGen
      ((1 / ((2 * Real.pi : ℂ) ^ 3)) * ∫ p : (ℝ × ℝ) × (ℝ × ℝ), F' (1 / 2) p) (1 / 2) := by
    rw [hgen_eq]
    exact hd_prod.const_mul _
  have huniq : (1 / ((2 * Real.pi : ℂ) ^ 3)) * ∫ p : (ℝ × ℝ) × (ℝ × ℝ), F' (1 / 2) p =
      ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) :=
    hd_gen2.unique bergmanChernGen_hasDerivAt
  have htrace_eq :
      (1 / ((2 * Real.pi : ℂ) ^ 3)) * ∫ p : (ℝ × ℝ) × (ℝ × ℝ), F' (1 / 2) p =
      -Complex.I * bergmanChernTrace := by
    rw [show (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) = volume.prod volume from rfl,
      integral_prod _ hF'_int]
    unfold bergmanChernTrace
    have hreord : ∀ a b : ℝ × ℝ,
        F' (1 / 2) (a, b) =
        (-Complex.I) *
          (Complex.exp (-((((a.1 ^ 2 + a.2 ^ 2 + b.1 ^ 2 + b.2 ^ 2 -
            (a.1 * b.1 + a.2 * b.2)) / 2 : ℝ) : ℂ)) -
            (Complex.I / 2) * ((a.1 * b.2 - a.2 * b.1 : ℝ) : ℂ)) *
            ((a.1 * b.2 - a.2 * b.1 : ℝ) : ℂ)) := by
      intro a b
      simp only [F', F]
      have hhalf : Complex.I * ((1 / 2 : ℝ) : ℂ) = Complex.I / 2 := by push_cast; ring
      rw [hhalf]
      ring
    simp_rw [hreord, integral_const_mul]
    ring
  rw [htrace_eq] at huniq
  have hmulI := congrArg (fun z : ℂ => Complex.I * z) huniq
  have hI2 : Complex.I * (-Complex.I) = 1 := by
    calc
      Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = -(-1) := by rw [Complex.I_mul_I]
      _ = 1 := by ring
  rw [← mul_assoc, hI2, one_mul] at hmulI
  rw [hmulI]
  push_cast
  ring

private lemma bergmanChernTrace_scaled :
    (2 * Real.pi * Complex.I) * bergmanChernTrace = 1 := by
  rw [bergmanChernTrace_eval]
  have hpine : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  field_simp [hpine]
  linear_combination -hI2

private lemma lem41_support_geom (y u v : ℝ × ℝ)
    (h1 : (0 ≤ y.1) ≠ (0 ≤ u.1)) (h2 : (0 ≤ u.2) ≠ (0 ≤ v.2)) :
    u.1 ^ 2 + u.2 ^ 2 ≤
      ((y.1 - u.1) ^ 2 + (y.2 - u.2) ^ 2) + ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
  have hx : u.1 ^ 2 ≤ (y.1 - u.1) ^ 2 := by
    by_cases hy : 0 ≤ y.1
    · have hu : ¬ 0 ≤ u.1 := fun h => h1 (by simp [hy, h])
      push Not at hu
      nlinarith
    · have hu : 0 ≤ u.1 := by
        by_contra h
        exact h1 (by simp [hy, h])
      push Not at hy
      nlinarith
  have hy2 : u.2 ^ 2 ≤ (u.2 - v.2) ^ 2 := by
    by_cases hu : 0 ≤ u.2
    · have hv : ¬ 0 ≤ v.2 := fun h => h2 (by simp [hu, h])
      push Not at hv
      nlinarith
    · have hv : 0 ≤ v.2 := by
        by_contra h
        exact h2 (by simp [hu, h])
      push Not at hu
      nlinarith
  nlinarith [sq_nonneg (y.2 - u.2), sq_nonneg (u.1 - v.1)]

private lemma abs_fst_le_dist2 (p q : ℝ × ℝ) : |p.1 - q.1| ≤ dist2 p q := by
  unfold dist2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.2 - q.2)])

private lemma abs_snd_le_dist2 (p q : ℝ × ℝ) : |p.2 - q.2| ≤ dist2 p q := by
  unfold dist2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1 - q.1)])

private lemma dist2_symm (p q : ℝ × ℝ) : dist2 p q = dist2 q p := by
  unfold dist2
  congr 1
  ring

private lemma dist2_nonneg (p q : ℝ × ℝ) : 0 ≤ dist2 p q := Real.sqrt_nonneg _

private lemma dist2_triangle (p q r : ℝ × ℝ) : dist2 p r ≤ dist2 p q + dist2 q r := by
  unfold dist2
  have h1 : 0 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by positivity
  have h2 : 0 ≤ (q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2 := by positivity
  have hcs : ((p.1 - q.1) * (q.1 - r.1) + (p.2 - q.2) * (q.2 - r.2)) ^ 2 ≤
      ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2) := by
    nlinarith [sq_nonneg ((p.1 - q.1) * (q.2 - r.2) - (p.2 - q.2) * (q.1 - r.1))]
  have hdot : (p.1 - q.1) * (q.1 - r.1) + (p.2 - q.2) * (q.2 - r.2) ≤
      Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) *
        Real.sqrt ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2) := by
    rw [← Real.sqrt_mul h1]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  have hsq : (p.1 - r.1) ^ 2 + (p.2 - r.2) ^ 2 ≤
      (Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) +
        Real.sqrt ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2)) ^ 2 := by
    calc
      (p.1 - r.1) ^ 2 + (p.2 - r.2) ^ 2
        = ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) + ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2) +
            2 * ((p.1 - q.1) * (q.1 - r.1) + (p.2 - q.2) * (q.2 - r.2)) := by ring
      _ ≤ (Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) ^ 2 +
            (Real.sqrt ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2)) ^ 2 +
            2 * (Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) *
              Real.sqrt ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2)) := by
          rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
          linarith
      _ = (Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) +
            Real.sqrt ((q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2)) ^ 2 := by ring
  exact le_trans (Real.sqrt_le_sqrt hsq)
    (by rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))])

private lemma onBox2Boundary_bounds {M : ℝ} {q : ℝ × ℝ} (hq : onBox2Boundary M q) :
    -M ≤ q.1 ∧ q.1 ≤ M ∧ 0 ≤ q.2 ∧ q.2 ≤ M := by
  rcases hq with ⟨h1 | h1, h2, h3⟩ | ⟨h1 | h1, h2, h3⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma lem46_staggered_box_dist (M : ℝ) (z w p q : ℝ × ℝ)
    (hM : 0 < M) (hp : onBox1Boundary M p) (hq : onBox2Boundary M q)
    (hout : (|z.1| > M / 2 ∨ |z.2| > 3 * M / 2) ∨ |w.1| > M / 2) :
    dist2 z p + dist2 w q + dist2 z w ≥ M / 2 := by
  have ⟨hq1l, hq1u, hq2l, hq2u⟩ := onBox2Boundary_bounds hq
  have hpq : dist2 p q ≤ dist2 z p + dist2 w q + dist2 z w := by
    have h1 := dist2_triangle p z w
    have h2 := dist2_triangle p w q
    rw [dist2_symm p z] at h1
    linarith
  rcases hp with ⟨hp1 | hp1, hp2l, hp2u⟩ | ⟨hp2 | hp2, hp1l, hp1u⟩
  · -- `p.1 = 0`, `p ∈ {0} × [-2M, 2M]`
    rcases hout with (hz1 | hz2) | hw1
    · have hle : |z.1| ≤ dist2 z p := by
        simpa [hp1] using abs_fst_le_dist2 z p
      linarith [dist2_nonneg w q, dist2_nonneg z w]
    · have hle : |z.2 - q.2| ≤ dist2 z q := abs_snd_le_dist2 z q
      have htri : dist2 z q ≤ dist2 z w + dist2 w q := dist2_triangle z w q
      have hdiff : M / 2 < |z.2 - q.2| := by
        rcases lt_or_ge (3 * M / 2) z.2 with hpos | hneg
        · have : z.2 - q.2 > M / 2 := by linarith
          exact lt_of_lt_of_le this (le_abs_self _)
        · have hneg' : z.2 < -(3 * M / 2) := by
            by_contra hc
            push Not at hc
            have : |z.2| ≤ 3 * M / 2 := abs_le.mpr ⟨by linarith, hneg⟩
            linarith
          have : -(z.2 - q.2) > M / 2 := by linarith
          exact lt_of_lt_of_le this (neg_le_abs _)
      linarith [dist2_nonneg z p]
    · have hle : |p.1 - w.1| ≤ dist2 p w := abs_fst_le_dist2 p w
      have htri : dist2 p w ≤ dist2 p z + dist2 z w := dist2_triangle p z w
      rw [dist2_symm p z] at htri
      have hpw : |p.1 - w.1| = |w.1| := by simp [hp1]
      linarith [dist2_nonneg w q]
  · -- `p.1 = 2 * M`
    have hle : |p.1 - q.1| ≤ dist2 p q := abs_fst_le_dist2 p q
    have hdiff : M ≤ |p.1 - q.1| := le_trans (by linarith) (le_abs_self _)
    linarith
  · -- `p.2 = -2 * M`
    have hle : |p.2 - q.2| ≤ dist2 p q := abs_snd_le_dist2 p q
    have hdiff : 2 * M ≤ |p.2 - q.2| := le_trans (by linarith) (neg_le_abs _)
    linarith
  · -- `p.2 = 2 * M`
    have hle : |p.2 - q.2| ≤ dist2 p q := abs_snd_le_dist2 p q
    have hdiff : M ≤ |p.2 - q.2| := le_trans (by linarith) (le_abs_self _)
    linarith

private lemma lem48_ramp_integral (L x : ℝ) (hL : 0 < L) :
    (∫ a in (-L)..L, (if a ≤ x then (1 : ℝ) else 0)) = rampFunc L x := by
  unfold rampFunc
  by_cases h1 : x ≤ -L
  · have hrhs : min (max (x + L) 0) (2 * L) = 0 := by
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    rw [hrhs]
    have hzero : ∫ a in (-L)..L, (if a ≤ x then (1 : ℝ) else 0) = ∫ _ in (-L)..L, (0 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
      have hna : ¬ (a ≤ x) := by linarith [ha.1]
      simp [hna]
    rw [hzero]
    simp
  · push Not at h1
    by_cases h2 : x ≤ L
    · have hrhs : min (max (x + L) 0) (2 * L) = x + L := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      rw [hrhs]
      have hleft : IntervalIntegrable (fun a : ℝ => if a ≤ x then (1 : ℝ) else 0) volume (-L) x := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).congr ?_
        intro a ha
        rw [Set.uIoc_of_le h1.le] at ha
        simp [ha.2]
      have hright : IntervalIntegrable (fun a : ℝ => if a ≤ x then (1 : ℝ) else 0) volume x L := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
        intro a ha
        rw [Set.uIoc_of_le h2] at ha
        have hna : ¬ (a ≤ x) := not_le_of_gt ha.1
        simp [hna]
      rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
      have hi1 : ∫ a in (-L)..x, (if a ≤ x then (1 : ℝ) else 0) = ∫ _ in (-L)..x, (1 : ℝ) := by
        rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h1.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun a ha => by simp [ha.2]
      have hi2 : ∫ a in x..L, (if a ≤ x then (1 : ℝ) else 0) = ∫ _ in x..L, (0 : ℝ) := by
        rw [intervalIntegral.integral_of_le h2, intervalIntegral.integral_of_le h2]
        refine setIntegral_congr_fun measurableSet_Ioc fun a ha => by
          have hna : ¬ (a ≤ x) := not_le_of_gt ha.1
          simp [hna]
      rw [hi1, hi2]
      simp
    · push Not at h2
      have hrhs : min (max (x + L) 0) (2 * L) = 2 * L := by
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      rw [hrhs]
      have hone : ∫ a in (-L)..L, (if a ≤ x then (1 : ℝ) else 0) = ∫ _ in (-L)..L, (1 : ℝ) := by
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_congr_fun measurableSet_Ioc fun a ha => by
          have hax : a ≤ x := by linarith [ha.2]
          simp [hax]
      rw [hone]
      simp
      ring

private lemma lem48_ramp_split (L x : ℝ) (hL : 0 < L) :
    rampFunc L x =
      (x + L) + (if x < -L then -(x + L) else 0) + (if L < x then -(x - L) else 0) := by
  unfold rampFunc
  split_ifs with h1 h2
  · linarith
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  · push Not at h1
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    ring

private lemma lem48_diameter_bound (u₁ u₂ v₁ v₂ : ℝ × ℝ) :
    let S : ℝ := max (max |u₁.1| |u₂.1|) (max |v₁.1| |v₂.1|)
    let δ : ℝ := max (dist2 u₁ u₂) (max (dist2 v₁ v₂) (dist2 u₁ v₁))
    let mNeg : ℝ := min (min (-u₁.1) (-u₂.1)) (min (-v₁.1) (-v₂.1))
    let mPos : ℝ := min (min u₁.1 u₂.1) (min v₁.1 v₂.1)
    max (max mNeg mPos) (3 * δ) ≥ S / 2 := by
  intro S δ mNeg mPos
  have h12 : |u₁.1 - u₂.1| ≤ δ := le_trans (abs_fst_le_dist2 u₁ u₂) (le_max_left _ _)
  have h34 : |v₁.1 - v₂.1| ≤ δ :=
    le_trans (abs_fst_le_dist2 v₁ v₂) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h13 : |u₁.1 - v₁.1| ≤ δ :=
    le_trans (abs_fst_le_dist2 u₁ v₁) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hpair : ∀ x y : ℝ, x ∈ ({u₁.1, u₂.1, v₁.1, v₂.1} : Set ℝ) →
      y ∈ ({u₁.1, u₂.1, v₁.1, v₂.1} : Set ℝ) → |x - y| ≤ 3 * δ := by
    intro x y hx hy
    have hδ0 : 0 ≤ δ := le_trans (dist2_nonneg u₁ u₂) (le_max_left _ _)
    have h21 : |u₂.1 - u₁.1| ≤ δ := by rw [abs_sub_comm]; exact h12
    have h43 : |v₂.1 - v₁.1| ≤ δ := by rw [abs_sub_comm]; exact h34
    have h31 : |v₁.1 - u₁.1| ≤ δ := by rw [abs_sub_comm]; exact h13
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals
      try (simp; linarith)
    · have := abs_add_le (u₁.1 - v₁.1) (v₁.1 - v₂.1)
      have heq : u₁.1 - v₂.1 = (u₁.1 - v₁.1) + (v₁.1 - v₂.1) := by ring
      rw [heq]; linarith
    · have := abs_add_le (u₂.1 - u₁.1) (u₁.1 - v₁.1)
      have heq : u₂.1 - v₁.1 = (u₂.1 - u₁.1) + (u₁.1 - v₁.1) := by ring
      rw [heq]; linarith
    · have hA := abs_add_le (u₂.1 - u₁.1) (u₁.1 - v₁.1)
      have hB := abs_add_le ((u₂.1 - u₁.1) + (u₁.1 - v₁.1)) (v₁.1 - v₂.1)
      have heq : u₂.1 - v₂.1 = ((u₂.1 - u₁.1) + (u₁.1 - v₁.1)) + (v₁.1 - v₂.1) := by ring
      rw [heq]; linarith
    · have := abs_add_le (v₁.1 - u₁.1) (u₁.1 - u₂.1)
      have heq : v₁.1 - u₂.1 = (v₁.1 - u₁.1) + (u₁.1 - u₂.1) := by ring
      rw [heq]; linarith
    · have := abs_add_le (v₂.1 - v₁.1) (v₁.1 - u₁.1)
      have heq : v₂.1 - u₁.1 = (v₂.1 - v₁.1) + (v₁.1 - u₁.1) := by ring
      rw [heq]; linarith
    · have hA := abs_add_le (v₂.1 - v₁.1) (v₁.1 - u₁.1)
      have hB := abs_add_le ((v₂.1 - v₁.1) + (v₁.1 - u₁.1)) (u₁.1 - u₂.1)
      have heq : v₂.1 - u₂.1 = ((v₂.1 - v₁.1) + (v₁.1 - u₁.1)) + (u₁.1 - u₂.1) := by ring
      rw [heq]; linarith
  by_cases hdiam : S / 2 ≤ 3 * δ
  · exact le_trans hdiam (le_max_right _ _)
  · push Not at hdiam
    have hex : ∃ x ∈ ({u₁.1, u₂.1, v₁.1, v₂.1} : Set ℝ), |x| = S := by
      simp only [S, max_def]
      split_ifs <;> first | exact ⟨u₁.1, by simp, rfl⟩ | exact ⟨u₂.1, by simp, rfl⟩ |
        exact ⟨v₁.1, by simp, rfl⟩ | exact ⟨v₂.1, by simp, rfl⟩
    obtain ⟨x, hx, hxS⟩ := hex
    by_cases hx0 : 0 ≤ x
    · have hxval : x = S := by rw [← hxS, abs_of_nonneg hx0]
      have hall : ∀ y ∈ ({u₁.1, u₂.1, v₁.1, v₂.1} : Set ℝ), S / 2 ≤ y := by
        intro y hy
        have hxy := hpair x y hx hy
        have : x - y ≤ 3 * δ := le_trans (le_abs_self _) hxy
        linarith
      have hmPos : S / 2 ≤ mPos := by
        simp only [mPos, le_min_iff]
        exact ⟨⟨hall u₁.1 (by simp), hall u₂.1 (by simp)⟩,
          ⟨hall v₁.1 (by simp), hall v₂.1 (by simp)⟩⟩
      exact le_trans hmPos (le_trans (le_max_right _ _) (le_max_left _ _))
    · push Not at hx0
      have hxval : -x = S := by rw [← hxS, abs_of_neg hx0]
      have hall : ∀ y ∈ ({u₁.1, u₂.1, v₁.1, v₂.1} : Set ℝ), S / 2 ≤ -y := by
        intro y hy
        have hxy := hpair y x hy hx
        have : y - x ≤ 3 * δ := le_trans (le_abs_self _) hxy
        linarith
      have hmNeg : S / 2 ≤ mNeg := by
        simp only [mNeg, le_min_iff]
        exact ⟨⟨hall u₁.1 (by simp), hall u₂.1 (by simp)⟩,
          ⟨hall v₁.1 (by simp), hall v₂.1 (by simp)⟩⟩
      exact le_trans hmNeg (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma summable_inv_one_add_int_sq :
    Summable (fun m : ℤ => (1 + (m : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    have hpow : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h0 : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by
        simp only [Finset.mem_singleton] at hn
        simp [hn])
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hpow.add h0)
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hle : (1 + (n : ℝ) ^ 2)⁻¹ ≤ 1 / (n : ℝ) ^ 2 := by
        rw [one_div]
        exact inv_anti₀ hnpos (by linarith)
      simp only [hn, ↓reduceIte, add_zero]
      exact hle
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using hnat
  · simpa using hnat

private lemma shift_sq_ge_quarter (m : ℤ) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f < 1) :
    (1 / 4 : ℝ) * (1 + (m : ℝ) ^ 2) ≤ 1 + ((m : ℝ) - f) ^ 2 := by
  by_cases hm0 : m = 0
  · subst hm0; nlinarith [sq_nonneg f]
  · by_cases hm1 : m = 1
    · subst hm1; nlinarith [sq_nonneg (1 - f)]
    · by_cases hpos : 2 ≤ m
      · have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
        nlinarith
      · have hneg : m ≤ -1 := by omega
        have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast hneg
        nlinarith

private lemma corner_lattice_sum_uniform :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℝ,
      Summable (fun p : ℤ × ℤ =>
        (1 + Real.sqrt (((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2)) ^ (-4 : ℝ)) ∧
      (∑' p : ℤ × ℤ,
        (1 + Real.sqrt (((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2)) ^ (-4 : ℝ)) ≤ C₀ := by
  set S1 : ℝ := ∑' m : ℤ, (1 + (m : ℝ) ^ 2)⁻¹
  have hS1_pos : 0 < S1 := by
    have h0 : (1 + ((0 : ℤ) : ℝ) ^ 2)⁻¹ ≤ S1 :=
      summable_inv_one_add_int_sq.le_tsum (0 : ℤ) (fun m _ => by positivity)
    norm_num at h0
    linarith
  refine ⟨(4 * S1) ^ 2, by positivity, fun a b => ?_⟩
  set ka : ℤ := ⌊a⌋
  set kb : ℤ := ⌊b⌋
  set fa : ℝ := a - (ka : ℝ)
  set fb : ℝ := b - (kb : ℝ)
  have hfa0 : 0 ≤ fa := Int.fract_nonneg a
  have hfa1 : fa < 1 := Int.fract_lt_one a
  have hfb0 : 0 ≤ fb := Int.fract_nonneg b
  have hfb1 : fb < 1 := Int.fract_lt_one b
  have hdom : ∀ p : ℤ × ℤ,
      (1 + Real.sqrt (((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2)) ^ (-4 : ℝ) ≤
      (4 * (1 + ((p.1 - ka : ℤ) : ℝ) ^ 2)⁻¹) * (4 * (1 + ((p.2 - kb : ℤ) : ℝ) ^ 2)⁻¹) := by
    intro p
    set u : ℝ := (p.1 : ℝ) - a
    set v : ℝ := (p.2 : ℝ) - b
    have hu_eq : u = ((p.1 - ka : ℤ) : ℝ) - fa := by simp [u, fa]
    have hv_eq : v = ((p.2 - kb : ℤ) : ℝ) - fb := by simp [v, fb]
    have hbase_pos : 0 < 1 + Real.sqrt (u ^ 2 + v ^ 2) := by positivity
    have hpow_eq : (1 + Real.sqrt (u ^ 2 + v ^ 2)) ^ (-4 : ℝ) =
        ((1 + Real.sqrt (u ^ 2 + v ^ 2)) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hbase_pos.le,
        Real.rpow_natCast]
    rw [hpow_eq]
    have hsq_ge : (1 + u ^ 2) * (1 + v ^ 2) ≤ (1 + Real.sqrt (u ^ 2 + v ^ 2)) ^ 4 := by
      have h1 : 1 + u ^ 2 + v ^ 2 ≤ (1 + Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + v ^ 2)
        nlinarith [Real.sqrt_nonneg (u ^ 2 + v ^ 2)]
      have h2 : (1 + u ^ 2) * (1 + v ^ 2) ≤ (1 + u ^ 2 + v ^ 2) ^ 2 := by
        nlinarith [sq_nonneg u, sq_nonneg v]
      have h3 : (1 + u ^ 2 + v ^ 2) ^ 2 ≤ ((1 + Real.sqrt (u ^ 2 + v ^ 2)) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      calc
        (1 + u ^ 2) * (1 + v ^ 2) ≤ (1 + u ^ 2 + v ^ 2) ^ 2 := h2
        _ ≤ ((1 + Real.sqrt (u ^ 2 + v ^ 2)) ^ 2) ^ 2 := h3
        _ = (1 + Real.sqrt (u ^ 2 + v ^ 2)) ^ 4 := by ring
    have hinv1 : ((1 + Real.sqrt (u ^ 2 + v ^ 2)) ^ 4)⁻¹ ≤ ((1 + u ^ 2) * (1 + v ^ 2))⁻¹ :=
      inv_anti₀ (by positivity) hsq_ge
    have hu_ge : (1 / 4 : ℝ) * (1 + ((p.1 - ka : ℤ) : ℝ) ^ 2) ≤ 1 + u ^ 2 := by
      rw [hu_eq]; exact shift_sq_ge_quarter (p.1 - ka) fa hfa0 hfa1
    have hv_ge : (1 / 4 : ℝ) * (1 + ((p.2 - kb : ℤ) : ℝ) ^ 2) ≤ 1 + v ^ 2 := by
      rw [hv_eq]; exact shift_sq_ge_quarter (p.2 - kb) fb hfb0 hfb1
    have hinv_u : (1 + u ^ 2)⁻¹ ≤ 4 * (1 + ((p.1 - ka : ℤ) : ℝ) ^ 2)⁻¹ := by
      have h := inv_anti₀ (by positivity) hu_ge
      rw [mul_inv] at h
      have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
      rwa [h4] at h
    have hinv_v : (1 + v ^ 2)⁻¹ ≤ 4 * (1 + ((p.2 - kb : ℤ) : ℝ) ^ 2)⁻¹ := by
      have h := inv_anti₀ (by positivity) hv_ge
      rw [mul_inv] at h
      have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
      rwa [h4] at h
    calc
      ((1 + Real.sqrt (u ^ 2 + v ^ 2)) ^ 4)⁻¹ ≤ ((1 + u ^ 2) * (1 + v ^ 2))⁻¹ := hinv1
      _ = (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := mul_inv _ _
      _ ≤ (4 * (1 + ((p.1 - ka : ℤ) : ℝ) ^ 2)⁻¹) *
            (4 * (1 + ((p.2 - kb : ℤ) : ℝ) ^ 2)⁻¹) :=
        mul_le_mul hinv_u hinv_v (by positivity) (by positivity)
  have hsum_a : Summable (fun m : ℤ => 4 * (1 + ((m - ka : ℤ) : ℝ) ^ 2)⁻¹) := by
    have heq : (fun m : ℤ => 4 * (1 + ((m - ka : ℤ) : ℝ) ^ 2)⁻¹) =
        (fun m : ℤ => 4 * (1 + (m : ℝ) ^ 2)⁻¹) ∘ (Equiv.subRight ka) := rfl
    rw [heq, Equiv.summable_iff]
    exact summable_inv_one_add_int_sq.mul_left 4
  have hsum_b : Summable (fun n : ℤ => 4 * (1 + ((n - kb : ℤ) : ℝ) ^ 2)⁻¹) := by
    have heq : (fun n : ℤ => 4 * (1 + ((n - kb : ℤ) : ℝ) ^ 2)⁻¹) =
        (fun n : ℤ => 4 * (1 + (n : ℝ) ^ 2)⁻¹) ∘ (Equiv.subRight kb) := rfl
    rw [heq, Equiv.summable_iff]
    exact summable_inv_one_add_int_sq.mul_left 4
  have hsum_prod : Summable (fun p : ℤ × ℤ =>
      (4 * (1 + ((p.1 - ka : ℤ) : ℝ) ^ 2)⁻¹) * (4 * (1 + ((p.2 - kb : ℤ) : ℝ) ^ 2)⁻¹)) :=
    hsum_a.mul_of_nonneg hsum_b (fun _ => by positivity) (fun _ => by positivity)
  have hsum : Summable (fun p : ℤ × ℤ =>
      (1 + Real.sqrt (((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2)) ^ (-4 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdom hsum_prod
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hdom hsum_prod
  have hprod_eq :
      (∑' p : ℤ × ℤ,
        (4 * (1 + ((p.1 - ka : ℤ) : ℝ) ^ 2)⁻¹) * (4 * (1 + ((p.2 - kb : ℤ) : ℝ) ^ 2)⁻¹)) =
      (∑' m : ℤ, 4 * (1 + ((m - ka : ℤ) : ℝ) ^ 2)⁻¹) *
        (∑' n : ℤ, 4 * (1 + ((n - kb : ℤ) : ℝ) ^ 2)⁻¹) := by
    rw [hsum_prod.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
    rw [tsum_mul_left]
  rw [hprod_eq] at hle
  have hta : (∑' m : ℤ, 4 * (1 + ((m - ka : ℤ) : ℝ) ^ 2)⁻¹) = 4 * S1 := by
    rw [tsum_mul_left]
    congr 1
    exact (Equiv.subRight ka).tsum_eq (fun m : ℤ => (1 + (m : ℝ) ^ 2)⁻¹)
  have htb : (∑' n : ℤ, 4 * (1 + ((n - kb : ℤ) : ℝ) ^ 2)⁻¹) = 4 * S1 := by
    rw [tsum_mul_left]
    congr 1
    exact (Equiv.subRight kb).tsum_eq (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹)
  rw [hta, htb, ← sq] at hle
  exact hle

/-- Integrals and geometry for Section 4: the product of three kernels, the Gaussian integral `bergmanChernTrace` with
`2π i` times its value equal to `1` (that it is the trace of the corner commutator is `Plane.trace_commOp`), the
distance estimates of Lemma 4.1 and (4.13), the ramp integral, its splitting and the estimate behind (4.19), and a uniform
bound for a lattice sum over the plane. -/
theorem sec4_bergman_chern_commutator_and_geometry :
    (∀ x a b : ℂ,
      bergmanKernel x (x + a) * bergmanKernel (x + a) (x + b) * bergmanKernel (x + b) x =
        (1 / ((2 * Real.pi : ℂ) ^ 3)) *
          Complex.exp (-((((Complex.normSq a + Complex.normSq b -
            (a.re * b.re + a.im * b.im)) / 2 : ℝ) : ℂ)) -
            (Complex.I / 2) * ((a.re * b.im - a.im * b.re : ℝ) : ℂ))) ∧
    (∀ t : ℝ,
      ∫ s : ℝ, ((if 0 ≤ s + t then (1 : ℝ) else 0) - (if 0 ≤ s then (1 : ℝ) else 0)) = t) ∧
    (∀ lam : ℝ,
      bergmanChernGen lam = ((2 / (Real.pi * (3 + 4 * lam ^ 2)) : ℝ) : ℂ)) ∧
    HasDerivAt bergmanChernGen ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) (1 / 2) ∧
    bergmanChernTrace = -(Complex.I / (2 * (Real.pi : ℂ))) ∧
    (2 * Real.pi * Complex.I) * bergmanChernTrace = 1 ∧
    (∀ y u v : ℝ × ℝ,
      (0 ≤ y.1) ≠ (0 ≤ u.1) → (0 ≤ u.2) ≠ (0 ≤ v.2) →
      u.1 ^ 2 + u.2 ^ 2 ≤
        ((y.1 - u.1) ^ 2 + (y.2 - u.2) ^ 2) + ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2)) ∧
    (∀ (M : ℝ) (z w p q : ℝ × ℝ), 0 < M →
      onBox1Boundary M p → onBox2Boundary M q →
      ((|z.1| > M / 2 ∨ |z.2| > 3 * M / 2) ∨ |w.1| > M / 2) →
      dist2 z p + dist2 w q + dist2 z w ≥ M / 2) ∧
    (∀ (L x : ℝ), 0 < L →
      (∫ a in (-L)..L, (if a ≤ x then (1 : ℝ) else 0)) = rampFunc L x) ∧
    (∀ (L x : ℝ), 0 < L →
      rampFunc L x =
        (x + L) + (if x < -L then -(x + L) else 0) + (if L < x then -(x - L) else 0)) ∧
    (∀ u₁ u₂ v₁ v₂ : ℝ × ℝ,
      let S : ℝ := max (max |u₁.1| |u₂.1|) (max |v₁.1| |v₂.1|)
      let δ : ℝ := max (dist2 u₁ u₂) (max (dist2 v₁ v₂) (dist2 u₁ v₁))
      let mNeg : ℝ := min (min (-u₁.1) (-u₂.1)) (min (-v₁.1) (-v₂.1))
      let mPos : ℝ := min (min u₁.1 u₂.1) (min v₁.1 v₂.1)
      max (max mNeg mPos) (3 * δ) ≥ S / 2) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℝ,
      Summable (fun p : ℤ × ℤ =>
        (1 + Real.sqrt (((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2)) ^ (-4 : ℝ)) ∧
      (∑' p : ℤ × ℤ,
        (1 + Real.sqrt (((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2)) ^ (-4 : ℝ)) ≤ C₀) :=
  ⟨bergman_three_point, step_shift_integral, bergmanChernGen_eval, bergmanChernGen_hasDerivAt,
    bergmanChernTrace_eval, bergmanChernTrace_scaled, lem41_support_geom, lem46_staggered_box_dist,
    lem48_ramp_integral, lem48_ramp_split, lem48_diameter_bound, corner_lattice_sum_uniform⟩

end LaughlinFQHE
