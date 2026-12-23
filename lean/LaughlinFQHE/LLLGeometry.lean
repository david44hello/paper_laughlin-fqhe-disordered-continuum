/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import LaughlinFQHE.Core

/-!
# Planar LLL Geometry and Haldane `V₁` Coherent-Orbit Resolution

Unconditional proofs of the planar Bargmann-Fock identities, magnetic translation cocycle
relations, and Lemma 2.1 (Haldane `V₁` pair expansion and 2D Gaussian coherent-orbit
resolution; Eqs. (2.1)--(2.6)).
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators
open MeasureTheory

private lemma normSq_eq_mul_conj (z : ℂ) : (Complex.normSq z : ℂ) = z * starRingEnd ℂ z := by
  simpa [mul_comm] using (Complex.mul_conj z).symm

private lemma bergmanKernel_phase_modulus (z w : ℂ) :
    bergmanKernel z w =
      (1 / (2 * Real.pi : ℂ)) *
        Complex.exp (-((Complex.normSq (z - w) : ℝ) / 4 : ℂ) -
          (Complex.I / 2) * ((z.re * w.im - z.im * w.re : ℝ) : ℂ)) := by
  unfold bergmanKernel
  congr 2
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

private lemma sqrt_two_pow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
  induction j with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

private lemma bergmanKernel_conj (z w : ℂ) :
    starRingEnd ℂ (bergmanKernel z w) = bergmanKernel w z := by
  unfold bergmanKernel
  rw [map_mul, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  congr 1
  simp only [map_neg, map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_ofReal,
    starRingEnd_self_apply]
  push_cast
  ring

private lemma bergmanKernel_diag (z : ℂ) :
    bergmanKernel z z = (1 / (2 * Real.pi : ℂ)) := by
  rw [bergmanKernel_phase_modulus]
  simp [mul_comm]

private lemma bergmanKernel_norm (z w : ℂ) :
    ‖bergmanKernel z w‖ = (1 / (2 * Real.pi)) * Real.exp (-Complex.normSq (z - w) / 4) := by
  rw [bergmanKernel_phase_modulus, norm_mul, norm_div, norm_one, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_exp]
  congr 1
  congr 1
  simp [Complex.div_ofNat]
  ring

private lemma fockBargmann_hasSum_bergman (z w : ℂ) :
    HasSum (fun j : ℕ => fockBargmann j z * starRingEnd ℂ (fockBargmann j w))
      (bergmanKernel z w) := by
  have hexp : HasSum (fun j : ℕ => (z * starRingEnd ℂ w / 2) ^ j / (j.factorial : ℂ))
      (Complex.exp (z * starRingEnd ℂ w / 2)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (z * starRingEnd ℂ w / 2)
  have hmul := hexp.mul_left
    ((1 / (2 * Real.pi : ℂ)) *
      Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) *
      Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)))
  have hterm :
      (fun j : ℕ =>
        (1 / (2 * Real.pi : ℂ)) *
          Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) *
          Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)) *
          ((z * starRingEnd ℂ w / 2) ^ j / (j.factorial : ℂ))) =
      (fun j : ℕ => fockBargmann j z * starRingEnd ℂ (fockBargmann j w)) := by
    funext j
    unfold fockBargmann
    rw [map_mul, map_div₀, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-((Complex.normSq w : ℝ) / 4 : ℂ)) =
        -((Complex.normSq w : ℝ) / 4 : ℂ) := by
      simp [map_ofNat]
    rw [hconj]
    have hpos : 0 ≤ 2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ) := by positivity
    have hsq : (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ) *
        (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ) =
        ((2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hpos
    have hne : (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ) ≠ 0 := by
      have hpos' : 0 < 2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ) := by positivity
      exact_mod_cast (Real.sqrt_pos.mpr hpos').ne'
    have hfactne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hpine : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc
      (1 / (2 * Real.pi : ℂ)) *
          Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) *
          Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)) *
          ((z * starRingEnd ℂ w / 2) ^ j / (j.factorial : ℂ))
        = (z ^ j * (starRingEnd ℂ w) ^ j) /
            ((2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ) : ℝ) : ℂ) *
            Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) *
            Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)) := by
          rw [div_pow, mul_pow]
          push_cast
          field_simp [hfactne, hpine]
      _ = (z ^ j * (starRingEnd ℂ w) ^ j) /
            ((Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ) *
             (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ)) *
            Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) *
            Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)) := by
          rw [hsq]
      _ = z ^ j / (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ) *
            Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) *
            ((starRingEnd ℂ w) ^ j /
              (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ) *
              Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ))) := by
          field_simp [hne]
  rw [hterm] at hmul
  convert hmul using 1
  unfold bergmanKernel
  rw [mul_assoc (1 / (2 * Real.pi : ℂ)), mul_assoc (1 / (2 * Real.pi : ℂ)),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

private lemma coherentCoeff_hasSum_coherentState (w z : ℂ) :
    HasSum (fun j : ℕ => coherentCoeff w j * fockBargmann j z) (coherentState w z) := by
  have h := (fockBargmann_hasSum_bergman z w).mul_left (Real.sqrt (2 * Real.pi) : ℂ)
  have hterm :
      (fun j : ℕ => (Real.sqrt (2 * Real.pi) : ℂ) *
        (fockBargmann j z * starRingEnd ℂ (fockBargmann j w))) =
      (fun j : ℕ => coherentCoeff w j * fockBargmann j z) := by
    funext j
    unfold fockBargmann coherentCoeff
    rw [map_mul, map_div₀, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-((Complex.normSq w : ℝ) / 4 : ℂ)) =
        -((Complex.normSq w : ℝ) / 4 : ℂ) := by
      simp [map_ofNat]
    rw [hconj]
    have hsqrt_split :
        Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) =
          Real.sqrt (2 * Real.pi) * (Real.sqrt 2) ^ j * Real.sqrt (j.factorial : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), sqrt_two_pow]
    have h2pi_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2j_ne : ((Real.sqrt 2 : ℂ) ^ j) ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfact_ne : (Real.sqrt (j.factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos j))).ne'
    have hsplitC :
        (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) : ℂ) =
          (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt 2 : ℂ) ^ j *
            (Real.sqrt (j.factorial : ℝ) : ℂ) := by
      exact_mod_cast hsqrt_split
    rw [div_pow]
    field_simp [h2pi_ne, h2j_ne, hfact_ne]
    rw [hsplitC]
    ring
  rw [hterm] at h
  exact h

private lemma magTrans_cocycle (a b z : ℂ) (ψ : ℂ → ℂ) :
    magTrans a (magTrans b ψ) z =
      Complex.exp ((Complex.I / 2) * ((a.re * b.im - a.im * b.re : ℝ) : ℂ)) *
        magTrans (a + b) ψ z := by
  unfold magTrans
  have hsub : z - a - b = z - (a + b) := by ring
  rw [hsub, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  apply Complex.ext <;> simp <;> ring

private lemma magTrans_coherentState (a w z : ℂ) :
    magTrans a (coherentState w) z =
      Complex.exp ((starRingEnd ℂ a * w - a * starRingEnd ℂ w) / 4) *
        coherentState (w + a) z := by
  unfold magTrans coherentState bergmanKernel
  have hmul :
      Complex.exp ((z * starRingEnd ℂ a - starRingEnd ℂ z * a) / 4) *
        ((Real.sqrt (2 * Real.pi) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            Complex.exp (-((((Complex.normSq (z - a) + Complex.normSq w : ℝ) : ℂ) -
              2 * (z - a) * starRingEnd ℂ w) / 4)))) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (1 / (2 * Real.pi : ℂ)) *
        Complex.exp ((z * starRingEnd ℂ a - starRingEnd ℂ z * a) / 4 +
          (-((((Complex.normSq (z - a) + Complex.normSq w : ℝ) : ℂ) -
              2 * (z - a) * starRingEnd ℂ w) / 4))) := by
    rw [Complex.exp_add]
    ring
  rw [hmul]
  have hmul2 :
      Complex.exp ((starRingEnd ℂ a * w - a * starRingEnd ℂ w) / 4) *
        ((Real.sqrt (2 * Real.pi) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            Complex.exp (-((((Complex.normSq z + Complex.normSq (w + a) : ℝ) : ℂ) -
              2 * z * starRingEnd ℂ (w + a)) / 4)))) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (1 / (2 * Real.pi : ℂ)) *
        Complex.exp ((starRingEnd ℂ a * w - a * starRingEnd ℂ w) / 4 +
          (-((((Complex.normSq z + Complex.normSq (w + a) : ℝ) : ℂ) -
              2 * z * starRingEnd ℂ (w + a)) / 4))) := by
    rw [Complex.exp_add]
    ring
  rw [hmul2]
  congr 2
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

private lemma magTrans_fock0 (a z : ℂ) :
    magTrans a (fockBargmann 0) z = coherentState a z := by
  have h0 : fockBargmann 0 = coherentState 0 := by
    funext u
    unfold fockBargmann coherentState bergmanKernel
    have hpos : 0 < 2 * Real.pi := by positivity
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hsq : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hpos.le
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      add_zero, map_zero, mul_zero, sub_zero]
    rw [← mul_assoc]
    congr 1
    push_cast at hsq
    field_simp [hne]
    rw [sq]
    exact hsq.symm
  rw [h0, magTrans_coherentState]
  simp

private lemma normSq_cm_rel (z₁ z₂ : ℂ) :
    Complex.normSq z₁ + Complex.normSq z₂ =
      Complex.normSq ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) +
      Complex.normSq ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) := by
  rw [map_div₀, map_div₀]
  have hsq : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  rw [hsq]
  simp [Complex.normSq_apply]
  ring

private lemma choose_diff_formula (b i : ℕ) (hb : 1 ≤ b) (hi : i ≤ b) :
    ((Nat.choose (b - 1) i : ℝ) - (if 0 < i then (Nat.choose (b - 1) (i - 1) : ℝ) else 0)) =
      (((b - i : ℕ) : ℝ) - (i : ℝ)) * (((b - 1).factorial : ℝ) /
        ((i.factorial : ℝ) * ((b - i).factorial : ℝ))) := by
  have hfact_i : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfact_bi : ((b - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b - i))
  cases i with
  | zero =>
    simp only [lt_self_iff_false, ↓reduceIte, sub_zero, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, Nat.cast_zero, Nat.factorial_zero, one_mul]
    have hbf : (b.factorial : ℝ) = (b : ℝ) * ((b - 1).factorial : ℝ) := by
      cases b with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [hbf]
    have hbn : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbm : ((b - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b - 1))
    field_simp [hbn, hbm]
  | succ k =>
    simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel]
    by_cases hkb : k + 1 = b
    · subst hkb
      simp only [Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero,
        Nat.choose_self, Nat.cast_one, zero_sub, Nat.sub_self, Nat.factorial_zero, mul_one]
      have hbf : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        simp [Nat.factorial_succ]
      rw [hbf]
      have hkn : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hkn, hkf]
    · have hk_le : k + 1 ≤ b - 1 := by omega
      have h1 : (Nat.choose (b - 1) (k + 1) : ℝ) =
          ((b - 1).factorial : ℝ) /
            (((k + 1).factorial : ℝ) * ((b - 1 - (k + 1)).factorial : ℝ)) := by
        rw [Nat.cast_choose ℝ hk_le]
      have h2 : (Nat.choose (b - 1) k : ℝ) =
          ((b - 1).factorial : ℝ) /
            ((k.factorial : ℝ) * ((b - 1 - k).factorial : ℝ)) := by
        rw [Nat.cast_choose ℝ (by omega : k ≤ b - 1)]
      have hsub1 : b - (k + 1) = (b - 1 - (k + 1)) + 1 := by omega
      have hsub2 : b - 1 - k = b - (k + 1) := by omega
      have hfac1 : ((b - (k + 1)).factorial : ℝ) =
          (((b - (k + 1)) : ℕ) : ℝ) * ((b - 1 - (k + 1)).factorial : ℝ) := by
        conv_lhs => rw [hsub1, Nat.factorial_succ]
        push_cast
        have : ((b - 1 - (k + 1) : ℕ) : ℝ) + 1 = ((b - (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hsub1.symm
        rw [this]
      have hfac2 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        simp [Nat.factorial_succ]
      rw [h1, h2, hsub2]
      have hfa : ((b - 1 - (k + 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfact_i, hfact_bi, hfa, hkf]
      rw [hfac1, hfac2]
      ring

private lemma poly_v1_expansion (b : ℕ) (z₁ z₂ : ℂ) (hb : 1 ≤ b) :
    -((z₁ + z₂) ^ (b - 1) * (z₁ - z₂)) =
      ∑ i ∈ Finset.range ((b + 1) / 2),
        ((((b - i : ℕ) : ℝ) - (i : ℝ)) * (((b - 1).factorial : ℝ) /
          ((i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) *
          (z₁ ^ i * z₂ ^ (b - i) - z₁ ^ (b - i) * z₂ ^ i) := by
  have hbin : (z₁ + z₂) ^ (b - 1) =
      ∑ k ∈ Finset.range b, (Nat.choose (b - 1) k : ℂ) * z₁ ^ k * z₂ ^ (b - 1 - k) := by
    rw [add_pow]
    have hrb : b - 1 + 1 = b := by omega
    rw [hrb]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h1 : -((z₁ + z₂) ^ (b - 1) * (z₁ - z₂)) =
      (z₁ + z₂) ^ (b - 1) * z₂ - (z₁ + z₂) ^ (b - 1) * z₁ := by ring
  rw [h1, hbin, Finset.sum_mul, Finset.sum_mul]
  have hsumA :
      (∑ k ∈ Finset.range b, (Nat.choose (b - 1) k : ℂ) * z₁ ^ k * z₂ ^ (b - 1 - k) * z₂) =
      ∑ i ∈ Finset.range (b + 1), (Nat.choose (b - 1) i : ℂ) * z₁ ^ i * z₂ ^ (b - i) := by
    rw [Finset.sum_range_succ]
    have hzero : (Nat.choose (b - 1) b : ℂ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hzero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < b := Finset.mem_range.mp hk
    have hexp : b - 1 - k + 1 = b - k := by omega
    rw [mul_assoc, ← pow_succ, hexp]
  have hsumB :
      (∑ k ∈ Finset.range b, (Nat.choose (b - 1) k : ℂ) * z₁ ^ k * z₂ ^ (b - 1 - k) * z₁) =
      ∑ i ∈ Finset.range (b + 1),
        (if 0 < i then (Nat.choose (b - 1) (i - 1) : ℂ) else 0) * z₁ ^ i * z₂ ^ (b - i) := by
    rw [Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel]
    have hsub : b - (k + 1) = b - 1 - k := by omega
    rw [hsub, pow_succ]
    ring
  rw [hsumA, hsumB, ← Finset.sum_sub_distrib]
  have hfull :
      (∑ i ∈ Finset.range (b + 1),
        ((Nat.choose (b - 1) i : ℂ) * z₁ ^ i * z₂ ^ (b - i) -
          (if 0 < i then (Nat.choose (b - 1) (i - 1) : ℂ) else 0) * z₁ ^ i * z₂ ^ (b - i))) =
      ∑ i ∈ Finset.range (b + 1),
        ((((b - i : ℕ) : ℝ) - (i : ℝ)) * (((b - 1).factorial : ℝ) /
          ((i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) *
          (z₁ ^ i * z₂ ^ (b - i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff := choose_diff_formula b i hb hile
    have hcoeffC :
        ((Nat.choose (b - 1) i : ℂ) -
          (if 0 < i then (Nat.choose (b - 1) (i - 1) : ℂ) else 0)) =
        ((((b - i : ℕ) : ℝ) - (i : ℝ)) * (((b - 1).factorial : ℝ) /
          ((i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) := by
      have hcast := congrArg (fun x : ℝ => (x : ℂ)) hcoeff
      simpa [apply_ite] using hcast
    rw [← hcoeffC]
    ring
  rw [hfull]
  -- Pair `i` with `b - i` using antisymmetry of the coefficient `((b - i) - i)`
  set f : ℕ → ℂ := fun i =>
    ((((b - i : ℕ) : ℝ) - (i : ℝ)) * (((b - 1).factorial : ℝ) /
      ((i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) * (z₁ ^ i * z₂ ^ (b - i))
  have hsplit : ∑ i ∈ Finset.range (b + 1), f i =
      (∑ i ∈ Finset.range ((b + 1) / 2), f i) +
      (∑ i ∈ Finset.Ico ((b + 1) / 2) (b + 1), f i) := by
    rw [← Finset.sum_range_add_sum_Ico f (by omega : (b + 1) / 2 ≤ b + 1)]
  rw [hsplit]
  have htail :
      ∑ i ∈ Finset.Ico ((b + 1) / 2) (b + 1), f i =
      ∑ i ∈ Finset.range ((b + 1) / 2), f (b - i) := by
    by_cases heven : Even b
    · obtain ⟨m, rfl⟩ := heven
      have hm1 : (m + m + 1) / 2 = m := by omega
      rw [hm1]
      have hmid : f m = 0 := by
        simp only [f]
        have hsub : m + m - m = m := by omega
        rw [hsub]
        simp
      have hIco : Finset.Ico m (m + m + 1) = insert m (Finset.Ico (m + 1) (m + m + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp), hmid, zero_add]
      refine Finset.sum_bij (fun i _ => m + m - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro j hj
        refine ⟨m + m - j, ?_, ?_⟩
        · simp only [Finset.mem_range] at hj
          simp only [Finset.mem_Ico]
          omega
        · simp only [Finset.mem_range] at hj
          omega
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        congr 1
        omega
    · have hodd : Odd b := Nat.not_even_iff_odd.mp heven
      obtain ⟨m, rfl⟩ := hodd
      have hm1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [hm1]
      refine Finset.sum_bij (fun i _ => 2 * m + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro j hj
        refine ⟨2 * m + 1 - j, ?_, ?_⟩
        · simp only [Finset.mem_range] at hj
          simp only [Finset.mem_Ico]
          omega
        · simp only [Finset.mem_range] at hj
          omega
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        congr 1
        omega
  rw [htail, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hilt : i < (b + 1) / 2 := Finset.mem_range.mp hi
  have hbb : b - (b - i) = i := by omega
  simp only [f, hbb]
  push_cast
  ring

private lemma v1PairWavefn_expansion (b : ℕ) (z₁ z₂ : ℂ) (hb : 1 ≤ b) :
    v1PairWavefn b z₁ z₂ =
      ∑ i ∈ Finset.range ((b + 1) / 2),
        (v1PairCoeff b i (b - i) : ℂ) *
          ((fockBargmann i z₁ * fockBargmann (b - i) z₂ -
            fockBargmann (b - i) z₁ * fockBargmann i z₂) / (Real.sqrt 2 : ℂ)) := by
  have hpoly := poly_v1_expansion b z₁ z₂ hb
  unfold v1PairWavefn fockBargmann v1PairCoeff
  have hexp_cm :
      Complex.exp (-((Complex.normSq ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) : ℝ) / 4 : ℂ)) *
        Complex.exp (-((Complex.normSq ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) : ℝ) / 4 : ℂ)) =
      Complex.exp (-((Complex.normSq z₁ : ℝ) / 4 : ℂ)) *
        Complex.exp (-((Complex.normSq z₂ : ℝ) / 4 : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hns := normSq_cm_rel z₁ z₂
    have hnsC : ((Complex.normSq z₁ + Complex.normSq z₂ : ℝ) : ℂ) =
        ((Complex.normSq ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) +
          Complex.normSq ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) : ℝ) : ℂ) := by
      exact_mod_cast hns
    push_cast at hnsC
    linear_combination hnsC / 4
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdenL :
      (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - 1) * ((b - 1).factorial : ℝ)) : ℂ) *
        (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) : ℂ) *
        (Real.sqrt 2 : ℂ) ^ (b - 1) * (Real.sqrt 2 : ℂ) =
      (2 * Real.pi : ℂ) * (2 : ℂ) ^ b * (Real.sqrt ((b - 1).factorial : ℝ) : ℂ) := by
    have hprodR :
        Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - 1) * ((b - 1).factorial : ℝ)) *
          Real.sqrt (2 * Real.pi * (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) *
          (Real.sqrt 2) ^ (b - 1) * Real.sqrt 2 =
        2 * Real.pi * (2 : ℝ) ^ b * Real.sqrt ((b - 1).factorial : ℝ) := by
      have hpowb : (2 : ℝ) ^ (b - 1) * 2 = (2 : ℝ) ^ b := by
        cases b with
        | zero => omega
        | succ m => simp [pow_succ]
      rw [← sqrt_two_pow, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      have harg :
          2 * Real.pi * (2 : ℝ) ^ (b - 1) * ((b - 1).factorial : ℝ) *
            (2 * Real.pi * (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) * (2 : ℝ) ^ (b - 1) * 2 =
          (2 * Real.pi * (2 : ℝ) ^ b) ^ 2 * ((b - 1).factorial : ℝ) := by
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
        rw [← hpowb]
        ring
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    exact_mod_cast hprodR
  have hLHS :
      -(((z₁ + z₂) / (Real.sqrt 2 : ℂ)) ^ (b - 1) /
          (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - 1) * ((b - 1).factorial : ℝ)) : ℂ) *
          Complex.exp (-((Complex.normSq ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) : ℝ) / 4 : ℂ)) *
        (((z₁ - z₂) / (Real.sqrt 2 : ℂ)) ^ 1 /
          (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) : ℂ) *
          Complex.exp (-((Complex.normSq ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) : ℝ) / 4 : ℂ)))) =
      (-((z₁ + z₂) ^ (b - 1) * (z₁ - z₂))) /
        ((2 * Real.pi : ℂ) * (2 : ℂ) ^ b * (Real.sqrt ((b - 1).factorial : ℝ) : ℂ)) *
        (Complex.exp (-((Complex.normSq z₁ : ℝ) / 4 : ℂ)) *
          Complex.exp (-((Complex.normSq z₂ : ℝ) / 4 : ℂ))) := by
    rw [div_pow, pow_one]
    have hd1 : (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - 1) * ((b - 1).factorial : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd2 : (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfacne : (Real.sqrt ((b - 1).factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (b - 1)))).ne'
    calc
      -(((z₁ + z₂) ^ (b - 1) / (Real.sqrt 2 : ℂ) ^ (b - 1)) /
          (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - 1) * ((b - 1).factorial : ℝ)) : ℂ) *
          Complex.exp (-((Complex.normSq ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) : ℝ) / 4 : ℂ)) *
        (((z₁ - z₂) / (Real.sqrt 2 : ℂ)) /
          (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) : ℂ) *
          Complex.exp (-((Complex.normSq ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) : ℝ) / 4 : ℂ))))
        = (-((z₁ + z₂) ^ (b - 1) * (z₁ - z₂))) /
            ((Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - 1) * ((b - 1).factorial : ℝ)) : ℂ) *
             (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) : ℂ) *
             (Real.sqrt 2 : ℂ) ^ (b - 1) * (Real.sqrt 2 : ℂ)) *
            (Complex.exp (-((Complex.normSq ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) : ℝ) / 4 : ℂ)) *
              Complex.exp (-((Complex.normSq ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) : ℝ) / 4 : ℂ))) := by
          field_simp [hd1, hd2, hsq2_ne]
      _ = (-((z₁ + z₂) ^ (b - 1) * (z₁ - z₂))) /
            ((2 * Real.pi : ℂ) * (2 : ℂ) ^ b * (Real.sqrt ((b - 1).factorial : ℝ) : ℂ)) *
            (Complex.exp (-((Complex.normSq z₁ : ℝ) / 4 : ℂ)) *
              Complex.exp (-((Complex.normSq z₂ : ℝ) / 4 : ℂ))) := by
          rw [hdenL, hexp_cm]
  rw [hLHS, hpoly, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hilt : i < (b + 1) / 2 := Finset.mem_range.mp hi
  have hile : i ≤ b := by omega
  have hdenR :
      (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ i * (i.factorial : ℝ)) : ℂ) *
        (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - i) * ((b - i).factorial : ℝ)) : ℂ) *
        (Real.sqrt 2 : ℂ) =
      (2 * Real.pi : ℂ) * (Real.sqrt ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) : ℂ) := by
    have hR :
        Real.sqrt (2 * Real.pi * (2 : ℝ) ^ i * (i.factorial : ℝ)) *
          Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - i) * ((b - i).factorial : ℝ)) *
          Real.sqrt 2 =
        2 * Real.pi * Real.sqrt ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      have hpow : (2 : ℝ) ^ i * (2 : ℝ) ^ (b - i) = (2 : ℝ) ^ b := by
        rw [← pow_add, Nat.add_sub_cancel' hile]
      have harg :
          2 * Real.pi * (2 : ℝ) ^ i * (i.factorial : ℝ) *
            (2 * Real.pi * (2 : ℝ) ^ (b - i) * ((b - i).factorial : ℝ)) * 2 =
          (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) := by
        calc
          2 * Real.pi * (2 : ℝ) ^ i * (i.factorial : ℝ) *
              (2 * Real.pi * (2 : ℝ) ^ (b - i) * ((b - i).factorial : ℝ)) * 2
            = (2 * Real.pi) ^ 2 * (((2 : ℝ) ^ i * (2 : ℝ) ^ (b - i)) * 2 *
                (i.factorial : ℝ) * ((b - i).factorial : ℝ)) := by ring
          _ = (2 * Real.pi) ^ 2 *
                ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) := by rw [hpow]
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    exact_mod_cast hR
  have hscalarR :
      (((b - i : ℕ) : ℝ) - (i : ℝ)) *
          (((b - 1).factorial : ℝ) / ((i.factorial : ℝ) * ((b - i).factorial : ℝ))) /
        (2 * Real.pi * (2 : ℝ) ^ b * Real.sqrt ((b - 1).factorial : ℝ)) =
      (((b - i : ℕ) : ℝ) - (i : ℝ)) *
          Real.sqrt (((b - 1).factorial : ℝ) /
            ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ))) /
        (2 * Real.pi * Real.sqrt ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ))) := by
    have hpowb : (2 : ℝ) ^ b = (2 : ℝ) ^ (b - 1) * 2 := by
      cases b with
      | zero => omega
      | succ m => simp [pow_succ]
    have hnum_sq : Real.sqrt ((b - 1).factorial : ℝ) * Real.sqrt ((b - 1).factorial : ℝ) =
        ((b - 1).factorial : ℝ) := Real.mul_self_sqrt (by positivity)
    have hden_prod :
        Real.sqrt ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) *
          Real.sqrt ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) =
        (2 : ℝ) ^ b * (i.factorial : ℝ) * ((b - i).factorial : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg :
          (2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ) *
            ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) =
          ((2 : ℝ) ^ b * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) ^ 2 := by
        rw [hpowb]
        ring
      rw [harg, Real.sqrt_sq (by positivity)]
    rw [Real.sqrt_div (by positivity)]
    have h1ne : Real.sqrt ((b - 1).factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (b - 1)))).ne'
    have h2ne : Real.sqrt ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have h3ne : Real.sqrt ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have h4ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have h5ne : ((b - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b - i))
    have h6ne : (2 : ℝ) ^ b ≠ 0 := by positivity
    field_simp [h1ne, h2ne, h3ne, h4ne, h5ne, h6ne, Real.pi_ne_zero]
    have hdp' :
        Real.sqrt ((i.factorial : ℝ) * ((b - i).factorial : ℝ) * (2 : ℝ) ^ (b - 1)) *
          Real.sqrt ((i.factorial : ℝ) * ((b - i).factorial : ℝ) * 2 * (2 : ℝ) ^ b) =
        (2 : ℝ) ^ b * (i.factorial : ℝ) * ((b - i).factorial : ℝ) := by
      have ha : (i.factorial : ℝ) * ((b - i).factorial : ℝ) * (2 : ℝ) ^ (b - 1) =
          (2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ) := by ring
      have hb' : (i.factorial : ℝ) * ((b - i).factorial : ℝ) * 2 * (2 : ℝ) ^ b =
          (2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ) := by ring
      rw [ha, hb']
      exact hden_prod
    have hsq_b1 : Real.sqrt ((b - 1).factorial : ℝ) ^ 2 = ((b - 1).factorial : ℝ) :=
      Real.sq_sqrt (by positivity)
    rw [hsq_b1]
    calc
      (((b - i : ℕ) : ℝ) - (i : ℝ)) * ((b - 1).factorial : ℝ) *
          Real.sqrt ((i.factorial : ℝ) * ((b - i).factorial : ℝ) * (2 : ℝ) ^ (b - 1)) *
          Real.sqrt ((i.factorial : ℝ) * ((b - i).factorial : ℝ) * 2 * (2 : ℝ) ^ b)
        = (((b - i : ℕ) : ℝ) - (i : ℝ)) * ((b - 1).factorial : ℝ) *
            (Real.sqrt ((i.factorial : ℝ) * ((b - i).factorial : ℝ) * (2 : ℝ) ^ (b - 1)) *
              Real.sqrt ((i.factorial : ℝ) * ((b - i).factorial : ℝ) * 2 * (2 : ℝ) ^ b)) := by ring
      _ = (((b - i : ℕ) : ℝ) - (i : ℝ)) * ((b - 1).factorial : ℝ) *
            ((2 : ℝ) ^ b * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) := by rw [hdp']
      _ = (((b - i : ℕ) : ℝ) - (i : ℝ)) * (i.factorial : ℝ) * ((b - i).factorial : ℝ) *
            (2 : ℝ) ^ b * ((b - 1).factorial : ℝ) := by ring
  have hscalarC :
      ((((b - i : ℕ) : ℝ) - (i : ℝ)) *
          (((b - 1).factorial : ℝ) / ((i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) /
        ((2 * Real.pi : ℂ) * (2 : ℂ) ^ b * (Real.sqrt ((b - 1).factorial : ℝ) : ℂ)) =
      ((((b - i : ℕ) : ℝ) - (i : ℝ)) *
          Real.sqrt (((b - 1).factorial : ℝ) /
            ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) /
        ((2 * Real.pi : ℂ) *
          (Real.sqrt ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) : ℂ)) := by
    exact_mod_cast hscalarR
  have hd_i : (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ i * (i.factorial : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd_bi : (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - i) * ((b - i).factorial : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd_comb :
      (2 * Real.pi : ℂ) *
        (Real.sqrt ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi *
      Real.sqrt ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ))) ≠ 0 by positivity)
  calc
    ((((b - i : ℕ) : ℝ) - (i : ℝ)) *
        (((b - 1).factorial : ℝ) / ((i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) *
        (z₁ ^ i * z₂ ^ (b - i) - z₁ ^ (b - i) * z₂ ^ i) /
      ((2 * Real.pi : ℂ) * (2 : ℂ) ^ b * (Real.sqrt ((b - 1).factorial : ℝ) : ℂ)) *
      (Complex.exp (-((Complex.normSq z₁ : ℝ) / 4 : ℂ)) *
        Complex.exp (-((Complex.normSq z₂ : ℝ) / 4 : ℂ)))
      = ((((b - i : ℕ) : ℝ) - (i : ℝ)) *
          (((b - 1).factorial : ℝ) / ((i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) /
          ((2 * Real.pi : ℂ) * (2 : ℂ) ^ b * (Real.sqrt ((b - 1).factorial : ℝ) : ℂ)) *
          ((z₁ ^ i * z₂ ^ (b - i) - z₁ ^ (b - i) * z₂ ^ i) *
            (Complex.exp (-((Complex.normSq z₁ : ℝ) / 4 : ℂ)) *
              Complex.exp (-((Complex.normSq z₂ : ℝ) / 4 : ℂ)))) := by ring
    _ = ((((b - i : ℕ) : ℝ) - (i : ℝ)) *
          Real.sqrt (((b - 1).factorial : ℝ) /
            ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) /
          ((2 * Real.pi : ℂ) *
            (Real.sqrt ((2 : ℝ) ^ b * 2 * (i.factorial : ℝ) * ((b - i).factorial : ℝ)) : ℂ)) *
          ((z₁ ^ i * z₂ ^ (b - i) - z₁ ^ (b - i) * z₂ ^ i) *
            (Complex.exp (-((Complex.normSq z₁ : ℝ) / 4 : ℂ)) *
              Complex.exp (-((Complex.normSq z₂ : ℝ) / 4 : ℂ)))) := by rw [hscalarC]
    _ = ((((b - i : ℕ) : ℝ) - (i : ℝ)) *
          Real.sqrt (((b - 1).factorial : ℝ) /
            ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℂ) /
          ((Real.sqrt (2 * Real.pi * (2 : ℝ) ^ i * (i.factorial : ℝ)) : ℂ) *
            (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - i) * ((b - i).factorial : ℝ)) : ℂ) *
            (Real.sqrt 2 : ℂ)) *
          ((z₁ ^ i * z₂ ^ (b - i) - z₁ ^ (b - i) * z₂ ^ i) *
            (Complex.exp (-((Complex.normSq z₁ : ℝ) / 4 : ℂ)) *
              Complex.exp (-((Complex.normSq z₂ : ℝ) / 4 : ℂ)))) := by rw [hdenR]
    _ = (((((b - i : ℕ) : ℝ) - (i : ℝ)) *
          Real.sqrt (((b - 1).factorial : ℝ) /
            ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ))) : ℝ) : ℂ) *
          ((z₁ ^ i / (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ i * (i.factorial : ℝ)) : ℂ) *
              Complex.exp (-((Complex.normSq z₁ : ℝ) / 4 : ℂ)) *
            (z₂ ^ (b - i) / (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - i) * ((b - i).factorial : ℝ)) : ℂ) *
              Complex.exp (-((Complex.normSq z₂ : ℝ) / 4 : ℂ))) -
            z₁ ^ (b - i) / (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ (b - i) * ((b - i).factorial : ℝ)) : ℂ) *
              Complex.exp (-((Complex.normSq z₁ : ℝ) / 4 : ℂ)) *
            (z₂ ^ i / (Real.sqrt (2 * Real.pi * (2 : ℝ) ^ i * (i.factorial : ℝ)) : ℂ) *
              Complex.exp (-((Complex.normSq z₂ : ℝ) / 4 : ℂ)))) /
            (Real.sqrt 2 : ℂ)) := by
        push_cast
        field_simp [hd_i, hd_bi, hsq2_ne]

private lemma binom_variance_sum (b : ℕ) :
    ∑ i ∈ Finset.range (b + 1), (((b : ℝ) - 2 * (i : ℝ)) ^ 2) * (Nat.choose b i : ℝ) =
      (b : ℝ) * (2 : ℝ) ^ b := by
  induction b with
  | zero => simp
  | succ n ih =>
    have hsplit :
        ∑ i ∈ Finset.range (n + 2), (((n + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) ^ 2 *
          (Nat.choose (n + 1) i : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          ((((n : ℝ) - 2 * (k : ℝ) + 1) ^ 2 + ((n : ℝ) - 2 * (k : ℝ) - 1) ^ 2) *
            (Nat.choose n k : ℝ)) := by
      have hA :
          ∑ i ∈ Finset.range (n + 2),
            (((n + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) ^ 2 * (Nat.choose n i : ℝ) =
          ∑ k ∈ Finset.range (n + 1),
            ((n : ℝ) - 2 * (k : ℝ) + 1) ^ 2 * (Nat.choose n k : ℝ) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
          mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        ring
      have hB :
          ∑ i ∈ Finset.range (n + 2),
            (((n + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) ^ 2 *
              (if 0 < i then (Nat.choose n (i - 1) : ℝ) else 0) =
          ∑ k ∈ Finset.range (n + 1),
            ((n : ℝ) - 2 * (k : ℝ) - 1) ^ 2 * (Nat.choose n k : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel]
        push_cast
        ring
      have hpascal :
          ∀ i, (Nat.choose (n + 1) i : ℝ) =
            (Nat.choose n i : ℝ) + (if 0 < i then (Nat.choose n (i - 1) : ℝ) else 0) := by
        intro i
        cases i with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ,
            Nat.cast_add]
          ring
      calc
        ∑ i ∈ Finset.range (n + 2),
            (((n + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) ^ 2 * (Nat.choose (n + 1) i : ℝ)
          = ∑ i ∈ Finset.range (n + 2),
              (((n + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) ^ 2 * (Nat.choose n i : ℝ) +
            ∑ i ∈ Finset.range (n + 2),
              (((n + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) ^ 2 *
                (if 0 < i then (Nat.choose n (i - 1) : ℝ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hpascal, mul_add]
        _ = ∑ k ∈ Finset.range (n + 1),
              ((n : ℝ) - 2 * (k : ℝ) + 1) ^ 2 * (Nat.choose n k : ℝ) +
            ∑ k ∈ Finset.range (n + 1),
              ((n : ℝ) - 2 * (k : ℝ) - 1) ^ 2 * (Nat.choose n k : ℝ) := by rw [hA, hB]
        _ = ∑ k ∈ Finset.range (n + 1),
              ((((n : ℝ) - 2 * (k : ℝ) + 1) ^ 2 + ((n : ℝ) - 2 * (k : ℝ) - 1) ^ 2) *
                (Nat.choose n k : ℝ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    have hsum_choose : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    have hsimp :
        ∑ k ∈ Finset.range (n + 1),
          ((((n : ℝ) - 2 * (k : ℝ) + 1) ^ 2 + ((n : ℝ) - 2 * (k : ℝ) - 1) ^ 2) *
            (Nat.choose n k : ℝ)) =
        2 * (∑ k ∈ Finset.range (n + 1), ((n : ℝ) - 2 * (k : ℝ)) ^ 2 * (Nat.choose n k : ℝ)) +
        2 * (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsimp, ih, hsum_choose]
    push_cast
    rw [pow_succ]
    ring

private lemma v1PairCoeff_sq_sum (b : ℕ) (hb : 1 ≤ b) :
    ∑ i ∈ Finset.range ((b + 1) / 2), (v1PairCoeff b i (b - i)) ^ 2 = 1 := by
  have hterm : ∀ i ∈ Finset.range (b + 1),
      (((b - i : ℕ) : ℝ) - (i : ℝ)) ^ 2 *
        (((b - 1).factorial : ℝ) / ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ))) =
      ((b : ℝ) - 2 * (i : ℝ)) ^ 2 * (Nat.choose b i : ℝ) / ((b : ℝ) * (2 : ℝ) ^ (b - 1)) := by
    intro i hi
    have hile : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_choose ℝ hile]
    have hbf : (b.factorial : ℝ) = (b : ℝ) * ((b - 1).factorial : ℝ) := by
      cases b with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hsub : ((b - i : ℕ) : ℝ) - (i : ℝ) = (b : ℝ) - 2 * (i : ℝ) := by
      rw [Nat.cast_sub hile]
      ring
    rw [hbf, hsub]
    have hbn : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfbi : ((b - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b - i))
    have h2ne : (2 : ℝ) ^ (b - 1) ≠ 0 := by positivity
    field_simp [hbn, hfi, hfbi, h2ne]
  set g : ℕ → ℝ := fun i =>
    (((b - i : ℕ) : ℝ) - (i : ℝ)) ^ 2 *
      (((b - 1).factorial : ℝ) / ((2 : ℝ) ^ (b - 1) * (i.factorial : ℝ) * ((b - i).factorial : ℝ)))
  have hfull : ∑ i ∈ Finset.range (b + 1), g i = 2 := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, binom_variance_sum]
    have hpow : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (b - 1) := by
      cases b with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    rw [hpow]
    have hbn : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2ne : (2 : ℝ) ^ (b - 1) ≠ 0 := by positivity
    field_simp [hbn, h2ne]
  have hsym : ∑ i ∈ Finset.range (b + 1), g i = 2 * ∑ i ∈ Finset.range ((b + 1) / 2), g i := by
    rw [← Finset.sum_range_add_sum_Ico g (by omega : (b + 1) / 2 ≤ b + 1)]
    have htail : ∑ i ∈ Finset.Ico ((b + 1) / 2) (b + 1), g i =
        ∑ i ∈ Finset.range ((b + 1) / 2), g i := by
      by_cases heven : Even b
      · obtain ⟨m, rfl⟩ := heven
        have hm1 : (m + m + 1) / 2 = m := by omega
        rw [hm1]
        have hmid : g m = 0 := by
          simp only [g]
          have : m + m - m = m := by omega
          rw [this]
          simp
        have hIco : Finset.Ico m (m + m + 1) = insert m (Finset.Ico (m + 1) (m + m + 1)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hIco, Finset.sum_insert (by simp), hmid, zero_add]
        refine Finset.sum_bij (fun i _ => m + m - i) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ h
          simp only [Finset.mem_Ico] at hi₁ hi₂
          omega
        · intro j hj
          refine ⟨m + m - j, ?_, ?_⟩
          · simp only [Finset.mem_range] at hj
            simp only [Finset.mem_Ico]
            omega
          · simp only [Finset.mem_range] at hj
            omega
        · intro i hi
          simp only [Finset.mem_Ico] at hi
          simp only [g]
          have hbb : m + m - (m + m - i) = i := by omega
          rw [hbb]
          ring
      · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp heven
        have hm1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        rw [hm1]
        refine Finset.sum_bij (fun i _ => 2 * m + 1 - i) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ h
          simp only [Finset.mem_Ico] at hi₁ hi₂
          omega
        · intro j hj
          refine ⟨2 * m + 1 - j, ?_, ?_⟩
          · simp only [Finset.mem_range] at hj
            simp only [Finset.mem_Ico]
            omega
          · simp only [Finset.mem_range] at hj
            omega
        · intro i hi
          simp only [Finset.mem_Ico] at hi
          simp only [g]
          have hbb : 2 * m + 1 - (2 * m + 1 - i) = i := by omega
          rw [hbb]
          ring
    rw [htail, two_mul]
  have hhalf : ∑ i ∈ Finset.range ((b + 1) / 2), g i = 1 := by linarith
  convert hhalf using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold v1PairCoeff
  rw [mul_pow, Real.sq_sqrt (by positivity)]

private lemma magTransTwo_v1PairWavefn1 (a z₁ z₂ : ℂ) :
    magTransTwo a (v1PairWavefn 1) z₁ z₂ =
      -(magTrans ((Real.sqrt 2 : ℂ) * a) (fockBargmann 0) ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) *
        fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ))) := by
  unfold magTransTwo magTrans v1PairWavefn
  simp only [Nat.sub_self]
  have hsub1 : (z₁ - a + (z₂ - a)) / (Real.sqrt 2 : ℂ) =
      (z₁ + z₂) / (Real.sqrt 2 : ℂ) - (Real.sqrt 2 : ℂ) * a := by
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hsq2_ne]
    have hsq2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq]; exact hsq2
    ring_nf
    rw [hsq2']
  have hsub2 : (z₁ - a - (z₂ - a)) / (Real.sqrt 2 : ℂ) = (z₁ - z₂) / (Real.sqrt 2 : ℂ) := by
    ring
  rw [hsub1, hsub2]
  have hexp :
      Complex.exp ((z₁ * starRingEnd ℂ a - starRingEnd ℂ z₁ * a) / 4) *
        Complex.exp ((z₂ * starRingEnd ℂ a - starRingEnd ℂ z₂ * a) / 4) =
      Complex.exp (((z₁ + z₂) / (Real.sqrt 2 : ℂ) * starRingEnd ℂ ((Real.sqrt 2 : ℂ) * a) -
        starRingEnd ℂ ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ) * a)) / 4) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [map_mul, map_div₀, map_add, Complex.conj_ofReal]
    have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hsq2_ne]
    ring
  calc
    Complex.exp ((z₁ * starRingEnd ℂ a - starRingEnd ℂ z₁ * a) / 4) *
        (Complex.exp ((z₂ * starRingEnd ℂ a - starRingEnd ℂ z₂ * a) / 4) *
          -(fockBargmann 0 ((z₁ + z₂) / (Real.sqrt 2 : ℂ) - (Real.sqrt 2 : ℂ) * a) *
            fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ))))
      = -(Complex.exp ((z₁ * starRingEnd ℂ a - starRingEnd ℂ z₁ * a) / 4) *
          Complex.exp ((z₂ * starRingEnd ℂ a - starRingEnd ℂ z₂ * a) / 4) *
          fockBargmann 0 ((z₁ + z₂) / (Real.sqrt 2 : ℂ) - (Real.sqrt 2 : ℂ) * a) *
          fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ))) := by ring
    _ = -(Complex.exp (((z₁ + z₂) / (Real.sqrt 2 : ℂ) * starRingEnd ℂ ((Real.sqrt 2 : ℂ) * a) -
            starRingEnd ℂ ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ) * a)) / 4) *
          fockBargmann 0 ((z₁ + z₂) / (Real.sqrt 2 : ℂ) - (Real.sqrt 2 : ℂ) * a) *
          fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ))) := by rw [hexp]

private lemma coherent_resolution_2d (Z W : ℂ) :
    (1 / (Real.pi : ℂ)) *
      (∫ a : ℝ × ℝ,
        coherentState ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) Z *
          starRingEnd ℂ (coherentState ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) W)) =
      bergmanKernel Z W := by
  set c₁ : ℂ := (Z + starRingEnd ℂ W) / (Real.sqrt 2 : ℂ)
  set c₂ : ℂ := Complex.I * (starRingEnd ℂ W - Z) / (Real.sqrt 2 : ℂ)
  set K0 : ℂ := (1 / (2 * Real.pi : ℂ)) *
    Complex.exp (-(((Complex.normSq Z + Complex.normSq W : ℝ) : ℂ) / 4))
  have hpoint : ∀ a : ℝ × ℝ,
      coherentState ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) Z *
        starRingEnd ℂ (coherentState ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) W) =
      K0 * (Complex.exp (-(1 : ℂ) * (a.1 : ℂ) ^ 2 + c₁ * (a.1 : ℂ) + 0) *
        Complex.exp (-(1 : ℂ) * (a.2 : ℂ) ^ 2 + c₂ * (a.2 : ℂ) + 0)) := by
    intro a
    unfold coherentState bergmanKernel
    have hpos : 0 < 2 * Real.pi := by positivity
    have hsq2pi : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hpos.le
    have hpine : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsq2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hstar :
        starRingEnd ℂ
          ((Real.sqrt (2 * Real.pi) : ℂ) *
            ((1 / (2 * Real.pi : ℂ)) *
              Complex.exp (-((((Complex.normSq W +
                Complex.normSq ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) : ℝ) : ℂ) -
                2 * W * starRingEnd ℂ ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ))) / 4)))) =
        (Real.sqrt (2 * Real.pi) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            Complex.exp (starRingEnd ℂ (-((((Complex.normSq W +
              Complex.normSq ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) : ℝ) : ℂ) -
              2 * W * starRingEnd ℂ ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ))) / 4)))) := by
      simp only [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [hstar]
    have hpref :
        (Real.sqrt (2 * Real.pi) : ℂ) * (1 / (2 * Real.pi : ℂ)) *
          ((Real.sqrt (2 * Real.pi) : ℂ) * (1 / (2 * Real.pi : ℂ))) =
        (1 / (2 * Real.pi : ℂ)) := by
      calc
        (Real.sqrt (2 * Real.pi) : ℂ) * (1 / (2 * Real.pi : ℂ)) *
            ((Real.sqrt (2 * Real.pi) : ℂ) * (1 / (2 * Real.pi : ℂ)))
          = ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) *
              (1 / (2 * Real.pi : ℂ)) * (1 / (2 * Real.pi : ℂ)) := by ring
        _ = ((2 * Real.pi : ℝ) : ℂ) * (1 / (2 * Real.pi : ℂ)) * (1 / (2 * Real.pi : ℂ)) := by
            rw [hsq2pi]
        _ = (1 / (2 * Real.pi : ℂ)) := by push_cast; field_simp [hpine]
    calc
      (Real.sqrt (2 * Real.pi) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            Complex.exp (-((((Complex.normSq Z +
              Complex.normSq ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) : ℝ) : ℂ) -
              2 * Z * starRingEnd ℂ ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ))) / 4))) *
        ((Real.sqrt (2 * Real.pi) : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            Complex.exp (starRingEnd ℂ (-((((Complex.normSq W +
              Complex.normSq ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) : ℝ) : ℂ) -
              2 * W * starRingEnd ℂ ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ))) / 4)))))
        = ((Real.sqrt (2 * Real.pi) : ℂ) * (1 / (2 * Real.pi : ℂ)) *
            ((Real.sqrt (2 * Real.pi) : ℂ) * (1 / (2 * Real.pi : ℂ)))) *
          Complex.exp (-((((Complex.normSq Z +
              Complex.normSq ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) : ℝ) : ℂ) -
              2 * Z * starRingEnd ℂ ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ))) / 4) +
            starRingEnd ℂ (-((((Complex.normSq W +
              Complex.normSq ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) : ℝ) : ℂ) -
              2 * W * starRingEnd ℂ ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ))) / 4))) := by
          rw [Complex.exp_add]
          ring
      _ = (1 / (2 * Real.pi : ℂ)) *
          Complex.exp (-(((Complex.normSq Z + Complex.normSq W : ℝ) : ℂ) / 4) +
            ((-(1 : ℂ) * (a.1 : ℂ) ^ 2 + c₁ * (a.1 : ℂ) + 0) +
             (-(1 : ℂ) * (a.2 : ℂ) ^ 2 + c₂ * (a.2 : ℂ) + 0))) := by
          rw [hpref]
          congr 2
          have hns_a : Complex.normSq ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) =
              2 * (a.1 ^ 2 + a.2 ^ 2) := by
            rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
            simp [Complex.normSq_apply]
            ring
          rw [hns_a]
          have hmk : (⟨a.1, a.2⟩ : ℂ) = (a.1 : ℂ) + (a.2 : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          have hmk_conj : starRingEnd ℂ (⟨a.1, a.2⟩ : ℂ) = (a.1 : ℂ) - (a.2 : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          simp only [map_neg, map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_ofReal,
            starRingEnd_self_apply]
          rw [hmk_conj, hmk]
          simp only [c₁, c₂]
          push_cast
          field_simp [hsq2ne]
          have hsq2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq]; exact hsq2
          ring_nf
          rw [hsq2']
          ring
      _ = K0 * (Complex.exp (-(1 : ℂ) * (a.1 : ℂ) ^ 2 + c₁ * (a.1 : ℂ) + 0) *
            Complex.exp (-(1 : ℂ) * (a.2 : ℂ) ^ 2 + c₂ * (a.2 : ℂ) + 0)) := by
          simp only [K0]
          rw [Complex.exp_add, Complex.exp_add]
          ring
  simp_rw [hpoint, integral_const_mul]
  have hint1 : Integrable (fun x : ℝ => Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 + c₁ * (x : ℂ) + 0)) :=
    integrable_cexp_quadratic' (by norm_num : (-(1 : ℂ)).re < 0) c₁ 0
  have hint2 : Integrable (fun y : ℝ => Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2 + c₂ * (y : ℂ) + 0)) :=
    integrable_cexp_quadratic' (by norm_num : (-(1 : ℂ)).re < 0) c₂ 0
  have hint_prod :
      Integrable (fun a : ℝ × ℝ =>
        Complex.exp (-(1 : ℂ) * (a.1 : ℂ) ^ 2 + c₁ * (a.1 : ℂ) + 0) *
        Complex.exp (-(1 : ℂ) * (a.2 : ℂ) ^ 2 + c₂ * (a.2 : ℂ) + 0)) :=
    hint1.mul_prod hint2
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod _ hint_prod]
  simp_rw [integral_const_mul, integral_mul_const]
  rw [integral_cexp_quadratic (by norm_num : (-(1 : ℂ)).re < 0) c₁ 0,
    integral_cexp_quadratic (by norm_num : (-(1 : ℂ)).re < 0) c₂ 0]
  have hpi_pow : ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) := by
    rw [neg_neg, div_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    norm_num
  have hpine : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  calc
    (1 / (Real.pi : ℂ)) * (K0 *
        (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (0 - c₁ ^ 2 / (4 * -(1 : ℂ))) *
        (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (0 - c₂ ^ 2 / (4 * -(1 : ℂ))))))
      = (1 / (Real.pi : ℂ)) *
          (((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / -(-(1 : ℂ))) ^ (1 / 2 : ℂ)) *
          K0 * Complex.exp ((0 - c₁ ^ 2 / (4 * -(1 : ℂ))) + (0 - c₂ ^ 2 / (4 * -(1 : ℂ)))) := by
        rw [Complex.exp_add]
        ring
    _ = K0 * Complex.exp (Z * starRingEnd ℂ W / 2) := by
        rw [hpi_pow, one_div_mul_cancel hpine, one_mul]
        congr 2
        simp only [c₁, c₂]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        field_simp [hsq2ne]
        rw [hI2]
        linear_combination -4 * Z * starRingEnd ℂ W * hsq2
    _ = bergmanKernel Z W := by
        simp only [K0, bergmanKernel]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        ring

private lemma v1PairKernel_resolution (z₁ z₂ w₁ w₂ : ℂ) :
    (1 / (Real.pi : ℂ)) *
      (∫ a : ℝ × ℝ,
        magTransTwo (⟨a.1, a.2⟩ : ℂ) (v1PairWavefn 1) z₁ z₂ *
          starRingEnd ℂ (magTransTwo (⟨a.1, a.2⟩ : ℂ) (v1PairWavefn 1) w₁ w₂)) =
      v1PairKernel z₁ z₂ w₁ w₂ := by
  have hrew : ∀ a : ℝ × ℝ,
      magTransTwo (⟨a.1, a.2⟩ : ℂ) (v1PairWavefn 1) z₁ z₂ *
        starRingEnd ℂ (magTransTwo (⟨a.1, a.2⟩ : ℂ) (v1PairWavefn 1) w₁ w₂) =
      (coherentState ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ)) ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) *
        starRingEnd ℂ (coherentState ((Real.sqrt 2 : ℂ) * (⟨a.1, a.2⟩ : ℂ))
          ((w₁ + w₂) / (Real.sqrt 2 : ℂ)))) *
        (fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) *
          starRingEnd ℂ (fockBargmann 1 ((w₁ - w₂) / (Real.sqrt 2 : ℂ)))) := by
    intro a
    rw [magTransTwo_v1PairWavefn1, magTransTwo_v1PairWavefn1, magTrans_fock0, magTrans_fock0]
    simp only [map_neg, map_mul]
    ring
  simp_rw [hrew, integral_mul_const]
  rw [← mul_assoc, coherent_resolution_2d]
  unfold v1PairKernel
  ring

private lemma v1PairKernel_trans_inv (a z₁ z₂ w₁ w₂ : ℂ) :
    Complex.exp ((z₁ * starRingEnd ℂ a - starRingEnd ℂ z₁ * a +
      z₂ * starRingEnd ℂ a - starRingEnd ℂ z₂ * a) / 4) *
      v1PairKernel (z₁ - a) (z₂ - a) (w₁ - a) (w₂ - a) *
      starRingEnd ℂ (Complex.exp ((w₁ * starRingEnd ℂ a - starRingEnd ℂ w₁ * a +
        w₂ * starRingEnd ℂ a - starRingEnd ℂ w₂ * a) / 4)) =
      v1PairKernel z₁ z₂ w₁ w₂ := by
  unfold v1PairKernel bergmanKernel
  have hrel1 : (z₁ - a - (z₂ - a)) / (Real.sqrt 2 : ℂ) = (z₁ - z₂) / (Real.sqrt 2 : ℂ) := by ring
  have hrel2 : (w₁ - a - (w₂ - a)) / (Real.sqrt 2 : ℂ) = (w₁ - w₂) / (Real.sqrt 2 : ℂ) := by ring
  rw [hrel1, hrel2, ← Complex.exp_conj]
  have hmain :
      Complex.exp ((z₁ * starRingEnd ℂ a - starRingEnd ℂ z₁ * a +
        z₂ * starRingEnd ℂ a - starRingEnd ℂ z₂ * a) / 4) *
      Complex.exp (-((((Complex.normSq ((z₁ - a + (z₂ - a)) / (Real.sqrt 2 : ℂ)) +
        Complex.normSq ((w₁ - a + (w₂ - a)) / (Real.sqrt 2 : ℂ)) : ℝ) : ℂ) -
        2 * ((z₁ - a + (z₂ - a)) / (Real.sqrt 2 : ℂ)) *
          starRingEnd ℂ ((w₁ - a + (w₂ - a)) / (Real.sqrt 2 : ℂ))) / 4)) *
      Complex.exp (starRingEnd ℂ ((w₁ * starRingEnd ℂ a - starRingEnd ℂ w₁ * a +
        w₂ * starRingEnd ℂ a - starRingEnd ℂ w₂ * a) / 4)) =
      Complex.exp (-((((Complex.normSq ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) +
        Complex.normSq ((w₁ + w₂) / (Real.sqrt 2 : ℂ)) : ℝ) : ℂ) -
        2 * ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) *
          starRingEnd ℂ ((w₁ + w₂) / (Real.sqrt 2 : ℂ))) / 4)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hsq2 : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
      rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    have hsq2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsq2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    simp only [map_div₀, map_sub, map_add, map_mul, map_ofNat, Complex.conj_ofReal,
      starRingEnd_self_apply, hsq2]
    apply Complex.ext
    · simp [Complex.normSq_apply]
      have hsq2r : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    · simp [Complex.normSq_apply]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
  calc
    Complex.exp ((z₁ * starRingEnd ℂ a - starRingEnd ℂ z₁ * a +
        z₂ * starRingEnd ℂ a - starRingEnd ℂ z₂ * a) / 4) *
      ((1 / (2 * Real.pi : ℂ)) *
        Complex.exp (-((((Complex.normSq ((z₁ - a + (z₂ - a)) / (Real.sqrt 2 : ℂ)) +
          Complex.normSq ((w₁ - a + (w₂ - a)) / (Real.sqrt 2 : ℂ)) : ℝ) : ℂ) -
          2 * ((z₁ - a + (z₂ - a)) / (Real.sqrt 2 : ℂ)) *
            starRingEnd ℂ ((w₁ - a + (w₂ - a)) / (Real.sqrt 2 : ℂ))) / 4)) *
        fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) *
        starRingEnd ℂ (fockBargmann 1 ((w₁ - w₂) / (Real.sqrt 2 : ℂ)))) *
      Complex.exp (starRingEnd ℂ ((w₁ * starRingEnd ℂ a - starRingEnd ℂ w₁ * a +
        w₂ * starRingEnd ℂ a - starRingEnd ℂ w₂ * a) / 4))
      = (1 / (2 * Real.pi : ℂ)) *
          (Complex.exp ((z₁ * starRingEnd ℂ a - starRingEnd ℂ z₁ * a +
            z₂ * starRingEnd ℂ a - starRingEnd ℂ z₂ * a) / 4) *
          Complex.exp (-((((Complex.normSq ((z₁ - a + (z₂ - a)) / (Real.sqrt 2 : ℂ)) +
            Complex.normSq ((w₁ - a + (w₂ - a)) / (Real.sqrt 2 : ℂ)) : ℝ) : ℂ) -
            2 * ((z₁ - a + (z₂ - a)) / (Real.sqrt 2 : ℂ)) *
              starRingEnd ℂ ((w₁ - a + (w₂ - a)) / (Real.sqrt 2 : ℂ))) / 4)) *
          Complex.exp (starRingEnd ℂ ((w₁ * starRingEnd ℂ a - starRingEnd ℂ w₁ * a +
            w₂ * starRingEnd ℂ a - starRingEnd ℂ w₂ * a) / 4))) *
          fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) *
          starRingEnd ℂ (fockBargmann 1 ((w₁ - w₂) / (Real.sqrt 2 : ℂ))) := by ring
    _ = (1 / (2 * Real.pi : ℂ)) *
          Complex.exp (-((((Complex.normSq ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) +
            Complex.normSq ((w₁ + w₂) / (Real.sqrt 2 : ℂ)) : ℝ) : ℂ) -
            2 * ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) *
              starRingEnd ℂ ((w₁ + w₂) / (Real.sqrt 2 : ℂ))) / 4)) *
          fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ)) *
          starRingEnd ℂ (fockBargmann 1 ((w₁ - w₂) / (Real.sqrt 2 : ℂ))) := by rw [hmain]

private lemma cm_coord_factor (z₁ z₂ : ℂ) :
    z₁.re + z₂.re = Real.sqrt 2 * ((z₁ + z₂) / (Real.sqrt 2 : ℂ)).re ∧
    z₁.im + z₂.im = Real.sqrt 2 * ((z₁ + z₂) / (Real.sqrt 2 : ℂ)).im := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  rw [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im]
  constructor <;> field_simp [hne]

/-- Section 2.1 and Lemma 2.1, as identities of functions and integral kernels: phase, modulus and series of the
kernel `Π(z, w)`, the series of the coherent states, the composition law of the magnetic translations and their action
on coherent states, the expansion of the `V₁` pair functions with coefficients of norm one, the resolution of the pair
kernel by translates of `v₀`, its translation invariance, and the center-of-mass coordinates. -/
theorem sec2_lll_geometry_and_v1_resolution :
    (∀ z w : ℂ,
      bergmanKernel z w =
        (1 / (2 * Real.pi : ℂ)) *
          Complex.exp (-((Complex.normSq (z - w) : ℝ) / 4 : ℂ) -
            (Complex.I / 2) * ((z.re * w.im - z.im * w.re : ℝ) : ℂ))) ∧
    (∀ z w : ℂ, starRingEnd ℂ (bergmanKernel z w) = bergmanKernel w z) ∧
    (∀ z : ℂ, bergmanKernel z z = (1 / (2 * Real.pi : ℂ))) ∧
    (∀ z w : ℂ,
      ‖bergmanKernel z w‖ = (1 / (2 * Real.pi)) * Real.exp (-Complex.normSq (z - w) / 4)) ∧
    (∀ z w : ℂ,
      HasSum (fun j : ℕ => fockBargmann j z * starRingEnd ℂ (fockBargmann j w))
        (bergmanKernel z w)) ∧
    (∀ w z : ℂ,
      HasSum (fun j : ℕ => coherentCoeff w j * fockBargmann j z) (coherentState w z)) ∧
    (∀ (a b z : ℂ) (ψ : ℂ → ℂ),
      magTrans a (magTrans b ψ) z =
        Complex.exp ((Complex.I / 2) * ((a.re * b.im - a.im * b.re : ℝ) : ℂ)) *
          magTrans (a + b) ψ z) ∧
    (∀ a w z : ℂ,
      magTrans a (coherentState w) z =
        Complex.exp ((starRingEnd ℂ a * w - a * starRingEnd ℂ w) / 4) *
          coherentState (w + a) z) ∧
    (∀ a z : ℂ, magTrans a (fockBargmann 0) z = coherentState a z) ∧
    (∀ z₁ z₂ : ℂ,
      Complex.normSq z₁ + Complex.normSq z₂ =
        Complex.normSq ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) +
        Complex.normSq ((z₁ - z₂) / (Real.sqrt 2 : ℂ))) ∧
    (∀ (b : ℕ) (z₁ z₂ : ℂ), 1 ≤ b →
      v1PairWavefn b z₁ z₂ =
        ∑ i ∈ Finset.range ((b + 1) / 2),
          (v1PairCoeff b i (b - i) : ℂ) *
            ((fockBargmann i z₁ * fockBargmann (b - i) z₂ -
              fockBargmann (b - i) z₁ * fockBargmann i z₂) / (Real.sqrt 2 : ℂ))) ∧
    (∀ b : ℕ, 1 ≤ b →
      ∑ i ∈ Finset.range ((b + 1) / 2), (v1PairCoeff b i (b - i)) ^ 2 = 1) ∧
    (∀ a z₁ z₂ : ℂ,
      magTransTwo a (v1PairWavefn 1) z₁ z₂ =
        -(magTrans ((Real.sqrt 2 : ℂ) * a) (fockBargmann 0) ((z₁ + z₂) / (Real.sqrt 2 : ℂ)) *
          fockBargmann 1 ((z₁ - z₂) / (Real.sqrt 2 : ℂ)))) ∧
    (∀ z₁ z₂ w₁ w₂ : ℂ,
      (1 / (Real.pi : ℂ)) *
        (∫ a : ℝ × ℝ,
          magTransTwo (⟨a.1, a.2⟩ : ℂ) (v1PairWavefn 1) z₁ z₂ *
            starRingEnd ℂ (magTransTwo (⟨a.1, a.2⟩ : ℂ) (v1PairWavefn 1) w₁ w₂)) =
        v1PairKernel z₁ z₂ w₁ w₂) ∧
    (∀ a z₁ z₂ w₁ w₂ : ℂ,
      Complex.exp ((z₁ * starRingEnd ℂ a - starRingEnd ℂ z₁ * a +
        z₂ * starRingEnd ℂ a - starRingEnd ℂ z₂ * a) / 4) *
        v1PairKernel (z₁ - a) (z₂ - a) (w₁ - a) (w₂ - a) *
        starRingEnd ℂ (Complex.exp ((w₁ * starRingEnd ℂ a - starRingEnd ℂ w₁ * a +
          w₂ * starRingEnd ℂ a - starRingEnd ℂ w₂ * a) / 4)) =
        v1PairKernel z₁ z₂ w₁ w₂) ∧
    (∀ z₁ z₂ : ℂ,
      z₁.re + z₂.re = Real.sqrt 2 * ((z₁ + z₂) / (Real.sqrt 2 : ℂ)).re ∧
      z₁.im + z₂.im = Real.sqrt 2 * ((z₁ + z₂) / (Real.sqrt 2 : ℂ)).im) :=
  ⟨bergmanKernel_phase_modulus, bergmanKernel_conj, bergmanKernel_diag, bergmanKernel_norm,
    fockBargmann_hasSum_bergman, coherentCoeff_hasSum_coherentState, magTrans_cocycle,
    magTrans_coherentState, magTrans_fock0, normSq_cm_rel, v1PairWavefn_expansion,
    v1PairCoeff_sq_sum, magTransTwo_v1PairWavefn1, v1PairKernel_resolution,
    v1PairKernel_trans_inv, cm_coord_factor⟩

end LaughlinFQHE
