/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.PinSymbol
public import LaughlinFQHE.Plane.SphereDecay
public import LaughlinFQHE.Plane.SphereTail

/-! # Decay of the frame coefficients of the weighted orbitals -/

@[expose] public section

namespace LaughlinFQHE.Plane

open Sphere
open scoped BigOperators ComplexConjugate

/-- `u` is the coherent orbital or the first excited orbital of the sphere. -/
def IsOrbitalPair (q : ℕ) (u : ℂ → ℕ → ℂ) : Prop := u = coherentVec q ∨ u = excitedVec q

/-! ## 1. Elementary bounds on the pinning weights and orbitals -/

/-- The radial chart weight `chartRho z = 1 + |z|² / 2` is at least one. -/
private lemma one_le_chartRho (z : ℂ) : 1 ≤ chartRho z := by
  unfold chartRho
  linarith [sq_nonneg ‖z‖]

/-- Inside the Lambert disk of flux `q`, the squared norm `‖z‖ ^ 2` is strictly less than `2 * q`. -/
private lemma norm_sq_lt_two_mul {q : ℕ} {z : ℂ} (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) :
    ‖z‖ ^ 2 < 2 * (q : ℝ) := by
  have hpos : 0 < Real.sqrt (2 * (q : ℝ)) + ‖z‖ := by linarith [norm_nonneg z]
  have hmul : 0 < (Real.sqrt (2 * (q : ℝ)) - ‖z‖) * (Real.sqrt (2 * (q : ℝ)) + ‖z‖) :=
    mul_pos (sub_pos.mpr hz) hpos
  have hdiff : Real.sqrt (2 * (q : ℝ)) ^ 2 - ‖z‖ ^ 2 =
      (Real.sqrt (2 * (q : ℝ)) - ‖z‖) * (Real.sqrt (2 * (q : ℝ)) + ‖z‖) := by ring
  linarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))]

/-- Inside the Lambert disk of flux `q ≥ 1`, the radial chart weight is at most `2 * q`. -/
private lemma chartRho_le_two_mul {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) : chartRho z ≤ 2 * (q : ℝ) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq : ‖z‖ ^ 2 < 2 * (q : ℝ) := norm_sq_lt_two_mul hz
  unfold chartRho
  linarith

/-- For `j ≤ q` inside the Lambert disk, `(1 + j) / ρ` lies in `[(2 * q)⁻¹, 2 * q]`. -/
private lemma pin_ratio_bounds {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) :
    0 < (1 + (j : ℝ)) / chartRho z ∧
      (2 * (q : ℝ))⁻¹ ≤ (1 + (j : ℝ)) / chartRho z ∧
      (1 + (j : ℝ)) / chartRho z ≤ 2 * (q : ℝ) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hjle : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hj
  have hρ1 : 1 ≤ chartRho z := one_le_chartRho z
  have hρ2 : chartRho z ≤ 2 * (q : ℝ) := chartRho_le_two_mul hq hz
  refine ⟨by positivity, ?_, ?_⟩
  · calc (2 * (q : ℝ))⁻¹ = 1 / (2 * (q : ℝ)) := (one_div _).symm
      _ ≤ 1 / chartRho z := one_div_le_one_div_of_le (by linarith) hρ2
      _ ≤ (1 + (j : ℝ)) / chartRho z :=
          div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
  · calc (1 + (j : ℝ)) / chartRho z ≤ 1 + (j : ℝ) := div_le_self (by positivity) hρ1
      _ ≤ 2 * (q : ℝ) := by linarith

/-- The pinning multiplier `((1 + j) / ρ)^{-s/2}` is bounded by `2 * q` for `j ≤ q` and `|s| ≤ 1`. -/
private lemma abs_pinMult_le {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) {s : ℝ} (hs : |s| ≤ 1) :
    |pinMult s (chartRho z) j| ≤ 2 * (q : ℝ) := by
  obtain ⟨hvpos, hvlo, hvhi⟩ := pin_ratio_bounds hq hj hz
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs' := abs_le.mp hs
  unfold pinMult
  rw [abs_of_nonneg (Real.rpow_nonneg hvpos.le _)]
  rcases le_total 1 ((1 + (j : ℝ)) / chartRho z) with hv1 | hv1
  · calc ((1 + (j : ℝ)) / chartRho z) ^ (-(s / 2))
        ≤ ((1 + (j : ℝ)) / chartRho z) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
      _ = (1 + (j : ℝ)) / chartRho z := Real.rpow_one _
      _ ≤ 2 * (q : ℝ) := hvhi
  · calc ((1 + (j : ℝ)) / chartRho z) ^ (-(s / 2))
        ≤ ((1 + (j : ℝ)) / chartRho z) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hvpos hv1 (by linarith)
      _ = ((1 + (j : ℝ)) / chartRho z)⁻¹ := Real.rpow_neg_one _
      _ ≤ 2 * (q : ℝ) := (inv_le_comm₀ hvpos (by positivity)).mpr hvlo

/-- The logarithm `|log ((1 + j) / ρ)|` is bounded by `2 * q` for `j ≤ q`. -/
private lemma abs_log_ratio_le {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) :
    |Real.log ((1 + (j : ℝ)) / chartRho z)| ≤ 2 * (q : ℝ) := by
  obtain ⟨hvpos, hvlo, hvhi⟩ := pin_ratio_bounds hq hj hz
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [abs_le]
  constructor
  · have hinv : ((1 + (j : ℝ)) / chartRho z)⁻¹ ≤ 2 * (q : ℝ) :=
      (inv_le_comm₀ hvpos (by positivity)).mpr hvlo
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hvpos)
    rw [Real.log_inv] at hlog
    linarith
  · linarith [Real.log_le_sub_one_of_pos hvpos]

/-- The Taylor remainder `|pinCurv ρ j|` is bounded by `2 * q` for `j ≤ q`. -/
private lemma abs_pinCurv_le {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) :
    |pinCurv (chartRho z) j| ≤ 2 * (q : ℝ) := by
  obtain ⟨hvpos, _, hvhi⟩ := pin_ratio_bounds hq hj hz
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog : |Real.log ((1 + (j : ℝ)) / chartRho z)| ≤ 2 * (q : ℝ) := abs_log_ratio_le hq hj hz
  have hsub : |(1 + (j : ℝ)) / chartRho z - 1| ≤ 2 * (q : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  unfold pinCurv
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := abs_sub (Real.log ((1 + (j : ℝ)) / chartRho z)) ((1 + (j : ℝ)) / chartRho z - 1)
  linarith

/-- All four pinning weights are bounded by `(2 * q) ^ 4` for `j ≤ q` and `|s| ≤ 1`. -/
private lemma pin_four_weights_le {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) {s : ℝ} (hs : |s| ≤ 1) :
    |pinMult s (chartRho z) j| ≤ (2 * (q : ℝ)) ^ 4 ∧
    |pinMult s (chartRho z) j * Real.log ((1 + (j : ℝ)) / chartRho z)| ≤ (2 * (q : ℝ)) ^ 4 ∧
    |chartRho z * pinCurv (chartRho z) j * pinMult s (chartRho z) j| ≤ (2 * (q : ℝ)) ^ 4 ∧
    |chartRho z * pinCurv (chartRho z) j * pinMult s (chartRho z) j *
      Real.log ((1 + (j : ℝ)) / chartRho z)| ≤ (2 * (q : ℝ)) ^ 4 := by
  set M : ℝ := 2 * (q : ℝ)
  have hM1 : 1 ≤ M := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp [M]; linarith
  have hρ : |chartRho z| ≤ M := by
    rw [abs_of_nonneg (by linarith [one_le_chartRho z])]
    exact chartRho_le_two_mul hq hz
  have hm : |pinMult s (chartRho z) j| ≤ M := abs_pinMult_le hq hj hz hs
  have hl : |Real.log ((1 + (j : ℝ)) / chartRho z)| ≤ M := abs_log_ratio_le hq hj hz
  have hc : |pinCurv (chartRho z) j| ≤ M := abs_pinCurv_le hq hj hz
  have hM14 : M ≤ M ^ 4 := by
    simpa [pow_one] using pow_le_pow_right₀ hM1 (show 1 ≤ 4 by norm_num)
  have hM24 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (show 2 ≤ 4 by norm_num)
  have hM34 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (show 3 ≤ 4 by norm_num)
  refine ⟨hm.trans hM14, ?_, ?_, ?_⟩
  · calc |pinMult s (chartRho z) j * Real.log ((1 + (j : ℝ)) / chartRho z)|
        = |pinMult s (chartRho z) j| * |Real.log ((1 + (j : ℝ)) / chartRho z)| := abs_mul _ _
      _ ≤ M * M := mul_le_mul hm hl (abs_nonneg _) (by linarith)
      _ = M ^ 2 := (sq M).symm
      _ ≤ M ^ 4 := hM24
  · calc |chartRho z * pinCurv (chartRho z) j * pinMult s (chartRho z) j|
        = |chartRho z| * |pinCurv (chartRho z) j| * |pinMult s (chartRho z) j| := by
          rw [abs_mul, abs_mul]
      _ ≤ M * M * M := mul_le_mul (mul_le_mul hρ hc (abs_nonneg _) (by linarith)) hm
          (abs_nonneg _) (by positivity)
      _ = M ^ 3 := by ring
      _ ≤ M ^ 4 := hM34
  · calc |chartRho z * pinCurv (chartRho z) j * pinMult s (chartRho z) j *
            Real.log ((1 + (j : ℝ)) / chartRho z)|
        = |chartRho z| * |pinCurv (chartRho z) j| * |pinMult s (chartRho z) j| *
            |Real.log ((1 + (j : ℝ)) / chartRho z)| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ M * M * M * M := mul_le_mul
          (mul_le_mul (mul_le_mul hρ hc (abs_nonneg _) (by linarith)) hm
            (abs_nonneg _) (by positivity)) hl (abs_nonneg _) (by positivity)
      _ = M ^ 4 := by ring

/-- Both weights appearing in `pinVec` and `pinVecCurv` are bounded by `4 * q²` for `j ≤ q`. -/
private lemma pin_bessel_weight_le {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) {s : ℝ} (hs : |s| ≤ 1) :
    |pinMult s (chartRho z) j| ≤ 4 * (q : ℝ) ^ 2 ∧
    |pinCurv (chartRho z) j * pinMult s (chartRho z) j| ≤ 4 * (q : ℝ) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hm : |pinMult s (chartRho z) j| ≤ 2 * (q : ℝ) := abs_pinMult_le hq hj hz hs
  have hc : |pinCurv (chartRho z) j| ≤ 2 * (q : ℝ) := abs_pinCurv_le hq hj hz
  refine ⟨by nlinarith, ?_⟩
  calc |pinCurv (chartRho z) j * pinMult s (chartRho z) j|
      = |pinCurv (chartRho z) j| * |pinMult s (chartRho z) j| := abs_mul _ _
    _ ≤ (2 * (q : ℝ)) * (2 * (q : ℝ)) := mul_le_mul hc hm (abs_nonneg _) (by positivity)
    _ = 4 * (q : ℝ) ^ 2 := by ring

/-- `pinVec` is `u` multiplied by the real weight `pinMult`. -/
private lemma pinVec_eq (s : ℝ) (u : ℂ → ℕ → ℂ) (z : ℂ) :
    pinVec s u z = fun j => (pinMult s (chartRho z) j : ℂ) * u z j := by
  funext j
  rfl

/-- `pinVecCurv` is `u` multiplied by the real weight `pinCurv * pinMult`. -/
private lemma pinVecCurv_eq (s : ℝ) (u : ℂ → ℕ → ℂ) (z : ℂ) :
    pinVecCurv s u z =
      fun j => ((pinCurv (chartRho z) j * pinMult s (chartRho z) j : ℝ) : ℂ) * u z j := by
  funext j
  simp [pinVecCurv, pinVec, mul_assoc]

/-- Either orbital of the pair has squared Euclidean norm one on the Lambert disk. -/
private lemma orbitalPair_norm_sq_sum {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) {u : ℂ → ℕ → ℂ} (hu : IsOrbitalPair q u) :
    ∑ j ∈ Finset.range (q + 1), ‖u z j‖ ^ 2 = 1 := by
  have hmem : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [← Fin.sum_univ_eq_sum_range]
  rcases hu with rfl | rfl
  · exact (coherentVec_excitedVec_orthonormal hq hmem).1
  · exact (coherentVec_excitedVec_orthonormal hq hmem).2

/-! ## 2. Frame Bessel inequality and `pin_bessel` -/

/-- Finite sums of complex summable families have the sum of their limits. -/
private lemma pin_hasSum_finset_sum {ι α : Type*} (indices : Finset ι)
    {terms : ι → α → ℂ} {limits : ι → ℂ}
    (hsum : ∀ i ∈ indices, HasSum (terms i) (limits i)) :
    HasSum (fun x => ∑ i ∈ indices, terms i x) (∑ i ∈ indices, limits i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using (hasSum_zero : HasSum (fun _ : α => (0 : ℂ)) 0)
  | @insert a s ha ih =>
    have h1 := hsum a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hsum i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Parseval for two basis orbitals gives the Gram identity for atom coordinates. -/
private lemma pin_atom_gram {η : ℝ → ℝ} (hη : IsCutoff η) (first second : ℕ) :
    HasSum (fun slot : Slot => atomCoeff η slot first * conj (atomCoeff η slot second))
      (if first = second then (1 : ℂ) else 0) := by
  have h := hasSum_frame hη (isLLL_fockBargmann first) (isLLL_fockBargmann second)
  simpa only [coeff_atomFn hη, braket_fockBargmann] using h

/-- The complexification of the squared norm is the conjugate product. -/
private lemma pin_complex_norm_sq (value : ℂ) : ((‖value‖ ^ 2 : ℝ) : ℂ) = conj value * value := by
  have him : (conj value * value).im = 0 := by
    simp [Complex.mul_im]
    ring
  have hre : 0 ≤ (conj value * value).re := by
    have hval : (conj value * value).re = value.re ^ 2 + value.im ^ 2 := by
      simp [Complex.mul_re]
      ring
    rw [hval]
    positivity
  have hw : conj value * value = (((conj value * value).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hnorm : ‖value‖ ^ 2 = (conj value * value).re := by
    calc ‖value‖ ^ 2 = ‖conj value * value‖ := by
          rw [norm_mul, Complex.norm_conj, sq]
      _ = ‖(((conj value * value).re : ℝ) : ℂ)‖ := congr_arg norm hw
      _ = (conj value * value).re := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]
  rw [hnorm]
  exact hw.symm

/-- Expanding a finite coefficient squared norm yields a double Gram sum. -/
private lemma pin_norm_expansion (indices : Finset ℕ) (atoms vector : ℕ → ℂ) :
    ((‖∑ index ∈ indices, conj (atoms index) * vector index‖ ^ 2 : ℝ) : ℂ) =
      ∑ first ∈ indices, ∑ second ∈ indices,
        (atoms first * conj (atoms second)) * (conj (vector first) * vector second) := by
  rw [pin_complex_norm_sq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun first _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun second _ => ?_
  have hconj : conj (conj (atoms first) * vector first) = atoms first * conj (vector first) := by
    simp
  rw [hconj]
  ring

/-- The frame preserves the energy of every finite orbital vector. -/
private lemma pin_hasSum_coeff_sq {η : ℝ → ℝ} (hη : IsCutoff η) (flux : ℕ) (vector : ℕ → ℂ) :
    HasSum (fun slot : Slot => ((‖sphereFrameCoeff η flux vector slot‖ ^ 2 : ℝ) : ℂ))
      ((∑ index ∈ Finset.range (flux + 1), ‖vector index‖ ^ 2 : ℝ) : ℂ) := by
  have hexp : (fun slot : Slot => ((‖sphereFrameCoeff η flux vector slot‖ ^ 2 : ℝ) : ℂ)) =
      fun slot => ∑ first ∈ Finset.range (flux + 1), ∑ second ∈ Finset.range (flux + 1),
        (atomCoeff η slot first * conj (atomCoeff η slot second)) *
          (conj (vector first) * vector second) := by
    funext slot
    exact pin_norm_expansion (Finset.range (flux + 1)) (atomCoeff η slot) vector
  rw [hexp]
  have hsum : HasSum
      (fun slot : Slot => ∑ first ∈ Finset.range (flux + 1), ∑ second ∈ Finset.range (flux + 1),
        (atomCoeff η slot first * conj (atomCoeff η slot second)) *
          (conj (vector first) * vector second))
      (∑ first ∈ Finset.range (flux + 1), ∑ second ∈ Finset.range (flux + 1),
        (if first = second then (1 : ℂ) else 0) * (conj (vector first) * vector second)) := by
    refine pin_hasSum_finset_sum (Finset.range (flux + 1)) fun first _ => ?_
    refine pin_hasSum_finset_sum (Finset.range (flux + 1)) fun second _ => ?_
    exact (pin_atom_gram hη first second).mul_right (conj (vector first) * vector second)
  convert hsum using 1
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun first hfirst => ?_
  rw [pin_complex_norm_sq]
  simp [ite_mul, hfirst]

/-- Restricting the frame energy to finitely many slots does not increase it. -/
private lemma pin_coeff_energy_le {η : ℝ → ℝ} (hη : IsCutoff η) (flux : ℕ)
    (vector : ℕ → ℂ) (slots : Finset Slot) :
    ∑ slot ∈ slots, ‖sphereFrameCoeff η flux vector slot‖ ^ 2 ≤
      ∑ index ∈ Finset.range (flux + 1), ‖vector index‖ ^ 2 := by
  have hre : HasSum (fun slot : Slot => ‖sphereFrameCoeff η flux vector slot‖ ^ 2)
      (∑ index ∈ Finset.range (flux + 1), ‖vector index‖ ^ 2) := by
    simpa [-Complex.ofReal_pow, -Complex.ofReal_sum] using
      Complex.reCLM.hasSum (pin_hasSum_coeff_sq hη flux vector)
  exact sum_le_hasSum slots (fun _ _ => sq_nonneg _) hre

/-- Scaling an orbital by a bounded real weight scales its frame energy by the squared bound. -/
private lemma pin_weighted_bessel {η : ℝ → ℝ} (hη : IsCutoff η) {q : ℕ} (hq : 1 ≤ q)
    {z : ℂ} (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) (σ : Finset Slot) {u : ℂ → ℕ → ℂ}
    (hu : IsOrbitalPair q u) (weight : ℕ → ℝ) {bound : ℝ} (hbound : 0 ≤ bound)
    (hw : ∀ j ≤ q, |weight j| ≤ bound) :
    ∑ x ∈ σ, ‖sphereFrameCoeff η q (fun j => (weight j : ℂ) * u z j) x‖ ^ 2 ≤ bound ^ 2 := by
  refine (pin_coeff_energy_le hη q _ σ).trans ?_
  calc ∑ j ∈ Finset.range (q + 1), ‖(weight j : ℂ) * u z j‖ ^ 2
      ≤ ∑ j ∈ Finset.range (q + 1), bound ^ 2 * ‖u z j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hw j hjle) 2) (sq_nonneg _)
    _ = bound ^ 2 * ∑ j ∈ Finset.range (q + 1), ‖u z j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = bound ^ 2 := by rw [orbitalPair_norm_sq_sum hq hz hu, mul_one]

/-- A bounded real weight gives a uniform bound on each individual frame coefficient. -/
private lemma pin_weighted_coeff_norm_le {η : ℝ → ℝ} (hη : IsCutoff η) {q : ℕ} (hq : 1 ≤ q)
    {z : ℂ} (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) (x : Slot) {u : ℂ → ℕ → ℂ}
    (hu : IsOrbitalPair q u) (weight : ℕ → ℝ) {bound : ℝ} (hbound : 0 ≤ bound)
    (hw : ∀ j ≤ q, |weight j| ≤ bound) :
    ‖sphereFrameCoeff η q (fun j => (weight j : ℂ) * u z j) x‖ ≤ bound := by
  have hsq : ‖sphereFrameCoeff η q (fun j => (weight j : ℂ) * u z j) x‖ ^ 2 ≤ bound ^ 2 := by
    simpa using pin_weighted_bessel hη hq hz {x} hu weight hbound hw
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hbound] at habs

/-- The square sums of the coefficients are bounded by a power of the flux. -/
theorem pin_bessel {η : ℝ → ℝ} (hη : IsCutoff η) : ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧
    ∀ (q : ℕ) (z : ℂ) (σ : Finset Slot) (s : ℝ) (u : ℂ → ℕ → ℂ), 1 ≤ q → ‖z‖ < Real.sqrt (2 * (q : ℝ)) →
      |s| ≤ 1 → IsOrbitalPair q u →
      ∑ x ∈ σ, ‖sphereFrameCoeff η q (pinVec s u z) x‖ ^ 2 ≤ c * (q : ℝ) ^ n ∧
      ∑ x ∈ σ, ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖ ^ 2 ≤ c * (q : ℝ) ^ n := by
  refine ⟨16, 4, by norm_num, fun q z σ s u hq hz hs hu => ?_⟩
  have hsq : (4 * (q : ℝ) ^ 2) ^ 2 = 16 * (q : ℝ) ^ 4 := by ring
  constructor
  · rw [pinVec_eq]
    have hb := pin_weighted_bessel hη hq hz σ hu (pinMult s (chartRho z)) (by positivity)
      fun j hj => (pin_bessel_weight_le hq hj hz hs).1
    simpa only [hsq] using hb
  · rw [pinVecCurv_eq]
    have hb := pin_weighted_bessel hη hq hz σ hu
      (fun j => pinCurv (chartRho z) j * pinMult s (chartRho z) j) (by positivity)
      fun j hj => (pin_bessel_weight_le hq hj hz hs).2
    simpa only [hsq] using hb

/-! ## 3. Northern decay and `north_pin_decay` -/

/-- The norm of a slot center is `√(2 (k² - 1))`. -/
private lemma pin_norm_slot_center (x : Slot) :
    ‖x.center‖ = Real.sqrt (2 * ((x.num : ℝ) ^ 2 - 1)) := by
  rw [Slot.center_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  simp

/-- Adding one inside the square root does not increase the distance between two square roots. -/
private lemma pin_abs_sqrt_one_add_sub_le {m m' : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m') :
    |Real.sqrt (1 + m) - Real.sqrt (1 + m')| ≤ |Real.sqrt m - Real.sqrt m'| := by
  have hpos : 0 < Real.sqrt (1 + m) + Real.sqrt (1 + m') := by
    have ha : 1 ≤ Real.sqrt (1 + m) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + m) := Real.sqrt_le_sqrt (by linarith)
    linarith [Real.sqrt_nonneg (1 + m')]
  have hle_sum : Real.sqrt m + Real.sqrt m' ≤ Real.sqrt (1 + m) + Real.sqrt (1 + m') :=
    add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  have hprod : |Real.sqrt (1 + m) - Real.sqrt (1 + m')| *
      (Real.sqrt (1 + m) + Real.sqrt (1 + m')) =
      |Real.sqrt m - Real.sqrt m'| * (Real.sqrt m + Real.sqrt m') := by
    rw [← abs_of_nonneg hpos.le, ← abs_mul,
      ← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg m')), ← abs_mul]
    congr 1
    have h1 : (Real.sqrt (1 + m) - Real.sqrt (1 + m')) *
        (Real.sqrt (1 + m) + Real.sqrt (1 + m')) = (1 + m) - (1 + m') := by
      calc _ = Real.sqrt (1 + m) ^ 2 - Real.sqrt (1 + m') ^ 2 := by ring
        _ = (1 + m) - (1 + m') := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have h2 : (Real.sqrt m - Real.sqrt m') * (Real.sqrt m + Real.sqrt m') = m - m' := by
      calc _ = Real.sqrt m ^ 2 - Real.sqrt m' ^ 2 := by ring
        _ = m - m' := by rw [Real.sq_sqrt hm, Real.sq_sqrt hm']
    linarith
  have hmul : |Real.sqrt (1 + m) - Real.sqrt (1 + m')| *
      (Real.sqrt (1 + m) + Real.sqrt (1 + m')) ≤
      |Real.sqrt m - Real.sqrt m'| * (Real.sqrt (1 + m) + Real.sqrt (1 + m')) := by
    rw [hprod]
    exact mul_le_mul_of_nonneg_left hle_sum (abs_nonneg _)
  exact le_of_mul_le_mul_right hmul hpos

/-- The radial distance `1 + |√ρ - k|` is bounded by `1 + |z - x.center|`. -/
private lemma pin_one_add_sqrt_rho_sub_num_le (z : ℂ) (x : Slot) :
    1 + |Real.sqrt (chartRho z) - (x.num : ℝ)| ≤ 1 + ‖z - x.center‖ := by
  set m : ℝ := ‖z‖ ^ 2 / 2
  set m' : ℝ := (x.num : ℝ) ^ 2 - 1
  have hm : 0 ≤ m := by positivity
  have hm' : 0 ≤ m' := by
    have h1 : (1 : ℝ) ≤ (x.num : ℝ) := by exact_mod_cast x.one_le_num
    nlinarith
  have hnum : (x.num : ℝ) = Real.sqrt (1 + m') := by
    have h1 : 1 + m' = (x.num : ℝ) ^ 2 := by dsimp [m']; ring
    rw [h1, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hrad : |Real.sqrt m - Real.sqrt m'| ≤ ‖z - x.center‖ := by
    have h2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hmz : Real.sqrt 2 * Real.sqrt m = ‖z‖ := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * m = ‖z‖ ^ 2 by dsimp [m]; ring,
        Real.sqrt_sq (norm_nonneg z)]
    have hmx : Real.sqrt 2 * Real.sqrt m' = ‖x.center‖ := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), pin_norm_slot_center]
    calc |Real.sqrt m - Real.sqrt m'|
        ≤ Real.sqrt 2 * |Real.sqrt m - Real.sqrt m'| := le_mul_of_one_le_left (abs_nonneg _) h2
      _ = |Real.sqrt 2 * Real.sqrt m - Real.sqrt 2 * Real.sqrt m'| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      _ = |‖z‖ - ‖x.center‖| := by rw [hmz, hmx]
      _ ≤ ‖z - x.center‖ := abs_norm_sub_norm_le z x.center
  have hdiff := pin_abs_sqrt_one_add_sub_le hm hm'
  rw [show chartRho z = 1 + m from rfl, hnum]
  linarith

/-- Rewriting a weighted frame coefficient by pulling out the normalization scale `L ^ n`. -/
private lemma pin_sphereFrameCoeff_weighted_eq (η : ℝ → ℝ) (q : ℕ) (u : ℂ → ℕ → ℂ)
    (z : ℂ) (x : Slot) (w : ℕ → ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    sphereFrameCoeff η q (fun j => (w j : ℂ) * u z j) x =
      (((Real.sqrt (x.len : ℝ))⁻¹ * L ^ n : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (q + 1),
          ((window η x.num j * w j / L ^ n : ℝ) : ℂ) *
            Complex.exp (Complex.I * (j * x.angle : ℝ)) * u z j := by
  rw [sphereFrameCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conj_atomCoeff]
  have hLn : (L ^ n : ℝ) ≠ 0 := by positivity
  have hfw : ((L ^ n : ℝ) : ℂ) * ((window η x.num j * w j / L ^ n : ℝ) : ℂ) =
      (window η x.num j : ℂ) * (w j : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hLn]
  calc (((Real.sqrt (x.len : ℝ))⁻¹ : ℝ) : ℂ) *
          ((window η x.num j : ℂ) * Complex.exp (Complex.I * (j * x.angle : ℝ))) *
          ((w j : ℂ) * u z j)
      = (((Real.sqrt (x.len : ℝ))⁻¹ : ℝ) : ℂ) * ((window η x.num j : ℂ) * (w j : ℂ)) *
          (Complex.exp (Complex.I * (j * x.angle : ℝ)) * u z j) := by ring
    _ = (((Real.sqrt (x.len : ℝ))⁻¹ : ℝ) : ℂ) *
          (((L ^ n : ℝ) : ℂ) * ((window η x.num j * w j / L ^ n : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (j * x.angle : ℝ)) * u z j) := by rw [← hfw]
    _ = (((Real.sqrt (x.len : ℝ))⁻¹ * L ^ n : ℝ) : ℂ) *
          (((window η x.num j * w j / L ^ n : ℝ) : ℂ) *
            Complex.exp (Complex.I * (j * x.angle : ℝ)) * u z j) := by
        rw [Complex.ofReal_mul (Real.sqrt (x.len : ℝ))⁻¹ (L ^ n)]
        ring

/-- A weighted orbital whose normalized window product is a symbol decays on northern slots. -/
private lemma pin_coeff_decay_of_symbol {η : ℝ → ℝ} {C : ℕ → ℝ} {n D : ℕ} {S B₀ : ℝ}
    (hB₀ : 0 ≤ B₀)
    (hdec : ∀ (q : ℕ) (z : ℂ) (k : ℕ) (θ : ℝ) (f : ℕ → ℝ),
      1 ≤ q → ‖z‖ < Real.sqrt (2 * (q : ℝ)) → 1 ≤ k → ((k : ℝ) + S) ^ 2 ≤ (q : ℝ) / 2 →
      IsSymbol 2 C k f →
      ‖∑ j ∈ Finset.range (q + 1), (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) *
        coherentVec q z j‖ ≤ B₀ * Real.sqrt k *
          ((1 + ‖z - (Real.sqrt (2 * ((k : ℝ) ^ 2 - 1)) : ℂ) * Complex.exp (Complex.I * θ)‖) ^
            (D + n))⁻¹ ∧
      ‖∑ j ∈ Finset.range (q + 1), (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) *
        excitedVec q z j‖ ≤ B₀ * Real.sqrt k *
          ((1 + ‖z - (Real.sqrt (2 * ((k : ℝ) ^ 2 - 1)) : ℂ) * Complex.exp (Complex.I * θ)‖) ^
            (D + n))⁻¹)
    {q : ℕ} {z : ℂ} {x : Slot} {u : ℂ → ℕ → ℂ} {w : ℕ → ℝ}
    (hq : 1 ≤ q) (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ)))
    (hmargin : ((x.num : ℝ) + S) ^ 2 ≤ (q : ℝ) / 2) (hu : IsOrbitalPair q u)
    (hsym : IsSymbol 2 C x.num (fun j => window η x.num j * w j /
      (1 + |Real.sqrt (chartRho z) - (x.num : ℝ)|) ^ n)) :
    ‖sphereFrameCoeff η q (fun j => (w j : ℂ) * u z j) x‖ ≤
      B₀ * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  set L : ℝ := 1 + |Real.sqrt (chartRho z) - (x.num : ℝ)|
  have hLpos : 0 < L := by positivity
  have hpair : ‖∑ j ∈ Finset.range (q + 1),
      ((window η x.num j * w j / L ^ n : ℝ) : ℂ) *
        Complex.exp (Complex.I * (j * x.angle : ℝ)) * u z j‖ ≤
      B₀ * Real.sqrt x.num * ((1 + ‖z - x.center‖) ^ (D + n))⁻¹ := by
    have hboth := hdec q z x.num x.angle (fun j => window η x.num j * w j / L ^ n)
      hq hz x.one_le_num hmargin hsym
    rw [← Slot.center_eq x] at hboth
    rcases hu with rfl | rfl
    · exact hboth.1
    · exact hboth.2
  have hLle : L ≤ 1 + ‖z - x.center‖ := pin_one_add_sqrt_rho_sub_num_le z x
  have hpow : L ^ n * ((1 + ‖z - x.center‖) ^ (D + n))⁻¹ ≤ ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
    calc L ^ n * ((1 + ‖z - x.center‖) ^ (D + n))⁻¹
        ≤ (1 + ‖z - x.center‖) ^ n * ((1 + ‖z - x.center‖) ^ (D + n))⁻¹ := by gcongr
      _ = ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
          have hd0 : 1 + ‖z - x.center‖ ≠ 0 := by positivity
          field_simp
          rw [pow_add]
          ring
  rw [pin_sphereFrameCoeff_weighted_eq η q u z x w hLpos n, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (Real.sqrt (x.len : ℝ))⁻¹ * L ^ n *
        ‖∑ j ∈ Finset.range (q + 1),
          ((window η x.num j * w j / L ^ n : ℝ) : ℂ) *
            Complex.exp (Complex.I * (j * x.angle : ℝ)) * u z j‖
      ≤ (Real.sqrt (x.len : ℝ))⁻¹ * L ^ n *
          (B₀ * Real.sqrt x.num * ((1 + ‖z - x.center‖) ^ (D + n))⁻¹) := by gcongr
    _ = ((Real.sqrt (x.len : ℝ))⁻¹ * Real.sqrt x.num) * B₀ *
          (L ^ n * ((1 + ‖z - x.center‖) ^ (D + n))⁻¹) := by ring
    _ ≤ 1 * B₀ * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (sqrt_num_le x) hB₀) hpow
          (by positivity) (by positivity)
    _ = B₀ * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by rw [one_mul]

/-- At sufficiently large flux, northern slots satisfy the margin required by symbol decay. -/
private lemma pin_flux_condition {margin : ℝ} (hmargin : 0 ≤ margin)
    {q : ℕ} {x : Slot} (hnorth : 4 * x.num ^ 2 ≤ q)
    (hlarge : 32 * (margin + 1) ^ 2 ≤ (q : ℝ)) :
    ((x.num : ℝ) + margin) ^ 2 ≤ (q : ℝ) / 2 := by
  have hnorthR : 4 * (x.num : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hnorth
  nlinarith [sq_nonneg ((x.num : ℝ) - 2 * margin), sq_nonneg margin]

/-- Bounded flux bounds the distance between a chart point and a northern slot center. -/
private lemma pin_distance_le {q : ℕ} {z : ℂ} {x : Slot} {threshold : ℝ}
    (hq : 1 ≤ q) (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ)))
    (hnorth : 4 * x.num ^ 2 ≤ q) (hflux : (q : ℝ) ≤ threshold) :
    1 + ‖z - x.center‖ ≤ 2 * threshold + 2 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hz_le : ‖z‖ ≤ (q : ℝ) + 1 := by
    have h1 : ‖z‖ ^ 2 < 2 * (q : ℝ) := norm_sq_lt_two_mul hz
    have hsq : ‖z‖ ^ 2 < ((q : ℝ) + 1) ^ 2 := by nlinarith
    have habs := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (norm_nonneg z), abs_of_nonneg (by positivity)] at habs
    exact habs.le
  have hx_le : ‖x.center‖ ≤ (q : ℝ) := by
    rw [pin_norm_slot_center]
    have hnorthR : 4 * (x.num : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hnorth
    have hsq : 2 * ((x.num : ℝ) ^ 2 - 1) ≤ (q : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (2 * ((x.num : ℝ) ^ 2 - 1)) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (q : ℝ) := Real.sqrt_sq (by positivity)
  have htri : ‖z - x.center‖ ≤ ‖z‖ + ‖x.center‖ := norm_sub_le z x.center
  linarith

/-- All four pinning weights decay on northern slots uniformly for all `q ≥ 1` and `|s| ≤ 1`. -/
private lemma north_pin_weights_decay {η : ℝ → ℝ} (hη : IsCutoff η) (D : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (q : ℕ) (z : ℂ) (x : Slot) (s : ℝ) (u : ℂ → ℕ → ℂ),
        1 ≤ q → ‖z‖ < Real.sqrt (2 * (q : ℝ)) → 4 * x.num ^ 2 ≤ q → |s| ≤ 1 →
        IsOrbitalPair q u →
        ‖sphereFrameCoeff η q (fun j => (pinMult s (chartRho z) j : ℂ) * u z j) x‖ ≤
          B * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
        ‖sphereFrameCoeff η q (fun j =>
          ((pinMult s (chartRho z) j * Real.log ((1 + (j : ℝ)) / chartRho z) : ℝ) : ℂ) *
            u z j) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
        ‖sphereFrameCoeff η q (fun j =>
          ((chartRho z * pinCurv (chartRho z) j * pinMult s (chartRho z) j : ℝ) : ℂ) *
            u z j) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
        ‖sphereFrameCoeff η q (fun j =>
          ((chartRho z * pinCurv (chartRho z) j * pinMult s (chartRho z) j *
            Real.log ((1 + (j : ℝ)) / chartRho z) : ℝ) : ℂ) * u z j) x‖ ≤
          B * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  obtain ⟨C, n, hsym⟩ := isSymbol_window_weights hη
  obtain ⟨S, B₀, hS, hB₀, hdec⟩ := sphere_symbol_decay 2 (by norm_num) C (D + n)
  let T : ℝ := 32 * (S + 1) ^ 2
  let B₁ : ℝ := (2 * T) ^ 4 * (2 * T + 2) ^ D
  refine ⟨max B₀ B₁, le_trans hB₀ (le_max_left _ _), fun q z x s u hq hz hnorth hs hu => ?_⟩
  by_cases hlarge : T ≤ (q : ℝ)
  · have hmargin : ((x.num : ℝ) + S) ^ 2 ≤ (q : ℝ) / 2 := pin_flux_condition hS hnorth hlarge
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hsym x.num (chartRho z) s x.one_le_num (one_le_chartRho z) hs
    have hup : B₀ * ((1 + ‖z - x.center‖) ^ D)⁻¹ ≤ max B₀ B₁ * ((1 + ‖z - x.center‖) ^ D)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact ⟨(pin_coeff_decay_of_symbol hB₀ hdec hq hz hmargin hu hs1).trans hup,
      (pin_coeff_decay_of_symbol hB₀ hdec hq hz hmargin hu hs2).trans hup,
      (pin_coeff_decay_of_symbol hB₀ hdec hq hz hmargin hu hs3).trans hup,
      (pin_coeff_decay_of_symbol hB₀ hdec hq hz hmargin hu hs4).trans hup⟩
  · have hsmall : (q : ℝ) ≤ T := le_of_not_ge hlarge
    have hdist : 1 + ‖z - x.center‖ ≤ 2 * T + 2 := pin_distance_le hq hz hnorth hsmall
    have hT0 : 0 ≤ T := by dsimp [T]; positivity
    have hfac : (2 * T) ^ 4 ≤ max B₀ B₁ * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc (2 * T) ^ 4 * (1 + ‖z - x.center‖) ^ D
          ≤ (2 * T) ^ 4 * (2 * T + 2) ^ D := by gcongr
        _ = B₁ := rfl
        _ ≤ max B₀ B₁ := le_max_right _ _
    have hqT : (2 * (q : ℝ)) ^ 4 ≤ (2 * T) ^ 4 := by gcongr
    refine ⟨(pin_weighted_coeff_norm_le hη hq hz x hu _ (by positivity) fun j hj =>
        (pin_four_weights_le hq hj hz hs).1.trans hqT).trans hfac,
      (pin_weighted_coeff_norm_le hη hq hz x hu _ (by positivity) fun j hj =>
        (pin_four_weights_le hq hj hz hs).2.1.trans hqT).trans hfac,
      (pin_weighted_coeff_norm_le hη hq hz x hu _ (by positivity) fun j hj =>
        (pin_four_weights_le hq hj hz hs).2.2.1.trans hqT).trans hfac,
      (pin_weighted_coeff_norm_le hη hq hz x hu _ (by positivity) fun j hj =>
        (pin_four_weights_le hq hj hz hs).2.2.2.trans hqT).trans hfac⟩

/-- Differentiating `s ↦ ((1 + j) / ρ)^{-s/2}` multiplies it by `-½ log ((1 + j) / ρ)`. -/
private lemma hasDerivAt_pinMult {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => pinMult t ρ j)
      (-(1 / 2) * (pinMult s ρ j * Real.log ((1 + (j : ℝ)) / ρ))) s := by
  have hv : 0 < (1 + (j : ℝ)) / ρ := by positivity
  have heq : (fun t : ℝ => pinMult t ρ j) =
      fun t : ℝ => Real.exp (Real.log ((1 + (j : ℝ)) / ρ) * -(t / 2)) := by
    funext t
    exact Real.rpow_def_of_pos hv (-(t / 2))
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ => Real.log ((1 + (j : ℝ)) / ρ) * -(t / 2))
      (Real.log ((1 + (j : ℝ)) / ρ) * -(1 / 2)) s := by
    simpa using ((hasDerivAt_id s).div_const 2).neg.const_mul (Real.log ((1 + (j : ℝ)) / ρ))
  have hexp := hlin.exp
  rw [← Real.rpow_def_of_pos hv (-(s / 2))] at hexp
  convert hexp using 1
  unfold pinMult
  ring

/-- A finite sum of differentiable complex-valued functions differentiates term by term. -/
private lemma pin_hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {f' : ι → ℂ}
    {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℂ)
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    have hfun : (f a + fun r => ∑ i ∈ s, f i r) = fun r => ∑ i ∈ insert a s, f i r := by
      funext r
      rw [Pi.add_apply, Finset.sum_insert ha]
    have hval : f' a + ∑ i ∈ s, f' i = ∑ i ∈ insert a s, f' i := (Finset.sum_insert ha).symm
    rw [hfun, hval] at hadd
    exact hadd

/-- Differentiating the frame coefficient of `pinVec` with respect to `s`. -/
private lemma hasDerivAt_pinVec_coeff (η : ℝ → ℝ) (q : ℕ) (u : ℂ → ℕ → ℂ) (z : ℂ) (x : Slot)
    (s : ℝ) :
    HasDerivAt (fun t => sphereFrameCoeff η q (pinVec t u z) x)
      ((-(1 / 2 : ℝ) : ℂ) * sphereFrameCoeff η q (fun j =>
        ((pinMult s (chartRho z) j * Real.log ((1 + (j : ℝ)) / chartRho z) : ℝ) : ℂ) *
          u z j) x) s := by
  have hρ : 0 < chartRho z := by linarith [one_le_chartRho z]
  have hterm : ∀ j ∈ Finset.range (q + 1),
      HasDerivAt (fun t => conj (atomCoeff η x j) * pinVec t u z j)
        ((-(1 / 2 : ℝ) : ℂ) * (conj (atomCoeff η x j) *
          (((pinMult s (chartRho z) j * Real.log ((1 + (j : ℝ)) / chartRho z) : ℝ) : ℂ) *
            u z j))) s := by
    intro j _
    have h1 := (hasDerivAt_pinMult hρ j s).smul_const (conj (atomCoeff η x j) * u z j)
    have hfun : (fun t => pinMult t (chartRho z) j • (conj (atomCoeff η x j) * u z j)) =
        fun t => conj (atomCoeff η x j) * pinVec t u z j := by
      funext t
      rw [Complex.real_smul, pinVec]
      ring
    rw [hfun] at h1
    convert h1 using 1
    rw [Complex.real_smul]
    push_cast
    ring
  have hsum := pin_hasDerivAt_finset_sum (Finset.range (q + 1)) hterm
  simpa only [sphereFrameCoeff, Finset.mul_sum] using hsum

/-- Differentiating `ρ` times the frame coefficient of `pinVecCurv` with respect to `s`. -/
private lemma hasDerivAt_pinVecCurv_coeff (η : ℝ → ℝ) (q : ℕ) (u : ℂ → ℕ → ℂ) (z : ℂ)
    (x : Slot) (s : ℝ) :
    HasDerivAt (fun t => (chartRho z : ℂ) * sphereFrameCoeff η q (pinVecCurv t u z) x)
      ((-(1 / 2 : ℝ) : ℂ) * sphereFrameCoeff η q (fun j =>
        ((chartRho z * pinCurv (chartRho z) j * pinMult s (chartRho z) j *
          Real.log ((1 + (j : ℝ)) / chartRho z) : ℝ) : ℂ) * u z j) x) s := by
  have hρ : 0 < chartRho z := by linarith [one_le_chartRho z]
  have hterm : ∀ j ∈ Finset.range (q + 1),
      HasDerivAt (fun t => (chartRho z : ℂ) * (conj (atomCoeff η x j) * pinVecCurv t u z j))
        ((-(1 / 2 : ℝ) : ℂ) * (conj (atomCoeff η x j) *
          (((chartRho z * pinCurv (chartRho z) j * pinMult s (chartRho z) j *
            Real.log ((1 + (j : ℝ)) / chartRho z) : ℝ) : ℂ) * u z j))) s := by
    intro j _
    let coeff : ℂ := (chartRho z : ℂ) * (pinCurv (chartRho z) j : ℂ) *
      (conj (atomCoeff η x j) * u z j)
    have h1 := (hasDerivAt_pinMult hρ j s).smul_const coeff
    have hfun : (fun t => pinMult t (chartRho z) j • coeff) =
        fun t => (chartRho z : ℂ) * (conj (atomCoeff η x j) * pinVecCurv t u z j) := by
      funext t
      dsimp [coeff]
      rw [pinVecCurv, pinVec]
      ring
    rw [hfun] at h1
    convert h1 using 1
    dsimp [coeff]
    push_cast
    ring
  have hsum := pin_hasDerivAt_finset_sum (Finset.range (q + 1)) hterm
  simpa only [sphereFrameCoeff, Finset.mul_sum] using hsum

/-- A uniform derivative bound on `[-1, 1]` yields a Lipschitz bound on `[-1, 1]`. -/
private lemma pin_lipschitz_on_Icc {f f' : ℝ → ℂ} {C s s' : ℝ}
    (hf : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hbound : ∀ t, |t| ≤ 1 → ‖f' t‖ ≤ C)
    (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) :
    ‖f s - f s'‖ ≤ |s - s'| * C := by
  have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound t (abs_le.mpr ht))
    (abs_le.mp hs') (abs_le.mp hs)
  simpa [Real.norm_eq_abs, mul_comm] using hmv

/-- Pulling `chartRho z` inside the frame coefficient of `pinVecCurv`. -/
private lemma rho_mul_pinVecCurv_coeff (η : ℝ → ℝ) (q : ℕ) (u : ℂ → ℕ → ℂ) (z : ℂ)
    (x : Slot) (s : ℝ) :
    (chartRho z : ℂ) * sphereFrameCoeff η q (pinVecCurv s u z) x =
      sphereFrameCoeff η q (fun j =>
        ((chartRho z * pinCurv (chartRho z) j * pinMult s (chartRho z) j : ℝ) : ℂ) * u z j) x := by
  simp only [sphereFrameCoeff, Finset.mul_sum, pinVecCurv, pinVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **Decay on the northern slots,** uniformly in the flux and in `s, s' ∈ [-1, 1]`: for the weighted orbitals, for
their differences in `s`, and with a gain of a factor `1/ρ` for the orbitals times the Taylor remainder. -/
theorem north_pin_decay {η : ℝ → ℝ} (hη : IsCutoff η) (D : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (q : ℕ) (z : ℂ) (x : Slot) (s s' : ℝ) (u : ℂ → ℕ → ℂ), 1 ≤ q → ‖z‖ < Real.sqrt (2 * (q : ℝ)) →
      4 * x.num ^ 2 ≤ q → |s| ≤ 1 → |s'| ≤ 1 → IsOrbitalPair q u →
      ‖sphereFrameCoeff η q (pinVec s u z) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
      ‖sphereFrameCoeff η q (pinVec s u z) x - sphereFrameCoeff η q (pinVec s' u z) x‖ ≤
        |s - s'| * (B * ((1 + ‖z - x.center‖) ^ D)⁻¹) ∧
      chartRho z * ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
      chartRho z * ‖sphereFrameCoeff η q (pinVecCurv s u z) x -
        sphereFrameCoeff η q (pinVecCurv s' u z) x‖ ≤
        |s - s'| * (B * ((1 + ‖z - x.center‖) ^ D)⁻¹) := by
  obtain ⟨B, hB, hmain⟩ := north_pin_weights_decay hη D
  refine ⟨B, hB, fun q z x s s' u hq hz hnorth hs hs' hu => ?_⟩
  have hρ : 0 < chartRho z := by linarith [one_le_chartRho z]
  have h1 : ‖sphereFrameCoeff η q (pinVec s u z) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ :=
    (hmain q z x s u hq hz hnorth hs hu).1
  have h2 : ‖sphereFrameCoeff η q (pinVec s u z) x - sphereFrameCoeff η q (pinVec s' u z) x‖ ≤
      |s - s'| * (B * ((1 + ‖z - x.center‖) ^ D)⁻¹) := by
    refine pin_lipschitz_on_Icc (fun t _ => hasDerivAt_pinVec_coeff η q u z x t)
      (fun t ht => ?_) hs hs'
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hb := (hmain q z x t u hq hz hnorth ht hu).2.1
    linarith [norm_nonneg (sphereFrameCoeff η q (fun j =>
      ((pinMult t (chartRho z) j * Real.log ((1 + (j : ℝ)) / chartRho z) : ℝ) : ℂ) * u z j) x)]
  have h3 : chartRho z * ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖ ≤
      B * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
    have hnorm : chartRho z * ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖ =
        ‖(chartRho z : ℂ) * sphereFrameCoeff η q (pinVecCurv s u z) x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    rw [hnorm, rho_mul_pinVecCurv_coeff]
    exact (hmain q z x s u hq hz hnorth hs hu).2.2.1
  have h4 : chartRho z * ‖sphereFrameCoeff η q (pinVecCurv s u z) x -
        sphereFrameCoeff η q (pinVecCurv s' u z) x‖ ≤
      |s - s'| * (B * ((1 + ‖z - x.center‖) ^ D)⁻¹) := by
    have hnorm : chartRho z * ‖sphereFrameCoeff η q (pinVecCurv s u z) x -
          sphereFrameCoeff η q (pinVecCurv s' u z) x‖ =
        ‖(chartRho z : ℂ) * sphereFrameCoeff η q (pinVecCurv s u z) x -
          (chartRho z : ℂ) * sphereFrameCoeff η q (pinVecCurv s' u z) x‖ := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    rw [hnorm]
    refine pin_lipschitz_on_Icc (fun t _ => hasDerivAt_pinVecCurv_coeff η q u z x t)
      (fun t ht => ?_) hs hs'
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hb := (hmain q z x t u hq hz hnorth ht hu).2.2.2
    linarith [norm_nonneg (sphereFrameCoeff η q (fun j =>
      ((chartRho z * pinCurv (chartRho z) j * pinMult t (chartRho z) j *
        Real.log ((1 + (j : ℝ)) / chartRho z) : ℝ) : ℂ) * u z j) x)]
  exact ⟨h1, h2, h3, h4⟩

/-! ## 4. Southern tail and `pin_tail` -/

/-- At large flux, a southern window vanishes below orbital index `flux / 8`. -/
private lemma pin_window_low_eq_zero {η : ℝ → ℝ} (hη : IsCutoff η) {flux index : ℕ}
    (hlarge : 256 ≤ flux) {slot : Slot} (hsouth : flux < 4 * slot.num ^ 2)
    (hindex : index < flux / 8) : window η slot.num index = 0 := by
  by_contra hne
  obtain ⟨C, hC⟩ := isSymbol_window hη
  have hsupp := (hC slot.num slot.one_le_num).supp index hne
  have hnum : 9 ≤ slot.num := by
    by_contra h
    have h8 : slot.num ≤ 8 := by omega
    have hsq8 : slot.num ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left h8 2
    omega
  have hnumR : (9 : ℝ) ≤ (slot.num : ℝ) := by exact_mod_cast hnum
  have hlow : (slot.num : ℝ) - 2 ≤ Real.sqrt (1 + (index : ℝ)) := by
    linarith [(abs_le.mp hsupp).1]
  have hsq : ((slot.num : ℝ) - 2) ^ 2 ≤ 1 + (index : ℝ) := by
    calc ((slot.num : ℝ) - 2) ^ 2 ≤ Real.sqrt (1 + (index : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hlow 2
      _ = 1 + (index : ℝ) := Real.sq_sqrt (by positivity)
  have hidx : 8 * (1 + (index : ℝ)) ≤ (flux : ℝ) := by
    have hnat : 8 * (1 + index) ≤ flux := by omega
    have hcast : ((8 * (1 + index) : ℕ) : ℝ) ≤ (flux : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have hsouthR : (flux : ℝ) < 4 * (slot.num : ℝ) ^ 2 := by exact_mod_cast hsouth
  have hquad : 0 ≤ ((slot.num : ℝ) - 9) * ((slot.num : ℝ) + 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Southern frame energy is bounded by the energy of the high orbital coordinates. -/
private lemma pin_southern_energy_le {η : ℝ → ℝ} (hη : IsCutoff η) {flux : ℕ}
    (hlarge : 256 ≤ flux) (vector : ℕ → ℂ) (slots : Finset Slot)
    (hsouth : ∀ slot ∈ slots, flux < 4 * slot.num ^ 2) :
    ∑ slot ∈ slots, ‖sphereFrameCoeff η flux vector slot‖ ^ 2 ≤
      ∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
        ‖vector index‖ ^ 2 := by
  let tailVec : ℕ → ℂ := fun index => if flux / 8 ≤ index then vector index else 0
  have heq : ∑ slot ∈ slots, ‖sphereFrameCoeff η flux vector slot‖ ^ 2 =
      ∑ slot ∈ slots, ‖sphereFrameCoeff η flux tailVec slot‖ ^ 2 := by
    refine Finset.sum_congr rfl fun slot hslot => ?_
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : flux / 8 ≤ j
    · simp [tailVec, hj]
    · have hlt : j < flux / 8 := Nat.lt_of_not_ge hj
      have hwin := pin_window_low_eq_zero hη hlarge (hsouth slot hslot) hlt
      simp [conj_atomCoeff, hwin, tailVec, hj]
  rw [heq]
  refine (pin_coeff_energy_le hη flux tailVec slots).trans_eq ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : flux / 8 ≤ j <;> simp [tailVec, hj]

/-- The squared norm of a power of a real square root in `ℂ`. -/
private lemma pin_norm_sqrt_pow_sq {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ‖(Real.sqrt r : ℂ) ^ m‖ ^ 2 = r ^ m := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r),
    ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr]

/-- The squared norm of a power of the conjugate chart coordinate. -/
private lemma pin_norm_conj_div_sqrt_pow_sq (q m : ℕ) (z : ℂ) :
    ‖(conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ m‖ ^ 2 = (‖z‖ ^ 2 / (2 * (q : ℝ))) ^ m := by
  rw [norm_pow, ← pow_mul, mul_comm m 2, pow_mul, norm_div, div_pow, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

/-- The squared norm of the chart coordinate `z / √(2q)`. -/
private lemma pin_norm_div_sqrt_sq (q : ℕ) (z : ℂ) :
    ‖z / (Real.sqrt (2 * (q : ℝ)) : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / (2 * (q : ℝ)) := by
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

/-- The squared coherent coordinate is its binomial probability weight. -/
private lemma pin_coherent_norm_sq (q : ℕ) (z : ℂ) (j : ℕ)
    (hprob : ‖z‖ ^ 2 / (2 * (q : ℝ)) ≤ 1) :
    ‖coherentVec q z j‖ ^ 2 =
      (‖z‖ ^ 2 / (2 * (q : ℝ))) ^ j * (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (q - j) *
        (q.choose j : ℝ) := by
  unfold coherentVec
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 / (2 * (q : ℝ)) := by linarith
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm (q - j) 2, pow_mul, Real.sq_sqrt h1,
    pin_norm_conj_div_sqrt_pow_sq]
  ring

/-- The binomial theorem bounds the coherent exponential moment at base two. -/
private lemma pin_coherent_moment {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : ‖z‖ ^ 2 ≤ (q : ℝ) / 16) :
    ∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖coherentVec q z j‖ ^ 2 ≤
      (33 / 32 : ℝ) ^ q := by
  set p : ℝ := ‖z‖ ^ 2 / (2 * (q : ℝ))
  have hp0 : 0 ≤ p := by positivity
  have hp32 : p ≤ 1 / 32 := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    dsimp [p]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsum : ∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖coherentVec q z j‖ ^ 2 =
      (2 * p + (1 - p)) ^ q := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pin_coherent_norm_sq q z j (by linarith), mul_pow]
    ring
  rw [hsum]
  exact pow_le_pow_left₀ (by linarith) (by linarith) q

/-- Pascal's balance identity for consecutive binomial coefficients. -/
private lemma pin_choose_balance (n k : ℕ) :
    (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
      by_cases h : k + 1 ≤ n
      · have h1 := ih k
        have h2 := ih (k + 1)
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        calc (k + 1 + 1) * (n.choose (k + 1) + n.choose (k + 1 + 1))
            = (k + 1) * n.choose (k + 1) + n.choose (k + 1) +
                (k + 1 + 1) * n.choose (k + 1 + 1) := by ring
          _ = (n - k) * n.choose k + n.choose (k + 1) +
                (n - (k + 1)) * n.choose (k + 1) := by rw [h1, h2]
          _ = (n - k) * n.choose k + ((n - (k + 1)) + 1) * n.choose (k + 1) := by ring
          _ = (n - k) * n.choose k + (n - k) * n.choose (k + 1) := by rw [← hsub2]
          _ = (n - k) * (n.choose k + n.choose (k + 1)) := by ring
      · have hlt1 : n < k + 1 := by omega
        have hlt2 : n < k + 1 + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
        have hzero : n + 1 - (k + 1) = 0 := by omega
        simp [hzero]

/-- The first term of the excited coordinate is bounded by `q` times the shifted coherent square. -/
private lemma pin_excited_term1_bound {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q) {z : ℂ}
    (hprob : ‖z‖ ^ 2 / (2 * (q : ℝ)) ≤ 1) :
    (q.choose j : ℝ) / (q : ℝ) *
      ‖(j : ℂ) * (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j + 1) *
        (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (j - 1)‖ ^ 2 ≤
      (q : ℝ) * ‖coherentVec q z (j - 1)‖ ^ 2 := by
  cases j with
  | zero => simp; positivity
  | succ i =>
    set p : ℝ := ‖z‖ ^ 2 / (2 * (q : ℝ))
    have hp1 : 0 ≤ 1 - p := by linarith
    have hsub : q - (i + 1) + 1 = q - i := by omega
    rw [hsub, Nat.add_sub_cancel, pin_coherent_norm_sq q z i hprob]
    have hnorm : ‖((i + 1 : ℕ) : ℂ) * (Real.sqrt (1 - p) : ℂ) ^ (q - i) *
        (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ i‖ ^ 2 =
        ((i + 1 : ℕ) : ℝ) ^ 2 * (1 - p) ^ (q - i) * p ^ i := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow, ← Complex.ofReal_natCast,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, pin_norm_sqrt_pow_sq hp1,
        pin_norm_conj_div_sqrt_pow_sq]
    rw [hnorm]
    have hbal : ((i + 1 : ℕ) : ℝ) * (q.choose (i + 1) : ℝ) =
        ((q - i : ℕ) : ℝ) * (q.choose i : ℝ) := by exact_mod_cast pin_choose_balance q i
    have hlhs : (q.choose (i + 1) : ℝ) / (q : ℝ) *
        (((i + 1 : ℕ) : ℝ) ^ 2 * (1 - p) ^ (q - i) * p ^ i) =
        (((i + 1 : ℕ) : ℝ) * ((q - i : ℕ) : ℝ) / (q : ℝ)) *
          (p ^ i * (1 - p) ^ (q - i) * (q.choose i : ℝ)) := by
      calc (q.choose (i + 1) : ℝ) / (q : ℝ) *
            (((i + 1 : ℕ) : ℝ) ^ 2 * (1 - p) ^ (q - i) * p ^ i)
          = (((i + 1 : ℕ) : ℝ) * (q.choose (i + 1) : ℝ)) *
              (((i + 1 : ℕ) : ℝ) * (1 - p) ^ (q - i) * p ^ i / (q : ℝ)) := by ring
        _ = (((q - i : ℕ) : ℝ) * (q.choose i : ℝ)) *
              (((i + 1 : ℕ) : ℝ) * (1 - p) ^ (q - i) * p ^ i / (q : ℝ)) := by rw [hbal]
        _ = (((i + 1 : ℕ) : ℝ) * ((q - i : ℕ) : ℝ) / (q : ℝ)) *
              (p ^ i * (1 - p) ^ (q - i) * (q.choose i : ℝ)) := by ring
    rw [hlhs]
    have hfac : ((i + 1 : ℕ) : ℝ) * ((q - i : ℕ) : ℝ) / (q : ℝ) ≤ (q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hiq : ((i + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hj
      have hsubq : ((q - i : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q i
      nlinarith
    exact mul_le_mul_of_nonneg_right hfac (by positivity)

/-- The second term of the excited coordinate is bounded by `q` times the coherent square. -/
private lemma pin_excited_term2_bound {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q) {z : ℂ}
    (hprob : ‖z‖ ^ 2 / (2 * (q : ℝ)) ≤ 1 / 2) :
    (q.choose j : ℝ) / (q : ℝ) *
      ‖((q : ℂ) - (j : ℂ)) * (z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) *
        (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j - 1) *
        (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ j‖ ^ 2 ≤
      (q : ℝ) * ‖coherentVec q z j‖ ^ 2 := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp; positivity
  · set p : ℝ := ‖z‖ ^ 2 / (2 * (q : ℝ))
    have hp1 : 0 ≤ 1 - p := by linarith
    have hple : p ≤ 1 - p := by linarith
    have hdiff : ‖(q : ℂ) - (j : ℂ)‖ ^ 2 = ((q : ℝ) - (j : ℝ)) ^ 2 := by
      rw [← Complex.ofReal_natCast q, ← Complex.ofReal_natCast j, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm : ‖((q : ℂ) - (j : ℂ)) * (z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) *
        (Real.sqrt (1 - p) : ℂ) ^ (q - j - 1) *
        (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ j‖ ^ 2 =
        ((q : ℝ) - (j : ℝ)) ^ 2 * p * (1 - p) ^ (q - j - 1) * p ^ j := by
      rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, hdiff,
        pin_norm_div_sqrt_sq, pin_norm_sqrt_pow_sq hp1, pin_norm_conj_div_sqrt_pow_sq]
    have hpow : p * (1 - p) ^ (q - j - 1) ≤ (1 - p) ^ (q - j) := by
      calc p * (1 - p) ^ (q - j - 1) ≤ (1 - p) * (1 - p) ^ (q - j - 1) :=
            mul_le_mul_of_nonneg_right hple (by positivity)
        _ = (1 - p) ^ (q - j - 1 + 1) := (pow_succ' (1 - p) (q - j - 1)).symm
        _ = (1 - p) ^ (q - j) := by congr 1; omega
    have hfac : ((q : ℝ) - (j : ℝ)) ^ 2 / (q : ℝ) ≤ (q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hjq : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hj
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    rw [hnorm, pin_coherent_norm_sq q z j (by linarith)]
    calc (q.choose j : ℝ) / (q : ℝ) *
          (((q : ℝ) - (j : ℝ)) ^ 2 * p * (1 - p) ^ (q - j - 1) * p ^ j)
        = (((q : ℝ) - (j : ℝ)) ^ 2 / (q : ℝ)) *
            (p ^ j * (p * (1 - p) ^ (q - j - 1)) * (q.choose j : ℝ)) := by ring
      _ ≤ (q : ℝ) * (p ^ j * (1 - p) ^ (q - j) * (q.choose j : ℝ)) := by
          exact mul_le_mul hfac
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity))
            (by positivity) (by positivity)

/-- Each excited coordinate is controlled by two neighboring coherent coordinates. -/
private lemma pin_excited_coordinate_bound {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ q) {z : ℂ}
    (hprob : ‖z‖ ^ 2 / (2 * (q : ℝ)) ≤ 1 / 2) :
    ‖excitedVec q z j‖ ^ 2 ≤
      2 * (q : ℝ) * (‖coherentVec q z (j - 1)‖ ^ 2 + ‖coherentVec q z j‖ ^ 2) := by
  unfold excitedVec
  set c : ℂ := (Real.sqrt ((q.choose j : ℝ) / (q : ℝ)) : ℂ)
  set t1 : ℂ := (j : ℂ) * (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j + 1) *
    (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (j - 1)
  set t2 : ℂ := ((q : ℂ) - (j : ℂ)) * (z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) *
    (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j - 1) *
    (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ j
  have hc : ‖c‖ ^ 2 = (q.choose j : ℝ) / (q : ℝ) := by
    dsimp [c]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have hsub : ‖t1 - t2‖ ^ 2 ≤ 2 * (‖t1‖ ^ 2 + ‖t2‖ ^ 2) := by
    have htri : ‖t1 - t2‖ ≤ ‖t1‖ + ‖t2‖ := norm_sub_le t1 t2
    nlinarith [sq_nonneg (‖t1‖ - ‖t2‖), norm_nonneg (t1 - t2), norm_nonneg t1, norm_nonneg t2]
  have h1 := pin_excited_term1_bound hq hj (by linarith : ‖z‖ ^ 2 / (2 * (q : ℝ)) ≤ 1)
  have h2 := pin_excited_term2_bound hq hj hprob
  rw [norm_mul, mul_pow, hc]
  calc (q.choose j : ℝ) / (q : ℝ) * ‖t1 - t2‖ ^ 2
      ≤ (q.choose j : ℝ) / (q : ℝ) * (2 * (‖t1‖ ^ 2 + ‖t2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 2 * ((q.choose j : ℝ) / (q : ℝ) * ‖t1‖ ^ 2 + (q.choose j : ℝ) / (q : ℝ) * ‖t2‖ ^ 2) := by
        ring
    _ ≤ 2 * ((q : ℝ) * ‖coherentVec q z (j - 1)‖ ^ 2 + (q : ℝ) * ‖coherentVec q z j‖ ^ 2) := by
        linarith
    _ = 2 * (q : ℝ) * (‖coherentVec q z (j - 1)‖ ^ 2 + ‖coherentVec q z j‖ ^ 2) := by ring

/-- Shifting a nonnegative sequence by natural predecessor costs at most a factor of three. -/
private lemma pin_shift_moment (flux : ℕ) (weight : ℕ → ℝ) (hnonneg : ∀ j, 0 ≤ weight j) :
    ∑ j ∈ Finset.range (flux + 1), (2 : ℝ) ^ j * weight (j - 1) ≤
      3 * ∑ j ∈ Finset.range (flux + 1), (2 : ℝ) ^ j * weight j := by
  rw [Finset.sum_range_succ']
  have h0 : (2 : ℝ) ^ 0 * weight (0 - 1) ≤
      ∑ j ∈ Finset.range (flux + 1), (2 : ℝ) ^ j * weight j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (hnonneg j))
      (Finset.mem_range.mpr (Nat.zero_lt_succ flux))
  have htail : ∑ i ∈ Finset.range flux, (2 : ℝ) ^ (i + 1) * weight ((i + 1) - 1) ≤
      2 * ∑ j ∈ Finset.range (flux + 1), (2 : ℝ) ^ j * weight j := by
    have heq : ∑ i ∈ Finset.range flux, (2 : ℝ) ^ (i + 1) * weight ((i + 1) - 1) =
        2 * ∑ i ∈ Finset.range flux, (2 : ℝ) ^ i * weight i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_cancel, pow_succ']
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ flux))
        fun i _ _ => mul_nonneg (by positivity) (hnonneg i)) (by norm_num)
  linarith

/-- Both rotated orbitals satisfy the common base-two exponential moment bound near the north pole. -/
private lemma pin_orbitalPair_moment {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : ‖z‖ ^ 2 ≤ (q : ℝ) / 16) {u : ℂ → ℕ → ℂ} (hu : IsOrbitalPair q u) :
    ∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖u z j‖ ^ 2 ≤
      8 * (q : ℝ) * (33 / 32 : ℝ) ^ q := by
  have hcoh := pin_coherent_moment hq hz
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rcases hu with rfl | rfl
  · calc ∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖coherentVec q z j‖ ^ 2
        ≤ (33 / 32 : ℝ) ^ q := hcoh
      _ ≤ 8 * (q : ℝ) * (33 / 32 : ℝ) ^ q :=
          le_mul_of_one_le_left (by positivity) (by linarith)
  · have hprob : ‖z‖ ^ 2 / (2 * (q : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hshift := pin_shift_moment q (fun j => ‖coherentVec q z j‖ ^ 2) (fun _ => sq_nonneg _)
    calc ∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖excitedVec q z j‖ ^ 2
        ≤ ∑ j ∈ Finset.range (q + 1),
            (2 : ℝ) ^ j * (2 * (q : ℝ) *
              (‖coherentVec q z (j - 1)‖ ^ 2 + ‖coherentVec q z j‖ ^ 2)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_left (pin_excited_coordinate_bound hq hjle hprob)
            (by positivity)
      _ = 2 * (q : ℝ) * ((∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖coherentVec q z (j - 1)‖ ^ 2) +
            (∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖coherentVec q z j‖ ^ 2)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * (q : ℝ) * (4 * ∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖coherentVec q z j‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * (q : ℝ) * ∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖coherentVec q z j‖ ^ 2 := by
          ring
      _ ≤ 8 * (q : ℝ) * (33 / 32 : ℝ) ^ q := mul_le_mul_of_nonneg_left hcoh (by positivity)

/-- The exponential moment at base two controls the energy above orbital index `flux / 8`. -/
private lemma pin_weighted_energy (flux : ℕ) (weight : ℕ → ℝ) (hnonneg : ∀ j, 0 ≤ weight j) :
    (2 : ℝ) ^ (flux / 8) *
        ∑ j ∈ (Finset.range (flux + 1)).filter (fun j => flux / 8 ≤ j), weight j ≤
      ∑ j ∈ Finset.range (flux + 1), (2 : ℝ) ^ j * weight j := by
  rw [Finset.mul_sum]
  calc ∑ j ∈ (Finset.range (flux + 1)).filter (fun j => flux / 8 ≤ j),
          (2 : ℝ) ^ (flux / 8) * weight j
      ≤ ∑ j ∈ (Finset.range (flux + 1)).filter (fun j => flux / 8 ≤ j),
          (2 : ℝ) ^ j * weight j := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hj).2) (hnonneg j)
    _ ≤ ∑ j ∈ Finset.range (flux + 1), (2 : ℝ) ^ j * weight j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
          mul_nonneg (by positivity) (hnonneg j)

/-- Grouping the flux into blocks of eight extracts a decaying geometric factor. -/
private lemma pin_geometric_factor (flux : ℕ) :
    (33 / 32 : ℝ) ^ flux ≤ 2 * ((3 / 4 : ℝ) ^ (flux / 8) * (2 : ℝ) ^ (flux / 8)) := by
  have hmod : flux % 8 ≤ 7 := by omega
  have hsplit : flux = 8 * (flux / 8) + flux % 8 := (Nat.div_add_mod flux 8).symm
  have hrem : (33 / 32 : ℝ) ^ (flux % 8) ≤ 2 := by
    calc (33 / 32 : ℝ) ^ (flux % 8) ≤ (33 / 32 : ℝ) ^ 7 :=
          pow_le_pow_right₀ (by norm_num) hmod
      _ ≤ 2 := by norm_num
  have hblk : (33 / 32 : ℝ) ^ 8 ≤ 3 / 2 := by norm_num
  calc (33 / 32 : ℝ) ^ flux
      = ((33 / 32 : ℝ) ^ 8) ^ (flux / 8) * (33 / 32 : ℝ) ^ (flux % 8) := by
        conv_lhs => rw [hsplit]
        rw [pow_add, pow_mul]
    _ ≤ (3 / 2 : ℝ) ^ (flux / 8) * 2 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) hblk _) hrem (by positivity) (by positivity)
    _ = 2 * ((3 / 4 : ℝ) ^ (flux / 8) * (2 : ℝ) ^ (flux / 8)) := by
        rw [← mul_pow, show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num, mul_comm]

/-- Every monomial times the decaying exponential is uniformly bounded on `[0, ∞)`. -/
private lemma pin_monomial_exp_le (degree : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ degree * Real.exp (-x) ≤ (degree : ℝ) ^ degree := by
  cases degree with
  | zero =>
    simp only [pow_zero, one_mul]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  | succ d =>
    have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have h1 : x / ((d + 1 : ℕ) : ℝ) ≤ Real.exp (x / ((d + 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (x / ((d + 1 : ℕ) : ℝ))]
    have h2 : (x / ((d + 1 : ℕ) : ℝ)) ^ (d + 1) ≤ Real.exp x := by
      calc (x / ((d + 1 : ℕ) : ℝ)) ^ (d + 1)
          ≤ Real.exp (x / ((d + 1 : ℕ) : ℝ)) ^ (d + 1) := pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp (((d + 1 : ℕ) : ℝ) * (x / ((d + 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp x := by rw [mul_div_cancel₀ x hd.ne']
    have h3 : x ^ (d + 1) ≤ ((d + 1 : ℕ) : ℝ) ^ (d + 1) * Real.exp x := by
      have hrewrite : x ^ (d + 1) =
          ((d + 1 : ℕ) : ℝ) ^ (d + 1) * (x / ((d + 1 : ℕ) : ℝ)) ^ (d + 1) := by
        rw [div_pow, mul_div_cancel₀ _ (by positivity)]
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc x ^ (d + 1) * Real.exp (-x)
        ≤ (((d + 1 : ℕ) : ℝ) ^ (d + 1) * Real.exp x) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = ((d + 1 : ℕ) : ℝ) ^ (d + 1) * (Real.exp x * Real.exp (-x)) := by ring
      _ = ((d + 1 : ℕ) : ℝ) ^ (d + 1) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Every power of the flux is uniformly dominated by the blockwise geometric decay. -/
private lemma pin_polynomial_geometric (degree : ℕ) {flux : ℕ} (hlarge : 256 ≤ flux) :
    (flux : ℝ) ^ degree * (3 / 4 : ℝ) ^ (flux / 8) ≤
      (36 : ℝ) ^ degree * (degree : ℝ) ^ degree := by
  have hq : (flux : ℝ) ≤ 36 * (((flux / 8 : ℕ) : ℝ) / 4) := by
    have hnat : flux ≤ 9 * (flux / 8) := by omega
    have hR : (flux : ℝ) ≤ 9 * ((flux / 8 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hge : (3 / 4 : ℝ) ^ (flux / 8) ≤ Real.exp (-(((flux / 8 : ℕ) : ℝ) / 4)) := by
    have hbase : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    calc (3 / 4 : ℝ) ^ (flux / 8)
        ≤ Real.exp (-(1 / 4 : ℝ)) ^ (flux / 8) := pow_le_pow_left₀ (by norm_num) hbase _
      _ = Real.exp (((flux / 8 : ℕ) : ℝ) * -(1 / 4 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(((flux / 8 : ℕ) : ℝ) / 4)) := by congr 1; ring
  calc (flux : ℝ) ^ degree * (3 / 4 : ℝ) ^ (flux / 8)
      ≤ (36 * (((flux / 8 : ℕ) : ℝ) / 4)) ^ degree *
          Real.exp (-(((flux / 8 : ℕ) : ℝ) / 4)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hq _) hge (by positivity) (by positivity)
    _ = (36 : ℝ) ^ degree * ((((flux / 8 : ℕ) : ℝ) / 4) ^ degree *
          Real.exp (-(((flux / 8 : ℕ) : ℝ) / 4))) := by rw [mul_pow]; ring
    _ ≤ (36 : ℝ) ^ degree * (degree : ℝ) ^ degree :=
        mul_le_mul_of_nonneg_left (pin_monomial_exp_le degree (by positivity)) (by positivity)

/-- For large flux near the north pole, high orbital coordinates decay faster than any `q^{-order}`. -/
private lemma pin_high_coord_tail (order : ℕ) {q : ℕ} (hlarge : 256 ≤ q) {z : ℂ}
    (hz : ‖z‖ ^ 2 ≤ (q : ℝ) / 16) {u : ℂ → ℕ → ℂ} (hu : IsOrbitalPair q u) :
    ∑ j ∈ (Finset.range (q + 1)).filter (fun j => q / 8 ≤ j), ‖u z j‖ ^ 2 ≤
      (16 * (36 : ℝ) ^ (order + 1) * ((order + 1 : ℕ) : ℝ) ^ (order + 1)) *
        ((q : ℝ) ^ order)⁻¹ := by
  have hq1 : 1 ≤ q := by omega
  have hmom := pin_orbitalPair_moment hq1 hz hu
  have hwe := pin_weighted_energy q (fun j => ‖u z j‖ ^ 2) (fun _ => sq_nonneg _)
  have hgf := pin_geometric_factor q
  have hgeo : ∑ j ∈ (Finset.range (q + 1)).filter (fun j => q / 8 ≤ j), ‖u z j‖ ^ 2 ≤
      16 * (q : ℝ) * (3 / 4 : ℝ) ^ (q / 8) := by
    have hmul : (2 : ℝ) ^ (q / 8) *
        ∑ j ∈ (Finset.range (q + 1)).filter (fun j => q / 8 ≤ j), ‖u z j‖ ^ 2 ≤
        (2 : ℝ) ^ (q / 8) * (16 * (q : ℝ) * (3 / 4 : ℝ) ^ (q / 8)) := by
      calc (2 : ℝ) ^ (q / 8) *
            ∑ j ∈ (Finset.range (q + 1)).filter (fun j => q / 8 ≤ j), ‖u z j‖ ^ 2
          ≤ ∑ j ∈ Finset.range (q + 1), (2 : ℝ) ^ j * ‖u z j‖ ^ 2 := hwe
        _ ≤ 8 * (q : ℝ) * (33 / 32 : ℝ) ^ q := hmom
        _ ≤ 8 * (q : ℝ) * (2 * ((3 / 4 : ℝ) ^ (q / 8) * (2 : ℝ) ^ (q / 8))) :=
            mul_le_mul_of_nonneg_left hgf (by positivity)
        _ = (2 : ℝ) ^ (q / 8) * (16 * (q : ℝ) * (3 / 4 : ℝ) ^ (q / 8)) := by ring
    exact le_of_mul_le_mul_left hmul (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (∑ j ∈ (Finset.range (q + 1)).filter (fun j => q / 8 ≤ j), ‖u z j‖ ^ 2) * (q : ℝ) ^ order
      ≤ (16 * (q : ℝ) * (3 / 4 : ℝ) ^ (q / 8)) * (q : ℝ) ^ order :=
        mul_le_mul_of_nonneg_right hgeo (by positivity)
    _ = 16 * ((q : ℝ) ^ (order + 1) * (3 / 4 : ℝ) ^ (q / 8)) := by rw [pow_succ]; ring
    _ ≤ 16 * ((36 : ℝ) ^ (order + 1) * ((order + 1 : ℕ) : ℝ) ^ (order + 1)) :=
        mul_le_mul_of_nonneg_left (pin_polynomial_geometric (order + 1) hlarge) (by norm_num)
    _ = 16 * (36 : ℝ) ^ (order + 1) * ((order + 1 : ℕ) : ℝ) ^ (order + 1) := by ring

/-- Points in the smaller chart disk `|z|² ≤ q / 16` lie strictly inside the Lambert disk. -/
private lemma pin_norm_lt_sqrt_two_mul {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : ‖z‖ ^ 2 ≤ (q : ℝ) / 16) : ‖z‖ < Real.sqrt (2 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsq : ‖z‖ ^ 2 < Real.sqrt (2 * (q : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have habs := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg z), abs_of_nonneg (Real.sqrt_nonneg _)] at habs

/-- At flux `q ≥ 256`, any weight bounded by `4 * q²` gives `O(q^{-k})` southern tail energy. -/
private lemma pin_weighted_tail_large_q {η : ℝ → ℝ} (hη : IsCutoff η) (k : ℕ) {q : ℕ}
    (hlarge : 256 ≤ q) {z : ℂ} (hz : ‖z‖ ^ 2 ≤ (q : ℝ) / 16) (σ : Finset Slot)
    {u : ℂ → ℕ → ℂ} (hu : IsOrbitalPair q u) (hsouth : ∀ x ∈ σ, q < 4 * x.num ^ 2)
    (weight : ℕ → ℝ) (hw : ∀ j ≤ q, |weight j| ≤ 4 * (q : ℝ) ^ 2) :
    ∑ x ∈ σ, ‖sphereFrameCoeff η q (fun j => (weight j : ℂ) * u z j) x‖ ^ 2 ≤
      (256 * (36 : ℝ) ^ (k + 5) * ((k + 5 : ℕ) : ℝ) ^ (k + 5)) * ((q : ℝ) ^ k)⁻¹ := by
  have h1 := pin_southern_energy_le hη hlarge (fun j => (weight j : ℂ) * u z j) σ hsouth
  have h2 : ∑ j ∈ (Finset.range (q + 1)).filter (fun j => q / 8 ≤ j),
      ‖(weight j : ℂ) * u z j‖ ^ 2 ≤
      16 * (q : ℝ) ^ 4 * ∑ j ∈ (Finset.range (q + 1)).filter (fun j => q / 8 ≤ j),
        ‖u z j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have hsq : |weight j| ^ 2 ≤ 16 * (q : ℝ) ^ 4 := by
      calc |weight j| ^ 2 ≤ (4 * (q : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hw j hjle) 2
        _ = 16 * (q : ℝ) ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have h3 := pin_high_coord_tail (k + 4) hlarge hz hu
  have hpow : (q : ℝ) ^ 4 * ((q : ℝ) ^ (k + 4))⁻¹ = ((q : ℝ) ^ k)⁻¹ := by
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    field_simp
    rw [pow_add]
    ring
  calc ∑ x ∈ σ, ‖sphereFrameCoeff η q (fun j => (weight j : ℂ) * u z j) x‖ ^ 2
      ≤ 16 * (q : ℝ) ^ 4 *
          ∑ j ∈ (Finset.range (q + 1)).filter (fun j => q / 8 ≤ j), ‖u z j‖ ^ 2 := h1.trans h2
    _ ≤ 16 * (q : ℝ) ^ 4 *
          ((16 * (36 : ℝ) ^ (k + 5) * ((k + 5 : ℕ) : ℝ) ^ (k + 5)) * ((q : ℝ) ^ (k + 4))⁻¹) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (256 * (36 : ℝ) ^ (k + 5) * ((k + 5 : ℕ) : ℝ) ^ (k + 5)) *
          ((q : ℝ) ^ 4 * ((q : ℝ) ^ (k + 4))⁻¹) := by ring
    _ = (256 * (36 : ℝ) ^ (k + 5) * ((k + 5 : ℕ) : ℝ) ^ (k + 5)) * ((q : ℝ) ^ k)⁻¹ := by
        rw [hpow]

/-- Near the north pole the slots outside the northern region carry a weight smaller than every power of
`1/q`. -/
theorem pin_tail {η : ℝ → ℝ} (hη : IsCutoff η) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) (z : ℂ) (σ : Finset Slot) (s : ℝ) (u : ℂ → ℕ → ℂ), 1 ≤ q → ‖z‖ ^ 2 ≤ (q : ℝ) / 16 →
      |s| ≤ 1 → IsOrbitalPair q u → (∀ x ∈ σ, q < 4 * x.num ^ 2) →
      ∑ x ∈ σ, ‖sphereFrameCoeff η q (pinVec s u z) x‖ ^ 2 ≤ C * ((q : ℝ) ^ k)⁻¹ ∧
      ∑ x ∈ σ, ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖ ^ 2 ≤ C * ((q : ℝ) ^ k)⁻¹ := by
  let C₁ : ℝ := 256 * (36 : ℝ) ^ (k + 5) * ((k + 5 : ℕ) : ℝ) ^ (k + 5)
  let C₂ : ℝ := 16 * (256 : ℝ) ^ (k + 4)
  refine ⟨max C₁ C₂, le_trans (by positivity : (0 : ℝ) ≤ C₁) (le_max_left _ _),
    fun q z σ s u hq hz hs hu hsouth => ?_⟩
  have hzdisk : ‖z‖ < Real.sqrt (2 * (q : ℝ)) := pin_norm_lt_sqrt_two_mul hq hz
  by_cases hlarge : 256 ≤ q
  · have hup : C₁ * ((q : ℝ) ^ k)⁻¹ ≤ max C₁ C₂ * ((q : ℝ) ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    constructor
    · exact (pin_weighted_tail_large_q hη k hlarge hz σ hu hsouth (pinMult s (chartRho z))
        fun j hj => (pin_bessel_weight_le hq hj hzdisk hs).1).trans hup
    · rw [pinVecCurv_eq]
      exact (pin_weighted_tail_large_q hη k hlarge hz σ hu hsouth
        (fun j => pinCurv (chartRho z) j * pinMult s (chartRho z) j)
        fun j hj => (pin_bessel_weight_le hq hj hzdisk hs).2).trans hup
  · have hqle : (q : ℝ) ≤ 256 := by exact_mod_cast (show q ≤ 256 by omega)
    have hfac : (4 * (q : ℝ) ^ 2) ^ 2 ≤ max C₁ C₂ * ((q : ℝ) ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc (4 * (q : ℝ) ^ 2) ^ 2 * (q : ℝ) ^ k = 16 * (q : ℝ) ^ (k + 4) := by rw [pow_add]; ring
        _ ≤ 16 * (256 : ℝ) ^ (k + 4) := by gcongr
        _ = C₂ := rfl
        _ ≤ max C₁ C₂ := le_max_right _ _
    constructor
    · exact (pin_weighted_bessel hη hq hzdisk σ hu (pinMult s (chartRho z)) (by positivity)
        fun j hj => (pin_bessel_weight_le hq hj hzdisk hs).1).trans hfac
    · rw [pinVecCurv_eq]
      exact (pin_weighted_bessel hη hq hzdisk σ hu
        (fun j => pinCurv (chartRho z) j * pinMult s (chartRho z) j) (by positivity)
        fun j hj => (pin_bessel_weight_le hq hj hzdisk hs).2).trans hfac

end LaughlinFQHE.Plane
