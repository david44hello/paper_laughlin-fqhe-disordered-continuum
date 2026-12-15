/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core

/-!
# Section 5.1--5.2 Analytic Engine: Shift Dilation and Isometry Algebra

Proves `sec5_shift_dilation_and_isometry_algebra` unconditionally from Lean's standard axioms:
1. Lemma 5.1: Binomial ratio `C(q - 1, j) / C(q, j + 1) = (j + 1) / q` (Eq. (5.2)) and maximal
   `L_z` eigenvalue identity;
2. Lemma 5.2(1): Exact `O(R^{-2})` shift-to-magnetic-translation coherent-state bound (Eq. (5.3));
3. Lemma 5.2(2): Exact finite-dimensional isometric dilation, auxiliary cancellation, and
   skew-adjoint block matrix exponential `exp(G(J)) (0 ⊕ f) = J f ⊕ 0`.
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators

/-! ## Parts 1 & 2: Binomial Ratio and Maximal `L_z` Eigenvalue (Lemma 5.1) -/

private lemma choose_ratio_shift (q j : ℕ) (hq : 1 ≤ q) (hj : j ≤ q - 1) :
    ((Nat.choose (q - 1) j : ℝ) / (Nat.choose q (j + 1) : ℝ)) = ((j : ℝ) + 1) / (q : ℝ) := by
  have hj1 : j + 1 ≤ q := by omega
  have hsub : q - (j + 1) = q - 1 - j := by omega
  have hf1 : Nat.choose (q - 1) j * j.factorial * (q - 1 - j).factorial = (q - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial hj
  have hf2 : Nat.choose q (j + 1) * (j + 1).factorial * (q - 1 - j).factorial = q.factorial := by
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial hj1
  have hqf : q.factorial = q * (q - 1).factorial := by
    cases q with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hjf : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
  have hreal : (q : ℝ) * (Nat.choose (q - 1) j : ℝ) =
      (Nat.choose q (j + 1) : ℝ) * ((j : ℝ) + 1) := by
    have hr1 : (Nat.choose (q - 1) j : ℝ) * (j.factorial : ℝ) * ((q - 1 - j).factorial : ℝ) =
        ((q - 1).factorial : ℝ) := by exact_mod_cast hf1
    have hr2 : (Nat.choose q (j + 1) : ℝ) * (((j : ℝ) + 1) * (j.factorial : ℝ)) *
        ((q - 1 - j).factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
      rw [hqf, hjf] at hf2
      have hcast : ((Nat.choose q (j + 1) * ((j + 1) * j.factorial) * (q - 1 - j).factorial : ℕ) : ℝ) =
          ((q * (q - 1).factorial : ℕ) : ℝ) := by exact_mod_cast hf2
      push_cast at hcast
      exact hcast
    have hne1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hne2 : ((q - 1 - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod : ((q : ℝ) * (Nat.choose (q - 1) j : ℝ) -
        (Nat.choose q (j + 1) : ℝ) * ((j : ℝ) + 1)) *
        ((j.factorial : ℝ) * ((q - 1 - j).factorial : ℝ)) = 0 := by
      linear_combination (q : ℝ) * hr1 - hr2
    have hzero := (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hne1 hne2)
    linarith
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (Nat.choose q (j + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hj1))
  rw [div_eq_div_iff hch_ne hq_ne]
  linarith

private lemma max_Lz_eigenvalue (N r : ℕ) (hN : 2 ≤ N) :
    (3 : ℝ) * ((N * (N - 1) / 2 : ℕ) : ℝ) + (r : ℝ) * (N : ℝ) =
      (3 / 2 : ℝ) * (N : ℝ) * ((N : ℝ) - 1) + (r : ℝ) * (N : ℝ) := by
  have hdvd : 2 ∣ N * (N - 1) := by
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (N - 1), ?_⟩
      rw [hk]; ring
    · have hsub : N - 1 = 2 * k := by omega
      refine ⟨N * k, ?_⟩
      rw [hsub]; ring
  have hcast_div : ((N * (N - 1) / 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_div hdvd (by norm_num)]
    norm_num
  rw [hcast_div, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  ring

/-! ## Part 3: `O(R^{-2})` Shift-to-Magnetic-Translation Bound (Lemma 5.2(1)) -/

private lemma hasSum_poisson_descFactorial (μ : ℝ) (m : ℕ) :
    HasSum (fun j : ℕ => (Nat.descFactorial j m : ℝ) * poissonWeight μ j) (μ ^ m) := by
  have h0 : HasSum (poissonWeight μ) 1 := by
    have hexp : HasSum (fun j : ℕ => μ ^ j / (j.factorial : ℝ)) (Real.exp μ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp μ
    have hmul := hexp.mul_right (Real.exp (-μ))
    have h1 : Real.exp μ * Real.exp (-μ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1] at hmul
    exact hmul
  have hshift : HasSum (fun k : ℕ => μ ^ m * poissonWeight μ k) (μ ^ m) := by
    simpa using h0.mul_left (μ ^ m)
  rw [← hasSum_nat_add_iff' m]
  have hhead : ∑ j ∈ Finset.range m, (Nat.descFactorial j m : ℝ) * poissonWeight μ j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j < m := Finset.mem_range.mp hj
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
  rw [hhead, sub_zero]
  refine hshift.congr_fun (fun k => ?_)
  unfold poissonWeight
  have hfac : ((k + m).factorial : ℝ) = ((k + m).descFactorial m : ℝ) * (k.factorial : ℝ) := by
    have hnat : (k + m).descFactorial m * k.factorial = (k + m).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ k + m by omega)
      have h2 := Nat.descFactorial_eq_factorial_mul_choose (k + m) m
      have hsub : k + m - m = k := by omega
      rw [hsub] at h1
      nlinarith
    exact_mod_cast hnat.symm
  have hfac_ne : ((k + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [pow_add, hfac]
  have hdesc_ne : ((k + m).descFactorial m : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hfac
    exact hfac_ne hfac
  field_simp [hk_ne, hdesc_ne]

private lemma poisson_centered_moments (μ : ℝ) :
    HasSum (poissonWeight μ) 1 ∧
    HasSum (fun j : ℕ => ((j : ℝ) - μ) ^ 2 * poissonWeight μ j) μ ∧
    HasSum (fun j : ℕ => ((j : ℝ) - μ) ^ 4 * poissonWeight μ j) (3 * μ ^ 2 + μ) := by
  have h0 := hasSum_poisson_descFactorial μ 0
  have h1 := hasSum_poisson_descFactorial μ 1
  have h2 := hasSum_poisson_descFactorial μ 2
  have h3 := hasSum_poisson_descFactorial μ 3
  have h4 := hasSum_poisson_descFactorial μ 4
  have hd0 : ∀ j : ℕ, (Nat.descFactorial j 0 : ℝ) = 1 := fun _ => by simp
  have hd1 : ∀ j : ℕ, (Nat.descFactorial j 1 : ℝ) = (j : ℝ) := fun _ => by simp
  have hd2 : ∀ j : ℕ, (Nat.descFactorial j 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
    intro j
    cases j with
    | zero => simp
    | succ n =>
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel]
      push_cast; ring
  have hd3 : ∀ j : ℕ, (Nat.descFactorial j 3 : ℝ) =
      (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) := by
    intro j
    rcases j with _ | _ | n
    · simp
    · simp
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
      have h1' : n + 2 - 1 = n + 1 := by omega
      have h2' : n + 2 - 2 = n := by omega
      rw [h1', h2']
      push_cast; ring
  have hd4 : ∀ j : ℕ, (Nat.descFactorial j 4 : ℝ) =
      (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) * ((j : ℝ) - 3) := by
    intro j
    rcases j with _ | _ | _ | n
    · simp
    · simp
    · simp
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
      have h1' : n + 3 - 1 = n + 2 := by omega
      have h2' : n + 3 - 2 = n + 1 := by omega
      have h3' : n + 3 - 3 = n := by omega
      rw [h1', h2', h3']
      push_cast; ring
  simp_rw [hd0, one_mul, pow_zero] at h0
  simp_rw [hd1, pow_one] at h1
  simp_rw [hd2] at h2
  simp_rw [hd3] at h3
  simp_rw [hd4] at h4
  refine ⟨h0, ?_, ?_⟩
  · have hcomb := (h2.add (h1.mul_left (1 - 2 * μ))).add (h0.mul_left (μ ^ 2))
    have hval : μ ^ 2 + (1 - 2 * μ) * μ + μ ^ 2 * 1 = μ := by ring
    rw [hval] at hcomb
    exact hcomb.congr_fun (fun j => by ring)
  · have hcomb :=
      (((h4.add (h3.mul_left (6 - 4 * μ))).add
        (h2.mul_left (7 - 12 * μ + 6 * μ ^ 2))).add
        (h1.mul_left (1 - 4 * μ + 6 * μ ^ 2 - 4 * μ ^ 3))).add
        (h0.mul_left (μ ^ 4))
    have hval : μ ^ 4 + (6 - 4 * μ) * μ ^ 3 + (7 - 12 * μ + 6 * μ ^ 2) * μ ^ 2 +
        (1 - 4 * μ + 6 * μ ^ 2 - 4 * μ ^ 3) * μ + μ ^ 4 * 1 = 3 * μ ^ 2 + μ := by ring
    rw [hval] at hcomb
    exact hcomb.congr_fun (fun j => by ring)

private lemma norm_coherentCoeff_sq (w : ℂ) (j : ℕ) :
    ‖coherentCoeff w j‖ ^ 2 = poissonWeight (Complex.normSq w / 2) j := by
  unfold coherentCoeff poissonWeight
  rw [norm_mul, norm_div, norm_pow, norm_div, Complex.norm_conj,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, mul_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have hpow' : ((‖w‖ / Real.sqrt 2) ^ j) ^ 2 = (Complex.normSq w / 2) ^ j := by
    rw [← pow_mul, mul_comm j 2, pow_mul, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.normSq_eq_norm_sq]
  have hexp : Real.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)).re ^ 2 =
      Real.exp (-(Complex.normSq w / 2)) := by
    have hre : (-((Complex.normSq w : ℝ) / 4 : ℂ)).re = -(Complex.normSq w / 4) := by simp
    rw [hre, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hpow', hexp]

private lemma norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ j : ℕ, ‖a ^ j - b ^ j‖ ≤ (j : ℝ) * ‖a - b‖
  | 0 => by simp
  | j + 1 => by
    have hsplit : a ^ (j + 1) - b ^ (j + 1) = (a - b) * a ^ j + b * (a ^ j - b ^ j) := by
      rw [pow_succ, pow_succ]; ring
    rw [hsplit]
    have h1 : ‖(a - b) * a ^ j‖ ≤ ‖a - b‖ := by
      rw [norm_mul, norm_pow]
      have haj : ‖a‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg a) ha
      nlinarith [norm_nonneg (a - b)]
    have h2 : ‖b * (a ^ j - b ^ j)‖ ≤ (j : ℝ) * ‖a - b‖ := by
      rw [norm_mul]
      have ih := norm_pow_sub_pow_le ha hb j
      calc
        ‖b‖ * ‖a ^ j - b ^ j‖ ≤ 1 * ((j : ℝ) * ‖a - b‖) :=
          mul_le_mul hb ih (norm_nonneg _) zero_le_one
        _ = (j : ℝ) * ‖a - b‖ := one_mul _
    calc
      ‖(a - b) * a ^ j + b * (a ^ j - b ^ j)‖
        ≤ ‖(a - b) * a ^ j‖ + ‖b * (a ^ j - b ^ j)‖ := norm_add_le _ _
      _ ≤ ‖a - b‖ + (j : ℝ) * ‖a - b‖ := add_le_add h1 h2
      _ = ((j + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

private lemma norm_cexp_sub_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z)‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.exp_bound hz (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.succ_eq_add_one] at h
  have hfac : ((2 + 1 : ℕ) : ℝ) * (((Nat.factorial 2 : ℝ) * (2 : ℕ))⁻¹) = 3 / 4 := by norm_num
  rw [hfac] at h
  nlinarith [sq_nonneg ‖z‖]

private lemma inv_sqrt_one_add_approx {s : ℝ} (hs : |s| ≤ 3 / 5) :
    |(Real.sqrt (1 + s))⁻¹ - (1 - s / 2)| ≤ 2 * s ^ 2 := by
  have hs_lo : -(3 / 5 : ℝ) ≤ s := (abs_le.mp hs).1
  have hs_hi : s ≤ 3 / 5 := (abs_le.mp hs).2
  have h1s_pos : 0 < 1 + s := by linarith
  have hsq_pos : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr h1s_pos
  have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + s) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt h1s_pos)]
    linarith
  have hlin_pos : 0 < 1 - s / 2 := by linarith
  have hden_ge1 : (1 : ℝ) ≤ 1 + (1 - s / 2) * Real.sqrt (1 + s) := by
    have : 0 ≤ (1 - s / 2) * Real.sqrt (1 + s) := by positivity
    linarith
  have hnum_id : (1 - (1 - s / 2) * Real.sqrt (1 + s)) *
      (1 + (1 - s / 2) * Real.sqrt (1 + s)) = (3 / 4 : ℝ) * s ^ 2 - (1 / 4 : ℝ) * s ^ 3 := by
    have hsq2 : (Real.sqrt (1 + s)) ^ 2 = 1 + s := Real.sq_sqrt (le_of_lt h1s_pos)
    calc
      (1 - (1 - s / 2) * Real.sqrt (1 + s)) * (1 + (1 - s / 2) * Real.sqrt (1 + s))
        = 1 - (1 - s / 2) ^ 2 * (Real.sqrt (1 + s)) ^ 2 := by ring
      _ = 1 - (1 - s / 2) ^ 2 * (1 + s) := by rw [hsq2]
      _ = (3 / 4 : ℝ) * s ^ 2 - (1 / 4 : ℝ) * s ^ 3 := by ring
  have hfrac : (Real.sqrt (1 + s))⁻¹ - (1 - s / 2) =
      ((3 / 4 : ℝ) * s ^ 2 - (1 / 4 : ℝ) * s ^ 3) /
        (Real.sqrt (1 + s) * (1 + (1 - s / 2) * Real.sqrt (1 + s))) := by
    have hne : 1 + (1 - s / 2) * Real.sqrt (1 + s) ≠ 0 := by linarith
    have h1 : (Real.sqrt (1 + s))⁻¹ - (1 - s / 2) =
        (1 - (1 - s / 2) * Real.sqrt (1 + s)) / Real.sqrt (1 + s) := by
      field_simp [ne_of_gt hsq_pos]
    rw [h1, ← hnum_id, mul_div_mul_right _ _ hne]
  rw [hfrac, abs_div, abs_of_pos (mul_pos hsq_pos (by linarith))]
  have hnum_le : |(3 / 4 : ℝ) * s ^ 2 - (1 / 4 : ℝ) * s ^ 3| ≤ s ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg s]
  have hden_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + s) * (1 + (1 - s / 2) * Real.sqrt (1 + s)) := by
    nlinarith [hsq_ge, hden_ge1]
  rw [div_le_iff₀ (mul_pos hsq_pos (by linarith))]
  nlinarith [hnum_le, hden_ge, sq_nonneg s]

private lemma shiftCoherentTerm_rot_inv (x z : ℂ) (hx : 0 < ‖x‖) (j : ℕ) :
    ‖shiftCoherentTerm x z j‖ =
      ‖shiftCoherentTerm (‖x‖ : ℂ) (z * (starRingEnd ℂ x / (‖x‖ : ℂ))) j‖ := by
  set R : ℝ := ‖x‖
  set u : ℂ := x / (R : ℂ)
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx), div_self (ne_of_gt hx)]
  have hu_conj : starRingEnd ℂ u = starRingEnd ℂ x / (R : ℂ) := by
    dsimp [u]
    rw [map_div₀, Complex.conj_ofReal]
  have hu_mul : u * starRingEnd ℂ u = 1 := by
    rw [mul_comm, Complex.conj_mul', hu_norm]; norm_num
  have hu_mul' : starRingEnd ℂ u * u = 1 := by rw [mul_comm, hu_mul]
  have hcoeff_rot : ∀ (w : ℂ) (k : ℕ),
      coherentCoeff (w * starRingEnd ℂ u) k = u ^ k * coherentCoeff w k := by
    intro w k
    unfold coherentCoeff
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.normSq_mul,
      Complex.normSq_conj, Complex.normSq_eq_norm_sq u, hu_norm, one_pow, mul_one,
      mul_div_right_comm, mul_pow]
    ring
  have hterm : shiftCoherentTerm (R : ℂ) (z * starRingEnd ℂ u) j =
      u ^ (j + 1) * shiftCoherentTerm x z j := by
    dsimp only [shiftCoherentTerm]
    have hnsq_R : Complex.normSq (R : ℂ) = R ^ 2 := by
      rw [Complex.normSq_ofReal, sq]
    have hnsq_x : Complex.normSq x = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
    have haR : -(R : ℂ) / ((Complex.normSq (R : ℂ) : ℝ) : ℂ) =
        (-x / ((Complex.normSq x : ℝ) : ℂ)) * starRingEnd ℂ u := by
      rw [hnsq_R, hnsq_x, hu_conj]
      have hx_mul : x * starRingEnd ℂ x = (R : ℂ) ^ 2 := by
        rw [mul_comm, Complex.conj_mul']
      push_cast
      field_simp [hR_ne]
      linear_combination hx_mul
    have hphase :
        (starRingEnd ℂ (-(R : ℂ) / ((Complex.normSq (R : ℂ) : ℝ) : ℂ)) * (z * starRingEnd ℂ u) -
          (-(R : ℂ) / ((Complex.normSq (R : ℂ) : ℝ) : ℂ)) * starRingEnd ℂ (z * starRingEnd ℂ u)) / 4 =
        (starRingEnd ℂ (-x / ((Complex.normSq x : ℝ) : ℂ)) * z -
          (-x / ((Complex.normSq x : ℝ) : ℂ)) * starRingEnd ℂ z) / 4 := by
      rw [haR, map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      congr 1
      calc
        starRingEnd ℂ (-x / ↑(Complex.normSq x)) * u * (z * starRingEnd ℂ u) -
            (-x / ↑(Complex.normSq x)) * starRingEnd ℂ u * (starRingEnd ℂ z * u)
          = starRingEnd ℂ (-x / ↑(Complex.normSq x)) * z * (u * starRingEnd ℂ u) -
              (-x / ↑(Complex.normSq x)) * starRingEnd ℂ z * (starRingEnd ℂ u * u) := by ring
        _ = starRingEnd ℂ (-x / ↑(Complex.normSq x)) * z -
              (-x / ↑(Complex.normSq x)) * starRingEnd ℂ z := by rw [hu_mul, hu_mul', mul_one, mul_one]
    have hsum_rot : z * starRingEnd ℂ u + -(R : ℂ) / ((Complex.normSq (R : ℂ) : ℝ) : ℂ) =
        (z + -x / ((Complex.normSq x : ℝ) : ℂ)) * starRingEnd ℂ u := by
      rw [haR]; ring
    have hRnorm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx)]
    have hRrat : starRingEnd ℂ (R : ℂ) / (‖(R : ℂ)‖ : ℂ) = 1 := by
      rw [Complex.conj_ofReal, hRnorm, div_self hR_ne]
    rw [hphase, hsum_rot, hRrat, one_mul, hcoeff_rot z (j + 1), hcoeff_rot _ j, ← hu_conj]
    rw [pow_succ]
    calc
      u ^ j * u * coherentCoeff z (j + 1) -
          Complex.exp ((starRingEnd ℂ (-x / ↑(Complex.normSq x)) * z -
            (-x / ↑(Complex.normSq x)) * starRingEnd ℂ z) / 4) *
            (u ^ j * coherentCoeff (z + -x / ↑(Complex.normSq x)) j)
        = u ^ j * u * coherentCoeff z (j + 1) -
            (u ^ j * (u * starRingEnd ℂ u)) *
              Complex.exp ((starRingEnd ℂ (-x / ↑(Complex.normSq x)) * z -
                (-x / ↑(Complex.normSq x)) * starRingEnd ℂ z) / 4) *
              coherentCoeff (z + -x / ↑(Complex.normSq x)) j := by rw [hu_mul]; ring
      _ = u ^ j * u * (coherentCoeff z (j + 1) -
            starRingEnd ℂ u *
              Complex.exp ((starRingEnd ℂ (-x / ↑(Complex.normSq x)) * z -
                (-x / ↑(Complex.normSq x)) * starRingEnd ℂ z) / 4) *
              coherentCoeff (z + -x / ↑(Complex.normSq x)) j) := by ring
  rw [← hu_conj, hterm, norm_mul, norm_pow, hu_norm, one_pow, one_mul]

/-- Helper 1 for Lemma 5.2(1): factoring `shiftCoherentTerm R z j = coherentCoeff z j * (T1 - T2)`. -/
private lemma shift_bulk_factor (R : ℝ) (z : ℂ) (j : ℕ) (hR_pos : 0 < R) (hz_ne : z ≠ 0) :
    shiftCoherentTerm (R : ℂ) z j =
      coherentCoeff z j *
        (starRingEnd ℂ z / (Real.sqrt (2 * ((j : ℝ) + 1)) : ℂ) -
          Complex.exp ((2 * starRingEnd ℂ z / (R : ℂ) - 1 / ((R : ℂ) ^ 2)) / 4) *
            (1 - 1 / ((R : ℂ) * starRingEnd ℂ z)) ^ j) := by
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR_pos
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  set z' : ℂ := z + (-(R : ℂ) / ((Complex.normSq (R : ℂ) : ℝ) : ℂ))
  have ha_val : -(R : ℂ) / ((Complex.normSq (R : ℂ) : ℝ) : ℂ) = -(1 / (R : ℂ)) := by
    rw [Complex.normSq_ofReal]
    push_cast
    field_simp [hR_ne]
  have hz'_eq : z' = z - (1 / (R : ℂ)) := by
    dsimp [z']; rw [ha_val]; ring
  dsimp only [shiftCoherentTerm, coherentCoeff]
  have hRnorm : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
  have hRrat : starRingEnd ℂ (R : ℂ) / (‖(R : ℂ)‖ : ℂ) = 1 := by
    rw [Complex.conj_ofReal, hRnorm, div_self hR_ne]
  rw [hRrat, one_mul]
  have h1 : (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ (j + 1) /
        (Real.sqrt (((j + 1).factorial : ℝ)) : ℂ) *
        Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) =
      ((starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ j / (Real.sqrt (j.factorial : ℝ) : ℂ) *
        Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ))) *
      (starRingEnd ℂ z / (Real.sqrt (2 * ((j : ℝ) + 1)) : ℂ)) := by
    have hfac : (((j + 1).factorial : ℝ)) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsq_fac : (Real.sqrt (((j + 1).factorial : ℝ)) : ℂ) =
        (Real.sqrt ((j : ℝ) + 1) : ℂ) * (Real.sqrt (j.factorial : ℝ) : ℂ) := by
      rw [hfac, Real.sqrt_mul (le_of_lt hj1_pos), Complex.ofReal_mul]
    have hsq_2j : (Real.sqrt (2 * ((j : ℝ) + 1)) : ℂ) =
        (Real.sqrt 2 : ℂ) * (Real.sqrt ((j : ℝ) + 1) : ℂ) := by
      rw [Real.sqrt_mul (by norm_num), Complex.ofReal_mul]
    rw [hsq_fac, hsq_2j, pow_succ]
    have hne1 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    have hne2 : (Real.sqrt ((j : ℝ) + 1) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hj1_pos)
    have hne3 : (Real.sqrt (j.factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos j)))
    field_simp [hne1, hne2, hne3]
  have hconj_z' : starRingEnd ℂ z' = starRingEnd ℂ z * (1 - 1 / ((R : ℂ) * starRingEnd ℂ z)) := by
    rw [hz'_eq, map_sub, map_div₀, map_one, Complex.conj_ofReal]
    have hcz_ne : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz_ne
    field_simp [hR_ne, hcz_ne]
  have hexp_comb :
      Complex.exp ((starRingEnd ℂ (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * z -
        (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * starRingEnd ℂ z) / 4) *
      Complex.exp (-((Complex.normSq z' : ℝ) / 4 : ℂ)) =
      Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) *
        Complex.exp ((2 * starRingEnd ℂ z / (R : ℂ) - 1 / ((R : ℂ) ^ 2)) / 4) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [ha_val, map_neg, map_div₀, map_one, Complex.conj_ofReal]
    have hnsq' : ((Complex.normSq z' : ℝ) : ℂ) =
        ((Complex.normSq z : ℝ) : ℂ) - (z + starRingEnd ℂ z) / (R : ℂ) + 1 / (R : ℂ) ^ 2 := by
      have hre_id : (z + starRingEnd ℂ z) = ((2 * z.re : ℝ) : ℂ) := by
        rw [Complex.add_conj]
      have hreal : Complex.normSq z' = Complex.normSq z - 2 * z.re / R + 1 / R ^ 2 := by
        rw [hz'_eq, Complex.normSq_apply, Complex.normSq_apply]
        have hre : (z - 1 / (R : ℂ)).re = z.re - 1 / R := by
          rw [Complex.sub_re, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
        have him : (z - 1 / (R : ℂ)).im = z.im := by
          rw [Complex.sub_im, one_div, ← Complex.ofReal_inv, Complex.ofReal_im, sub_zero]
        rw [hre, him]; field_simp [ne_of_gt hR_pos]; ring
      rw [hreal, hre_id]; push_cast; ring
    rw [hnsq']
    ring
  have h2 : Complex.exp ((starRingEnd ℂ (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * z -
        (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * starRingEnd ℂ z) / 4) *
        ((starRingEnd ℂ z' / (Real.sqrt 2 : ℂ)) ^ j / (Real.sqrt (j.factorial : ℝ) : ℂ) *
          Complex.exp (-((Complex.normSq z' : ℝ) / 4 : ℂ))) =
      ((starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ j / (Real.sqrt (j.factorial : ℝ) : ℂ) *
        Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ))) *
      (Complex.exp ((2 * starRingEnd ℂ z / (R : ℂ) - 1 / ((R : ℂ) ^ 2)) / 4) *
        (1 - 1 / ((R : ℂ) * starRingEnd ℂ z)) ^ j) := by
    rw [hconj_z', mul_div_right_comm, mul_pow]
    calc
      Complex.exp ((starRingEnd ℂ (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * z -
          (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * starRingEnd ℂ z) / 4) *
        ((starRingEnd ℂ z / ↑√2) ^ j * (1 - 1 / (↑R * starRingEnd ℂ z)) ^ j /
          ↑√↑j.factorial * Complex.exp (-(↑(Complex.normSq z') / 4)))
        = ((starRingEnd ℂ z / ↑√2) ^ j / ↑√↑j.factorial) *
            (Complex.exp ((starRingEnd ℂ (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * z -
              (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * starRingEnd ℂ z) / 4) *
              Complex.exp (-(↑(Complex.normSq z') / 4))) *
            (1 - 1 / (↑R * starRingEnd ℂ z)) ^ j := by ring
      _ = _ := by rw [hexp_comb]; ring
  rw [h1, h2]
  ring

/-- Helper 2 for Lemma 5.2(1): bulk `T1` approximation error against `L_ref`. -/
private lemma shift_bulk_T1_bound (R r : ℝ) (z : ℂ) (j : ℕ)
    (hR : 8 ≤ R) (hr : 2 ≤ r) (h4r : 4 * r ≤ R) (hz : ‖z - (R : ℂ)‖ ≤ r)
    (hbulk : |(j : ℝ) - Complex.normSq z / 2| < (Complex.normSq z / 2) / 2) :
    let lam : ℝ := Complex.normSq z / 2
    let δ : ℝ := (j : ℝ) - lam
    let L_ref : ℂ := 1 - Complex.I * ((z.im / R : ℝ) : ℂ) - ((δ / (2 * lam) : ℝ) : ℂ)
    ‖starRingEnd ℂ z / (Real.sqrt (2 * ((j : ℝ) + 1)) : ℂ) - L_ref‖ ≤
      (5 * (1 + r ^ 2) + 8 * r * |δ| / R + 64 * δ ^ 2 / R ^ 2) / R ^ 2 := by
  intro lam δ L_ref
  have hR_pos : 0 < R := by linarith
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR_pos
  set u : ℝ := z.re - R
  set y : ℝ := z.im
  have hz_re : z.re = R + u := by dsimp [u]; ring
  have hu_le : |u| ≤ r := by
    have : (z - (R : ℂ)).re = u := by simp [u]
    rw [← this]; exact le_trans (Complex.abs_re_le_norm _) hz
  have hy_le : |y| ≤ r := by
    have : (z - (R : ℂ)).im = y := by simp [y]
    rw [← this]; exact le_trans (Complex.abs_im_le_norm _) hz
  have hnorm_z_lo : (3 / 4 : ℝ) * R ≤ ‖z‖ := by
    have h1 := norm_sub_norm_le (R : ℂ) z
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)] at h1
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hlam_eq : lam = ‖z‖ ^ 2 / 2 := by dsimp [lam]; rw [Complex.normSq_eq_norm_sq]
  have hlam_lo : (9 / 32 : ℝ) * R ^ 2 ≤ lam := by rw [hlam_eq]; nlinarith
  have hlam_ge18 : 18 ≤ lam := by nlinarith
  have hlam_pos : 0 < lam := by linarith
  have hbulk' : |δ| < lam / 2 := hbulk
  set s : ℝ := (δ + 1) / lam
  have hs_abs : |s| ≤ 3 / 5 := by
    dsimp [s]
    rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
    have h1 : |δ + 1| ≤ |δ| + 1 := by simpa using abs_add_le δ 1
    linarith
  set U : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
  have hT1_eq : starRingEnd ℂ z / (Real.sqrt (2 * ((j : ℝ) + 1)) : ℂ) =
      U * (((Real.sqrt (1 + s))⁻¹ : ℝ) : ℂ) := by
    dsimp [U, s]
    have h1s : 1 + (δ + 1) / lam = ((j : ℝ) + 1) / lam := by
      dsimp [δ]; field_simp [ne_of_gt hlam_pos]; ring
    have h2j : Real.sqrt (2 * ((j : ℝ) + 1)) = ‖z‖ * Real.sqrt (1 + (δ + 1) / lam) := by
      rw [h1s]
      have hmul : ‖z‖ ^ 2 * (((j : ℝ) + 1) / lam) = 2 * ((j : ℝ) + 1) := by
        rw [hlam_eq]; field_simp [ne_of_gt hz_pos]
      rw [← Real.sqrt_sq (le_of_lt hz_pos), ← Real.sqrt_mul (by positivity), hmul]
    rw [h2j, Complex.ofReal_mul]
    have hne1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hz_pos
    have hne2 : (Real.sqrt (1 + (δ + 1) / lam) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by linarith [(abs_le.mp hs_abs).1]))
    push_cast
    field_simp [hne1, hne2]
  have hunit_norm : ‖U‖ = 1 := by
    dsimp [U]
    rw [norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hz_pos), div_self (ne_of_gt hz_pos)]
  have hzR_abs : |‖z‖ - R| ≤ r := by
    rw [abs_le]
    have h1 : ‖z‖ - R ≤ r := by
      have := norm_add_le (R : ℂ) (z - (R : ℂ))
      rw [add_sub_cancel, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)] at this
      linarith
    have h2 : R - ‖z‖ ≤ r := by
      have := norm_sub_norm_le (R : ℂ) z
      rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)] at this
      linarith
    exact ⟨by linarith, h1⟩
  have hphase_err : ‖U - (1 - Complex.I * ((y / R : ℝ) : ℂ))‖ ≤ 3 * r ^ 2 / R ^ 2 := by
    dsimp [U]
    have hz_bar : starRingEnd ℂ z = ((R + u : ℝ) : ℂ) - Complex.I * (y : ℂ) := by
      apply Complex.ext <;> simp [hz_re, y]
    have hdiff_eq : starRingEnd ℂ z / (‖z‖ : ℂ) - (1 - Complex.I * ((y / R : ℝ) : ℂ)) =
        (((R + u - ‖z‖) / ‖z‖ : ℝ) : ℂ) +
          Complex.I * ((y * (‖z‖ - R) / (R * ‖z‖) : ℝ) : ℂ) := by
      rw [hz_bar]
      have hne_z : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hz_pos
      push_cast
      field_simp [hne_z, hR_ne]
      ring
    rw [hdiff_eq]
    have hre_bd : |(R + u - ‖z‖) / ‖z‖| ≤ r ^ 2 / R ^ 2 := by
      have hRu_pos : 0 < R + u := by linarith [(abs_le.mp hu_le).1]
      have hsq_diff : (R + u) ^ 2 - ‖z‖ ^ 2 = -(y ^ 2) := by
        have hz2 : ‖z‖ ^ 2 = (R + u) ^ 2 + y ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re]; dsimp [y]; ring
        linarith
      have hnum : |R + u - ‖z‖| = y ^ 2 / (R + u + ‖z‖) := by
        have hden_pos : 0 < R + u + ‖z‖ := by linarith
        have heq : R + u - ‖z‖ = -(y ^ 2) / (R + u + ‖z‖) := by
          rw [eq_div_iff (ne_of_gt hden_pos)]; linarith
        rw [heq, abs_div, abs_neg, abs_of_nonneg (sq_nonneg y), abs_of_pos hden_pos]
      rw [abs_div, abs_of_pos hz_pos, hnum, div_div]
      have hy2 : y ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy_le 2
      have hden_ge : R ^ 2 ≤ (R + u + ‖z‖) * ‖z‖ := by
        have h1 : (3 / 2 : ℝ) * R ≤ R + u + ‖z‖ := by linarith [(abs_le.mp hu_le).1]
        nlinarith
      calc
        y ^ 2 / ((R + u + ‖z‖) * ‖z‖) ≤ r ^ 2 / ((R + u + ‖z‖) * ‖z‖) :=
          div_le_div_of_nonneg_right hy2 (by positivity)
        _ ≤ r ^ 2 / R ^ 2 := div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) hden_ge
    have him_bd : |y * (‖z‖ - R) / (R * ‖z‖)| ≤ 2 * r ^ 2 / R ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hR_pos hz_pos)]
      have hnum : |y| * |‖z‖ - R| ≤ r ^ 2 := by nlinarith [abs_nonneg y, abs_nonneg (‖z‖ - R)]
      have hden : (3 / 4 : ℝ) * R ^ 2 ≤ R * ‖z‖ := by nlinarith
      calc
        |y| * |‖z‖ - R| / (R * ‖z‖) ≤ r ^ 2 / ((3 / 4 : ℝ) * R ^ 2) :=
          div_le_div₀ (sq_nonneg r) hnum (by positivity) hden
        _ ≤ 2 * r ^ 2 / R ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg r, sq_nonneg R]
    calc
      ‖(((R + u - ‖z‖) / ‖z‖ : ℝ) : ℂ) +
          Complex.I * ((y * (‖z‖ - R) / (R * ‖z‖) : ℝ) : ℂ)‖
        ≤ ‖(((R + u - ‖z‖) / ‖z‖ : ℝ) : ℂ)‖ +
            ‖Complex.I * ((y * (‖z‖ - R) / (R * ‖z‖) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |(R + u - ‖z‖) / ‖z‖| + |y * (‖z‖ - R) / (R * ‖z‖)| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 3 * r ^ 2 / R ^ 2 := by
          have : r ^ 2 / R ^ 2 + 2 * r ^ 2 / R ^ 2 = 3 * r ^ 2 / R ^ 2 := by ring
          linarith
  have hU_sub1 : ‖U - 1‖ ≤ 3 * r / R := by
    dsimp [U]
    have hne_z : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hz_pos
    have heq : starRingEnd ℂ z / (‖z‖ : ℂ) - 1 = (starRingEnd ℂ z - (‖z‖ : ℂ)) / (‖z‖ : ℂ) := by
      field_simp [hne_z]
    rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz_pos)]
    have hnum : ‖starRingEnd ℂ z - (‖z‖ : ℂ)‖ ≤ 2 * r := by
      have h1 : ‖starRingEnd ℂ z - (R : ℂ)‖ ≤ r := by
        have : starRingEnd ℂ z - (R : ℂ) = starRingEnd ℂ (z - (R : ℂ)) := by
          rw [map_sub, Complex.conj_ofReal]
        rw [this, Complex.norm_conj]; exact hz
      have h2 : ‖(R : ℂ) - (‖z‖ : ℂ)‖ ≤ r := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact hzR_abs
      have hsplit : starRingEnd ℂ z - (‖z‖ : ℂ) =
          (starRingEnd ℂ z - (R : ℂ)) + ((R : ℂ) - (‖z‖ : ℂ)) := by ring
      rw [hsplit]
      exact le_trans (norm_add_le _ _) (by linarith)
    calc
      ‖starRingEnd ℂ z - (‖z‖ : ℂ)‖ / ‖z‖ ≤ (2 * r) / ((3 / 4 : ℝ) * R) :=
        div_le_div₀ (by positivity) hnum (by positivity) hnorm_z_lo
      _ ≤ 3 * r / R := by rw [div_le_div_iff₀ (by positivity) hR_pos]; nlinarith
  have hsplit : starRingEnd ℂ z / (Real.sqrt (2 * ((j : ℝ) + 1)) : ℂ) - L_ref =
      U * ((((Real.sqrt (1 + s))⁻¹ - (1 - s / 2) : ℝ) : ℂ)) +
      (U - (1 - Complex.I * ((y / R : ℝ) : ℂ))) +
      (U - 1) * (-((δ / (2 * lam) : ℝ) : ℂ)) +
      U * (-((1 / (2 * lam) : ℝ) : ℂ)) := by
    rw [hT1_eq]
    dsimp [L_ref, s, y]
    push_cast
    ring
  rw [hsplit]
  have hb1 : ‖U * ((((Real.sqrt (1 + s))⁻¹ - (1 - s / 2) : ℝ) : ℂ))‖ ≤
      (1 + 64 * δ ^ 2 / R ^ 2) / R ^ 2 := by
    rw [norm_mul, hunit_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hs_bd := inv_sqrt_one_add_approx hs_abs
    have h2s2 : 2 * s ^ 2 ≤ 4 * (δ ^ 2 + 1) / lam ^ 2 := by
      dsimp [s]; rw [div_pow]
      have hsq1 : (δ + 1) ^ 2 ≤ 2 * (δ ^ 2 + 1) := by nlinarith [sq_nonneg (δ - 1)]
      have hdiv := div_le_div_of_nonneg_right hsq1 (sq_nonneg lam)
      have hrew : 2 * (2 * (δ ^ 2 + 1) / lam ^ 2) = 4 * (δ ^ 2 + 1) / lam ^ 2 := by ring
      linarith
    have hlam2_ge : R ^ 4 ≤ 16 * lam ^ 2 := by
      have h1 : R ^ 2 ≤ 4 * lam := by linarith [hlam_lo, sq_nonneg R]
      have h2 := pow_le_pow_left₀ (sq_nonneg R) h1 2
      have h3 : (R ^ 2) ^ 2 = R ^ 4 := by ring
      have h4 : (4 * lam) ^ 2 = 16 * lam ^ 2 := by ring
      linarith
    have h4lam2 : 4 * (δ ^ 2 + 1) / lam ^ 2 ≤ 64 * (δ ^ 2 + 1) / R ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hlam_pos 2) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlam2_ge (show (0 : ℝ) ≤ 4 * (δ ^ 2 + 1) by positivity)
      have h1 : 4 * (δ ^ 2 + 1) * (16 * lam ^ 2) = 64 * (δ ^ 2 + 1) * lam ^ 2 := by ring
      linarith
    have h64_split : 64 * (δ ^ 2 + 1) / R ^ 4 ≤ (1 + 64 * δ ^ 2 / R ^ 2) / R ^ 2 := by
      have heq : 64 * (δ ^ 2 + 1) / R ^ 4 = (64 / R ^ 2 + 64 * δ ^ 2 / R ^ 2) / R ^ 2 := by
        field_simp [ne_of_gt hR_pos]; ring
      rw [heq]
      apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      have h64R2 : 64 / R ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 : (8 : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) hR 2
        linarith [show (8 : ℝ) ^ 2 = 64 by norm_num]
      linarith
    linarith
  have hb3 : ‖(U - 1) * (-((δ / (2 * lam) : ℝ) : ℂ))‖ ≤ (8 * r * |δ| / R) / R ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * lam)]
    have hdl : |δ| / (2 * lam) ≤ 2 * |δ| / R ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : R ^ 2 ≤ 4 * lam := by linarith [hlam_lo, sq_nonneg R]
      have hm := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
      linarith [show |δ| * (4 * lam) = 2 * |δ| * (2 * lam) by ring]
    calc
      ‖U - 1‖ * (|δ| / (2 * lam)) ≤ (3 * r / R) * (2 * |δ| / R ^ 2) :=
        mul_le_mul hU_sub1 hdl (by positivity) (by positivity)
      _ = (6 * r * |δ| / R) / R ^ 2 := by ring
      _ ≤ (8 * r * |δ| / R) / R ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg R)
        have hnn : 0 ≤ r * |δ| / R := by positivity
        have h6 : 6 * r * |δ| / R = 6 * (r * |δ| / R) := by ring
        have h8 : 8 * r * |δ| / R = 8 * (r * |δ| / R) := by ring
        linarith
  have hb4 : ‖U * (-((1 / (2 * lam) : ℝ) : ℂ))‖ ≤ 2 / R ^ 2 := by
    rw [norm_mul, hunit_norm, one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * lam)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : R ^ 2 ≤ 4 * lam := by linarith [hlam_lo, sq_nonneg R]
    linarith
  have htri :
      ‖U * ((((Real.sqrt (1 + s))⁻¹ - (1 - s / 2) : ℝ) : ℂ)) +
        (U - (1 - Complex.I * ((y / R : ℝ) : ℂ))) +
        (U - 1) * (-((δ / (2 * lam) : ℝ) : ℂ)) +
        U * (-((1 / (2 * lam) : ℝ) : ℂ))‖ ≤
      ‖U * ((((Real.sqrt (1 + s))⁻¹ - (1 - s / 2) : ℝ) : ℂ))‖ +
        ‖U - (1 - Complex.I * ((y / R : ℝ) : ℂ))‖ +
        ‖(U - 1) * (-((δ / (2 * lam) : ℝ) : ℂ))‖ +
        ‖U * (-((1 / (2 * lam) : ℝ) : ℂ))‖ := by
    have h1 := norm_add_le
      (U * ((((Real.sqrt (1 + s))⁻¹ - (1 - s / 2) : ℝ) : ℂ)) +
        (U - (1 - Complex.I * ((y / R : ℝ) : ℂ))) +
        (U - 1) * (-((δ / (2 * lam) : ℝ) : ℂ)))
      (U * (-((1 / (2 * lam) : ℝ) : ℂ)))
    have h2 := norm_add_le
      (U * ((((Real.sqrt (1 + s))⁻¹ - (1 - s / 2) : ℝ) : ℂ)) +
        (U - (1 - Complex.I * ((y / R : ℝ) : ℂ))))
      ((U - 1) * (-((δ / (2 * lam) : ℝ) : ℂ)))
    have h3 := norm_add_le
      (U * ((((Real.sqrt (1 + s))⁻¹ - (1 - s / 2) : ℝ) : ℂ)))
      (U - (1 - Complex.I * ((y / R : ℝ) : ℂ)))
    linarith
  have hcomb : (1 + 64 * δ ^ 2 / R ^ 2) / R ^ 2 + 3 * r ^ 2 / R ^ 2 +
      (8 * r * |δ| / R) / R ^ 2 + 2 / R ^ 2 ≤
      (5 * (1 + r ^ 2) + 8 * r * |δ| / R + 64 * δ ^ 2 / R ^ 2) / R ^ 2 := by
    have h1 : (1 + 64 * δ ^ 2 / R ^ 2) / R ^ 2 + 3 * r ^ 2 / R ^ 2 +
        (8 * r * |δ| / R) / R ^ 2 + 2 / R ^ 2 =
        (3 + 3 * r ^ 2 + 8 * r * |δ| / R + 64 * δ ^ 2 / R ^ 2) / R ^ 2 := by ring
    rw [h1]
    apply div_le_div_of_nonneg_right _ (sq_nonneg R)
    have hnn : 0 ≤ r ^ 2 := sq_nonneg r
    linarith
  exact le_trans htri (le_trans (add_le_add (add_le_add (add_le_add hb1 hphase_err) hb3) hb4) hcomb)

/-- Helper 3 for Lemma 5.2(1): bulk `T2` approximation error against `L_ref`. -/
private lemma shift_bulk_T2_bound (R r : ℝ) (z : ℂ) (j : ℕ)
    (hR : 8 ≤ R) (hr : 2 ≤ r) (h4r : 4 * r ≤ R) (hz : ‖z - (R : ℂ)‖ ≤ r)
    (hbulk : |(j : ℝ) - Complex.normSq z / 2| < (Complex.normSq z / 2) / 2) :
    let lam : ℝ := Complex.normSq z / 2
    let δ : ℝ := (j : ℝ) - lam
    let L_ref : ℂ := 1 - Complex.I * ((z.im / R : ℝ) : ℂ) - ((δ / (2 * lam) : ℝ) : ℂ)
    ‖Complex.exp ((2 * starRingEnd ℂ z / (R : ℂ) - 1 / ((R : ℂ) ^ 2)) / 4) *
        (1 - 1 / ((R : ℂ) * starRingEnd ℂ z)) ^ j - L_ref‖ ≤
      (5 * (1 + r ^ 2) + 2 * r * |δ| / R + 6 * δ ^ 2 / R ^ 2) / R ^ 2 := by
  intro lam δ L_ref
  have hR_pos : 0 < R := by linarith
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR_pos
  set u : ℝ := z.re - R
  set y : ℝ := z.im
  have hz_re : z.re = R + u := by dsimp [u]; ring
  have hu_le : |u| ≤ r := by
    have : (z - (R : ℂ)).re = u := by simp [u]
    rw [← this]; exact le_trans (Complex.abs_re_le_norm _) hz
  have hy_le : |y| ≤ r := by
    have : (z - (R : ℂ)).im = y := by simp [y]
    rw [← this]; exact le_trans (Complex.abs_im_le_norm _) hz
  have hnorm_z_lo : (3 / 4 : ℝ) * R ≤ ‖z‖ := by
    have h1 := norm_sub_norm_le (R : ℂ) z
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)] at h1
    linarith
  have hnorm_z_hi : ‖z‖ ≤ (5 / 4 : ℝ) * R := by
    have h1 := norm_add_le (R : ℂ) (z - (R : ℂ))
    rw [add_sub_cancel, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)] at h1
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
  have hlam_eq : lam = ‖z‖ ^ 2 / 2 := by dsimp [lam]; rw [Complex.normSq_eq_norm_sq]
  have hbulk' : |δ| < lam / 2 := hbulk
  set E : ℂ := Complex.exp ((2 * starRingEnd ℂ z / (R : ℂ) - 1 / ((R : ℂ) ^ 2)) / 4)
  set w_inv : ℂ := 1 / ((R : ℂ) * starRingEnd ℂ z)
  have hE_norm : ‖E‖ ≤ 3 := by
    dsimp [E]
    rw [Complex.norm_exp]
    have hre : ((2 * starRingEnd ℂ z / (R : ℂ) - 1 / ((R : ℂ) ^ 2)) / 4).re ≤ 1 := by
      have h1 : (2 * starRingEnd ℂ z / (R : ℂ)).re = 2 * (R + u) / R := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_re, Complex.conj_re]
        simp [hz_re, div_eq_mul_inv]
      have h2 : (1 / ((R : ℂ) ^ 2)).re = 1 / R ^ 2 := by
        rw [one_div, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
      have h3 : ((2 * starRingEnd ℂ z / (R : ℂ) - 1 / ((R : ℂ) ^ 2)) / 4).re =
          ((2 * starRingEnd ℂ z / (R : ℂ)).re - (1 / ((R : ℂ) ^ 2)).re) / 4 := by
        rw [div_eq_mul_inv, show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_re]
        simp [div_eq_mul_inv]
      rw [h3, h1, h2]
      have huR : u ≤ R / 4 := by linarith [(abs_le.mp hu_le).2]
      have hfrac : 2 * (R + u) / R ≤ 5 / 2 := by rw [div_le_iff₀ hR_pos]; linarith
      have hnn : 0 ≤ 1 / R ^ 2 := by positivity
      linarith
    exact le_trans (Real.exp_le_exp.mpr hre) (by linarith [Real.exp_one_lt_d9])
  have hw_norm : ‖w_inv‖ = 1 / (R * ‖z‖) := by
    dsimp [w_inv]
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos),
      Complex.norm_conj]
  have hw_le1 : ‖w_inv‖ ≤ 1 := by
    rw [hw_norm, div_le_one (mul_pos hR_pos hz_pos)]
    nlinarith [hnorm_z_lo, hR]
  have hw_re_eq : w_inv.re = (R + u) / (R * ‖z‖ ^ 2) := by
    have hw_eq : w_inv = z / (((R * ‖z‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp [w_inv]
      have hzz : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.conj_mul']
      have hcz_ne : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz_ne
      have hden_ne : ((R * ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (mul_pos hR_pos (pow_pos hz_pos 2))
      rw [div_eq_div_iff (mul_ne_zero hR_ne hcz_ne) hden_ne, one_mul]
      push_cast
      linear_combination (R : ℂ) * hzz.symm
    rw [hw_eq, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, hz_re, div_eq_mul_inv]
  have hw_re_pos : 0 < w_inv.re := by
    rw [hw_re_eq]
    have hRu : 0 < R + u := by linarith [(abs_le.mp hu_le).1]
    positivity
  have h1mw_le1 : ‖1 - w_inv‖ ≤ 1 := by
    have hsq : ‖1 - w_inv‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      have hnsq : Complex.normSq (1 - w_inv) = 1 - 2 * w_inv.re + Complex.normSq w_inv := by
        rw [Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        ring
      rw [hnsq, Complex.normSq_eq_norm_sq, hw_norm, hw_re_eq]
      have hRu : (3 / 4 : ℝ) * R ≤ R + u := by linarith [(abs_le.mp hu_le).1]
      have h1 : (3 / 2 : ℝ) / ‖z‖ ^ 2 ≤ 2 * ((R + u) / (R * ‖z‖ ^ 2)) := by
        rw [div_le_iff₀ (pow_pos hz_pos 2)]
        have heq : 2 * ((R + u) / (R * ‖z‖ ^ 2)) * ‖z‖ ^ 2 = 2 * (R + u) / R := by
          field_simp [ne_of_gt hR_pos, ne_of_gt hz_pos]
        rw [heq, le_div_iff₀ hR_pos]; linarith
      have h2 : (1 / (R * ‖z‖)) ^ 2 ≤ (1 / 64 : ℝ) / ‖z‖ ^ 2 := by
        rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ (by positivity) (pow_pos hz_pos 2)]
        have hR2 : (64 : ℝ) ≤ R ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hR 2; linarith
        have hmul := mul_le_mul_of_nonneg_right hR2 (pow_nonneg (le_of_lt hz_pos) 2)
        linarith
      have hpos_z2 : 0 < 1 / ‖z‖ ^ 2 := by positivity
      have h32 : (3 / 2 : ℝ) / ‖z‖ ^ 2 = (3 / 2 : ℝ) * (1 / ‖z‖ ^ 2) := by ring
      have h64 : (1 / 64 : ℝ) / ‖z‖ ^ 2 = (1 / 64 : ℝ) * (1 / ‖z‖ ^ 2) := by ring
      linarith
    calc
      ‖1 - w_inv‖ = Real.sqrt (‖1 - w_inv‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
      _ = 1 := Real.sqrt_one
  have hexpw_le1 : ‖Complex.exp (-w_inv)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    linarith
  set ξ0 : ℂ := -Complex.I * ((y / R : ℝ) : ℂ) - (δ : ℂ) * w_inv - 1 / (4 * (R : ℂ) ^ 2)
  have hEexp_eq : E * Complex.exp (-((j : ℂ) * w_inv)) = Complex.exp ξ0 := by
    dsimp [E, ξ0]
    rw [← Complex.exp_add]
    congr 1
    have hj_eq : (j : ℂ) = (lam : ℂ) + (δ : ℂ) := by dsimp [δ]; push_cast; ring
    have hlam_w : (lam : ℂ) * w_inv = z / (2 * (R : ℂ)) := by
      dsimp [w_inv]
      have hzz : z * starRingEnd ℂ z = 2 * (lam : ℂ) := by
        rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
        dsimp [lam]; push_cast; ring
      have hcz_ne : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz_ne
      field_simp [hR_ne, hcz_ne]
      linear_combination hzz.symm
    have hcz_sub : starRingEnd ℂ z - z = -2 * Complex.I * (y : ℂ) := by
      apply Complex.ext
      · simp [hz_re]
      · simp [y]; ring
    rw [hj_eq, add_mul, hlam_w]
    push_cast
    field_simp [hR_ne]
    linear_combination 4 * (R : ℂ) * hcz_sub
  have hstep1 : ‖E * (1 - w_inv) ^ j - Complex.exp ξ0‖ ≤ 3 / R ^ 2 := by
    rw [← hEexp_eq]
    have hmul_sub : E * (1 - w_inv) ^ j - E * Complex.exp (-((j : ℂ) * w_inv)) =
        E * ((1 - w_inv) ^ j - (Complex.exp (-w_inv)) ^ j) := by
      rw [← Complex.exp_nat_mul]
      have harg : (j : ℂ) * (-w_inv) = -((j : ℂ) * w_inv) := by ring
      rw [harg]; ring
    rw [hmul_sub, norm_mul]
    have hpow_bd := norm_pow_sub_pow_le h1mw_le1 hexpw_le1 j
    have h1m_exp : ‖(1 - w_inv) - Complex.exp (-w_inv)‖ ≤ ‖w_inv‖ ^ 2 := by
      have h1 := norm_cexp_sub_one_sub_le (z := -w_inv) (by simpa using hw_le1)
      rw [norm_sub_rev]
      simpa [sub_eq_add_neg, norm_neg] using h1
    have hj_le : (j : ℝ) ≤ (3 / 2 : ℝ) * lam := by
      have h1 := (abs_lt.mp hbulk').2; dsimp [δ] at h1; linarith
    have hjw2 : (j : ℝ) * ‖w_inv‖ ^ 2 ≤ 1 / R ^ 2 := by
      rw [hw_norm, div_pow, one_pow, mul_pow]
      calc
        (j : ℝ) * (1 / (R ^ 2 * ‖z‖ ^ 2)) ≤ ((3 / 2 : ℝ) * lam) * (1 / (R ^ 2 * ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hj_le (by positivity)
        _ = 3 / (4 * R ^ 2) := by
            rw [hlam_eq]; field_simp [ne_of_gt hR_pos, ne_of_gt hz_pos]; ring
        _ ≤ 1 / R ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [pow_pos hR_pos 2]
    calc
      ‖E‖ * ‖(1 - w_inv) ^ j - Complex.exp (-w_inv) ^ j‖
        ≤ 3 * ((j : ℝ) * ‖(1 - w_inv) - Complex.exp (-w_inv)‖) :=
          mul_le_mul hE_norm hpow_bd (norm_nonneg _) (by norm_num)
      _ ≤ 3 * ((j : ℝ) * ‖w_inv‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1m_exp (Nat.cast_nonneg j)) (by norm_num)
      _ ≤ 3 * (1 / R ^ 2) := mul_le_mul_of_nonneg_left hjw2 (by norm_num)
      _ = 3 / R ^ 2 := by ring
  have h4_norm : ‖(4 : ℂ)‖ = 4 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
  have hξ0_norm : ‖ξ0‖ ≤ |y| / R + |δ| / (R * ‖z‖) + 1 / (4 * R ^ 2) := by
    dsimp [ξ0]
    have h1 : ‖-Complex.I * ((y / R : ℝ) : ℂ)‖ = |y| / R := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hR_pos]
    have h2 : ‖(δ : ℂ) * w_inv‖ = |δ| / (R * ‖z‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm]; ring
    have h3 : ‖(1 : ℂ) / (4 * (R : ℂ) ^ 2)‖ = 1 / (4 * R ^ 2) := by
      rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos), h4_norm]
    have htri : ‖-Complex.I * ((y / R : ℝ) : ℂ) - (δ : ℂ) * w_inv - 1 / (4 * (R : ℂ) ^ 2)‖ ≤
        ‖-Complex.I * ((y / R : ℝ) : ℂ)‖ + ‖(δ : ℂ) * w_inv‖ + ‖(1 : ℂ) / (4 * (R : ℂ) ^ 2)‖ := by
      have ha := norm_sub_le (-Complex.I * ((y / R : ℝ) : ℂ) - (δ : ℂ) * w_inv)
        ((1 : ℂ) / (4 * (R : ℂ) ^ 2))
      have hb := norm_sub_le (-Complex.I * ((y / R : ℝ) : ℂ)) ((δ : ℂ) * w_inv)
      linarith
    linarith
  have hξ0_le1 : ‖ξ0‖ ≤ 1 := by
    have ha : |y| / R ≤ 1 / 4 := by rw [div_le_iff₀ hR_pos]; linarith
    have hb : |δ| / (R * ‖z‖) ≤ 5 / 16 := by
      rw [div_le_iff₀ (mul_pos hR_pos hz_pos)]
      have h1 : |δ| ≤ ‖z‖ ^ 2 / 4 := by linarith [le_of_lt hbulk', hlam_eq]
      have h2 : ‖z‖ ^ 2 / 4 ≤ (5 / 16 : ℝ) * (R * ‖z‖) := by
        have hm := mul_le_mul_of_nonneg_right hnorm_z_hi (le_of_lt hz_pos)
        linarith [show ‖z‖ ^ 2 = ‖z‖ * ‖z‖ by ring]
      linarith
    have hc : 1 / (4 * R ^ 2) ≤ 1 / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hR2 : (64 : ℝ) ≤ R ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hR 2; linarith
      linarith
    linarith
  have hstep2 : ‖Complex.exp ξ0 - (1 + ξ0)‖ ≤ (3 * r ^ 2 + 6 * δ ^ 2 / R ^ 2 + 1) / R ^ 2 := by
    have h1 := norm_cexp_sub_one_sub_le hξ0_le1
    have h2 : ‖ξ0‖ ^ 2 ≤ (|y| / R + |δ| / (R * ‖z‖) + 1 / (4 * R ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hξ0_norm 2
    have h3 : (|y| / R + |δ| / (R * ‖z‖) + 1 / (4 * R ^ 2)) ^ 2 ≤
        3 * ((|y| / R) ^ 2 + (|δ| / (R * ‖z‖)) ^ 2 + (1 / (4 * R ^ 2)) ^ 2) := by
      set a1 := |y| / R; set a2 := |δ| / (R * ‖z‖); set a3 := 1 / (4 * R ^ 2)
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a2 - a3), sq_nonneg (a3 - a1)]
    have hy2 : (|y| / R) ^ 2 ≤ r ^ 2 / R ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy_le 2) (sq_nonneg R)
    have hδ2 : (|δ| / (R * ‖z‖)) ^ 2 ≤ 2 * δ ^ 2 / R ^ 4 := by
      rw [div_pow, sq_abs, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h916 : (9 / 16 : ℝ) * R ^ 2 ≤ ‖z‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hnorm_z_lo 2
        rw [mul_pow] at this; linarith [show ((3 / 4 : ℝ) ^ 2) = 9 / 16 by norm_num]
      have hmul := mul_le_mul_of_nonneg_left h916 (show (0 : ℝ) ≤ 2 * δ ^ 2 * R ^ 2 by positivity)
      have hlhs : 2 * δ ^ 2 * R ^ 2 * ((9 / 16 : ℝ) * R ^ 2) = (9 / 8 : ℝ) * (δ ^ 2 * R ^ 4) := by ring
      have hrhs : 2 * δ ^ 2 * R ^ 2 * ‖z‖ ^ 2 = 2 * δ ^ 2 * (R ^ 2 * ‖z‖ ^ 2) := by ring
      have hnn : 0 ≤ δ ^ 2 * R ^ 4 := by positivity
      linarith
    have h14 : 3 * (1 / (4 * R ^ 2)) ^ 2 ≤ 1 / R ^ 2 := by
      rw [div_pow, one_pow, mul_pow]
      have hrew : 3 * (1 / (4 ^ 2 * (R ^ 2) ^ 2)) = 3 / (16 * R ^ 4) := by ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      have hR2 : (64 : ℝ) ≤ R ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hR 2; linarith
      have hmul := mul_le_mul_of_nonneg_right hR2 (sq_nonneg R)
      have hR4 : R ^ 4 = R ^ 2 * R ^ 2 := by ring
      linarith
    have hcomb : 3 * (r ^ 2 / R ^ 2) + 3 * (2 * δ ^ 2 / R ^ 4) + 1 / R ^ 2 =
        (3 * r ^ 2 + 6 * δ ^ 2 / R ^ 2 + 1) / R ^ 2 := by field_simp [ne_of_gt hR_pos]; ring
    have h3exp : 3 * ((|y| / R) ^ 2 + (|δ| / (R * ‖z‖)) ^ 2 + (1 / (4 * R ^ 2)) ^ 2) ≤
        3 * (r ^ 2 / R ^ 2) + 3 * (2 * δ ^ 2 / R ^ 4) + 1 / R ^ 2 := by
      have hdist : 3 * ((|y| / R) ^ 2 + (|δ| / (R * ‖z‖)) ^ 2 + (1 / (4 * R ^ 2)) ^ 2) =
          3 * (|y| / R) ^ 2 + 3 * (|δ| / (R * ‖z‖)) ^ 2 + 3 * (1 / (4 * R ^ 2)) ^ 2 := by ring
      rw [hdist]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy2 (by norm_num))
        (mul_le_mul_of_nonneg_left hδ2 (by norm_num))) h14
    exact le_trans h1 (le_trans h2 (le_trans h3 (by rw [← hcomb]; exact h3exp)))
  have hstep3 : ‖(1 + ξ0) - L_ref‖ ≤ (2 * r * |δ| / R + 1) / R ^ 2 := by
    have heq : (1 + ξ0) - L_ref =
        (δ : ℂ) * (((1 / (2 * lam) : ℝ) : ℂ) - w_inv) - 1 / (4 * (R : ℂ) ^ 2) := by
      dsimp [ξ0, L_ref, y]; push_cast; ring
    rw [heq]
    have hdiff_w : ((1 / (2 * lam) : ℝ) : ℂ) - w_inv =
        ((R : ℂ) - z) / ((R : ℂ) * z * starRingEnd ℂ z) := by
      dsimp [w_inv]
      have h2lam : (2 : ℂ) * (lam : ℂ) = z * starRingEnd ℂ z := by
        rw [mul_comm z, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
        dsimp [lam]; push_cast; ring
      have hcz_ne : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz_ne
      push_cast
      rw [h2lam]
      field_simp [hR_ne, hz_ne, hcz_ne]
    have hdw_norm : ‖((1 / (2 * lam) : ℝ) : ℂ) - w_inv‖ ≤ 2 * r / R ^ 3 := by
      rw [hdiff_w, norm_div, norm_sub_rev, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos), Complex.norm_conj]
      have hden : (9 / 16 : ℝ) * R ^ 3 ≤ R * ‖z‖ * ‖z‖ := by
        have h916 : (9 / 16 : ℝ) * R ^ 2 ≤ ‖z‖ * ‖z‖ := by
          have := pow_le_pow_left₀ (by positivity) hnorm_z_lo 2
          rw [mul_pow, sq] at this; linarith [show ((3 / 4 : ℝ) ^ 2) = 9 / 16 by norm_num]
        have hm := mul_le_mul_of_nonneg_left h916 (le_of_lt hR_pos)
        linarith [show R * ((9 / 16 : ℝ) * R ^ 2) = (9 / 16 : ℝ) * R ^ 3 by ring,
          show R * (‖z‖ * ‖z‖) = R * ‖z‖ * ‖z‖ by ring]
      calc
        ‖z - (R : ℂ)‖ / (R * ‖z‖ * ‖z‖) ≤ r / ((9 / 16 : ℝ) * R ^ 3) :=
          div_le_div₀ (by positivity) hz (by positivity) hden
        _ ≤ 2 * r / R ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hnn : 0 ≤ r * R ^ 3 := by positivity
          linarith [show 2 * r * ((9 / 16 : ℝ) * R ^ 3) = (9 / 8 : ℝ) * (r * R ^ 3) by ring]
    have h1 : ‖(δ : ℂ) * (((1 / (2 * lam) : ℝ) : ℂ) - w_inv)‖ ≤ (2 * r * |δ| / R) / R ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |δ| * ‖((1 / (2 * lam) : ℝ) : ℂ) - w_inv‖ ≤ |δ| * (2 * r / R ^ 3) :=
          mul_le_mul_of_nonneg_left hdw_norm (abs_nonneg δ)
        _ = (2 * r * |δ| / R) / R ^ 2 := by ring
    have h2 : ‖(1 : ℂ) / (4 * (R : ℂ) ^ 2)‖ ≤ 1 / R ^ 2 := by
      rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos), h4_norm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [pow_pos hR_pos 2]
    have htri := norm_sub_le ((δ : ℂ) * (((1 / (2 * lam) : ℝ) : ℂ) - w_inv))
      (1 / (4 * (R : ℂ) ^ 2))
    have hcomb : (2 * r * |δ| / R) / R ^ 2 + 1 / R ^ 2 = (2 * r * |δ| / R + 1) / R ^ 2 := by ring
    exact le_trans htri (by rw [← hcomb]; exact add_le_add h1 h2)
  have htri_T2 : ‖E * (1 - w_inv) ^ j - L_ref‖ ≤
      ‖E * (1 - w_inv) ^ j - Complex.exp ξ0‖ + ‖Complex.exp ξ0 - (1 + ξ0)‖ +
        ‖(1 + ξ0) - L_ref‖ := by
    have hsp : E * (1 - w_inv) ^ j - L_ref =
        (E * (1 - w_inv) ^ j - Complex.exp ξ0) + (Complex.exp ξ0 - (1 + ξ0)) +
        ((1 + ξ0) - L_ref) := by ring
    rw [hsp]
    have ha := norm_add_le ((E * (1 - w_inv) ^ j - Complex.exp ξ0) + (Complex.exp ξ0 - (1 + ξ0)))
      ((1 + ξ0) - L_ref)
    have hb := norm_add_le (E * (1 - w_inv) ^ j - Complex.exp ξ0) (Complex.exp ξ0 - (1 + ξ0))
    linarith
  have hcomb : 3 / R ^ 2 + (3 * r ^ 2 + 6 * δ ^ 2 / R ^ 2 + 1) / R ^ 2 +
      (2 * r * |δ| / R + 1) / R ^ 2 ≤
      (5 * (1 + r ^ 2) + 2 * r * |δ| / R + 6 * δ ^ 2 / R ^ 2) / R ^ 2 := by
    have h1 : 3 / R ^ 2 + (3 * r ^ 2 + 6 * δ ^ 2 / R ^ 2 + 1) / R ^ 2 +
        (2 * r * |δ| / R + 1) / R ^ 2 =
        (5 + 3 * r ^ 2 + 2 * r * |δ| / R + 6 * δ ^ 2 / R ^ 2) / R ^ 2 := by ring
    rw [h1]
    apply div_le_div_of_nonneg_right _ (sq_nonneg R)
    have hnn : 0 ≤ r ^ 2 := sq_nonneg r
    linarith
  exact le_trans htri_T2 (le_trans (add_le_add (add_le_add hstep1 hstep2) hstep3) hcomb)

private lemma shift_final_arith (R r lam lam' : ℝ)
    (hR : 8 ≤ R) (hlam_lo : (9 / 32 : ℝ) * R ^ 2 ≤ lam) (hlam_hi : lam ≤ (25 / 32 : ℝ) * R ^ 2)
    (hlam'_lo : (1 / 4 : ℝ) * R ^ 2 ≤ lam') :
    (300 * (1 + r ^ 2) ^ 2 * 1 + 300 * r ^ 2 * lam / R ^ 2 +
        15000 * (3 * lam ^ 2 + lam) / R ^ 4) / R ^ 4 +
      2 * (3 / lam) ^ 4 * (3 * lam ^ 2 + lam) +
      2 * (4 / lam') ^ 4 * (3 * lam' ^ 2 + lam') ≤
      (400 * (1 + r ^ 2) / R ^ 2) ^ 2 := by
  have hR_pos : 0 < R := by linarith
  have hR2_ge64 : (64 : ℝ) ≤ R ^ 2 := by nlinarith
  have hlam_ge18 : 18 ≤ lam := by nlinarith
  have hlam_pos : 0 < lam := by linarith
  have hlam'_ge16 : 16 ≤ lam' := by nlinarith
  have hlam'_pos : 0 < lam' := by linarith
  have h1r : (1 : ℝ) ≤ (1 + r ^ 2) ^ 2 := one_le_pow₀ (by linarith [sq_nonneg r])
  have hb_num : 300 * (1 + r ^ 2) ^ 2 * 1 + 300 * r ^ 2 * lam / R ^ 2 +
      15000 * (3 * lam ^ 2 + lam) / R ^ 4 ≤ 40000 * (1 + r ^ 2) ^ 2 := by
    have hlam_R2 : lam / R ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have hterm2 : 300 * r ^ 2 * lam / R ^ 2 ≤ 300 * (1 + r ^ 2) ^ 2 := by
      have hrew : 300 * r ^ 2 * lam / R ^ 2 = (300 * r ^ 2) * (lam / R ^ 2) := by ring
      rw [hrew]
      have h1 : r ^ 2 ≤ (1 + r ^ 2) ^ 2 := by nlinarith [sq_nonneg r]
      have hm := mul_le_mul_of_nonneg_left hlam_R2 (show (0 : ℝ) ≤ 300 * r ^ 2 by positivity)
      linarith
    have hterm3 : 15000 * (3 * lam ^ 2 + lam) / R ^ 4 ≤ 38000 := by
      have h1 : 3 * lam ^ 2 + lam ≤ 4 * lam ^ 2 := by nlinarith
      have h2 : lam ^ 2 ≤ (25 / 32 : ℝ) ^ 2 * R ^ 4 := by
        have hsq := pow_le_pow_left₀ (le_of_lt hlam_pos) hlam_hi 2
        rw [mul_pow, show (R ^ 2) ^ 2 = R ^ 4 by ring] at hsq
        exact hsq
      rw [div_le_iff₀ (by positivity)]
      have h3 : 15000 * (3 * lam ^ 2 + lam) ≤ 60000 * lam ^ 2 := by linarith
      have h4 : 60000 * lam ^ 2 ≤ 60000 * ((25 / 32 : ℝ) ^ 2 * R ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      have h5 : 60000 * ((25 / 32 : ℝ) ^ 2 * R ^ 4) ≤ 38000 * R ^ 4 := by
        have hc : 60000 * (25 / 32 : ℝ) ^ 2 ≤ 38000 := by norm_num
        have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg (le_of_lt hR_pos) 4)
        linarith [show 60000 * ((25 / 32 : ℝ) ^ 2 * R ^ 4) = 60000 * (25 / 32 : ℝ) ^ 2 * R ^ 4 by ring]
      linarith
    linarith
  have ht1_bd : 2 * (3 / lam) ^ 4 * (3 * lam ^ 2 + lam) ≤ 20000 / R ^ 4 := by
    have h1 : 3 * lam ^ 2 + lam ≤ 4 * lam ^ 2 := by nlinarith
    have h2 : 2 * (3 / lam) ^ 4 * (4 * lam ^ 2) = 648 / lam ^ 2 := by
      field_simp [ne_of_gt hlam_pos]; ring
    have h3 : R ^ 4 ≤ 16 * lam ^ 2 := by
      have ha : R ^ 2 ≤ 4 * lam := by linarith [hlam_lo, sq_nonneg R]
      have hsq := pow_le_pow_left₀ (sq_nonneg R) ha 2
      linarith [show (R ^ 2) ^ 2 = R ^ 4 by ring, show (4 * lam) ^ 2 = 16 * lam ^ 2 by ring]
    have h4 : 648 / lam ^ 2 ≤ 20000 / R ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hlam_pos 2) (by positivity)]
      nlinarith [sq_nonneg lam]
    have hle : 2 * (3 / lam) ^ 4 * (3 * lam ^ 2 + lam) ≤ 2 * (3 / lam) ^ 4 * (4 * lam ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have ht2_bd : 2 * (4 / lam') ^ 4 * (3 * lam' ^ 2 + lam') ≤ 40000 / R ^ 4 := by
    have h1 : 3 * lam' ^ 2 + lam' ≤ 4 * lam' ^ 2 := by nlinarith
    have h2 : 2 * (4 / lam') ^ 4 * (4 * lam' ^ 2) = 2048 / lam' ^ 2 := by
      field_simp [ne_of_gt hlam'_pos]; ring
    have h3 : R ^ 4 ≤ 16 * lam' ^ 2 := by
      have ha : R ^ 2 ≤ 4 * lam' := by linarith [hlam'_lo]
      have hsq := pow_le_pow_left₀ (sq_nonneg R) ha 2
      linarith [show (R ^ 2) ^ 2 = R ^ 4 by ring, show (4 * lam') ^ 2 = 16 * lam' ^ 2 by ring]
    have h4 : 2048 / lam' ^ 2 ≤ 40000 / R ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hlam'_pos 2) (by positivity)]
      nlinarith [sq_nonneg lam']
    have hle : 2 * (4 / lam') ^ 4 * (3 * lam' ^ 2 + lam') ≤ 2 * (4 / lam') ^ 4 * (4 * lam' ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hdiv_mono : (300 * (1 + r ^ 2) ^ 2 * 1 + 300 * r ^ 2 * lam / R ^ 2 +
      15000 * (3 * lam ^ 2 + lam) / R ^ 4) / R ^ 4 ≤ 40000 * (1 + r ^ 2) ^ 2 / R ^ 4 :=
    div_le_div_of_nonneg_right hb_num (by positivity)
  have htot_bd : (40000 * (1 + r ^ 2) ^ 2) / R ^ 4 + 20000 / R ^ 4 + 40000 / R ^ 4 ≤
      (400 * (1 + r ^ 2) / R ^ 2) ^ 2 := by
    rw [div_pow, mul_pow, show (R ^ 2) ^ 2 = R ^ 4 by ring]
    have hsum : (40000 * (1 + r ^ 2) ^ 2) / R ^ 4 + 20000 / R ^ 4 + 40000 / R ^ 4 =
        (40000 * (1 + r ^ 2) ^ 2 + 60000) / R ^ 4 := by ring
    rw [hsum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h400 : (400 : ℝ) ^ 2 = 160000 := by norm_num
    rw [h400]
    linarith
  linarith

private lemma shift_coherent_bound_real (R r : ℝ) (z : ℂ)
    (hR : 8 ≤ R) (hr : 2 ≤ r) (h4r : 4 * r ≤ R) (hz : ‖z - (R : ℂ)‖ ≤ r) :
    Summable (fun j : ℕ => ‖shiftCoherentTerm (R : ℂ) z j‖ ^ 2) ∧
    ∑' j : ℕ, ‖shiftCoherentTerm (R : ℂ) z j‖ ^ 2 ≤
      (400 * (1 + r ^ 2) / R ^ 2) ^ 2 := by
  have hR_pos : 0 < R := by linarith
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR_pos
  have hnorm_z_lo : (3 / 4 : ℝ) * R ≤ ‖z‖ := by
    have h1 := norm_sub_norm_le (R : ℂ) z
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)] at h1
    linarith
  have hnorm_z_hi : ‖z‖ ≤ (5 / 4 : ℝ) * R := by
    have h1 := norm_add_le (R : ℂ) (z - (R : ℂ))
    rw [add_sub_cancel, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)] at h1
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
  set lam : ℝ := Complex.normSq z / 2
  have hlam_eq : lam = ‖z‖ ^ 2 / 2 := by dsimp [lam]; rw [Complex.normSq_eq_norm_sq]
  have hlam_lo : (9 / 32 : ℝ) * R ^ 2 ≤ lam := by rw [hlam_eq]; nlinarith
  have hlam_hi : lam ≤ (25 / 32 : ℝ) * R ^ 2 := by rw [hlam_eq]; nlinarith
  have hlam_ge18 : 18 ≤ lam := by nlinarith
  have hlam_pos : 0 < lam := by linarith
  set z' : ℂ := z + (-(R : ℂ) / ((Complex.normSq (R : ℂ) : ℝ) : ℂ))
  have hz'_eq : z' = z - (1 / (R : ℂ)) := by
    dsimp [z']
    rw [Complex.normSq_ofReal]
    push_cast
    field_simp [hR_ne]
    ring
  set lam' : ℝ := Complex.normSq z' / 2
  have hlam'_diff : |lam' - lam| ≤ 2 := by
    have hnsq : Complex.normSq z' = Complex.normSq z - 2 * z.re / R + 1 / R ^ 2 := by
      rw [hz'_eq, Complex.normSq_apply, Complex.normSq_apply]
      have hre : (z - 1 / (R : ℂ)).re = z.re - 1 / R := by
        rw [Complex.sub_re, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
      have him : (z - 1 / (R : ℂ)).im = z.im := by
        rw [Complex.sub_im, one_div, ← Complex.ofReal_inv, Complex.ofReal_im, sub_zero]
      rw [hre, him]
      field_simp [ne_of_gt hR_pos]
      ring
    have hu_le : |z.re - R| ≤ r := by
      have : (z - (R : ℂ)).re = z.re - R := by simp
      rw [← this]; exact le_trans (Complex.abs_re_le_norm _) hz
    have hdiff : lam' - lam = -(1 + (z.re - R) / R) + 1 / (2 * R ^ 2) := by
      dsimp [lam', lam]
      rw [hnsq]
      field_simp [ne_of_gt hR_pos]
      ring
    rw [hdiff, abs_le]
    have huR : |(z.re - R) / R| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]; linarith
    have h12R : 1 / (2 * R ^ 2) ≤ 1 / 128 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h12R_nn : 0 ≤ 1 / (2 * R ^ 2) := by positivity
    constructor <;> linarith [(abs_le.mp huR).1, (abs_le.mp huR).2]
  have hlam'_lo : (1 / 4 : ℝ) * R ^ 2 ≤ lam' := by
    have h1 : lam - 2 ≤ lam' := by linarith [(abs_le.mp hlam'_diff).1]
    nlinarith [hlam_lo, hR]
  have hlam'_pos : 0 < lam' := by nlinarith
  have htriv_bound : ∀ j : ℕ, ‖shiftCoherentTerm (R : ℂ) z j‖ ^ 2 ≤
      2 * poissonWeight lam (j + 1) + 2 * poissonWeight lam' j := by
    intro j
    dsimp only [shiftCoherentTerm]
    have hRnorm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
    have hphase_norm : ‖starRingEnd ℂ (R : ℂ) / (‖(R : ℂ)‖ : ℂ) *
        Complex.exp ((starRingEnd ℂ (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * z -
          (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * starRingEnd ℂ z) / 4)‖ = 1 := by
      rw [norm_mul, Complex.conj_ofReal, hRnorm, div_self hR_ne, norm_one, one_mul, Complex.norm_exp]
      have hre0 : ((starRingEnd ℂ (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * z -
          (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * starRingEnd ℂ z) / 4).re = 0 := by
        have ha_real : starRingEnd ℂ (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) =
            -(R : ℂ) / ↑(Complex.normSq (R : ℂ)) := by
          rw [map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]
        rw [ha_real]
        set aR : ℝ := -(R / Complex.normSq (R : ℂ))
        have hcast : -(R : ℂ) / (Complex.normSq (R : ℂ) : ℂ) = (aR : ℂ) := by
          dsimp [aR]; push_cast; ring
        rw [hcast]
        simp [Complex.sub_re, Complex.mul_re]
      rw [hre0, Real.exp_zero]
    have htri : ‖coherentCoeff z (j + 1) -
        starRingEnd ℂ (R : ℂ) / (‖(R : ℂ)‖ : ℂ) *
          Complex.exp ((starRingEnd ℂ (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * z -
            (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * starRingEnd ℂ z) / 4) *
          coherentCoeff z' j‖ ≤
        ‖coherentCoeff z (j + 1)‖ + ‖coherentCoeff z' j‖ := by
      calc
        _ ≤ ‖coherentCoeff z (j + 1)‖ + ‖starRingEnd ℂ (R : ℂ) / (‖(R : ℂ)‖ : ℂ) *
              Complex.exp ((starRingEnd ℂ (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * z -
                (-(R : ℂ) / ↑(Complex.normSq (R : ℂ))) * starRingEnd ℂ z) / 4) *
              coherentCoeff z' j‖ := norm_sub_le _ _
        _ = ‖coherentCoeff z (j + 1)‖ + ‖coherentCoeff z' j‖ := by
            rw [norm_mul, hphase_norm, one_mul]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2ab : (‖coherentCoeff z (j + 1)‖ + ‖coherentCoeff z' j‖) ^ 2 ≤
        2 * ‖coherentCoeff z (j + 1)‖ ^ 2 + 2 * ‖coherentCoeff z' j‖ ^ 2 := by
      nlinarith [sq_nonneg (‖coherentCoeff z (j + 1)‖ - ‖coherentCoeff z' j‖)]
    have hle := le_trans hsq h2ab
    rw [norm_coherentCoeff_sq z (j + 1), norm_coherentCoeff_sq z' j] at hle
    exact hle
  have hmom := poisson_centered_moments lam
  have hmom' := poisson_centered_moments lam'
  have hsumm_shift : Summable (fun j : ℕ => poissonWeight lam (j + 1)) :=
    (summable_nat_add_iff 1).mpr hmom.1.summable
  have hsumm : Summable (fun j : ℕ => ‖shiftCoherentTerm (R : ℂ) z j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) htriv_bound
      ((hsumm_shift.mul_left 2).add (hmom'.1.summable.mul_left 2))
  refine ⟨hsumm, ?_⟩
  let M_bulk : ℝ → ℝ := fun δ =>
    (300 * (1 + r ^ 2) ^ 2 + 300 * r ^ 2 * δ ^ 2 / R ^ 2 + 15000 * δ ^ 4 / R ^ 4) / R ^ 4
  let g : ℕ → ℝ := fun j =>
    M_bulk ((j : ℝ) - lam) * poissonWeight lam j +
    2 * (3 / lam) ^ 4 * (((j + 1 : ℕ) : ℝ) - lam) ^ 4 * poissonWeight lam (j + 1) +
    2 * (4 / lam') ^ 4 * ((j : ℝ) - lam') ^ 4 * poissonWeight lam' j
  have hpw_nn : ∀ μ ≥ 0, ∀ j, 0 ≤ poissonWeight μ j := fun μ hμ j => by
    unfold poissonWeight; positivity
  have hpt_le : ∀ j : ℕ, ‖shiftCoherentTerm (R : ℂ) z j‖ ^ 2 ≤ g j := by
    intro j
    by_cases hbulk : |(j : ℝ) - lam| < lam / 2
    · set δ : ℝ := (j : ℝ) - lam
      have hT1 := shift_bulk_T1_bound R r z j hR hr h4r hz hbulk
      have hT2 := shift_bulk_T2_bound R r z j hR hr h4r hz hbulk
      set T1 : ℂ := starRingEnd ℂ z / (Real.sqrt (2 * ((j : ℝ) + 1)) : ℂ)
      set T2 : ℂ :=
        Complex.exp ((2 * starRingEnd ℂ z / (R : ℂ) - 1 / ((R : ℂ) ^ 2)) / 4) *
          (1 - 1 / ((R : ℂ) * starRingEnd ℂ z)) ^ j
      set L_ref : ℂ := 1 - Complex.I * ((z.im / R : ℝ) : ℂ) - ((δ / (2 * lam) : ℝ) : ℂ)
      have hT12 : ‖T1 - T2‖ ≤
          (10 * (1 + r ^ 2) + 10 * r * |δ| / R + 70 * δ ^ 2 / R ^ 2) / R ^ 2 := by
        have hsp : T1 - T2 = (T1 - L_ref) - (T2 - L_ref) := by ring
        rw [hsp]
        have htri := norm_sub_le (T1 - L_ref) (T2 - L_ref)
        have hcomb : (5 * (1 + r ^ 2) + 8 * r * |δ| / R + 64 * δ ^ 2 / R ^ 2) / R ^ 2 +
            (5 * (1 + r ^ 2) + 2 * r * |δ| / R + 6 * δ ^ 2 / R ^ 2) / R ^ 2 =
            (10 * (1 + r ^ 2) + 10 * r * |δ| / R + 70 * δ ^ 2 / R ^ 2) / R ^ 2 := by ring
        linarith
      have hT12_sq : ‖T1 - T2‖ ^ 2 ≤ M_bulk δ := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hT12 2
        have h3 : ((10 * (1 + r ^ 2) + 10 * r * |δ| / R + 70 * δ ^ 2 / R ^ 2) / R ^ 2) ^ 2 ≤
            M_bulk δ := by
          dsimp [M_bulk]
          rw [div_pow, show (R ^ 2) ^ 2 = R ^ 4 by ring]
          apply div_le_div_of_nonneg_right _ (by positivity)
          set a1 := 10 * (1 + r ^ 2); set a2 := 10 * r * |δ| / R; set a3 := 70 * δ ^ 2 / R ^ 2
          have hcs : (a1 + a2 + a3) ^ 2 ≤ 3 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
            nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a2 - a3), sq_nonneg (a3 - a1)]
          have ha1 : 3 * a1 ^ 2 = 300 * (1 + r ^ 2) ^ 2 := by dsimp [a1]; ring
          have ha2 : 3 * a2 ^ 2 = 300 * r ^ 2 * δ ^ 2 / R ^ 2 := by
            dsimp [a2]; rw [div_pow, mul_pow, mul_pow, sq_abs]; ring
          have ha3 : 3 * a3 ^ 2 = 14700 * δ ^ 4 / R ^ 4 := by
            dsimp [a3]; rw [div_pow, mul_pow]; ring
          have hcs3 : 3 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) = 3 * a1 ^ 2 + 3 * a2 ^ 2 + 3 * a3 ^ 2 := by
            ring
          have hnn : 0 ≤ δ ^ 4 / R ^ 4 := by positivity
          have h147 : 14700 * δ ^ 4 / R ^ 4 = 14700 * (δ ^ 4 / R ^ 4) := by ring
          have h150 : 15000 * δ ^ 4 / R ^ 4 = 15000 * (δ ^ 4 / R ^ 4) := by ring
          linarith
        exact le_trans hsq h3
      have hmain : ‖shiftCoherentTerm (R : ℂ) z j‖ ^ 2 ≤ M_bulk δ * poissonWeight lam j := by
        rw [shift_bulk_factor R z j hR_pos hz_ne, norm_mul, mul_pow, norm_coherentCoeff_sq z j,
          mul_comm]
        exact mul_le_mul_of_nonneg_right hT12_sq (hpw_nn lam (le_of_lt hlam_pos) j)
      have hnn1 : 0 ≤ 2 * (3 / lam) ^ 4 * (((j + 1 : ℕ) : ℝ) - lam) ^ 4 * poissonWeight lam (j + 1) :=
        mul_nonneg (by positivity) (hpw_nn lam (le_of_lt hlam_pos) (j + 1))
      have hnn2 : 0 ≤ 2 * (4 / lam') ^ 4 * ((j : ℝ) - lam') ^ 4 * poissonWeight lam' j :=
        mul_nonneg (by positivity) (hpw_nn lam' (le_of_lt hlam'_pos) j)
      dsimp [g]
      linarith
    · push Not at hbulk
      have h1 : lam / 3 ≤ |((j + 1 : ℕ) : ℝ) - lam| := by
        have htri : |(j : ℝ) - lam| ≤ |((j + 1 : ℕ) : ℝ) - lam| + 1 := by
          have : (j : ℝ) - lam = (((j + 1 : ℕ) : ℝ) - lam) - 1 := by push_cast; ring
          rw [this]
          simpa using abs_sub (((j + 1 : ℕ) : ℝ) - lam) 1
        linarith
      have h2 : lam' / 4 ≤ |(j : ℝ) - lam'| := by
        have htri : |(j : ℝ) - lam| ≤ |(j : ℝ) - lam'| + |lam' - lam| := by
          have : (j : ℝ) - lam = ((j : ℝ) - lam') + (lam' - lam) := by ring
          rw [this]; exact abs_add_le _ _
        have hlam'_le : lam' ≤ lam + 2 := by linarith [(abs_le.mp hlam'_diff).2]
        linarith
      have hcheb1 : 1 ≤ (3 / lam) ^ 4 * (((j + 1 : ℕ) : ℝ) - lam) ^ 4 := by
        have hge1 : 1 ≤ (3 / lam) * |((j + 1 : ℕ) : ℝ) - lam| := by
          rw [div_mul_eq_mul_div, one_le_div hlam_pos]; linarith
        have hpow := pow_le_pow_left₀ zero_le_one hge1 4
        have habs4 : |((j + 1 : ℕ) : ℝ) - lam| ^ 4 = (((j + 1 : ℕ) : ℝ) - lam) ^ 4 := by
          have : (4 : ℕ) = 2 * 2 := rfl
          rw [this, pow_mul, sq_abs, ← pow_mul]
        rw [one_pow, mul_pow, habs4] at hpow
        exact hpow
      have hcheb2 : 1 ≤ (4 / lam') ^ 4 * ((j : ℝ) - lam') ^ 4 := by
        have hge1 : 1 ≤ (4 / lam') * |(j : ℝ) - lam'| := by
          rw [div_mul_eq_mul_div, one_le_div hlam'_pos]; linarith
        have hpow := pow_le_pow_left₀ zero_le_one hge1 4
        have habs4 : |(j : ℝ) - lam'| ^ 4 = ((j : ℝ) - lam') ^ 4 := by
          have : (4 : ℕ) = 2 * 2 := rfl
          rw [this, pow_mul, sq_abs, ← pow_mul]
        rw [one_pow, mul_pow, habs4] at hpow
        exact hpow
      have ht1 : 2 * poissonWeight lam (j + 1) ≤
          2 * (3 / lam) ^ 4 * (((j + 1 : ℕ) : ℝ) - lam) ^ 4 * poissonWeight lam (j + 1) := by
        have hnn := hpw_nn lam (le_of_lt hlam_pos) (j + 1)
        nlinarith
      have ht2 : 2 * poissonWeight lam' j ≤
          2 * (4 / lam') ^ 4 * ((j : ℝ) - lam') ^ 4 * poissonWeight lam' j := by
        have hnn := hpw_nn lam' (le_of_lt hlam'_pos) j
        nlinarith
      have hbulk_nn : 0 ≤ M_bulk ((j : ℝ) - lam) * poissonWeight lam j := by
        dsimp [M_bulk]
        exact mul_nonneg (by positivity) (hpw_nn lam (le_of_lt hlam_pos) j)
      dsimp [g]
      linarith [htriv_bound j]
  have hS_bulk : HasSum (fun j : ℕ => M_bulk ((j : ℝ) - lam) * poissonWeight lam j)
      ((300 * (1 + r ^ 2) ^ 2 * 1 + 300 * r ^ 2 * lam / R ^ 2 +
        15000 * (3 * lam ^ 2 + lam) / R ^ 4) / R ^ 4) := by
    have h1 := hmom.1.mul_left (300 * (1 + r ^ 2) ^ 2 / R ^ 4)
    have h2 := hmom.2.1.mul_left (300 * r ^ 2 / R ^ 6)
    have h3 := hmom.2.2.mul_left (15000 / R ^ 8)
    have htot := (h1.add h2).add h3
    have hval : 300 * (1 + r ^ 2) ^ 2 / R ^ 4 * 1 + 300 * r ^ 2 / R ^ 6 * lam +
        15000 / R ^ 8 * (3 * lam ^ 2 + lam) =
        (300 * (1 + r ^ 2) ^ 2 * 1 + 300 * r ^ 2 * lam / R ^ 2 +
          15000 * (3 * lam ^ 2 + lam) / R ^ 4) / R ^ 4 := by
      field_simp [ne_of_gt hR_pos]
    rw [hval] at htot
    exact htot.congr_fun (fun j => by dsimp [M_bulk]; field_simp [ne_of_gt hR_pos])
  have hS_t1_summ : Summable (fun j : ℕ =>
      2 * (3 / lam) ^ 4 * (((j + 1 : ℕ) : ℝ) - lam) ^ 4 * poissonWeight lam (j + 1)) := by
    have h0 : Summable (fun k : ℕ => 2 * (3 / lam) ^ 4 * (((k : ℝ) - lam) ^ 4 * poissonWeight lam k)) :=
      hmom.2.2.summable.mul_left _
    have h1 := (summable_nat_add_iff 1).mpr h0
    exact h1.congr (fun j => by ring)
  have hS_t1_le : (∑' j : ℕ,
      2 * (3 / lam) ^ 4 * (((j + 1 : ℕ) : ℝ) - lam) ^ 4 * poissonWeight lam (j + 1)) ≤
      2 * (3 / lam) ^ 4 * (3 * lam ^ 2 + lam) := by
    have h0 : HasSum (fun k : ℕ => 2 * (3 / lam) ^ 4 * (((k : ℝ) - lam) ^ 4 * poissonWeight lam k))
        (2 * (3 / lam) ^ 4 * (3 * lam ^ 2 + lam)) := hmom.2.2.mul_left _
    have hsplit := h0.summable.sum_add_tsum_nat_add 1
    rw [h0.tsum_eq, Finset.sum_range_one] at hsplit
    have h0nn : 0 ≤ 2 * (3 / lam) ^ 4 * ((((0 : ℕ) : ℝ) - lam) ^ 4 * poissonWeight lam 0) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (hpw_nn lam (le_of_lt hlam_pos) 0))
    have heq : (∑' j : ℕ, 2 * (3 / lam) ^ 4 * (((j + 1 : ℕ) : ℝ) - lam) ^ 4 * poissonWeight lam (j + 1)) =
        ∑' j : ℕ, 2 * (3 / lam) ^ 4 * ((((j + 1 : ℕ) : ℝ) - lam) ^ 4 * poissonWeight lam (j + 1)) := by
      congr 1; ext j; ring
    rw [heq]
    linarith
  have hS_t2 : HasSum (fun j : ℕ =>
      2 * (4 / lam') ^ 4 * ((j : ℝ) - lam') ^ 4 * poissonWeight lam' j)
      (2 * (4 / lam') ^ 4 * (3 * lam' ^ 2 + lam')) :=
    (hmom'.2.2.mul_left (2 * (4 / lam') ^ 4)).congr_fun (fun j => by ring)
  have hg_summ : Summable g := (hS_bulk.summable.add hS_t1_summ).add hS_t2.summable
  have htsum_g : ∑' j : ℕ, g j ≤
      (300 * (1 + r ^ 2) ^ 2 * 1 + 300 * r ^ 2 * lam / R ^ 2 +
        15000 * (3 * lam ^ 2 + lam) / R ^ 4) / R ^ 4 +
      2 * (3 / lam) ^ 4 * (3 * lam ^ 2 + lam) +
      2 * (4 / lam') ^ 4 * (3 * lam' ^ 2 + lam') := by
    have hadd : ∑' j : ℕ, g j =
        (∑' j : ℕ, M_bulk ((j : ℝ) - lam) * poissonWeight lam j) +
        (∑' j : ℕ, 2 * (3 / lam) ^ 4 * (((j + 1 : ℕ) : ℝ) - lam) ^ 4 * poissonWeight lam (j + 1)) +
        (∑' j : ℕ, 2 * (4 / lam') ^ 4 * ((j : ℝ) - lam') ^ 4 * poissonWeight lam' j) := by
      dsimp [g]
      rw [(hS_bulk.summable.add hS_t1_summ).tsum_add hS_t2.summable,
        hS_bulk.summable.tsum_add hS_t1_summ]
    rw [hadd, hS_bulk.tsum_eq, hS_t2.tsum_eq]
    linarith
  have htsum_le := hsumm.tsum_le_tsum hpt_le hg_summ
  exact le_trans htsum_le (le_trans htsum_g (shift_final_arith R r lam lam' hR hlam_lo hlam_hi hlam'_lo))

private lemma shift_coherent_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (x z : ℂ) (r : ℝ),
      8 ≤ ‖x‖ → 2 ≤ r → 4 * r ≤ ‖x‖ → ‖z - x‖ ≤ r →
      Summable (fun j : ℕ => ‖shiftCoherentTerm x z j‖ ^ 2) ∧
      Real.sqrt (∑' j : ℕ, ‖shiftCoherentTerm x z j‖ ^ 2) ≤ C * (1 + r ^ 2) / ‖x‖ ^ 2 := by
  refine ⟨400, by norm_num, fun x z r hx hr h4r hzx => ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  set u : ℂ := starRingEnd ℂ x / (‖x‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hx_pos), div_self (ne_of_gt hx_pos)]
  have hrot_dist : ‖z * u - (‖x‖ : ℂ)‖ ≤ r := by
    have hxu : x * u = (‖x‖ : ℂ) := by
      dsimp [u]
      have hx_ne : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx_pos
      have hmul : x * starRingEnd ℂ x = (‖x‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.conj_mul']
      rw [mul_div_assoc', hmul]
      field_simp [hx_ne]
    have hsub : z * u - (‖x‖ : ℂ) = (z - x) * u := by rw [sub_mul, hxu]
    rw [hsub, norm_mul, hu_norm, mul_one]
    exact hzx
  have hreal := shift_coherent_bound_real ‖x‖ r (z * u) hx hr h4r hrot_dist
  have hterm_eq : (fun j : ℕ => ‖shiftCoherentTerm x z j‖ ^ 2) =
      (fun j : ℕ => ‖shiftCoherentTerm (‖x‖ : ℂ) (z * u) j‖ ^ 2) := by
    ext j; rw [shiftCoherentTerm_rot_inv x z hx_pos j]
  rw [hterm_eq]
  refine ⟨hreal.1, ?_⟩
  calc
    Real.sqrt (∑' j : ℕ, ‖shiftCoherentTerm (‖x‖ : ℂ) (z * u) j‖ ^ 2)
      ≤ Real.sqrt ((400 * (1 + r ^ 2) / ‖x‖ ^ 2) ^ 2) := Real.sqrt_le_sqrt hreal.2
    _ = 400 * (1 + r ^ 2) / ‖x‖ ^ 2 := Real.sqrt_sq (by positivity)

/-! ## Parts 4 & 5: Finite-Dimensional Isometric Dilation and Skew-Adjoint Block Exponential -/

private lemma isometric_dilation_algebra (n m : ℕ)
    (K₁ K₂ : Matrix (Fin m) (Fin n) ℂ) (R : Matrix (Fin m) (Fin m) ℂ)
    (hK : K₁ * K₁.conjTranspose = K₂ * K₂.conjTranspose)
    (hRh : R.conjTranspose = R)
    (hR2 : R * R = 1 - K₁ * K₁.conjTranspose) :
    let J₁ : Matrix (Fin n ⊕ Fin m) (Fin m) ℂ := Matrix.of (Sum.elim K₁.conjTranspose R)
    let J₂ : Matrix (Fin n ⊕ Fin m) (Fin m) ℂ := Matrix.of (Sum.elim K₂.conjTranspose R)
    J₁.conjTranspose * J₁ = 1 ∧
    J₂.conjTranspose * J₂ = 1 ∧
    J₁ - J₂ = Matrix.of (Sum.elim (K₁.conjTranspose - K₂.conjTranspose) 0) := by
  intro J₁ J₂
  have hprod : ∀ (K : Matrix (Fin m) (Fin n) ℂ),
      K * K.conjTranspose = K₁ * K₁.conjTranspose →
      (Matrix.of (Sum.elim K.conjTranspose R)).conjTranspose *
        Matrix.of (Sum.elim K.conjTranspose R) = 1 := by
    intro K hKe
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin n,
        (Matrix.of (Sum.elim K.conjTranspose R)).conjTranspose a (Sum.inl i) *
          Matrix.of (Sum.elim K.conjTranspose R) (Sum.inl i) b =
        (K * K.conjTranspose) a b := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp [Matrix.conjTranspose_apply, Sum.elim]
    have h2 : ∑ j : Fin m,
        (Matrix.of (Sum.elim K.conjTranspose R)).conjTranspose a (Sum.inr j) *
          Matrix.of (Sum.elim K.conjTranspose R) (Sum.inr j) b =
        (R.conjTranspose * R) a b := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      simp [Matrix.conjTranspose_apply, Sum.elim]
    rw [h1, h2, hRh, hKe, hR2]
    simp
  refine ⟨hprod K₁ rfl, hprod K₂ hK.symm, ?_⟩
  ext (i | j) b
  · simp [J₁, J₂, Sum.elim]
  · simp [J₁, J₂, Sum.elim]

private lemma block_skew_gen_exp (p m : ℕ) (J : Matrix (Fin p) (Fin m) ℂ)
    (hJ : J.conjTranspose * J = 1) :
    (blockSkewGen J).conjTranspose = -(blockSkewGen J) ∧
    (NormedSpace.exp (blockSkewGen J)).conjTranspose *
      NormedSpace.exp (blockSkewGen J) = 1 ∧
    ∀ f : Fin m → ℂ,
      (NormedSpace.exp (blockSkewGen J)).mulVec (Sum.elim 0 f) = Sum.elim (J.mulVec f) 0 := by
  set A : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℂ := Matrix.fromBlocks 0 J (-J.conjTranspose) 0
  have hA_skew : A.conjTranspose = -A := by
    dsimp [A]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
    simp
  have hG_skew : (blockSkewGen J).conjTranspose = -(blockSkewGen J) := by
    unfold blockSkewGen
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA_skew, smul_neg]
  have hA2 : A * A = Matrix.fromBlocks (-(J * J.conjTranspose)) 0 0 (-1) := by
    dsimp [A]
    rw [Matrix.fromBlocks_multiply]
    simp [hJ]
  have hA3 : A * (A * A) = -A := by
    rw [hA2]
    dsimp [A]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    have hJJJ : J.conjTranspose * (J * J.conjTranspose) = J.conjTranspose := by
      rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
    simp [hJJJ]
  -- Exact powers of A via A^3 = -A
  have hA_pow : ∀ n : ℕ,
      A ^ n = (if n = 0 then (1 + A * A) else 0) +
        (if Odd n then ((-1 : ℂ) ^ (n / 2)) • A else 0) -
        (if Even n then ((-1 : ℂ) ^ (n / 2)) • (A * A) else 0) := by
    intro n
    have hodd : ∀ k : ℕ, A ^ (2 * k + 1) = ((-1 : ℂ) ^ k) • A := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [hstep, pow_add, pow_two, ihk, smul_mul_assoc, hA3, pow_succ, mul_neg_one, neg_smul,
          smul_neg]
    have heven : ∀ k : ℕ, A ^ (2 * k + 2) = ((-1 : ℂ) ^ k) • (A * A) := by
      intro k
      induction k with
      | zero => simp [pow_two]
      | succ k ihk =>
        have hstep : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
        have hA4 : (A * A) * (A * A) = -(A * A) := by
          calc
            (A * A) * (A * A) = A * (A * (A * A)) := by simp [Matrix.mul_assoc]
            _ = -(A * A) := by rw [hA3, Matrix.mul_neg]
        rw [hstep, pow_add, pow_two, ihk, smul_mul_assoc, hA4, pow_succ, mul_neg_one, neg_smul,
          smul_neg]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · cases k with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0; simp
      | succ r =>
        have hn : n = 2 * r + 2 := by omega
        subst hn
        have hn_ne : 2 * r + 2 ≠ 0 := by omega
        have hne_odd : ¬ Odd (2 * r + 2) := by intro ⟨m, hm⟩; omega
        have hev : Even (2 * r + 2) := ⟨r + 1, by omega⟩
        have hdiv : (2 * r + 2) / 2 = r + 1 := by omega
        simp only [hn_ne, hne_odd, hev, ↓reduceIte, hdiv, heven r, pow_succ, mul_neg_one,
          neg_smul, zero_add, zero_sub, neg_neg]
    · subst hk
      have hn_ne : 2 * k + 1 ≠ 0 := by omega
      have hodd_n : Odd (2 * k + 1) := ⟨k, rfl⟩
      have hne_ev : ¬ Even (2 * k + 1) := by intro ⟨m, hm⟩; omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [hn_ne, hodd_n, hne_ev, ↓reduceIte, hdiv, hodd k, zero_add, sub_zero]
  set θ : ℂ := ((Real.pi / 2 : ℝ) : ℂ)
  have hpos : HasSum (fun n : ℕ => (Complex.I * θ) ^ n / (n.factorial : ℂ))
      (Complex.exp (Complex.I * θ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (Complex.I * θ)
  have hneg : HasSum (fun n : ℕ => (-(Complex.I * θ)) ^ n / (n.factorial : ℂ))
      (Complex.exp (-(Complex.I * θ))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-(Complex.I * θ))
  have hcos_val : (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ))) / 2 = 0 := by
    have h1 : Complex.exp (Complex.I * θ) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      dsimp [θ]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have h2 : Complex.exp (-(Complex.I * θ)) = -Complex.I := by
      have hneg' : -(Complex.I * θ) = (-θ) * Complex.I := by ring
      rw [hneg', Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      dsimp [θ]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [h1, h2]
    simp
  have hsin_val : (Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * θ))) / (2 * Complex.I) = 1 := by
    have h1 : Complex.exp (Complex.I * θ) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      dsimp [θ]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have h2 : Complex.exp (-(Complex.I * θ)) = -Complex.I := by
      have hneg' : -(Complex.I * θ) = (-θ) * Complex.I := by ring
      rw [hneg', Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      dsimp [θ]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [h1, h2]
    have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hnum : Complex.I - -Complex.I = 2 * Complex.I := by ring
    rw [hnum, div_self hne]
  have hcos_sum : HasSum (fun n : ℕ =>
      if Even n then (-1 : ℂ) ^ (n / 2) * θ ^ n / (n.factorial : ℂ) else 0) 0 := by
    have h := (hpos.add hneg).div_const 2
    rw [hcos_val] at h
    refine h.congr_fun (fun n => ?_)
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hev : Even n := ⟨k, hk⟩
      have hdiv : n / 2 = k := by omega
      simp only [hev, ↓reduceIte, hdiv]
      have hneg_pow : (-(Complex.I * θ)) ^ n = (Complex.I * θ) ^ n := by
        rw [hk, ← two_mul, pow_mul, neg_sq, ← pow_mul]
      have hI_pow : (Complex.I * θ) ^ n = (-1 : ℂ) ^ k * θ ^ n := by
        rw [mul_pow, hk, ← two_mul, pow_mul, Complex.I_sq]
      rw [hneg_pow, hI_pow]; ring
    · have hne : ¬ Even n := by rw [hk]; intro ⟨m, hm⟩; omega
      simp only [hne, ↓reduceIte]
      have hneg_pow : (-(Complex.I * θ)) ^ n = -((Complex.I * θ) ^ n) := by
        rw [hk, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      rw [hneg_pow]; ring
  have hsin_sum : HasSum (fun n : ℕ =>
      if Odd n then (-1 : ℂ) ^ (n / 2) * θ ^ n / (n.factorial : ℂ) else 0) 1 := by
    have h := (hpos.sub hneg).div_const (2 * Complex.I)
    rw [hsin_val] at h
    refine h.congr_fun (fun n => ?_)
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hne : ¬ Odd n := by rw [hk]; intro ⟨m, hm⟩; omega
      simp only [hne, ↓reduceIte]
      have hneg_pow : (-(Complex.I * θ)) ^ n = (Complex.I * θ) ^ n := by
        rw [hk, ← two_mul, pow_mul, neg_sq, ← pow_mul]
      rw [hneg_pow]; ring
    · have hodd : Odd n := ⟨k, hk⟩
      have hdiv : n / 2 = k := by omega
      simp only [hodd, ↓reduceIte, hdiv]
      have hneg_pow : (-(Complex.I * θ)) ^ n = -((Complex.I * θ) ^ n) := by
        rw [hk, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      have hI_pow : (Complex.I * θ) ^ n = Complex.I * ((-1 : ℂ) ^ k * θ ^ n) := by
        rw [mul_pow, hk, pow_succ, pow_mul, Complex.I_sq]; ring
      rw [hneg_pow, hI_pow]
      have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      field_simp [hne]
      ring
  have hexp_hasSum : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (θ • A) ^ n) (1 + A + A * A) := by
    have h0 : HasSum (fun n : ℕ => if n = 0 then (1 + A * A) else 0) (1 + A * A) :=
      hasSum_ite_eq 0 _
    have h1 : HasSum (fun n : ℕ =>
        (if Odd n then (-1 : ℂ) ^ (n / 2) * θ ^ n / (n.factorial : ℂ) else 0) • A) A := by
      simpa using hsin_sum.smul_const A
    have h2 : HasSum (fun n : ℕ =>
        (if Even n then (-1 : ℂ) ^ (n / 2) * θ ^ n / (n.factorial : ℂ) else 0) • (A * A)) 0 := by
      simpa using hcos_sum.smul_const (A * A)
    have hcomb := (h0.add h1).sub h2
    have hval : (1 + A * A) + A - 0 = 1 + A + A * A := by abel
    rw [hval] at hcomb
    refine hcomb.congr_fun (fun n => ?_)
    rw [smul_pow, smul_smul, hA_pow n, smul_sub, smul_add]
    have hterm0 : ((n.factorial : ℂ)⁻¹ * θ ^ n) • (if n = 0 then 1 + A * A else 0) =
        if n = 0 then 1 + A * A else 0 := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · simp [hn0]
    have hterm1 : ((n.factorial : ℂ)⁻¹ * θ ^ n) • (if Odd n then (-1 : ℂ) ^ (n / 2) • A else 0) =
        (if Odd n then (-1 : ℂ) ^ (n / 2) * θ ^ n / (n.factorial : ℂ) else 0) • A := by
      by_cases ho : Odd n
      · simp only [ho, ↓reduceIte, smul_smul]
        congr 1; ring
      · simp [ho]
    have hterm2 : ((n.factorial : ℂ)⁻¹ * θ ^ n) • (if Even n then (-1 : ℂ) ^ (n / 2) • (A * A) else 0) =
        (if Even n then (-1 : ℂ) ^ (n / 2) * θ ^ n / (n.factorial : ℂ) else 0) • (A * A) := by
      by_cases he : Even n
      · simp only [he, ↓reduceIte, smul_smul]
        congr 1; ring
      · simp [he]
    rw [hterm0, hterm1, hterm2]
  have hexp_eq : NormedSpace.exp (blockSkewGen J) =
      Matrix.fromBlocks (1 - J * J.conjTranspose) J (-J.conjTranspose) 0 := by
    have h1 : NormedSpace.exp (blockSkewGen J) = 1 + A + A * A := by
      unfold blockSkewGen
      rw [NormedSpace.exp_eq_tsum ℂ]
      exact hexp_hasSum.tsum_eq
    rw [h1, hA2]
    dsimp [A]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    simp [sub_eq_add_neg]
  refine ⟨hG_skew, ?_, ?_⟩
  · rw [hexp_eq, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hP_herm : (1 - J * J.conjTranspose).conjTranspose = 1 - J * J.conjTranspose := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have hP_sq : (1 - J * J.conjTranspose) * (1 - J * J.conjTranspose) + J * J.conjTranspose = 1 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      have hJJ2 : (J * J.conjTranspose) * (J * J.conjTranspose) = J * J.conjTranspose := by
        calc
          (J * J.conjTranspose) * (J * J.conjTranspose)
            = J * (J.conjTranspose * J) * J.conjTranspose := by simp [Matrix.mul_assoc]
          _ = J * J.conjTranspose := by rw [hJ, Matrix.mul_one]
      rw [hJJ2]
      abel
    have hPJ : (1 - J * J.conjTranspose) * J = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hJ, Matrix.mul_one, sub_self]
    have hJP : J.conjTranspose * (1 - J * J.conjTranspose) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hJ, Matrix.one_mul, sub_self]
    rw [hP_herm]
    simp [hP_sq, hPJ, hJP, hJ, Matrix.fromBlocks_one]
  · intro f
    rw [hexp_eq, Matrix.fromBlocks_mulVec]
    simp

/-! ## Headline Theorem -/

/-- Unconditional Section 5.1--5.2 engine: Lemma 5.1 binomial ratio (Eq. (5.2)) and maximal
`L_z` eigenvalue; Lemma 5.2(1) exact `O(R^{-2})` shift-to-magnetic-translation coherent-state
bound (Eq. (5.3)); and Lemma 5.2(2) exact finite-dimensional isometric dilation, auxiliary
cancellation, and skew-adjoint block matrix exponential `exp(G_m)(0 ⊕ f) = J_m f ⊕ 0`. -/
theorem sec5_shift_dilation_and_isometry_algebra :
    (∀ (q j : ℕ), 1 ≤ q → j ≤ q - 1 →
      ((Nat.choose (q - 1) j : ℝ) / (Nat.choose q (j + 1) : ℝ)) =
        ((j : ℝ) + 1) / (q : ℝ)) ∧
    (∀ (N r : ℕ), 2 ≤ N →
      (3 : ℝ) * ((N * (N - 1) / 2 : ℕ) : ℝ) + (r : ℝ) * (N : ℝ) =
        (3 / 2 : ℝ) * (N : ℝ) * ((N : ℝ) - 1) + (r : ℝ) * (N : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (x z : ℂ) (r : ℝ),
      8 ≤ ‖x‖ → 2 ≤ r → 4 * r ≤ ‖x‖ → ‖z - x‖ ≤ r →
      Summable (fun j : ℕ => ‖shiftCoherentTerm x z j‖ ^ 2) ∧
      Real.sqrt (∑' j : ℕ, ‖shiftCoherentTerm x z j‖ ^ 2) ≤ C * (1 + r ^ 2) / ‖x‖ ^ 2) ∧
    (∀ (n m : ℕ) (K₁ K₂ : Matrix (Fin m) (Fin n) ℂ) (R : Matrix (Fin m) (Fin m) ℂ),
      K₁ * K₁.conjTranspose = K₂ * K₂.conjTranspose →
      R.conjTranspose = R →
      R * R = 1 - K₁ * K₁.conjTranspose →
      let J₁ : Matrix (Fin n ⊕ Fin m) (Fin m) ℂ := Matrix.of (Sum.elim K₁.conjTranspose R)
      let J₂ : Matrix (Fin n ⊕ Fin m) (Fin m) ℂ := Matrix.of (Sum.elim K₂.conjTranspose R)
      J₁.conjTranspose * J₁ = 1 ∧
      J₂.conjTranspose * J₂ = 1 ∧
      J₁ - J₂ = Matrix.of (Sum.elim (K₁.conjTranspose - K₂.conjTranspose) 0)) ∧
    (∀ (p m : ℕ) (J : Matrix (Fin p) (Fin m) ℂ),
      J.conjTranspose * J = 1 →
      (blockSkewGen J).conjTranspose = -(blockSkewGen J) ∧
      (NormedSpace.exp (blockSkewGen J)).conjTranspose *
        NormedSpace.exp (blockSkewGen J) = 1 ∧
      ∀ f : Fin m → ℂ,
        (NormedSpace.exp (blockSkewGen J)).mulVec (Sum.elim 0 f) =
          Sum.elim (J.mulVec f) 0) :=
  ⟨choose_ratio_shift, max_Lz_eigenvalue, shift_coherent_bound,
    isometric_dilation_algebra, block_skew_gen_exp⟩

end LaughlinFQHE
