/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Plane.CoordinatesAux

/-!
# The Bergman projection on `L²(ℝ²)`

`bergProj v = Π v` lies in `H_LLL` for every `v ∈ L²`, is the identity on `H_LLL`, and is symmetric.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter

/-- The kernel is a coherent state: `Π(z, w) = conj (k_z(w)) / √(2π)`. -/
lemma bergmanKernel_eq (z w : ℂ) :
    bergmanKernel z w = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * conj (coherentState z w) := by
  have hpi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  rw [coherentState, map_mul, Complex.conj_ofReal, inv_mul_cancel_left₀ hpi]
  unfold bergmanKernel
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  · simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
  · congr 1
    simp only [map_neg, map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_ofReal,
      starRingEnd_self_apply]
    push_cast
    ring

/-- `|Π(z, w)| = (2π)⁻¹ e^{-|z-w|²/4}`. -/
lemma norm_bergmanKernel (z w : ℂ) :
    ‖bergmanKernel z w‖ = (2 * Real.pi)⁻¹ * Real.exp (-(‖z - w‖ ^ 2 / 4)) := by
  rw [bergmanKernel, norm_mul, Complex.norm_exp]
  congr 1
  · rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos (by norm_num) Real.pi_pos).le]
  · congr 1
    rw [← Complex.normSq_eq_norm_sq, Complex.neg_re,
      show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, div_eq_mul_inv, ← Complex.ofReal_inv]
    simp [Complex.normSq_apply]
    ring

/-- `Π v (z) = ⟨k_z, v⟩ / √(2π)`. -/
lemma bergProj_eq_braket (v : ℂ → ℂ) (z : ℂ) :
    bergProj v z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * braket (coherentState z) v := by
  simp only [bergProj, braket, bergmanKernel_eq, mul_assoc, integral_const_mul]

-- Each Fock-Bargmann basis function lies in `H_LLL`.
private lemma isLLL_fockBargmann (j : ℕ) : IsLLL (fockBargmann j) :=
  ⟨⟨fun z => z ^ j / (fockNorm j : ℂ), (differentiable_pow j).div_const _,
    fockBargmann_eq j⟩, memLp_fockBargmann j⟩

-- Every coherent state belongs to `H_LLL`.
private lemma isLLL_coherentState (z : ℂ) : IsLLL (coherentState z) := by
  rw [coherentState_eq_magTrans]
  exact (isLLL_fockBargmann 0).magTrans z

-- The Fock-Bargmann coefficients of a coherent state are `coherentCoeff`.
private lemma coeff_coherentState (z : ℂ) (j : ℕ) :
    braket (fockBargmann j) (coherentState z) = coherentCoeff z j :=
  coeff_eq_of_hasSum (isLLL_coherentState z) (hasSum_coherentState z) j

-- Conjugating `coherentCoeff` recovers `√(2π) ϕ_j(z)`.
private lemma conj_coherentCoeff (z : ℂ) (j : ℕ) :
    conj (coherentCoeff z j) = (Real.sqrt (2 * Real.pi) : ℂ) * fockBargmann j z := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := (mul_pos (by norm_num) Real.pi_pos).le
  have hpow : Real.sqrt ((2 : ℝ) ^ j) = Real.sqrt 2 ^ j := by
    induction j with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  have hsqrt : Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt 2 ^ j * Real.sqrt (j.factorial : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg h2pi (pow_nonneg (by norm_num) j)), Real.sqrt_mul h2pi, hpow]
  have hpi : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  unfold coherentCoeff fockBargmann
  rw [hsqrt, map_mul, ← Complex.exp_conj]
  simp only [map_div₀, map_pow, map_neg, map_ofNat, Complex.conj_ofReal,
    starRingEnd_self_apply]
  push_cast
  rw [← mul_assoc]
  congr 1
  rw [div_pow, div_div, mul_assoc (Real.sqrt (2 * Real.pi) : ℂ), ← mul_div_assoc,
    mul_div_mul_left _ _ hpi]

-- For `u ∈ H_LLL` and `w ∈ L²`, `⟨u, w⟩ = ∑_j conj ⟨ϕ_j, u⟩ ⟨ϕ_j, w⟩`.
private lemma hasSum_braket {u w : ℂ → ℂ} (hu : IsLLL u) (hw : MemLp w 2 volume) :
    HasSum (fun j => conj (braket (fockBargmann j) u) * braket (fockBargmann j) w)
      (braket u w) := by
  have hcont : Continuous fun x : Lp ℂ 2 volume => ⟪x, hw.toLp w⟫_ℂ :=
    continuous_id.inner continuous_const
  have h := (hcont.tendsto (hu.2.toLp u)).comp (hasSum_fock_L2 hu)
  rw [inner_toLp_eq hu.2 hw] at h
  refine h.congr fun s => ?_
  simp only [Function.comp_apply, sum_inner, inner_smul_left]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_toLp_eq (memLp_fockBargmann j) hw]

-- Every `L²` function has a pointwise Fock-Bargmann expansion for its Bergman projection.
private lemma hasSum_bergProj {v : ℂ → ℂ} (hv : MemLp v 2 volume) (z : ℂ) :
    HasSum (fun j => braket (fockBargmann j) v * fockBargmann j z) (bergProj v z) := by
  have hpi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  have hmul := (hasSum_braket (isLLL_coherentState z) hv).mul_left
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹
  rw [← bergProj_eq_braket v z] at hmul
  have hfun : (fun j => ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      (conj (braket (fockBargmann j) (coherentState z)) * braket (fockBargmann j) v)) =
      fun j => braket (fockBargmann j) v * fockBargmann j z := by
    ext j
    rw [coeff_coherentState, conj_coherentCoeff, ← mul_assoc, inv_mul_cancel_left₀ hpi, mul_comm]
  rwa [hfun] at hmul

/-- `Π` is the identity on `H_LLL`. -/
theorem bergProj_self {u : ℂ → ℂ} (hu : IsLLL u) : bergProj u = u := by
  ext z
  exact (hasSum_bergProj hu.2 z).unique (hasSum_fock hu z)

-- The `ϕ_j` form an orthonormal family in `L²`.
private lemma orthonormal_fock :
    Orthonormal ℂ fun j => (memLp_fockBargmann j).toLp (fockBargmann j) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_toLp_eq (memLp_fockBargmann i) (memLp_fockBargmann j), braket_fock_fock]

-- Each Fock-Bargmann coefficient is bounded by the `L²` norm.
private lemma norm_braket_fock_le {v : ℂ → ℂ} (hv : MemLp v 2 volume) (j : ℕ) :
    ‖braket (fockBargmann j) v‖ ≤ ‖hv.toLp v‖ := by
  rw [← inner_toLp_eq (memLp_fockBargmann j) hv]
  calc ‖⟪(memLp_fockBargmann j).toLp (fockBargmann j), hv.toLp v⟫_ℂ‖
      ≤ ‖(memLp_fockBargmann j).toLp (fockBargmann j)‖ * ‖hv.toLp v‖ := norm_inner_le_norm _ _
    _ = ‖hv.toLp v‖ := by rw [orthonormal_fock.1 j, one_mul]

-- The majorant `R^j / fockNorm j` is summable for every `R ≥ 0`.
private lemma summable_pow_div_fockNorm {R : ℝ} (hR : 0 ≤ R) :
    Summable fun j : ℕ => R ^ j / fockNorm j := by
  have hmaj : Summable fun j : ℕ =>
      ((2 * R) ^ 2) ^ j / (j.factorial : ℝ) + (1 / 4 : ℝ) ^ j :=
    (Real.summable_pow_div_factorial ((2 * R) ^ 2)).add
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1))
  refine hmaj.of_nonneg_of_le (fun j => div_nonneg (pow_nonneg hR j) (fockNorm_pos j).le) fun j => ?_
  have hfac_pos : (0 : ℝ) < Real.sqrt (j.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos j))
  have h12 : (1 : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ j := by
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hle : Real.sqrt (j.factorial : ℝ) ≤ fockNorm j :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) h12)
  have hstep1 : R ^ j / fockNorm j ≤ R ^ j / Real.sqrt (j.factorial : ℝ) :=
    div_le_div_of_nonneg_left (pow_nonneg hR j) hfac_pos hle
  set a := (2 * R) ^ j / Real.sqrt (j.factorial : ℝ)
  set b := (1 / 2 : ℝ) ^ j
  have hab : a * b = R ^ j / Real.sqrt (j.factorial : ℝ) := by
    simp only [a, b, div_mul_eq_mul_div, ← mul_pow]
    congr 1; congr 1; ring
  have ha2 : a ^ 2 = ((2 * R) ^ 2) ^ j / (j.factorial : ℝ) := by
    simp only [a, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← pow_mul, mul_comm j 2, pow_mul]
  have hb2 : b ^ 2 = (1 / 4 : ℝ) ^ j := by
    simp only [b]
    rw [← pow_mul, mul_comm j 2, pow_mul]
    congr 1; norm_num
  have hstep2 : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
  linarith

-- Elementary bound `j * x^(j-1) ≤ (1 + x)^j` for `x ≥ 0`.
private lemma nat_mul_pow_pred_le {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    (j : ℝ) * x ^ (j - 1) ≤ (1 + x) ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp; linarith
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h1 : x ^ (m + 1) ≤ (1 + x) ^ (m + 1) :=
        pow_le_pow_left₀ hx (by linarith) (m + 1)
      calc ((m + 2 : ℕ) : ℝ) * x ^ (m + 1)
          = ((m + 1 : ℕ) : ℝ) * x ^ m * x + x ^ (m + 1) := by
            rw [pow_succ x m]; push_cast; ring
        _ ≤ (1 + x) ^ (m + 1) * x + (1 + x) ^ (m + 1) :=
            add_le_add (mul_le_mul_of_nonneg_right ih hx) h1
        _ = (1 + x) ^ (m + 2) := by rw [pow_succ]; ring

-- Quadratic remainder bound for `(z + h)^j - z^j - j z^(j-1) h` when `‖h‖ ≤ 1`.
private lemma norm_pow_sub_linear_le (z h : ℂ) (hh : ‖h‖ ≤ 1) (j : ℕ) :
    ‖(z + h) ^ j - z ^ j - (j : ℂ) * z ^ (j - 1) * h‖ ≤ ‖h‖ ^ 2 * (2 + ‖z‖) ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      have hz : (z + h) ^ (0 + 1) - z ^ (0 + 1) - ((0 + 1 : ℕ) : ℂ) * z ^ (0 + 1 - 1) * h = 0 := by
        simp only [zero_add, pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]; ring
      rw [hz, norm_zero]; positivity
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hid : (z + h) ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * h =
          (z + h) * ((z + h) ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * h) +
            ((m + 1 : ℕ) : ℂ) * z ^ m * h ^ 2 := by push_cast; ring
      have hzh : ‖z + h‖ ≤ 1 + ‖z‖ := (norm_add_le z h).trans (by linarith)
      have hterm1 : ‖(z + h) * ((z + h) ^ (m + 1) - z ^ (m + 1) -
          ((m + 1 : ℕ) : ℂ) * z ^ m * h)‖ ≤ (1 + ‖z‖) * (‖h‖ ^ 2 * (2 + ‖z‖) ^ (m + 1)) := by
        rw [norm_mul]
        exact mul_le_mul hzh ih (norm_nonneg _) (by positivity)
      have hterm2 : ‖((m + 1 : ℕ) : ℂ) * z ^ m * h ^ 2‖ ≤ (2 + ‖z‖) ^ (m + 1) * ‖h‖ ^ 2 := by
        have hnc : ‖((m + 1 : ℕ) : ℂ)‖ = ((m + 1 : ℕ) : ℝ) := by
          rw [show ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        rw [norm_mul, norm_mul, norm_pow, norm_pow, hnc]
        have hm1 : ((m + 1 : ℕ) : ℝ) * ‖z‖ ^ m ≤ (1 + ‖z‖) ^ (m + 1) :=
          nat_mul_pow_pred_le (norm_nonneg z) (m + 1)
        have hm2 : (1 + ‖z‖) ^ (m + 1) ≤ (2 + ‖z‖) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (m + 1)
        exact mul_le_mul_of_nonneg_right (hm1.trans hm2) (sq_nonneg _)
      rw [hid]
      calc ‖(z + h) * ((z + h) ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * h) +
              ((m + 1 : ℕ) : ℂ) * z ^ m * h ^ 2‖
          ≤ ‖(z + h) * ((z + h) ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ) * z ^ m * h)‖ +
              ‖((m + 1 : ℕ) : ℂ) * z ^ m * h ^ 2‖ := norm_add_le _ _
        _ ≤ (1 + ‖z‖) * (‖h‖ ^ 2 * (2 + ‖z‖) ^ (m + 1)) + (2 + ‖z‖) ^ (m + 1) * ‖h‖ ^ 2 :=
            add_le_add hterm1 hterm2
        _ = ‖h‖ ^ 2 * (2 + ‖z‖) ^ (m + 2) := by rw [pow_succ]; ring

-- Quadratic remainder bound for an entire power series on the closed unit disk around `z`.
private lemma powerSeries_rem_bound {a : ℕ → ℂ}
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ => ‖a j‖ * R ^ j)
    (z w : ℂ) (hw : ‖w - z‖ ≤ 1) :
    ‖(∑' j, a j * w ^ j) - (∑' j, a j * z ^ j) -
        (w - z) * ∑' j, a j * ((j : ℂ) * z ^ (j - 1))‖ ≤
      ‖w - z‖ ^ 2 * ∑' j, ‖a j‖ * (2 + ‖z‖) ^ j := by
  have hM : Summable fun j : ℕ => ‖a j‖ * (2 + ‖z‖) ^ j := ha (2 + ‖z‖) (by positivity)
  have hsum_pt : ∀ u : ℂ, ‖u‖ ≤ 2 + ‖z‖ → Summable fun j => a j * u ^ j := fun u hu =>
    Summable.of_norm (hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu j) (norm_nonneg _))
  have hsum_deriv : Summable fun j => a j * ((j : ℂ) * z ^ (j - 1)) :=
    Summable.of_norm (hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
      have hnc : ‖(j : ℂ)‖ = (j : ℝ) := by
        rw [show (j : ℂ) = ((j : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      rw [norm_mul, norm_mul, norm_pow, hnc]
      have hj1 : (j : ℝ) * ‖z‖ ^ (j - 1) ≤ (1 + ‖z‖) ^ j := nat_mul_pow_pred_le (norm_nonneg z) j
      have hj2 : (1 + ‖z‖) ^ j ≤ (2 + ‖z‖) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      exact mul_le_mul_of_nonneg_left (hj1.trans hj2) (norm_nonneg _))
  have hzw : z + (w - z) = w := by ring
  have hwR : ‖w‖ ≤ 2 + ‖z‖ := by
    have htri := norm_add_le z (w - z); rw [hzw] at htri; linarith
  have hfun : (fun j => a j * (w ^ j - z ^ j - (j : ℂ) * z ^ (j - 1) * (w - z))) =
      fun j => a j * w ^ j - a j * z ^ j - (w - z) * (a j * ((j : ℂ) * z ^ (j - 1))) := by
    ext j; ring
  have hdiff : HasSum (fun j => a j * (w ^ j - z ^ j - (j : ℂ) * z ^ (j - 1) * (w - z)))
      ((∑' j, a j * w ^ j) - (∑' j, a j * z ^ j) -
        (w - z) * ∑' j, a j * ((j : ℂ) * z ^ (j - 1))) := by
    rw [hfun]
    exact ((hsum_pt w hwR).hasSum.sub (hsum_pt z (by linarith)).hasSum).sub
      (hsum_deriv.hasSum.mul_left (w - z))
  refine le_of_tendsto_of_tendsto hdiff.tendsto_sum_nat.norm
    (hM.hasSum.mul_left (‖w - z‖ ^ 2)).tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  have hrem := norm_pow_sub_linear_le z (w - z) hw j; rw [hzw] at hrem
  calc ‖a j‖ * ‖w ^ j - z ^ j - (j : ℂ) * z ^ (j - 1) * (w - z)‖
      ≤ ‖a j‖ * (‖w - z‖ ^ 2 * (2 + ‖z‖) ^ j) := mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
    _ = ‖w - z‖ ^ 2 * (‖a j‖ * (2 + ‖z‖) ^ j) := by ring

-- A power series with globally summable majorants is entire.
private lemma differentiable_powerSeries {a : ℕ → ℂ}
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ => ‖a j‖ * R ^ j) :
    Differentiable ℂ fun z => ∑' j : ℕ, a j * z ^ j := by
  intro z
  let L : ℂ := ∑' j, a j * ((j : ℂ) * z ^ (j - 1))
  let C : ℝ := ∑' j, ‖a j‖ * (2 + ‖z‖) ^ j
  suffices HasDerivAt (fun w => ∑' j : ℕ, a j * w ^ j) L z from this.differentiableAt
  rw [hasDerivAt_iff_tendsto]
  have hzero : Tendsto (fun w : ℂ => ‖w - z‖ * C) (𝓝 z) (𝓝 0) := by
    have hcont : Continuous fun w : ℂ => ‖w - z‖ * C :=
      (continuous_id.sub continuous_const).norm.mul continuous_const
    simpa using hcont.tendsto z
  refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ hzero
  filter_upwards [Metric.closedBall_mem_nhds z (zero_lt_one : (0 : ℝ) < 1)] with w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hle := powerSeries_rem_bound ha z w hw
  simp only [smul_eq_mul]
  calc ‖w - z‖⁻¹ * ‖(∑' j, a j * w ^ j) - (∑' j, a j * z ^ j) - (w - z) * L‖
      ≤ ‖w - z‖⁻¹ * (‖w - z‖ ^ 2 * C) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ‖w - z‖ * C := by
      by_cases h0 : ‖w - z‖ = 0
      · simp [h0]
      · rw [sq, mul_assoc ‖w - z‖, inv_mul_cancel_left₀ h0]

-- The holomorphic factor of `Π v` is entire and reproduces `Π v` after Gaussian weighting.
private lemma exists_entire_bergProj {v : ℂ → ℂ} (hv : MemLp v 2 volume) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z, bergProj v z = f z * Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)) := by
  let a : ℕ → ℂ := fun j => braket (fockBargmann j) v / (fockNorm j : ℂ)
  have ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ => ‖a j‖ * R ^ j := by
    intro R hR
    have hu : Summable fun j : ℕ => ‖hv.toLp v‖ * (R ^ j / fockNorm j) :=
      (summable_pow_div_fockNorm hR).mul_left _
    refine hu.of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    simp only [a, norm_div, Complex.norm_real, Real.norm_of_nonneg (fockNorm_pos j).le]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (norm_braket_fock_le hv j)
      (div_nonneg (pow_nonneg hR j) (fockNorm_pos j).le)
  refine ⟨fun z => ∑' j, a j * z ^ j, differentiable_powerSeries ha, fun z => ?_⟩
  have hsum : Summable fun j => a j * z ^ j :=
    Summable.of_norm (by simpa only [norm_mul, norm_pow] using ha ‖z‖ (norm_nonneg z))
  have hmul := hsum.hasSum.mul_right (Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)))
  have hfun : (fun j => a j * z ^ j * Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ))) =
      fun j => braket (fockBargmann j) v * fockBargmann j z := by
    ext j
    simp only [a, fockBargmann_eq]
    ring
  rw [hfun] at hmul
  exact (hasSum_bergProj hv z).unique hmul

-- The product of a complex conjugate with itself is the squared norm.
private lemma conj_mul_self_eq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

-- The squared `L²` norm is the real part of the self-inner product.
private lemma norm_sq_eq_re_inner_L2 (x : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := by
  have h : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h, Complex.ofReal_re]

-- Inner product of a finite Fock-Bargmann combination with itself.
private lemma inner_sum_fock_self (s : Finset ℕ) (c : ℕ → ℂ) :
    ⟪∑ i ∈ s, c i • (memLp_fockBargmann i).toLp (fockBargmann i),
      ∑ j ∈ s, c j • (memLp_fockBargmann j).toLp (fockBargmann j)⟫_ℂ =
      ∑ j ∈ s, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [sum_inner, inner_smul_left, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hsum : (∑ x ∈ s, conj (c x) * ⟪(memLp_fockBargmann x).toLp (fockBargmann x),
      (memLp_fockBargmann i).toLp (fockBargmann i)⟫_ℂ) = conj (c i) := by
    trans ∑ x ∈ s, if x = i then conj (c x) else 0
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [inner_toLp_eq (memLp_fockBargmann x) (memLp_fockBargmann i), braket_fock_fock]
      split_ifs <;> simp
    · simp [hi]
  rw [hsum, mul_comm, conj_mul_self_eq]

-- Squared `L²` norm of a finite Fock-Bargmann combination.
private lemma norm_sum_fock_sq (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ j ∈ s, c j • (memLp_fockBargmann j).toLp (fockBargmann j)‖ ^ 2 =
      ∑ j ∈ s, ‖c j‖ ^ 2 := by
  rw [norm_sq_eq_re_inner_L2, inner_sum_fock_self]
  simp only [Complex.re_sum, Complex.ofReal_re]

-- Bessel's inequality for the Fock-Bargmann coefficients of an `L²` function.
private lemma sum_sq_norm_braket_le {v : ℂ → ℂ} (hv : MemLp v 2 volume) (s : Finset ℕ) :
    ∑ j ∈ s, ‖braket (fockBargmann j) v‖ ^ 2 ≤ ‖hv.toLp v‖ ^ 2 := by
  let x := hv.toLp v
  let c : ℕ → ℂ := fun j => braket (fockBargmann j) v
  let w := ∑ j ∈ s, c j • (memLp_fockBargmann j).toLp (fockBargmann j)
  have hwx : ⟪w, x⟫_ℂ = ∑ j ∈ s, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [w, sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_toLp_eq (memLp_fockBargmann j) hv]
    exact conj_mul_self_eq (c j)
  have hxw : ⟪x, w⟫_ℂ = ∑ j ∈ s, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hwx, map_sum]
    simp
  have hsub : ⟪x - w, x - w⟫_ℂ = ⟪x, x⟫_ℂ - ∑ j ∈ s, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hxw, hwx, inner_sum_fock_self]
    ring
  have hnonneg : 0 ≤ (⟪x - w, x - w⟫_ℂ).re := by
    rw [← norm_sq_eq_re_inner_L2]
    exact sq_nonneg _
  rw [hsub, Complex.sub_re, ← norm_sq_eq_re_inner_L2] at hnonneg
  simp only [Complex.re_sum, Complex.ofReal_re] at hnonneg
  linarith

-- The `L²` partial sums of the Fock-Bargmann expansion form a Cauchy sequence.
private lemma cauchySeq_sum_fock {v : ℂ → ℂ} (hv : MemLp v 2 volume) :
    CauchySeq fun n : ℕ =>
      ∑ j ∈ Finset.range n,
        braket (fockBargmann j) v • (memLp_fockBargmann j).toLp (fockBargmann j) := by
  let c : ℕ → ℂ := fun j => braket (fockBargmann j) v
  let S : ℕ → Lp ℂ 2 (volume : Measure ℂ) :=
    fun n => ∑ j ∈ Finset.range n, c j • (memLp_fockBargmann j).toLp (fockBargmann j)
  let T : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, ‖c j‖ ^ 2
  have hsum : Summable fun j : ℕ => ‖c j‖ ^ 2 :=
    summable_of_sum_le (fun _ => sq_nonneg _) (sum_sq_norm_braket_le hv)
  have hTcauchy : CauchySeq T := hsum.hasSum.tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at hTcauchy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hTcauchy (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hle : ∀ {a b : ℕ}, N ≤ a → N ≤ b → a ≤ b → dist (S a) (S b) < ε := by
    intro a b ha hb hab
    have hdiff : S b - S a =
        ∑ j ∈ Finset.Ico a b, c j • (memLp_fockBargmann j).toLp (fockBargmann j) :=
      (Finset.sum_Ico_eq_sub _ hab).symm
    have hTdiff : T b - T a = ∑ j ∈ Finset.Ico a b, ‖c j‖ ^ 2 :=
      (Finset.sum_Ico_eq_sub _ hab).symm
    have hsq : dist (S a) (S b) ^ 2 = T b - T a := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_sum_fock_sq, hTdiff]
    have hlt : T b - T a < ε ^ 2 := by
      have h := hN b hb a ha
      rw [Real.dist_eq] at h
      exact lt_of_le_of_lt (le_abs_self _) h
    nlinarith [dist_nonneg (x := S a) (y := S b)]
  rcases le_total m n with hmn | hnm
  · exact hle hm hn hmn
  · rw [dist_comm]
    exact hle hn hm hnm

-- The `L²` partial sums agree almost everywhere with the pointwise partial sums.
private lemma coeFn_sum_fock_ae (c : ℕ → ℂ) (n : ℕ) :
    (⇑(∑ j ∈ Finset.range n,
        c j • (memLp_fockBargmann j).toLp (fockBargmann j)) : ℂ → ℂ) =ᵐ[volume]
      fun z => ∑ j ∈ Finset.range n, c j * fockBargmann j z := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz
    simpa using hz
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    refine (Lp.coeFn_add _ _).trans ?_
    have hterm : (⇑(c n • (memLp_fockBargmann n).toLp (fockBargmann n)) : ℂ → ℂ) =ᵐ[volume]
        fun z => c n * fockBargmann n z :=
      (Lp.coeFn_smul (c n) _).trans
        ((memLp_fockBargmann n).coeFn_toLp.mono fun z hz => by
          simp [Pi.smul_apply, smul_eq_mul, hz])
    filter_upwards [ih, hterm] with z hz1 hz2
    rw [Pi.add_apply, hz1, hz2]

-- `Π v` is square integrable for every `v ∈ L²`.
private lemma memLp_bergProj {v : ℂ → ℂ} (hv : MemLp v 2 volume) :
    MemLp (bergProj v) 2 volume := by
  let c : ℕ → ℂ := fun j => braket (fockBargmann j) v
  let S : ℕ → Lp ℂ 2 (volume : Measure ℂ) :=
    fun n => ∑ j ∈ Finset.range n, c j • (memLp_fockBargmann j).toLp (fockBargmann j)
  obtain ⟨Ψ, hΨ⟩ := cauchySeq_tendsto_of_complete (cauchySeq_sum_fock hv)
  have hnorm : Tendsto (fun n => ‖S n - Ψ‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hΨ
  have heLp : Tendsto (fun n => eLpNorm (⇑(S n) - ⇑Ψ) 2 volume) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ENNReal.ofReal ‖S n - Ψ‖) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
      rw [ENNReal.ofReal_zero] at h
      exact h
    refine h0.congr fun n => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (ne_of_lt (Lp.memLp (S n - Ψ)))]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (S n) Ψ)
  have htm : TendstoInMeasure volume (fun n => (S n : ℂ → ℂ)) atTop (Ψ : ℂ → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0) heLp
  obtain ⟨ns, hns_mono, hns_ae⟩ := htm.exists_seq_tendsto_ae
  have hae_eq : ∀ᵐ z ∂volume, ∀ k : ℕ,
      (S (ns k) : ℂ → ℂ) z = ∑ j ∈ Finset.range (ns k), c j * fockBargmann j z :=
    ae_all_iff.mpr fun k => coeFn_sum_fock_ae c (ns k)
  have hberg_ae : (Ψ : ℂ → ℂ) =ᵐ[volume] bergProj v := by
    filter_upwards [hns_ae, hae_eq] with z hz hzeq
    have h1 : Tendsto (fun k => ∑ j ∈ Finset.range (ns k), c j * fockBargmann j z)
        atTop (𝓝 ((Ψ : ℂ → ℂ) z)) := hz.congr hzeq
    have h2 : Tendsto (fun k => ∑ j ∈ Finset.range (ns k), c j * fockBargmann j z)
        atTop (𝓝 (bergProj v z)) :=
      (hasSum_bergProj hv z).tendsto_sum_nat.comp hns_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  exact (Lp.memLp Ψ).ae_eq hberg_ae

/-- `Π` maps `L²(ℝ²)` to `H_LLL`. -/
theorem isLLL_bergProj {v : ℂ → ℂ} (hv : MemLp v 2 volume) : IsLLL (bergProj v) :=
  ⟨exists_entire_bergProj hv, memLp_bergProj hv⟩

/-- `Π` is the orthogonal projection: `⟨u, Π v⟩ = ⟨u, v⟩` for `u ∈ H_LLL`. -/
theorem braket_bergProj {u v : ℂ → ℂ} (hu : IsLLL u) (hv : MemLp v 2 volume) :
    braket u (bergProj v) = braket u v := by
  have hPv : IsLLL (bergProj v) := isLLL_bergProj hv
  have hcoeff : ∀ j, braket (fockBargmann j) (bergProj v) = braket (fockBargmann j) v :=
    coeff_eq_of_hasSum hPv (hasSum_bergProj hv)
  have h1 := hasSum_braket hu hPv.2
  simp_rw [hcoeff] at h1
  exact h1.unique (hasSum_braket hu hv)

end LaughlinFQHE.Plane
