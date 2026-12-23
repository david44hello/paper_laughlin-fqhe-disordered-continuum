/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.DensityFamily
public import LaughlinFQHE.Sphere.PinDefs

/-! # Integrals over the plane with the weight `1/(1 + |z|²/2)` -/

@[expose] public section

namespace LaughlinFQHE.Plane

open MeasureTheory Sphere
open scoped BigOperators

/-- `(1 + |z|)^{-4}` is integrable on the plane. -/
private lemma integrable_decay_zero : Integrable fun z : ℂ => ((1 + ‖z‖) ^ 4)⁻¹ := by
  simpa using Abstract.integrable_decay 0

/-- The integral of `(1 + |z|)^{-4}` on the plane is `decayInt`. -/
private lemma integral_decay_zero : ∫ z : ℂ, ((1 + ‖z‖) ^ 4)⁻¹ = Abstract.decayInt := by
  simpa using Abstract.integral_decay 0

/-- `(1 + |z - w|)^{-4}` is integrable in `w`. -/
private lemma integrable_decay_sub_left (z : ℂ) :
    Integrable fun w : ℂ => ((1 + ‖z - w‖) ^ 4)⁻¹ := by
  have h : (fun w : ℂ => ((1 + ‖z - w‖) ^ 4)⁻¹) = fun w : ℂ => ((1 + ‖w - z‖) ^ 4)⁻¹ := by
    funext w; rw [norm_sub_rev]
  rw [h]
  exact Abstract.integrable_decay z

/-- The integral of `(1 + |z - w|)^{-4}` in `w` is `decayInt`. -/
private lemma integral_decay_sub_left (z : ℂ) :
    ∫ w : ℂ, ((1 + ‖z - w‖) ^ 4)⁻¹ = Abstract.decayInt := by
  have h : (fun w : ℂ => ((1 + ‖z - w‖) ^ 4)⁻¹) = fun w : ℂ => ((1 + ‖w - z‖) ^ 4)⁻¹ := by
    funext w; rw [norm_sub_rev]
  rw [h]
  exact Abstract.integral_decay z

/-- Converts a multiplicative bound `c * d ≤ k * (a * b)` into a bound on inverses. -/
private lemma inv_mul_inv_le_div_mul_inv {a b c d k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : c * d ≤ k * (a * b)) :
    a⁻¹ * b⁻¹ ≤ k / c * d⁻¹ := by
  have h1 : a⁻¹ * b⁻¹ * (a * b * c * d) = c * d := by
    calc a⁻¹ * b⁻¹ * (a * b * c * d)
        = (a⁻¹ * a) * (b⁻¹ * b) * (c * d) := by ring
      _ = 1 * 1 * (c * d) := by rw [inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne']
      _ = c * d := by ring
  have h2 : k / c * d⁻¹ * (a * b * c * d) = k * (a * b) := by
    calc k / c * d⁻¹ * (a * b * c * d)
        = k * (a * b) * (c⁻¹ * c) * (d⁻¹ * d) := by rw [div_eq_mul_inv]; ring
      _ = k * (a * b) * 1 * 1 := by rw [inv_mul_cancel₀ hc.ne', inv_mul_cancel₀ hd.ne']
      _ = k * (a * b) := by ring
  have hmul : a⁻¹ * b⁻¹ * (a * b * c * d) ≤ k / c * d⁻¹ * (a * b * c * d) := by
    rw [h1, h2]
    exact h
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- `chartRho z = 1 + |z|²/2` is strictly positive. -/
private lemma chartRho_pos (z : ℂ) : 0 < chartRho z := by
  unfold chartRho
  positivity

/-- `1 ≤ chartRho z`. -/
private lemma one_le_chartRho (z : ℂ) : 1 ≤ chartRho z := by
  unfold chartRho
  linarith [sq_nonneg ‖z‖]

/-- Inner-region pointwise bound for `(1/ρ(z)) (1 + |z - x|)^{-4}` when `|z| < |x|/2`. -/
private lemma rho_decay_inner_le {x z : ℂ} (hcase : ‖z‖ < ‖x‖ / 2) :
    (chartRho z)⁻¹ * ((1 + ‖z - x‖) ^ 4)⁻¹ ≤ 16 / (1 + ‖x‖ ^ 2) * ((1 + ‖z‖) ^ 4)⁻¹ := by
  have hdist : ‖x‖ - ‖z‖ ≤ ‖z - x‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le x z
  have h1 : (1 + ‖z‖) ^ 2 ≤ 4 * chartRho z := by
    unfold chartRho
    nlinarith [norm_nonneg z]
  have h2 : 1 + ‖x‖ ^ 2 ≤ 4 * (1 + ‖x‖ / 2) ^ 2 := by
    nlinarith [norm_nonneg x]
  have h3 : (1 + ‖x‖ / 2) ^ 2 * (1 + ‖z‖) ^ 2 ≤ (1 + ‖z - x‖) ^ 4 := by
    have ha : (1 + ‖x‖ / 2) ^ 2 ≤ (1 + ‖z - x‖) ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg z]
    have hb : (1 + ‖z‖) ^ 2 ≤ (1 + ‖z - x‖) ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg z]
    calc (1 + ‖x‖ / 2) ^ 2 * (1 + ‖z‖) ^ 2
        ≤ (1 + ‖z - x‖) ^ 2 * (1 + ‖z - x‖) ^ 2 := mul_le_mul ha hb (by positivity) (by positivity)
      _ = (1 + ‖z - x‖) ^ 4 := by ring
  have hmul : (1 + ‖x‖ ^ 2) * (1 + ‖z‖) ^ 4 ≤ 16 * (chartRho z * (1 + ‖z - x‖) ^ 4) := by
    have hstep1 := mul_le_mul h2 h1 (by positivity) (by positivity)
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 (sq_nonneg (1 + ‖z‖))
    have hstep3 := mul_le_mul_of_nonneg_left h3 (by have := chartRho_pos z; positivity : 0 ≤ 16 * chartRho z)
    calc (1 + ‖x‖ ^ 2) * (1 + ‖z‖) ^ 4
        = (1 + ‖x‖ ^ 2) * (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 2 := by ring
      _ ≤ (4 * (1 + ‖x‖ / 2) ^ 2) * (4 * chartRho z) * (1 + ‖z‖) ^ 2 := hstep2
      _ = 16 * chartRho z * ((1 + ‖x‖ / 2) ^ 2 * (1 + ‖z‖) ^ 2) := by ring
      _ ≤ 16 * chartRho z * (1 + ‖z - x‖) ^ 4 := hstep3
      _ = 16 * (chartRho z * (1 + ‖z - x‖) ^ 4) := by ring
  exact inv_mul_inv_le_div_mul_inv (chartRho_pos z) (by positivity) (by positivity) (by positivity) hmul

/-- Pointwise bound for `(1/ρ(z)) (1 + |z - x|)^{-4}` by shifted and centered decay kernels. -/
private lemma rho_decay_pointwise_le (x z : ℂ) :
    (chartRho z)⁻¹ * ((1 + ‖z - x‖) ^ 4)⁻¹ ≤
      16 / (1 + ‖x‖ ^ 2) * (((1 + ‖z - x‖) ^ 4)⁻¹ + ((1 + ‖z‖) ^ 4)⁻¹) := by
  rw [mul_add]
  by_cases hcase : ‖x‖ / 2 ≤ ‖z‖
  · have h1 : 1 + ‖x‖ ^ 2 ≤ 16 * chartRho z := by
      unfold chartRho
      nlinarith [norm_nonneg x, norm_nonneg z]
    have hmul : (1 + ‖x‖ ^ 2) * (1 + ‖z - x‖) ^ 4 ≤ 16 * (chartRho z * (1 + ‖z - x‖) ^ 4) := by
      have hstep := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 + ‖z - x‖) ^ 4)
      linarith
    have hle := inv_mul_inv_le_div_mul_inv (chartRho_pos z) (by positivity) (by positivity)
      (by positivity) hmul
    have hnn : 0 ≤ 16 / (1 + ‖x‖ ^ 2) * ((1 + ‖z‖) ^ 4)⁻¹ := by positivity
    linarith
  · have hle := rho_decay_inner_le (not_le.mp hcase)
    have hnn : 0 ≤ 16 / (1 + ‖x‖ ^ 2) * ((1 + ‖z - x‖) ^ 4)⁻¹ := by positivity
    linarith

/-- The weighted decay integrand `(1/ρ(z)) (1 + |z - x|)^{-4}` is continuous. -/
private lemma continuous_rho_decay (x : ℂ) :
    Continuous fun z : ℂ => (chartRho z)⁻¹ * ((1 + ‖z - x‖) ^ 4)⁻¹ := by
  have h1 : Continuous fun z : ℂ => chartRho z :=
    continuous_const.add ((continuous_norm.pow 2).div_const 2)
  have h2 : Continuous fun z : ℂ => (1 + ‖z - x‖) ^ 4 :=
    (continuous_const.add (continuous_id.sub continuous_const).norm).pow 4
  exact (h1.inv₀ fun z => (chartRho_pos z).ne').mul
    (h2.inv₀ fun z => ne_of_gt (by positivity))

/-- `(1/ρ(z)) (1 + |z - x|)^{-4}` is integrable on the plane. -/
private lemma integrable_rho_decay (x : ℂ) :
    Integrable fun z : ℂ => (chartRho z)⁻¹ * ((1 + ‖z - x‖) ^ 4)⁻¹ := by
  refine (Abstract.integrable_decay x).mono' (continuous_rho_decay x).aestronglyMeasurable ?_
  filter_upwards with z
  have hrho := chartRho_pos z
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (chartRho z)⁻¹ ≤ 1 :=
    le_of_mul_le_mul_right (by rw [inv_mul_cancel₀ hrho.ne', one_mul]; exact one_le_chartRho z) hrho
  calc (chartRho z)⁻¹ * ((1 + ‖z - x‖) ^ 4)⁻¹
      ≤ 1 * ((1 + ‖z - x‖) ^ 4)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((1 + ‖z - x‖) ^ 4)⁻¹ := one_mul _

/-- `∫ (1/ρ(z)) (1 + |z - x|)^{-4} d²z ≤ C/(1 + |x|²)`. -/
theorem exists_integral_rho_le : ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ,
    Integrable (fun z : ℂ => (chartRho z)⁻¹ * ((1 + ‖z - x‖) ^ 4)⁻¹) ∧
      ∫ z : ℂ, (chartRho z)⁻¹ * ((1 + ‖z - x‖) ^ 4)⁻¹ ≤ C / (1 + ‖x‖ ^ 2) := by
  refine ⟨32 * Abstract.decayInt + 1, by linarith [Abstract.decayInt_nonneg], fun x => ?_⟩
  refine ⟨integrable_rho_decay x, ?_⟩
  have hsum : Integrable fun z : ℂ => ((1 + ‖z - x‖) ^ 4)⁻¹ + ((1 + ‖z‖) ^ 4)⁻¹ :=
    (Abstract.integrable_decay x).add integrable_decay_zero
  have hrhs : Integrable fun z : ℂ =>
      16 / (1 + ‖x‖ ^ 2) * (((1 + ‖z - x‖) ^ 4)⁻¹ + ((1 + ‖z‖) ^ 4)⁻¹) :=
    hsum.const_mul _
  calc ∫ z : ℂ, (chartRho z)⁻¹ * ((1 + ‖z - x‖) ^ 4)⁻¹
      ≤ ∫ z : ℂ, 16 / (1 + ‖x‖ ^ 2) * (((1 + ‖z - x‖) ^ 4)⁻¹ + ((1 + ‖z‖) ^ 4)⁻¹) :=
        integral_mono (integrable_rho_decay x) hrhs (rho_decay_pointwise_le x)
    _ = 16 / (1 + ‖x‖ ^ 2) * ∫ z : ℂ, (((1 + ‖z - x‖) ^ 4)⁻¹ + ((1 + ‖z‖) ^ 4)⁻¹) :=
        integral_const_mul _ _
    _ = 16 / (1 + ‖x‖ ^ 2) * (Abstract.decayInt + Abstract.decayInt) := by
        rw [integral_add (Abstract.integrable_decay x) integrable_decay_zero,
          Abstract.integral_decay x, integral_decay_zero]
    _ = (32 * Abstract.decayInt) / (1 + ‖x‖ ^ 2) := by ring
    _ ≤ (32 * Abstract.decayInt + 1) / (1 + ‖x‖ ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Grid point on the circle of radius `R` indexed by `k` and three booleans. -/
private noncomputable def circlePt (R : ℝ) (k : ℕ) (swap sx sy : Bool) : ℂ :=
  let x : ℝ := if sx then (k : ℝ) else -(k : ℝ)
  let y : ℝ := if sy then Real.sqrt (R ^ 2 - (k : ℝ) ^ 2) else -Real.sqrt (R ^ 2 - (k : ℝ) ^ 2)
  if swap then ⟨y, x⟩ else ⟨x, y⟩

/-- Real part of an unswapped circle grid point. -/
private lemma circlePt_false_re (R : ℝ) (k : ℕ) (sx sy : Bool) :
    (circlePt R k false sx sy).re = if sx then (k : ℝ) else -(k : ℝ) := by
  simp [circlePt]

/-- Imaginary part of an unswapped circle grid point. -/
private lemma circlePt_false_im (R : ℝ) (k : ℕ) (sx sy : Bool) :
    (circlePt R k false sx sy).im =
      if sy then Real.sqrt (R ^ 2 - (k : ℝ) ^ 2) else -Real.sqrt (R ^ 2 - (k : ℝ) ^ 2) := by
  simp [circlePt]

/-- Real part of a swapped circle grid point. -/
private lemma circlePt_true_re (R : ℝ) (k : ℕ) (sx sy : Bool) :
    (circlePt R k true sx sy).re =
      if sy then Real.sqrt (R ^ 2 - (k : ℝ) ^ 2) else -Real.sqrt (R ^ 2 - (k : ℝ) ^ 2) := by
  simp [circlePt]

/-- Imaginary part of a swapped circle grid point. -/
private lemma circlePt_true_im (R : ℝ) (k : ℕ) (sx sy : Bool) :
    (circlePt R k true sx sy).im = if sx then (k : ℝ) else -(k : ℝ) := by
  simp [circlePt]

/-- Index finset for the grid covering the circle of radius `R`. -/
private noncomputable def circlePts (R : ℝ) : Finset (ℕ × Bool × Bool × Bool) :=
  Finset.range (Nat.floor R + 1) ×ˢ (Finset.univ : Finset (Bool × Bool × Bool))

/-- Sum of shifted decay kernels centered at the grid points on the circle of radius `R`. -/
private noncomputable def circleCover (R : ℝ) (z : ℂ) : ℝ :=
  ∑ p ∈ circlePts R, ((1 + ‖z - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖) ^ 4)⁻¹

/-- The circle grid has at most `8 (1 + R)` points. -/
private lemma card_circlePts_le {R : ℝ} (hR : 0 ≤ R) :
    ((circlePts R).card : ℝ) ≤ 8 * (1 + R) := by
  have h8 : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  have hcard : (circlePts R).card = (Nat.floor R + 1) * 8 := by
    rw [circlePts, Finset.card_product, Finset.card_range, h8]
  rw [hcard]
  push_cast
  linarith [Nat.floor_le hR]

/-- Difference of the larger coordinate on the circle is at most `1` when the smaller shifts by `≤ 1`. -/
private lemma circle_grid_y_diff_le {R x y1 y2 k : ℝ} (hk0 : 0 ≤ k) (hkx : k ≤ x)
    (hxy : x ≤ y1) (hxk : x - k ≤ 1) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hsq1 : y1 ^ 2 = R ^ 2 - x ^ 2) (hsq2 : y2 ^ 2 = R ^ 2 - k ^ 2) :
    0 ≤ y2 - y1 ∧ y2 - y1 ≤ 1 := by
  have hle : y1 ≤ y2 := by nlinarith
  refine ⟨by linarith, ?_⟩
  by_cases hsum : y2 + y1 = 0
  · linarith
  · have hpos : 0 < y2 + y1 := lt_of_le_of_ne (add_nonneg hy2 hy1) (Ne.symm hsum)
    have hprod : (y2 - y1) * (y2 + y1) = (x - k) * (x + k) := by
      rw [show (y2 - y1) * (y2 + y1) = y2 ^ 2 - y1 ^ 2 by ring, hsq2, hsq1]
      ring
    have hbd : (y2 - y1) * (y2 + y1) ≤ 1 * (y2 + y1) := by
      rw [hprod]
      exact mul_le_mul hxk (by linarith) (by linarith) zero_le_one
    exact le_of_mul_le_mul_right hbd hpos

/-- A point `(a, b)` on the circle of radius `R` with `|a| ≤ |b|` is within `√2` of a grid point. -/
private lemma exists_circle_grid_near {R a b : ℝ} (hR : 0 ≤ R)
    (hab : a ^ 2 + b ^ 2 = R ^ 2) (hle : |a| ≤ |b|) :
    ∃ k ∈ Finset.range (Nat.floor R + 1), ∃ sx sy : Bool,
      (a - if sx then (k : ℝ) else -(k : ℝ)) ^ 2 +
        (b - if sy then Real.sqrt (R ^ 2 - (k : ℝ) ^ 2) else -Real.sqrt (R ^ 2 - (k : ℝ) ^ 2)) ^ 2 ≤ 2 := by
  let k : ℕ := Nat.floor |a|
  have ha_le_R : |a| ≤ R := by nlinarith [sq_abs a, sq_nonneg b]
  have hk_le : (k : ℝ) ≤ |a| := Nat.floor_le (abs_nonneg a)
  have hk_lt : |a| < (k : ℝ) + 1 := Nat.lt_floor_add_one |a|
  have hk_mem : k ∈ Finset.range (Nat.floor R + 1) := by
    rw [Finset.mem_range]
    have hlt : (k : ℝ) < ((Nat.floor R + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.lt_floor_add_one R]
    exact Nat.cast_lt.mp hlt
  set y2 : ℝ := Real.sqrt (R ^ 2 - (k : ℝ) ^ 2)
  have hy2_sq : y2 ^ 2 = R ^ 2 - (k : ℝ) ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_abs a, sq_nonneg b, abs_nonneg a, Nat.cast_nonneg (α := ℝ) k])
  have hy1_sq : |b| ^ 2 = R ^ 2 - |a| ^ 2 := by nlinarith [sq_abs a, sq_abs b]
  obtain ⟨hy_nonneg, hy_le⟩ := circle_grid_y_diff_le (Nat.cast_nonneg k) hk_le hle (by linarith)
    (abs_nonneg b) (Real.sqrt_nonneg _) hy1_sq hy2_sq
  have hx : ∃ sx : Bool, (a - if sx then (k : ℝ) else -(k : ℝ)) ^ 2 = (|a| - (k : ℝ)) ^ 2 := by
    by_cases ha0 : 0 ≤ a
    · exact ⟨true, by simp [abs_of_nonneg ha0]⟩
    · exact ⟨false, by rw [abs_of_neg (not_le.mp ha0)]; simp; ring⟩
  have hy : ∃ sy : Bool, (b - if sy then y2 else -y2) ^ 2 = (y2 - |b|) ^ 2 := by
    by_cases hb0 : 0 ≤ b
    · exact ⟨true, by simp [abs_of_nonneg hb0]; ring⟩
    · exact ⟨false, by rw [abs_of_neg (not_le.mp hb0)]; simp; ring⟩
  obtain ⟨sx, hsx⟩ := hx
  obtain ⟨sy, hsy⟩ := hy
  refine ⟨k, hk_mem, sx, sy, ?_⟩
  rw [hsx, hsy]
  nlinarith

/-- Every point `w` on the circle `|w| = R` lies within distance `2` of some grid point. -/
private lemma exists_circlePt_dist_le {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ = R) :
    ∃ p ∈ circlePts R, ‖w - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤ 2 := by
  have hw_sq : w.re ^ 2 + w.im ^ 2 = R ^ 2 := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    nlinarith
  rcases le_total |w.re| |w.im| with hle | hle
  · obtain ⟨k, hk, sx, sy, hdist⟩ := exists_circle_grid_near hR hw_sq hle
    refine ⟨(k, false, sx, sy), Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩, ?_⟩
    have hsq : ‖w - circlePt R k false sx sy‖ ^ 2 ≤ 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        circlePt_false_re, circlePt_false_im]
      simp only [← sq]
      linarith
    nlinarith [norm_nonneg (w - circlePt R k false sx sy)]
  · obtain ⟨k, hk, sx, sy, hdist⟩ := exists_circle_grid_near hR (by linarith) hle
    refine ⟨(k, true, sx, sy), Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩, ?_⟩
    have hsq : ‖w - circlePt R k true sx sy‖ ^ 2 ≤ 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        circlePt_true_re, circlePt_true_im]
      simp only [← sq]
      linarith
    nlinarith [norm_nonneg (w - circlePt R k true sx sy)]

/-- Norm of a real number coerced to `ℂ` equals its absolute value. -/
private lemma norm_ofReal_eq_abs (t : ℝ) : ‖(t : ℂ)‖ = |t| := by
  simp [Real.norm_eq_abs]

/-- Every point `z` in the plane lies within `||z| - R| + 2` of some circle grid point. -/
private lemma exists_circlePt_sub_le {R : ℝ} (hR : 0 ≤ R) (z : ℂ) :
    ∃ p ∈ circlePts R, ‖z - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤ |‖z‖ - R| + 2 := by
  by_cases hz : z = 0
  · subst hz
    have hRn : ‖(R : ℂ)‖ = R := by rw [norm_ofReal_eq_abs, abs_of_nonneg hR]
    obtain ⟨p, hp, hdist⟩ := exists_circlePt_dist_le hR hRn
    refine ⟨p, hp, ?_⟩
    have htri : ‖(0 : ℂ) - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤
        ‖(0 : ℂ) - (R : ℂ)‖ + ‖(R : ℂ) - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖ := by
      have heq : (0 : ℂ) - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2 =
          ((0 : ℂ) - (R : ℂ)) + ((R : ℂ) - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2) := by ring
      rw [heq]
      exact norm_add_le _ _
    have h0R : ‖(0 : ℂ) - (R : ℂ)‖ = R := by rw [zero_sub, norm_neg, hRn]
    have habs : |‖(0 : ℂ)‖ - R| = R := by rw [norm_zero, zero_sub, abs_neg, abs_of_nonneg hR]
    rw [habs]
    linarith
  · let w : ℂ := ((R / ‖z‖ : ℝ) : ℂ) * z
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hw : ‖w‖ = R := by
      have h1 : ‖((R / ‖z‖ : ℝ) : ℂ)‖ = R / ‖z‖ := by
        rw [norm_ofReal_eq_abs, abs_of_nonneg (div_nonneg hR hpos.le)]
      rw [norm_mul, h1, div_mul_cancel₀ _ hpos.ne']
    have hzw : ‖z - w‖ = |‖z‖ - R| := by
      have h1 : ‖((1 - R / ‖z‖ : ℝ) : ℂ)‖ = |1 - R / ‖z‖| := norm_ofReal_eq_abs (1 - R / ‖z‖)
      calc ‖z - w‖
          = ‖(((1 - R / ‖z‖ : ℝ) : ℂ) * z)‖ := by congr 1; dsimp only [w]; push_cast; ring
        _ = |1 - R / ‖z‖| * |‖z‖| := by rw [norm_mul, h1, abs_of_pos hpos]
        _ = |(1 - R / ‖z‖) * ‖z‖| := (abs_mul _ _).symm
        _ = |‖z‖ - R| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    obtain ⟨p, hp, hdist⟩ := exists_circlePt_dist_le hR hw
    refine ⟨p, hp, ?_⟩
    have htri : ‖z - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤
        ‖z - w‖ + ‖w - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (z - w) (w - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2)
    linarith

/-- `(1 + ||z| - R|)^{-4}` is bounded by `81` times the circle grid sum. -/
private lemma inv_radial_le_circleCover {R : ℝ} (hR : 0 ≤ R) (z : ℂ) :
    ((1 + |‖z‖ - R|) ^ 4)⁻¹ ≤ 81 * circleCover R z := by
  obtain ⟨p, hp, hdist⟩ := exists_circlePt_sub_le hR z
  have h1 : 1 + ‖z - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖ ≤ 3 * (1 + |‖z‖ - R|) := by
    linarith [abs_nonneg (‖z‖ - R)]
  have h2 : ((1 + |‖z‖ - R|) ^ 4)⁻¹ ≤
      3 ^ 4 * ((1 + ‖z - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖) ^ 4)⁻¹ :=
    Abstract.inv_pow_le_of_le_mul (by positivity) (by positivity) h1 4
  have h3 : ((1 + ‖z - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖) ^ 4)⁻¹ ≤ circleCover R z :=
    Finset.single_le_sum
      (f := fun q : ℕ × Bool × Bool × Bool => ((1 + ‖z - circlePt R q.1 q.2.1 q.2.2.1 q.2.2.2‖) ^ 4)⁻¹)
      (fun _ _ => by positivity) hp
  calc ((1 + |‖z‖ - R|) ^ 4)⁻¹
      ≤ 3 ^ 4 * ((1 + ‖z - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖) ^ 4)⁻¹ := h2
    _ = 81 * ((1 + ‖z - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖) ^ 4)⁻¹ := by norm_num
    _ ≤ 81 * circleCover R z := by linarith

/-- The circle grid sum is integrable on the plane. -/
private lemma integrable_circleCover (R : ℝ) : Integrable (circleCover R) := by
  unfold circleCover
  exact integrable_finset_sum _ fun p _ => Abstract.integrable_decay _

/-- The integral of the circle grid sum is at most `8 (1 + R) decayInt`. -/
private lemma integral_circleCover_le {R : ℝ} (hR : 0 ≤ R) :
    ∫ z : ℂ, circleCover R z ≤ 8 * (1 + R) * Abstract.decayInt := by
  unfold circleCover
  rw [integral_finset_sum _ fun p _ => Abstract.integrable_decay _]
  have hterm : ∀ p ∈ circlePts R,
      ∫ z : ℂ, ((1 + ‖z - circlePt R p.1 p.2.1 p.2.2.1 p.2.2.2‖) ^ 4)⁻¹ = Abstract.decayInt :=
    fun p _ => Abstract.integral_decay _
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_circlePts_le hR) Abstract.decayInt_nonneg

/-- Inner-region pointwise bound for `(1 + |z|)^{-2} (1 + ||z| - R|)^{-4}` when `|z| < R/2`. -/
private lemma circle_decay_inner_le {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hcase : ‖z‖ < R / 2) :
    ((1 + ‖z‖) ^ 2)⁻¹ * ((1 + |‖z‖ - R|) ^ 4)⁻¹ ≤ 2 / (1 + R) * ((1 + ‖z‖) ^ 4)⁻¹ := by
  have habs : |‖z‖ - R| = R - ‖z‖ := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have h1 : 1 + R ≤ 2 * (1 + |‖z‖ - R|) := by linarith
  have h2 : 1 + ‖z‖ ≤ 1 + |‖z‖ - R| := by linarith [norm_nonneg z]
  have h3 : (1 + R) * (1 + ‖z‖) ^ 2 ≤ 2 * (1 + |‖z‖ - R|) ^ 4 := by
    have ha : 1 + R ≤ 2 * (1 + |‖z‖ - R|) ^ 2 := by nlinarith [abs_nonneg (‖z‖ - R)]
    have hb : (1 + ‖z‖) ^ 2 ≤ (1 + |‖z‖ - R|) ^ 2 := by nlinarith [norm_nonneg z, abs_nonneg (‖z‖ - R)]
    calc (1 + R) * (1 + ‖z‖) ^ 2
        ≤ (2 * (1 + |‖z‖ - R|) ^ 2) * (1 + |‖z‖ - R|) ^ 2 :=
          mul_le_mul ha hb (by positivity) (by positivity)
      _ = 2 * (1 + |‖z‖ - R|) ^ 4 := by ring
  have hmul : (1 + R) * (1 + ‖z‖) ^ 4 ≤ 2 * ((1 + ‖z‖) ^ 2 * (1 + |‖z‖ - R|) ^ 4) := by
    have hstep := mul_le_mul_of_nonneg_right h3 (sq_nonneg (1 + ‖z‖))
    calc (1 + R) * (1 + ‖z‖) ^ 4
        = (1 + R) * (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 2 := by ring
      _ ≤ 2 * (1 + |‖z‖ - R|) ^ 4 * (1 + ‖z‖) ^ 2 := hstep
      _ = 2 * ((1 + ‖z‖) ^ 2 * (1 + |‖z‖ - R|) ^ 4) := by ring
  exact inv_mul_inv_le_div_mul_inv (by positivity) (by positivity) (by positivity) (by positivity) hmul

/-- Pointwise bound for `(1 + |z|)^{-2} (1 + ||z| - R|)^{-4}` across the whole plane. -/
private lemma circle_decay_pointwise_le {R : ℝ} (hR : 0 ≤ R) (z : ℂ) :
    ((1 + ‖z‖) ^ 2)⁻¹ * ((1 + |‖z‖ - R|) ^ 4)⁻¹ ≤
      324 / (1 + R) ^ 2 * circleCover R z + 2 / (1 + R) * ((1 + ‖z‖) ^ 4)⁻¹ := by
  have hcov_nn : 0 ≤ circleCover R z := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hcase : R / 2 ≤ ‖z‖
  · have h1 : (1 + R) ^ 2 ≤ 4 * (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
    have h2 : ((1 + ‖z‖) ^ 2)⁻¹ ≤ 4 / (1 + R) ^ 2 := by
      have hmul : (1 + R) ^ 2 * 1 ≤ 4 * ((1 + ‖z‖) ^ 2 * 1) := by linarith
      simpa using inv_mul_inv_le_div_mul_inv (by positivity) zero_lt_one
        (by positivity : 0 < (1 + R) ^ 2) zero_lt_one hmul
    have h3 : ((1 + |‖z‖ - R|) ^ 4)⁻¹ ≤ 81 * circleCover R z := inv_radial_le_circleCover hR z
    have h4 : ((1 + ‖z‖) ^ 2)⁻¹ * ((1 + |‖z‖ - R|) ^ 4)⁻¹ ≤
        4 / (1 + R) ^ 2 * (81 * circleCover R z) :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    have h5 : 4 / (1 + R) ^ 2 * (81 * circleCover R z) = 324 / (1 + R) ^ 2 * circleCover R z := by ring
    have h6 : 0 ≤ 2 / (1 + R) * ((1 + ‖z‖) ^ 4)⁻¹ := by positivity
    linarith
  · have hle := circle_decay_inner_le hR (not_le.mp hcase)
    have hnn : 0 ≤ 324 / (1 + R) ^ 2 * circleCover R z := by positivity
    linarith

/-- The radial integrand `(1 + |z|)^{-2} (1 + ||z| - R|)^{-4}` is continuous. -/
private lemma continuous_circle_decay (R : ℝ) :
    Continuous fun z : ℂ => ((1 + ‖z‖) ^ 2)⁻¹ * ((1 + |‖z‖ - R|) ^ 4)⁻¹ := by
  have h1 : Continuous fun z : ℂ => (1 + ‖z‖) ^ 2 :=
    (continuous_const.add continuous_norm).pow 2
  have h2 : Continuous fun z : ℂ => (1 + |‖z‖ - R|) ^ 4 :=
    (continuous_const.add (continuous_norm.sub continuous_const).abs).pow 4
  exact (h1.inv₀ fun z => ne_of_gt (by positivity)).mul
    (h2.inv₀ fun z => ne_of_gt (by positivity))

/-- Cancels one factor of `1 + R` in `324 / (1 + R)² * (8 (1 + R) decayInt)`. -/
private lemma circle_bound_cancel {R : ℝ} (hR : 0 ≤ R) :
    324 / (1 + R) ^ 2 * (8 * (1 + R) * Abstract.decayInt) =
      (2592 * Abstract.decayInt) / (1 + R) := by
  have hR1 : (1 + R) ≠ 0 := ne_of_gt (by positivity)
  apply mul_right_cancel₀ (pow_ne_zero 2 hR1)
  calc 324 / (1 + R) ^ 2 * (8 * (1 + R) * Abstract.decayInt) * (1 + R) ^ 2
      = 324 * (8 * (1 + R) * Abstract.decayInt) * (((1 + R) ^ 2)⁻¹ * (1 + R) ^ 2) := by
          rw [div_eq_mul_inv]; ring
    _ = 324 * (8 * (1 + R) * Abstract.decayInt) * 1 := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hR1)]
    _ = 2592 * Abstract.decayInt * (1 + R) * 1 := by ring
    _ = 2592 * Abstract.decayInt * (1 + R) * ((1 + R)⁻¹ * (1 + R)) := by
          rw [inv_mul_cancel₀ hR1]
    _ = (2592 * Abstract.decayInt) / (1 + R) * (1 + R) ^ 2 := by
          rw [div_eq_mul_inv]; ring

/-- `∫ (1 + |z|)^{-2} (1 + ||z| - R|)^{-4} d²z ≤ C/(1 + R)`. -/
theorem exists_integral_circle_le : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R →
    Integrable (fun z : ℂ => ((1 + ‖z‖) ^ 2)⁻¹ * ((1 + |‖z‖ - R|) ^ 4)⁻¹) ∧
      ∫ z : ℂ, ((1 + ‖z‖) ^ 2)⁻¹ * ((1 + |‖z‖ - R|) ^ 4)⁻¹ ≤ C / (1 + R) := by
  refine ⟨2594 * Abstract.decayInt + 1, by linarith [Abstract.decayInt_nonneg], fun R hR => ?_⟩
  have hrhs1 : Integrable fun z : ℂ => 324 / (1 + R) ^ 2 * circleCover R z :=
    (integrable_circleCover R).const_mul _
  have hrhs2 : Integrable fun z : ℂ => 2 / (1 + R) * ((1 + ‖z‖) ^ 4)⁻¹ :=
    integrable_decay_zero.const_mul _
  have hrhs : Integrable fun z : ℂ =>
      324 / (1 + R) ^ 2 * circleCover R z + 2 / (1 + R) * ((1 + ‖z‖) ^ 4)⁻¹ :=
    hrhs1.add hrhs2
  have hint : Integrable fun z : ℂ => ((1 + ‖z‖) ^ 2)⁻¹ * ((1 + |‖z‖ - R|) ^ 4)⁻¹ := by
    refine hrhs.mono' (continuous_circle_decay R).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity)]
    exact circle_decay_pointwise_le hR z
  refine ⟨hint, ?_⟩
  calc ∫ z : ℂ, ((1 + ‖z‖) ^ 2)⁻¹ * ((1 + |‖z‖ - R|) ^ 4)⁻¹
      ≤ ∫ z : ℂ, (324 / (1 + R) ^ 2 * circleCover R z + 2 / (1 + R) * ((1 + ‖z‖) ^ 4)⁻¹) :=
        integral_mono hint hrhs (circle_decay_pointwise_le hR)
    _ = 324 / (1 + R) ^ 2 * (∫ z : ℂ, circleCover R z) +
          2 / (1 + R) * (∫ z : ℂ, ((1 + ‖z‖) ^ 4)⁻¹) := by
        rw [integral_add hrhs1 hrhs2, integral_const_mul, integral_const_mul]
    _ ≤ 324 / (1 + R) ^ 2 * (8 * (1 + R) * Abstract.decayInt) +
          2 / (1 + R) * Abstract.decayInt := by
        rw [integral_decay_zero]
        have hmul := mul_le_mul_of_nonneg_left (integral_circleCover_le hR)
          (by positivity : 0 ≤ 324 / (1 + R) ^ 2)
        linarith
    _ = (2594 * Abstract.decayInt) / (1 + R) := by rw [circle_bound_cancel hR]; ring
    _ ≤ (2594 * Abstract.decayInt + 1) / (1 + R) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Integral of `(1 + |z - w|)^{-(D + 4)}` over a measurable set at distance `≥ r` from `z`. -/
private lemma setIntegral_decay_pow_le (D : ℕ) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) {S : Set ℂ}
    (hS : MeasurableSet S) (hdist : ∀ w ∈ S, r ≤ ‖z - w‖) :
    ∫ w in S, ((1 + ‖z - w‖) ^ (D + 4))⁻¹ ≤ (Abstract.decayInt + 1) * ((1 + r) ^ D)⁻¹ := by
  have hcont : Continuous fun w : ℂ => ((1 + ‖z - w‖) ^ (D + 4))⁻¹ := by
    have h1 : Continuous fun w : ℂ => (1 + ‖z - w‖) ^ (D + 4) :=
      (continuous_const.add (continuous_const.sub continuous_id).norm).pow (D + 4)
    exact h1.inv₀ fun w => ne_of_gt (by positivity)
  have hint : Integrable fun w : ℂ => ((1 + ‖z - w‖) ^ (D + 4))⁻¹ := by
    refine (integrable_decay_sub_left z).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (by positivity)]
    simpa using Abstract.inv_pow_split (le_refl 0) (norm_nonneg (z - w)) D
  have hg : Integrable fun w : ℂ => ((1 + r) ^ D)⁻¹ * ((1 + ‖z - w‖) ^ 4)⁻¹ :=
    (integrable_decay_sub_left z).const_mul _
  have hle_ae : (fun w : ℂ => ((1 + ‖z - w‖) ^ (D + 4))⁻¹) ≤ᵐ[volume.restrict S]
      fun w : ℂ => ((1 + r) ^ D)⁻¹ * ((1 + ‖z - w‖) ^ 4)⁻¹ :=
    (ae_restrict_mem hS).mono fun w hw => Abstract.inv_pow_split hr (hdist w hw) D
  have hset_le : ∫ w in S, ((1 + ‖z - w‖) ^ 4)⁻¹ ≤ Abstract.decayInt := by
    rw [← integral_indicator hS, ← integral_decay_sub_left z]
    refine integral_mono ((integrable_decay_sub_left z).indicator hS) (integrable_decay_sub_left z) ?_
    intro w
    classical
    by_cases hw : w ∈ S
    · simp only [Set.indicator_apply, if_pos hw, le_refl]
    · rw [Set.indicator_apply, if_neg hw]; positivity
  calc ∫ w in S, ((1 + ‖z - w‖) ^ (D + 4))⁻¹
      ≤ ∫ w in S, ((1 + r) ^ D)⁻¹ * ((1 + ‖z - w‖) ^ 4)⁻¹ :=
        integral_mono_ae hint.integrableOn hg.integrableOn hle_ae
    _ = ((1 + r) ^ D)⁻¹ * ∫ w in S, ((1 + ‖z - w‖) ^ 4)⁻¹ := integral_const_mul _ _
    _ ≤ ((1 + r) ^ D)⁻¹ * Abstract.decayInt :=
        mul_le_mul_of_nonneg_left hset_le (by positivity)
    _ ≤ (Abstract.decayInt + 1) * ((1 + r) ^ D)⁻¹ := by
        have : 0 ≤ ((1 + r) ^ D)⁻¹ := by positivity
        linarith

/-- The part of the plane on the other side of the circle `|w| = R` is far from `z`. -/
theorem exists_integral_side_le (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (z : ℂ), 0 ≤ R →
    (‖z‖ ≤ R → ∫ w in {w : ℂ | R < ‖w‖}, ((1 + ‖z - w‖) ^ (D + 4))⁻¹ ≤
      C * ((1 + |‖z‖ - R|) ^ D)⁻¹) ∧
    (R < ‖z‖ → ∫ w in {w : ℂ | ‖w‖ ≤ R}, ((1 + ‖z - w‖) ^ (D + 4))⁻¹ ≤
      C * ((1 + |‖z‖ - R|) ^ D)⁻¹) := by
  refine ⟨Abstract.decayInt + 1, by linarith [Abstract.decayInt_nonneg], fun R z _ => ?_⟩
  constructor
  · intro hzR
    have hS : MeasurableSet {w : ℂ | R < ‖w‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    refine setIntegral_decay_pow_le D z (abs_nonneg _) hS fun w hw => ?_
    have htri : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le w z
    rw [abs_of_nonpos (by linarith)]
    linarith [show R < ‖w‖ from hw]
  · intro hRz
    have hS : MeasurableSet {w : ℂ | ‖w‖ ≤ R} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    refine setIntegral_decay_pow_le D z (abs_nonneg _) hS fun w hw => ?_
    have htri : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
    rw [abs_of_pos (by linarith)]
    linarith [show ‖w‖ ≤ R from hw]

end LaughlinFQHE.Plane
