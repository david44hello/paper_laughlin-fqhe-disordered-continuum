/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Dominated
public import LaughlinFQHE.Plane.CoherentLimit
public import LaughlinFQHE.Plane.Embedding
public import LaughlinFQHE.Plane.ExcitedLimit
public import LaughlinFQHE.Plane.SphereTail

/-!
# Plane and northern spheres under one roof

The coefficients of the plane and of the northern slots of all spheres obey the same decay bounds, so
their pair interactions are systems over one dominating lattice, which does not depend on the disorder.
The northern coefficients converge to those of the plane for `q → ∞`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract

variable {η : ℝ → ℝ} {𝔅 : Type} [CStarAlgebra 𝔅]

/-- Common decay constants for the plane and for the northern slots of the spheres. -/
noncomputable def commonBd (hη : IsCutoff η) (D : ℕ) : ℝ := decayConst hη D + (north_decay hη D).choose

lemma continuous_coherentVec' (q j : ℕ) : Continuous fun z => Sphere.coherentVec q z j := by
  unfold Sphere.coherentVec
  fun_prop

lemma continuous_excitedVec' (q j : ℕ) : Continuous fun z => Sphere.excitedVec q z j := by
  unfold Sphere.excitedVec
  fun_prop

lemma continuous_sphereFrameCoeff (q : ℕ) (x : Slot) {u : ℂ → ℕ → ℂ}
    (hu : ∀ j, Continuous fun z => u z j) :
    Continuous fun z => sphereFrameCoeff η q (u z) x := by
  unfold sphereFrameCoeff
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (hu j)

/-- The points of the Lambert disk of flux `q`. -/
abbrev InDisk (q : ℕ) (z : ℂ) : Prop := ‖z‖ < Real.sqrt (2 * (q : ℝ))

open Classical in
/-- The coefficients of a vector of the sphere on the northern slots, zero elsewhere. -/
noncomputable def northCoeff (η : ℝ → ℝ) (q : ℕ) (u : ℕ → ℂ) (z : ℂ) (x : Slot) : ℂ :=
  if 4 * x.num ^ 2 ≤ q ∧ InDisk q z then conj (sphereFrameCoeff η q u x) else 0

lemma northCoeff_pos {q : ℕ} {u : ℕ → ℂ} {z : ℂ} {x : Slot} (h : 4 * x.num ^ 2 ≤ q ∧ InDisk q z) :
    northCoeff η q u z x = conj (sphereFrameCoeff η q u x) := by
  simp only [northCoeff, h, and_self, if_true]

lemma northCoeff_neg {q : ℕ} {u : ℕ → ℂ} {z : ℂ} {x : Slot} (h : ¬ (4 * x.num ^ 2 ≤ q ∧ InDisk q z)) :
    northCoeff η q u z x = 0 := by
  simp only [northCoeff, h, if_false]

lemma measurable_northCoeff (q : ℕ) (x : Slot) {u : ℂ → ℕ → ℂ} (hu : ∀ j, Continuous fun z => u z j) :
    Measurable fun z => northCoeff η q (u z) z x := by
  classical
  by_cases hx : 4 * x.num ^ 2 ≤ q
  · have h1 : (fun z => northCoeff η q (u z) z x) = fun z =>
        if z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))) then
          conj (sphereFrameCoeff η q (u z) x) else 0 := by
      funext z
      by_cases hz : InDisk q z
      · rw [northCoeff_pos ⟨hx, hz⟩]
        simp only [mem_ball_zero_iff.mpr hz, if_true]
      · rw [northCoeff_neg fun h => hz h.2]
        simp only [mem_ball_zero_iff, hz, if_false]
    rw [h1]
    exact Measurable.ite Metric.isOpen_ball.measurableSet
      (Complex.continuous_conj.comp (continuous_sphereFrameCoeff q x hu)).measurable measurable_const
  · have h1 : (fun z => northCoeff η q (u z) z x) = fun _ => 0 := by
      funext z
      exact northCoeff_neg fun h => hx h.1
    rw [h1]
    exact measurable_const

lemma one_le_of_north {q : ℕ} {x : Slot} (h : 4 * x.num ^ 2 ≤ q) : 1 ≤ q := by
  have h1 := x.one_le_num
  nlinarith

lemma abs_ratio_le {a b : ℝ} (hb : 0 ≤ b) (h : |a| ≤ b) : |a / b| ≤ 1 := by
  rw [abs_div, abs_of_nonneg hb]
  exact div_le_one_of_le₀ h hb

namespace SlotFermions

variable (F : SlotFermions 𝔅) (hη : IsCutoff η)

/-- The pair model that carries the common bounds. -/
noncomputable def roofModel : PairModel Slot 𝔅 where
  pos := Slot.center
  density := slot_count.choose
  card_le := slot_card_le
  a := F.a
  car := F.isCAR
  f _ _ := 0
  g _ _ := 0
  measurable_f _ := measurable_const
  measurable_g _ := measurable_const
  bd := commonBd hη
  bd_nonneg D := add_nonneg (add_nonneg (excitedState_decay hη D).choose_spec.1
    (coherentState_decay hη D).choose_spec.1) (north_decay hη D).choose_spec.1
  f_le D z x := by
    rw [norm_zero]
    exact mul_nonneg (add_nonneg (add_nonneg (excitedState_decay hη D).choose_spec.1
      (coherentState_decay hη D).choose_spec.1) (north_decay hη D).choose_spec.1) (by positivity)
  g_le D z x := by
    rw [norm_zero]
    exact mul_nonneg (add_nonneg (add_nonneg (excitedState_decay hη D).choose_spec.1
      (coherentState_decay hη D).choose_spec.1) (north_decay hη D).choose_spec.1) (by positivity)
  w₂ _ := 0
  w₁ _ := 0
  measurable_w₂ := measurable_const
  measurable_w₁ := measurable_const
  wt := 1
  w₂_le _ := by simp
  w₁_le _ := by simp

/-- The dominating lattice system. It does not depend on the disorder. -/
noncomputable def roof : LatticeSystem Slot (PairModel.Index Slot) 𝔅 := (F.roofModel hη).roof

variable {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)

/-- The coefficients of the plane, one-body weight `φ/(2π)`. -/
noncomputable def planeCoeffs : (F.roofModel hη).Coeffs where
  f z x := braket (magTrans z (fockBargmann 1)) (atomFn η x)
  g z x := braket (magTrans z (fockBargmann 0)) (atomFn η x)
  measurable_f := (F.planeModel hη (lam := 0) (by simp) hφ).measurable_f
  measurable_g := (F.planeModel hη (lam := 0) (by simp) hφ).measurable_g
  f_le D z x := ((F.planeModel hη (lam := 0) (by simp) hφ).f_le D z x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (north_decay hη D).choose_spec.1)
      (by positivity))
  g_le D z x := ((F.planeModel hη (lam := 0) (by simp) hφ).g_le D z x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (north_decay hη D).choose_spec.1)
      (by positivity))
  w₂ _ := 1 / Real.pi
  w₁ z := 1 / (2 * Real.pi) * φ z
  measurable_w₂ := measurable_const
  measurable_w₁ := hφ.1.const_mul _
  w₂_le _ := by
    refine abs_ratio_le Real.pi_pos.le ?_
    rw [abs_one]
    linarith [Real.pi_gt_three]
  w₁_le z := by
    rw [abs_mul]
    refine mul_le_one₀ (abs_ratio_le (by positivity) ?_) (abs_nonneg _) (hφ.2 z)
    rw [abs_one]
    linarith [Real.pi_gt_three]

/-- The coefficients of the sphere of flux `q` on its northern slots. -/
noncomputable def northCoeffs (q : ℕ) : (F.roofModel hη).Coeffs where
  f z x := northCoeff η q (Sphere.excitedVec q z) z x
  g z x := northCoeff η q (Sphere.coherentVec q z) z x
  measurable_f x := measurable_northCoeff q x (continuous_excitedVec' q)
  measurable_g x := measurable_northCoeff q x (continuous_coherentVec' q)
  f_le D z x := by
    by_cases h : 4 * x.num ^ 2 ≤ q ∧ InDisk q z
    · rw [northCoeff_pos h, RCLike.norm_conj]
      refine (((north_decay hη D).choose_spec.2 q z x (one_le_of_north h.1) h.2 h.1).2).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg
        (excitedState_decay hη D).choose_spec.1 (coherentState_decay hη D).choose_spec.1))
        (by positivity)
    · rw [northCoeff_neg h, norm_zero]
      exact mul_nonneg ((F.roofModel hη).bd_nonneg D) (by positivity)
  g_le D z x := by
    by_cases h : 4 * x.num ^ 2 ≤ q ∧ InDisk q z
    · rw [northCoeff_pos h, RCLike.norm_conj]
      refine (((north_decay hη D).choose_spec.2 q z x (one_le_of_north h.1) h.2 h.1).1).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg
        (excitedState_decay hη D).choose_spec.1 (coherentState_decay hη D).choose_spec.1))
        (by positivity)
    · rw [northCoeff_neg h, norm_zero]
      exact mul_nonneg ((F.roofModel hη).bd_nonneg D) (by positivity)
  w₂ _ := (2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))
  w₁ z := ((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) * φ z
  measurable_w₂ := measurable_const
  measurable_w₁ := hφ.1.const_mul _
  w₂_le _ := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [roofModel]
    · have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hpi := Real.pi_gt_three
      refine abs_ratio_le (by positivity) ?_
      rw [abs_of_nonneg (by linarith)]
      nlinarith
  w₁_le z := by
    rw [abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) (hφ.2 z)
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hpi := Real.pi_gt_three
      refine abs_ratio_le (by positivity) ?_
      rw [abs_of_nonneg (by linarith)]
      nlinarith

include hη in
/-- The limit of a frame coefficient on a fixed slot. -/
lemma tendsto_northCoeff {uq : ℕ → ℂ → ℕ → ℂ} {ψ : ℂ → ℂ} {z : ℂ} (hψ : IsLLL ψ)
    (hu : ∀ j, Tendsto (fun q => uq q z j) atTop (𝓝 (braket (fockBargmann j) ψ))) (x : Slot) :
    Tendsto (fun q => northCoeff η q (uq q z) z x) atTop (𝓝 (braket ψ (atomFn η x))) := by
  have h1 : braket ψ (atomFn η x) = ∑ j ∈ Finset.range ((x.num + 2) ^ 2),
      conj (braket (fockBargmann j) ψ) * atomCoeff η x j := by
    refine (hasSum_braket hψ (isLLL_atomFn hη x)).unique ?_
    simp only [coeff_atomFn hη]
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    rw [atomCoeff_support hη x j (by simpa using hj), mul_zero]
  have h2 : Tendsto (fun q => ∑ j ∈ Finset.range ((x.num + 2) ^ 2),
      conj (uq q z j) * atomCoeff η x j) atTop (𝓝 (braket ψ (atomFn η x))) := by
    rw [h1]
    exact tendsto_finsetSum _ fun j _ =>
      ((Complex.continuous_conj.tendsto _).comp (hu j)).mul_const _
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (4 * x.num ^ 2), eventually_ge_atTop ((x.num + 2) ^ 2),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (‖z‖ ^ 2)] with q hq1 hq2 hq3
  have hz : InDisk q z := (Real.lt_sqrt (norm_nonneg z)).mpr (by linarith [sq_nonneg ‖z‖])
  rw [northCoeff_pos ⟨hq1, hz⟩, sphereFrameCoeff, map_sum]
  simp only [map_mul, Complex.conj_conj]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (hq2.trans (Nat.le_succ q)))
    fun j _ hj => ?_).trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  rw [atomCoeff_support hη x j (by simpa using hj), mul_zero]

/-- **The northern coefficients converge to those of the plane.** -/
theorem tends_northCoeffs :
    PairModel.Coeffs.Tends (F.northCoeffs hη hφ) (F.planeCoeffs hη hφ) := by
  have hinv : Tendsto (fun q : ℕ => ((q : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hpi := Real.pi_pos.ne'
  refine ⟨fun z x => ?_, fun z x => ?_, fun z => ?_, fun z => ?_⟩
  · refine tendsto_northCoeff hη (uq := fun q z => Sphere.excitedVec q z)
      (isLLL_magTrans (isLLL_fockBargmann 1) z) (fun j => ?_) x
    rw [coeff_magTrans]
    exact tendsto_excitedVec z j
  · refine tendsto_northCoeff hη (uq := fun q z => Sphere.coherentVec q z)
      (isLLL_magTrans (isLLL_fockBargmann 0) z) (fun j => ?_) x
    rw [← coherentState_eq_magTrans, coeff_coherentState]
    exact tendsto_coherentVec z j
  · have h1 : Tendsto (fun q : ℕ => 1 / Real.pi - 1 / (2 * Real.pi) * ((q : ℝ))⁻¹) atTop
        (𝓝 (1 / Real.pi - 1 / (2 * Real.pi) * 0)) := tendsto_const_nhds.sub (hinv.const_mul _)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ((eventually_ge_atTop 1).mono fun q hq => ?_)
    have hq0 : (q : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    change _ = (2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))
    field_simp
  · have h1 : Tendsto (fun q : ℕ => (1 / (2 * Real.pi) + 1 / (2 * Real.pi) * ((q : ℝ))⁻¹) * φ z) atTop
        (𝓝 ((1 / (2 * Real.pi) + 1 / (2 * Real.pi) * 0) * φ z)) :=
      (tendsto_const_nhds.add (hinv.const_mul _)).mul_const _
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ((eventually_ge_atTop 1).mono fun q hq => ?_)
    have hq0 : (q : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    change _ = ((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) * φ z
    field_simp

/-- The same with a potential that varies with the flux and converges pointwise. -/
theorem tends_northCoeffs_family {φs : ℕ → ℂ → ℝ} (hφs : ∀ q, Sphere.IsDisorder (φs q))
    (h : ∀ z, Tendsto (fun q => φs q z) atTop (𝓝 (φ z))) :
    PairModel.Coeffs.Tends (fun q => F.northCoeffs hη (hφs q) q) (F.planeCoeffs hη hφ) := by
  have h0 := F.tends_northCoeffs hη hφ
  have hinv : Tendsto (fun q : ℕ => ((q : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  refine ⟨h0.f, h0.g, h0.w₂, fun z => ?_⟩
  have h1 : Tendsto (fun q : ℕ => (1 / (2 * Real.pi) + 1 / (2 * Real.pi) * ((q : ℝ))⁻¹) * φs q z)
      atTop (𝓝 ((1 / (2 * Real.pi) + 1 / (2 * Real.pi) * 0) * φ z)) :=
    (tendsto_const_nhds.add (hinv.const_mul _)).mul (h z)
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ((eventually_ge_atTop 1).mono fun q hq => ?_)
  have hpi := Real.pi_pos.ne'
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  change _ = ((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) * φs q z
  field_simp

end SlotFermions

end LaughlinFQHE.Plane
