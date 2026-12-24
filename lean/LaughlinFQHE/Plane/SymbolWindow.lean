/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Symbol

/-! # The windows of the frame are symbols -/

@[expose] public section

namespace LaughlinFQHE.Plane

/-- The cutoff vanishes at every point whose absolute value is at least two. -/
private lemma cutoff_eq_zero_of_two_le_abs {η : ℝ → ℝ} (hη : IsCutoff η)
    (position : ℝ) (hposition : 2 ≤ |position|) :
    η position = 0 := by
  by_contra hnonzero
  have hsupport : position ∈ tsupport η :=
    subset_closure (show position ∈ Function.support η from hnonzero)
  have hbound : |position| < 2 := abs_lt.mpr (hη.support hsupport)
  linarith

/-- Nine consecutive translates suffice to normalize the cutoff near its support. -/
private noncomputable def windowProfileDenominator (η : ℝ → ℝ) (position : ℝ) : ℝ :=
  ∑ offset ∈ Finset.range 9, η (position + 4 - (offset : ℝ)) ^ 2

/-- This fixed profile expresses every window whose window number is at least five. -/
private noncomputable def windowProfile (η : ℝ → ℝ) (position : ℝ) : ℝ :=
  η position / Real.sqrt (windowProfileDenominator η position)

/-- The fixed profile vanishes outside the same interval as the cutoff. -/
private lemma windowProfile_eq_zero {η : ℝ → ℝ} (hη : IsCutoff η)
    (position : ℝ) (hposition : 2 ≤ |position|) :
    windowProfile η position = 0 := by
  simp [windowProfile, cutoff_eq_zero_of_two_le_abs hη position hposition]

/-- The finite normalization denominator is positive on a neighborhood of the cutoff support. -/
private lemma windowProfileDenominator_pos {η : ℝ → ℝ} (hη : IsCutoff η)
    (position : ℝ) (hposition : position ∈ Set.Icc (-3 : ℝ) 3) :
    0 < windowProfileDenominator η position := by
  have hfloorLowerReal : (-4 : ℝ) < (⌊position⌋ : ℝ) := by
    linarith [hposition.1, Int.lt_floor_add_one position]
  have hfloorLower : (-4 : ℤ) < ⌊position⌋ := by
    exact_mod_cast hfloorLowerReal
  have hfloorUpper : ⌊position⌋ ≤ (3 : ℤ) := by
    exact_mod_cast (le_trans (Int.floor_le position) hposition.2)
  let offset : ℕ := (⌊position⌋ + 4).toNat
  have hoffsetCastInt : (offset : ℤ) = ⌊position⌋ + 4 :=
    Int.toNat_of_nonneg (by omega)
  have hoffsetCast : (offset : ℝ) = (⌊position⌋ : ℝ) + 4 := by
    exact_mod_cast hoffsetCastInt
  have hoffset : offset ∈ Finset.range 9 :=
    Finset.mem_range.mpr (by omega)
  have hcutoff : 0 < η (position + 4 - (offset : ℝ)) := by
    apply hη.pos
    apply abs_le.mpr
    constructor
    · linarith [Int.floor_le position]
    · linarith [Int.lt_floor_add_one position]
  have hpositive : 0 < η (position + 4 - (offset : ℝ)) ^ 2 := by
    positivity
  unfold windowProfileDenominator
  exact hpositive.trans_le
    (Finset.single_le_sum
      (fun (otherOffset : ℕ) (_ : otherOffset ∈ Finset.range 9) =>
        sq_nonneg (η (position + 4 - (otherOffset : ℝ))))
      hoffset)

/-- The finite normalization denominator is smooth. -/
private lemma windowProfileDenominator_smooth {η : ℝ → ℝ} (hη : IsCutoff η) :
    ContDiff ℝ (⊤ : ℕ∞) (windowProfileDenominator η) := by
  have hcutoff := hη.smooth
  unfold windowProfileDenominator
  fun_prop

/-- The profile is smooth, including where its normalization denominator can vanish. -/
private lemma windowProfile_smooth {η : ℝ → ℝ} (hη : IsCutoff η) :
    ContDiff ℝ (⊤ : ℕ∞) (windowProfile η) := by
  have hcutoff := hη.smooth
  have hdenominator := windowProfileDenominator_smooth hη
  rw [contDiff_iff_contDiffAt]
  intro position
  by_cases hnear : |position| < 3
  · have hposition : position ∈ Set.Icc (-3 : ℝ) 3 := by
      obtain ⟨hlower, hupper⟩ := abs_lt.mp hnear
      exact ⟨hlower.le, hupper.le⟩
    have hpositive := windowProfileDenominator_pos hη position hposition
    have hnonzero : windowProfileDenominator η position ≠ 0 :=
      ne_of_gt hpositive
    have hsqrt : Real.sqrt (windowProfileDenominator η position) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hpositive)
    unfold windowProfile
    fun_prop
  · have hfar : 2 < |position| := by
      have hthree : 3 ≤ |position| := le_of_not_gt hnear
      linarith
    have hequal :
        windowProfile η =ᶠ[nhds position] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hfar]
        with nearby hnearby
      exact windowProfile_eq_zero hη nearby hnearby.le
    have hconstant :
        ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ)) position :=
      contDiffAt_const
    first
    | exact hconstant.congr_of_eventuallyEq hequal
    | exact hconstant.congr_of_eventuallyEq hequal.symm

/-- Casting the first index in the nine-term normalization gives the expected real number. -/
private lemma window_start_cast (windowNumber : ℕ) (hwindowNumber : 5 ≤ windowNumber) :
    ((windowNumber - 5 : ℕ) : ℝ) = (windowNumber : ℝ) - 5 := by
  have hcast : ((windowNumber - 5 : ℕ) : ℝ) + 5 = (windowNumber : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hwindowNumber)
  linarith

/-- Near a window center, every nonzero lattice term belongs to nine consecutive indices. -/
private lemma cutoff_lattice_index_mem {η : ℝ → ℝ} (hη : IsCutoff η)
    (position : ℝ) (windowNumber latticeIndex : ℕ)
    (hwindowNumber : 5 ≤ windowNumber)
    (hposition : |position - windowNumber| ≤ 2)
    (hnonzero : η (position - ((latticeIndex : ℝ) + 1)) ^ 2 ≠ 0) :
    latticeIndex ∈
      (Finset.range 9).image (fun offset : ℕ => windowNumber - 5 + offset) := by
  have hcutoff : η (position - ((latticeIndex : ℝ) + 1)) ≠ 0 := by
    intro hzero
    exact hnonzero (by simp [hzero])
  have hsupport :
      position - ((latticeIndex : ℝ) + 1) ∈ Set.Ioo (-2 : ℝ) 2 :=
    hη.support
      (subset_closure
        (show position - ((latticeIndex : ℝ) + 1) ∈ Function.support η
          from hcutoff))
  obtain ⟨hpositionLower, hpositionUpper⟩ := abs_le.mp hposition
  have hstart := window_start_cast windowNumber hwindowNumber
  have hindexLowerReal : ((windowNumber - 5 : ℕ) : ℝ) ≤ latticeIndex := by
    linarith [hsupport.2]
  have hindexUpperReal :
      (latticeIndex : ℝ) < ((windowNumber - 5 : ℕ) : ℝ) + 9 := by
    linarith [hsupport.1]
  have hindexLower : windowNumber - 5 ≤ latticeIndex := by
    exact_mod_cast hindexLowerReal
  have hindexUpper : latticeIndex < windowNumber - 5 + 9 := by
    exact_mod_cast hindexUpperReal
  exact Finset.mem_image.mpr
    ⟨latticeIndex - (windowNumber - 5), Finset.mem_range.mpr (by omega), by omega⟩

/-- Near a window center, the infinite normalization equals the fixed finite normalization. -/
private lemma window_denominator_eq_profile {η : ℝ → ℝ} (hη : IsCutoff η)
    (position : ℝ) (windowNumber : ℕ) (hwindowNumber : 5 ≤ windowNumber)
    (hposition : |position - windowNumber| ≤ 2) :
    (∑' latticeIndex : ℕ, η (position - ((latticeIndex : ℝ) + 1)) ^ 2) =
      windowProfileDenominator η (position - windowNumber) := by
  classical
  calc
    _ = ∑ latticeIndex ∈
          (Finset.range 9).image (fun offset : ℕ => windowNumber - 5 + offset),
          η (position - ((latticeIndex : ℝ) + 1)) ^ 2 := by
      apply tsum_eq_sum
      intro latticeIndex hnot
      by_contra hnonzero
      exact hnot
        (cutoff_lattice_index_mem hη position windowNumber latticeIndex
          hwindowNumber hposition hnonzero)
    _ = windowProfileDenominator η (position - windowNumber) := by
      unfold windowProfileDenominator
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro offset hoffset
        have hargument :
            position - (((windowNumber - 5 + offset : ℕ) : ℝ) + 1) =
              (position - (windowNumber : ℝ)) + 4 - (offset : ℝ) := by
          rw [Nat.cast_add, window_start_cast windowNumber hwindowNumber]
          ring
        rw [hargument]
      · intro first hfirst second hsecond hequal
        change windowNumber - 5 + first = windowNumber - 5 + second at hequal
        exact Nat.add_left_cancel hequal

/-- Every sufficiently high window is obtained by sampling the same fixed smooth profile. -/
private lemma window_eq_profile {η : ℝ → ℝ} (hη : IsCutoff η)
    (windowNumber : ℕ) (hwindowNumber : 5 ≤ windowNumber) (index : ℕ) :
    window η windowNumber index =
      windowProfile η (Real.sqrt (1 + (index : ℝ)) - windowNumber) := by
  by_cases hposition : |Real.sqrt (1 + (index : ℝ)) - windowNumber| ≤ 2
  · unfold window windowProfile
    rw [window_denominator_eq_profile hη
      (Real.sqrt (1 + (index : ℝ))) windowNumber hwindowNumber hposition]
  · have hzero :=
      cutoff_eq_zero_of_two_le_abs hη
        (Real.sqrt (1 + (index : ℝ)) - windowNumber)
        (le_of_lt (not_le.mp hposition))
    simp [window, windowProfile, hzero]

/-- A nonzero window can occur only within distance two of its window number. -/
private lemma window_support_bound {η : ℝ → ℝ} (hη : IsCutoff η)
    (windowNumber index : ℕ) (hnonzero : window η windowNumber index ≠ 0) :
    |Real.sqrt (1 + (index : ℝ)) - windowNumber| ≤ 2 := by
  have hcutoff :
      η (Real.sqrt (1 + (index : ℝ)) - windowNumber) ≠ 0 := by
    intro hzero
    apply hnonzero
    simp [window, hzero]
  have hsupport :
      Real.sqrt (1 + (index : ℝ)) - windowNumber ∈ tsupport η :=
    subset_closure
      (show Real.sqrt (1 + (index : ℝ)) - windowNumber ∈ Function.support η
        from hcutoff)
  exact (abs_lt.mpr (hη.support hsupport)).le

/-- The nonnegativity of the cutoff makes every window nonnegative. -/
private lemma window_nonneg {η : ℝ → ℝ} (hη : IsCutoff η)
    (windowNumber index : ℕ) :
    0 ≤ window η windowNumber index := by
  exact div_nonneg (hη.nonneg _) (Real.sqrt_nonneg _)

/-- At a fixed real position, only finitely many denominator terms are nonzero. -/
private lemma cutoff_lattice_finite_support {η : ℝ → ℝ} (hη : IsCutoff η)
    (position : ℝ) :
    (Function.support
      (fun latticeIndex : ℕ =>
        η (position - ((latticeIndex : ℝ) + 1)) ^ 2)).Finite := by
  obtain ⟨cutoffBound, hcutoffBound⟩ := exists_nat_gt (position + 2)
  refine (Finset.range cutoffBound).finite_toSet.subset ?_
  intro latticeIndex hnonzero
  change η (position - ((latticeIndex : ℝ) + 1)) ^ 2 ≠ 0 at hnonzero
  have hcutoff : η (position - ((latticeIndex : ℝ) + 1)) ≠ 0 := by
    intro hzero
    apply hnonzero
    simp [hzero]
  have hsupport :
      position - ((latticeIndex : ℝ) + 1) ∈ tsupport η :=
    subset_closure
      (show position - ((latticeIndex : ℝ) + 1) ∈ Function.support η
        from hcutoff)
  have hlower := (hη.support hsupport).1
  have hindexBound : (latticeIndex : ℝ) < cutoffBound := by
    linarith
  exact Finset.mem_range.mpr (by exact_mod_cast hindexBound)

/-- The square of a window numerator is one of the nonnegative denominator terms. -/
private lemma cutoff_term_le_tsum {η : ℝ → ℝ} (hη : IsCutoff η)
    (position : ℝ) (windowNumber : ℕ) (hwindowNumber : 1 ≤ windowNumber) :
    η (position - windowNumber) ^ 2 ≤
      ∑' latticeIndex : ℕ, η (position - ((latticeIndex : ℝ) + 1)) ^ 2 := by
  classical
  let supportIndices : Finset ℕ :=
    (cutoff_lattice_finite_support hη position).toFinset
  let summationIndices : Finset ℕ := insert (windowNumber - 1) supportIndices
  have hsum :
      (∑' latticeIndex : ℕ, η (position - ((latticeIndex : ℝ) + 1)) ^ 2) =
        ∑ latticeIndex ∈ summationIndices,
          η (position - ((latticeIndex : ℝ) + 1)) ^ 2 := by
    apply tsum_eq_sum
    intro latticeIndex hnot
    by_contra hnonzero
    have hmem : latticeIndex ∈ supportIndices := by
      simpa [supportIndices, Function.support] using hnonzero
    exact hnot (Finset.mem_insert_of_mem hmem)
  have hcast :
      ((windowNumber - 1 : ℕ) : ℝ) + 1 = (windowNumber : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hwindowNumber)
  rw [hsum]
  have hterm :
      η (position - (((windowNumber - 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
        ∑ latticeIndex ∈ summationIndices,
          η (position - ((latticeIndex : ℝ) + 1)) ^ 2 :=
    Finset.single_le_sum
      (fun (latticeIndex : ℕ) (_ : latticeIndex ∈ summationIndices) =>
        sq_nonneg (η (position - ((latticeIndex : ℝ) + 1))))
      (show windowNumber - 1 ∈ summationIndices from Finset.mem_insert_self _ _)
  simpa only [hcast] using hterm

/-- Every window with positive window number has absolute value at most one. -/
private lemma window_abs_le_one {η : ℝ → ℝ} (hη : IsCutoff η)
    (windowNumber : ℕ) (hwindowNumber : 1 ≤ windowNumber) (index : ℕ) :
    |window η windowNumber index| ≤ 1 := by
  let position : ℝ := Real.sqrt (1 + (index : ℝ))
  let denominator : ℝ :=
    Real.sqrt
      (∑' latticeIndex : ℕ, η (position - ((latticeIndex : ℝ) + 1)) ^ 2)
  have hnumerator : η (position - windowNumber) ≤ denominator := by
    calc
      η (position - windowNumber) =
          Real.sqrt (η (position - windowNumber) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (hη.nonneg _)]
      _ ≤ denominator :=
        Real.sqrt_le_sqrt
          (cutoff_term_le_tsum hη position windowNumber hwindowNumber)
  have hdenominator : 0 ≤ denominator := Real.sqrt_nonneg _
  rw [abs_of_nonneg (window_nonneg hη windowNumber index)]
  change η (position - windowNumber) / denominator ≤ 1
  by_cases hzero : denominator = 0
  · simp [hzero]
  · have hpositive : 0 < denominator :=
      lt_of_le_of_ne hdenominator (Ne.symm hzero)
    exact (div_le_iff₀ hpositive).mpr (by simpa using hnumerator)

/-- Iterated unit forward differences of a sequence bounded by one are bounded by powers of two. -/
private lemma fwdDiff_abs_le_two_pow {sequence : ℕ → ℝ}
    (hsequence : ∀ index, |sequence index| ≤ 1)
    (differenceOrder index : ℕ) :
    |(fwdDiff 1)^[differenceOrder] sequence index| ≤
      (2 : ℝ) ^ differenceOrder := by
  induction differenceOrder generalizing index with
  | zero =>
      simpa using hsequence index
  | succ differenceOrder inductionHypothesis =>
      rw [Function.iterate_succ_apply']
      change
        |(fwdDiff 1)^[differenceOrder] sequence (index + 1) -
          (fwdDiff 1)^[differenceOrder] sequence index| ≤
            (2 : ℝ) ^ (differenceOrder + 1)
      calc
        _ ≤ |(fwdDiff 1)^[differenceOrder] sequence (index + 1)| +
              |(fwdDiff 1)^[differenceOrder] sequence index| :=
          abs_sub _ _
        _ ≤ (2 : ℝ) ^ differenceOrder + (2 : ℝ) ^ differenceOrder :=
          add_le_add (inductionHypothesis (index + 1)) (inductionHypothesis index)
        _ = (2 : ℝ) ^ (differenceOrder + 1) := by
          rw [pow_succ]
          ring

/-- The unit bound supplies the symbol estimate for window numbers at most the order plus ten. -/
private lemma window_small_difference_bound {η : ℝ → ℝ} (hη : IsCutoff η)
    (differenceOrder windowNumber index : ℕ) (hwindowNumber : 1 ≤ windowNumber)
    (hsmall : windowNumber ≤ differenceOrder + 10) :
    |(fwdDiff 1)^[differenceOrder] (window η windowNumber) index| ≤
      ((2 : ℝ) ^ differenceOrder *
        ((differenceOrder + 10 : ℕ) : ℝ) ^ differenceOrder) /
          (windowNumber : ℝ) ^ differenceOrder := by
  have hpositive : 0 < (windowNumber : ℝ) := by
    exact_mod_cast (show 0 < windowNumber by omega)
  have hpowers :
      (windowNumber : ℝ) ^ differenceOrder ≤
        ((differenceOrder + 10 : ℕ) : ℝ) ^ differenceOrder := by
    gcongr <;> exact_mod_cast hsmall
  have hcoarse :=
    fwdDiff_abs_le_two_pow
      (window_abs_le_one hη windowNumber hwindowNumber) differenceOrder index
  refine (le_div_iff₀ (pow_pos hpositive differenceOrder)).mpr ?_
  exact
    (mul_le_mul_of_nonneg_right hcoarse (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpowers (by positivity))

/-- An iterated difference vanishes when all samples in its finite stencil vanish. -/
private lemma fwdDiff_iter_eq_zero_on_stencil {sequence : ℕ → ℝ}
    (differenceOrder index : ℕ)
    (hzero : ∀ shift : ℕ, shift ≤ differenceOrder → sequence (index + shift) = 0) :
    (fwdDiff 1)^[differenceOrder] sequence index = 0 := by
  induction differenceOrder generalizing index with
  | zero =>
      simpa using hzero 0 (by omega)
  | succ differenceOrder inductionHypothesis =>
      rw [Function.iterate_succ_apply']
      change
        (fwdDiff 1)^[differenceOrder] sequence (index + 1) -
          (fwdDiff 1)^[differenceOrder] sequence index = 0
      have hnext : ∀ shift : ℕ, shift ≤ differenceOrder →
          sequence (index + 1 + shift) = 0 := by
        intro shift hshift
        have harithmetic : index + 1 + shift = index + (shift + 1) := by omega
        rw [harithmetic]
        exact hzero (shift + 1) (by omega)
      have hcurrent : ∀ shift : ℕ, shift ≤ differenceOrder →
          sequence (index + shift) = 0 := by
        intro shift hshift
        exact hzero shift (by omega)
      rw [inductionHypothesis (index + 1) hnext,
        inductionHypothesis index hcurrent, sub_self]

/-- Sampling along an affine progression intertwines natural and real forward differences. -/
private lemma fwdDiff_iter_affine_sample (realFunction : ℝ → ℝ)
    (step start : ℝ) (differenceOrder index : ℕ) :
    (fwdDiff 1)^[differenceOrder]
        (fun orbitalIndex : ℕ => realFunction (start + (orbitalIndex : ℝ) * step))
        index =
      (fwdDiff step)^[differenceOrder] realFunction (start + (index : ℝ) * step) := by
  induction differenceOrder generalizing index with
  | zero => rfl
  | succ differenceOrder inductionHypothesis =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change
        (fwdDiff 1)^[differenceOrder]
            (fun orbitalIndex : ℕ =>
              realFunction (start + (orbitalIndex : ℝ) * step)) (index + 1) -
          (fwdDiff 1)^[differenceOrder]
            (fun orbitalIndex : ℕ =>
              realFunction (start + (orbitalIndex : ℝ) * step)) index =
        (fwdDiff step)^[differenceOrder] realFunction
            ((start + (index : ℝ) * step) + step) -
          (fwdDiff step)^[differenceOrder] realFunction (start + (index : ℝ) * step)
      simp only [inductionHypothesis]
      congr 2 <;> push_cast <;> ring

/-- Rationalizing the square root gives a rescaling that remains regular at inverse scale zero. -/
private lemma sqrt_rescaling_identity (windowScale : ℝ) (hscale : 0 < windowScale)
    (radialSquare : ℝ) (hradialSquare : 0 ≤ radialSquare) :
    ((radialSquare - windowScale ^ 2) / windowScale) /
        (Real.sqrt (1 + (1 / windowScale) *
          ((radialSquare - windowScale ^ 2) / windowScale)) + 1) =
      Real.sqrt radialSquare - windowScale := by
  have hscaleNe : windowScale ≠ 0 := ne_of_gt hscale
  let normalizedRoot : ℝ :=
    Real.sqrt (1 + (1 / windowScale) *
      ((radialSquare - windowScale ^ 2) / windowScale))
  have hargument :
      1 + (1 / windowScale) * ((radialSquare - windowScale ^ 2) / windowScale) =
        radialSquare / windowScale ^ 2 := by
    field_simp [hscaleNe] <;> ring
  have hargumentNonneg :
      0 ≤ 1 + (1 / windowScale) *
        ((radialSquare - windowScale ^ 2) / windowScale) := by
    rw [hargument]
    positivity
  have hroot : normalizedRoot * windowScale = Real.sqrt radialSquare := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hscale.le)
      (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hargumentNonneg, Real.sq_sqrt hradialSquare, hargument]
    field_simp [hscaleNe]
  change ((radialSquare - windowScale ^ 2) / windowScale) /
    (normalizedRoot + 1) = Real.sqrt radialSquare - windowScale
  have hdenominator : normalizedRoot + 1 ≠ 0 := by
    have hrootNonneg : 0 ≤ normalizedRoot := Real.sqrt_nonneg _
    positivity
  apply (div_eq_iff hdenominator).mpr
  apply (div_eq_iff hscaleNe).mpr
  calc
    radialSquare - windowScale ^ 2 =
        (Real.sqrt radialSquare - windowScale) *
          (Real.sqrt radialSquare + windowScale) := by
      nlinarith [Real.sq_sqrt hradialSquare]
    _ = (Real.sqrt radialSquare - windowScale) *
          (normalizedRoot * windowScale + windowScale) := by rw [hroot]
    _ = ((Real.sqrt radialSquare - windowScale) * (normalizedRoot + 1)) *
          windowScale := by ring

/-- The rationalized profile is a smooth two-parameter model near inverse scale zero. -/
private noncomputable def rescaledProfile (profile : ℝ → ℝ)
    (inverseWindow position : ℝ) : ℝ :=
  profile (position / (Real.sqrt (1 + inverseWindow * position) + 1))

/-- The orbital coordinate is affine in the orbital index, with step equal to inverse scale. -/
private noncomputable def rescaledOrbital (windowNumber index : ℕ) : ℝ :=
  (1 + (index : ℝ) - (windowNumber : ℝ) ^ 2) / (windowNumber : ℝ)

/-- The two-parameter profile is smooth wherever the argument of its square root is positive. -/
private lemma rescaledProfile_contDiffAt {profile : ℝ → ℝ}
    (hprofileSmooth : ContDiff ℝ (⊤ : ℕ∞) profile)
    (inverseWindow position : ℝ) (hpositive : 0 < 1 + inverseWindow * position) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun parameters : ℝ × ℝ =>
        rescaledProfile profile parameters.1 parameters.2)
      (inverseWindow, position) := by
  have hargument : 1 + inverseWindow * position ≠ 0 := ne_of_gt hpositive
  have hdenominator : Real.sqrt (1 + inverseWindow * position) + 1 ≠ 0 := by
    positivity
  unfold rescaledProfile
  fun_prop

/-- Rationalization identifies each original sample with its rescaled profile sample. -/
private lemma profile_sample_rescaling (profile : ℝ → ℝ)
    (windowNumber index : ℕ) (hwindowNumber : 1 ≤ windowNumber) :
    profile (Real.sqrt (1 + (index : ℝ)) - windowNumber) =
      rescaledProfile profile (1 / (windowNumber : ℝ))
        (rescaledOrbital windowNumber index) := by
  have hpositive : 0 < (windowNumber : ℝ) := by
    exact_mod_cast (show 0 < windowNumber by omega)
  unfold rescaledProfile rescaledOrbital
  rw [sqrt_rescaling_identity (windowNumber : ℝ) hpositive
    (1 + (index : ℝ)) (by positivity)]

/-- Shifting the orbital index shifts the rescaled coordinate by the inverse window number. -/
private lemma rescaledOrbital_add (windowNumber index shift : ℕ) :
    rescaledOrbital windowNumber (index + shift) =
      rescaledOrbital windowNumber index +
        (shift : ℝ) * (1 / (windowNumber : ℝ)) := by
  unfold rescaledOrbital
  push_cast
  ring

/-- The complete difference stencil is transported exactly to the rescaled real profile. -/
private lemma profile_differences_rescaling (profile : ℝ → ℝ)
    (windowNumber index differenceOrder : ℕ) (hwindowNumber : 1 ≤ windowNumber) :
    (fwdDiff 1)^[differenceOrder]
        (fun orbitalIndex : ℕ =>
          profile (Real.sqrt (1 + (orbitalIndex : ℝ)) - windowNumber)) index =
      (fwdDiff (1 / (windowNumber : ℝ)))^[differenceOrder]
        (rescaledProfile profile (1 / (windowNumber : ℝ)))
        (rescaledOrbital windowNumber index) := by
  have hequal :
      (fun orbitalIndex : ℕ =>
        profile (Real.sqrt (1 + (orbitalIndex : ℝ)) - windowNumber)) =
      (fun orbitalIndex : ℕ =>
        rescaledProfile profile (1 / (windowNumber : ℝ))
          (rescaledOrbital windowNumber 0 +
            (orbitalIndex : ℝ) * (1 / (windowNumber : ℝ)))) := by
    funext orbitalIndex
    rw [profile_sample_rescaling profile windowNumber orbitalIndex hwindowNumber]
    congr 1
    simpa using rescaledOrbital_add windowNumber 0 orbitalIndex
  rw [hequal, fwdDiff_iter_affine_sample]
  exact congrArg
    ((fwdDiff (1 / (windowNumber : ℝ)))^[differenceOrder]
      (rescaledProfile profile (1 / (windowNumber : ℝ))))
    (by
      simpa only [Nat.zero_add] using
        (rescaledOrbital_add windowNumber 0 index).symm)

/-- A nonzero sample in a short stencil forces its initial rescaled coordinate into a fixed box. -/
private lemma rescaledOrbital_mem_of_active_stencil {profile : ℝ → ℝ}
    (hprofileSupport : ∀ position : ℝ, 2 ≤ |position| → profile position = 0)
    (differenceOrder windowNumber index shift : ℕ)
    (hwindowNumber : differenceOrder + 10 ≤ windowNumber)
    (hshift : shift ≤ differenceOrder)
    (hnonzero :
      profile (Real.sqrt (1 + ((index + shift : ℕ) : ℝ)) - windowNumber) ≠ 0) :
    rescaledOrbital windowNumber index ∈ Set.Icc (-5 : ℝ) 5 := by
  have hwindowReal : 10 ≤ (windowNumber : ℝ) := by
    exact_mod_cast (show 10 ≤ windowNumber by omega)
  have hshiftReal : (shift : ℝ) ≤ (windowNumber : ℝ) := by
    exact_mod_cast (show shift ≤ windowNumber by omega)
  have hrootBound :
      |Real.sqrt (1 + ((index + shift : ℕ) : ℝ)) - windowNumber| < 2 := by
    by_contra hnot
    exact hnonzero (hprofileSupport _ (le_of_not_gt hnot))
  obtain ⟨hlower, hupper⟩ := abs_lt.mp hrootBound
  have hrootNonneg := Real.sqrt_nonneg (1 + ((index + shift : ℕ) : ℝ))
  have hrootSquare :
      Real.sqrt (1 + ((index + shift : ℕ) : ℝ)) ^ 2 =
        1 + (index : ℝ) + (shift : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hlowerSquare : ((windowNumber : ℝ) - 2) ^ 2 ≤
      Real.sqrt (1 + ((index + shift : ℕ) : ℝ)) ^ 2 := by
    gcongr <;> linarith
  have hupperSquare : Real.sqrt (1 + ((index + shift : ℕ) : ℝ)) ^ 2 ≤
      ((windowNumber : ℝ) + 2) ^ 2 := by
    gcongr <;> linarith
  unfold rescaledOrbital
  constructor
  · apply (le_div_iff₀ (by linarith : 0 < (windowNumber : ℝ))).mpr
    nlinarith
  · apply (div_le_iff₀ (by linarith : 0 < (windowNumber : ℝ))).mpr
    nlinarith

/-- Differentiating a finite difference differentiates each point of its stencil. -/
private lemma fwdDiff_iter_hasDerivAt
    (realFunction realDerivative : ℝ → ℝ) (step position : ℝ)
    (differenceOrder : ℕ)
    (hderivative : ∀ shift : ℕ, shift ≤ differenceOrder →
      HasDerivAt realFunction
        (realDerivative (position + (shift : ℝ) * step))
        (position + (shift : ℝ) * step)) :
    HasDerivAt ((fwdDiff step)^[differenceOrder] realFunction)
      ((fwdDiff step)^[differenceOrder] realDerivative position) position := by
  induction differenceOrder generalizing position with
  | zero =>
      simpa using hderivative 0 (by omega)
  | succ differenceOrder inductionHypothesis =>
      have hnext :
          HasDerivAt ((fwdDiff step)^[differenceOrder] realFunction)
            ((fwdDiff step)^[differenceOrder] realDerivative (position + step))
            (position + step) := by
        apply inductionHypothesis (position + step)
        intro shift hshift
        have harithmetic : (position + step) + (shift : ℝ) * step =
            position + ((shift + 1 : ℕ) : ℝ) * step := by
          push_cast
          ring
        rw [harithmetic]
        exact hderivative (shift + 1) (by omega)
      have hcurrent :=
        inductionHypothesis position (fun shift hshift => hderivative shift (by omega))
      have hshifted :=
        hnext.comp position ((hasDerivAt_id position).add_const step)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change HasDerivAt
        (fun argument =>
          (fwdDiff step)^[differenceOrder] realFunction (argument + step) -
            (fwdDiff step)^[differenceOrder] realFunction argument)
        ((fwdDiff step)^[differenceOrder] realDerivative (position + step) -
          (fwdDiff step)^[differenceOrder] realDerivative position) position
      convert hshifted.sub hcurrent using 1 <;>
        first
        | rfl
        | (funext argument; simp only [mul_one, Function.comp_def, Pi.sub_apply, id_eq])
        | simp only [mul_one, Function.comp_def, Pi.sub_apply, id_eq]

/-- A shifted interval of one fewer step lies in the original difference interval. -/
private lemma difference_interval_mono
    (start step position point : ℝ) (differenceOrder : ℕ)
    (hposition : position ∈ Set.Icc start (start + step))
    (hpoint : point ∈
      Set.Icc position (position + (differenceOrder : ℝ) * step)) :
    point ∈ Set.Icc start
      (start + ((differenceOrder + 1 : ℕ) : ℝ) * step) := by
  constructor
  · exact hposition.1.trans hpoint.1
  · push_cast
    nlinarith [hposition.2, hpoint.2]

/-- The mean value inequality bounds a first difference by the step times a derivative bound. -/
private lemma fwdDiff_abs_le_of_derivative_bound
    {realFunction realDerivative : ℝ → ℝ}
    (step start derivativeBound : ℝ) (hstep : 0 ≤ step)
    (hderivative : ∀ point ∈ Set.Icc start (start + step),
      HasDerivAt realFunction (realDerivative point) point)
    (hbound : ∀ point ∈ Set.Icc start (start + step),
      |realDerivative point| ≤ derivativeBound) :
    |fwdDiff step realFunction start| ≤ derivativeBound * step := by
  have hestimate :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun point hpoint => (hderivative point hpoint).hasDerivWithinAt)
      (fun point hpoint => by
        simpa only [Real.norm_eq_abs] using
          hbound point ⟨hpoint.1, hpoint.2.le⟩)
      (start + step) ⟨by linarith, le_rfl⟩
  have hlength : start + step - start = step := by ring
  change |realFunction (start + step) - realFunction start| ≤ derivativeBound * step
  simpa only [Real.norm_eq_abs, hlength] using hestimate

/-- A derivative tower bounds an iterated difference by the corresponding power of its step. -/
private lemma fwdDiff_abs_le_of_derivative_tower
    (tower : ℕ → ℝ → ℝ) (differenceOrder : ℕ)
    (step start derivativeBound : ℝ) (hstep : 0 ≤ step)
    (hderivative : ∀ order : ℕ, order < differenceOrder →
      ∀ point ∈ Set.Icc start (start + (differenceOrder : ℝ) * step),
        HasDerivAt (tower order) (tower (order + 1) point) point)
    (hbound : ∀ point ∈ Set.Icc start (start + (differenceOrder : ℝ) * step),
      |tower differenceOrder point| ≤ derivativeBound) :
    |(fwdDiff step)^[differenceOrder] (tower 0) start| ≤
      derivativeBound * step ^ differenceOrder := by
  induction differenceOrder generalizing tower start with
  | zero => simpa using hbound start (by simp)
  | succ differenceOrder inductionHypothesis =>
      have hdiff : ∀ point ∈ Set.Icc start (start + step),
          HasDerivAt ((fwdDiff step)^[differenceOrder] (tower 0))
            ((fwdDiff step)^[differenceOrder] (tower 1) point) point := by
        intro point hpoint
        apply fwdDiff_iter_hasDerivAt
        intro shift hshift
        apply hderivative 0 (by omega)
        apply difference_interval_mono start step point _ differenceOrder hpoint
        constructor
        · have hnonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) shift) hstep
          linarith
        · exact add_le_add_right (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hshift : (shift : ℝ) ≤ (differenceOrder : ℝ)) hstep) point
      have hdiffBound : ∀ point ∈ Set.Icc start (start + step),
          |(fwdDiff step)^[differenceOrder] (tower 1) point| ≤
            derivativeBound * step ^ differenceOrder := by
        intro point hpoint
        apply inductionHypothesis (fun order => tower (order + 1)) point
        · intro order horder argument hargument
          exact hderivative (order + 1) (by omega) argument
            (difference_interval_mono start step point argument differenceOrder hpoint hargument)
        · intro argument hargument
          exact hbound argument
            (difference_interval_mono start step point argument differenceOrder hpoint hargument)
      rw [Function.iterate_succ_apply']
      calc
        _ ≤ (derivativeBound * step ^ differenceOrder) * step :=
          fwdDiff_abs_le_of_derivative_bound step start
            (derivativeBound * step ^ differenceOrder) hstep hdiff hdiffBound
        _ = derivativeBound * step ^ (differenceOrder + 1) := by rw [pow_succ]; ring

/-- The natural smoothness domain of the rescaled profile is open. -/
private def rescaledProfileDomain : Set (ℝ × ℝ) :=
  {parameters | 0 < 1 + parameters.1 * parameters.2}

/-- Strict positivity of the square-root argument defines an open parameter domain. -/
private lemma rescaledProfileDomain_isOpen : IsOpen rescaledProfileDomain := by
  unfold rescaledProfileDomain
  exact isOpen_lt continuous_const
    (continuous_const.add (continuous_fst.mul continuous_snd))

/-- Repeated differentiation in the second coordinate gives a joint parameter derivative tower. -/
private noncomputable def rescaledProfileDerivative (profile : ℝ → ℝ) :
    ℕ → (ℝ × ℝ) → ℝ
  | 0 => fun parameters => rescaledProfile profile parameters.1 parameters.2
  | derivativeOrder + 1 => fun parameters =>
      fderiv ℝ (rescaledProfileDerivative profile derivativeOrder) parameters
        ((0 : ℝ), (1 : ℝ))

/-- Every member of the parameter derivative tower is smooth on the positive-argument domain. -/
private lemma rescaledProfileDerivative_smooth {profile : ℝ → ℝ}
    (hprofileSmooth : ContDiff ℝ (⊤ : ℕ∞) profile) (derivativeOrder : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (rescaledProfileDerivative profile derivativeOrder) rescaledProfileDomain := by
  induction derivativeOrder with
  | zero =>
      intro parameters hparameters
      exact (rescaledProfile_contDiffAt hprofileSmooth parameters.1 parameters.2
        hparameters).contDiffWithinAt
  | succ derivativeOrder inductionHypothesis =>
      have hfrechet : ContDiffOn ℝ (⊤ : ℕ∞)
          (fderiv ℝ (rescaledProfileDerivative profile derivativeOrder))
          rescaledProfileDomain := by
        apply inductionHypothesis.fderiv_of_isOpen rescaledProfileDomain_isOpen
        simp
      change ContDiffOn ℝ (⊤ : ℕ∞)
        (fun parameters =>
          fderiv ℝ (rescaledProfileDerivative profile derivativeOrder) parameters
            ((0 : ℝ), (1 : ℝ))) rescaledProfileDomain
      exact hfrechet.clm_apply contDiffOn_const

/-- Restriction to a vertical parameter line turns the tower into ordinary real derivatives. -/
private lemma rescaledProfileDerivative_hasDerivAt {profile : ℝ → ℝ}
    (hprofileSmooth : ContDiff ℝ (⊤ : ℕ∞) profile) (derivativeOrder : ℕ)
    (inverseWindow position : ℝ)
    (hpositive : 0 < 1 + inverseWindow * position) :
    HasDerivAt
      (fun point => rescaledProfileDerivative profile derivativeOrder
        (inverseWindow, point))
      (rescaledProfileDerivative profile (derivativeOrder + 1)
        (inverseWindow, position)) position := by
  have hdifferentiable : DifferentiableAt ℝ
      (rescaledProfileDerivative profile derivativeOrder) (inverseWindow, position) :=
    ((rescaledProfileDerivative_smooth hprofileSmooth derivativeOrder).contDiffAt
      (rescaledProfileDomain_isOpen.mem_nhds hpositive)).differentiableAt (by simp)
  have hline : HasDerivAt
      (fun point : ℝ => (inverseWindow, point)) ((0 : ℝ), (1 : ℝ)) position :=
    (hasDerivAt_const position inverseWindow).prodMk (hasDerivAt_id position)
  exact hdifferentiable.hasFDerivAt.comp_hasDerivAt position hline

/-- The fixed parameter box stays strictly inside the positive-argument domain. -/
private lemma rescaledProfile_box_mem_domain (inverseWindow position : ℝ)
    (hinverseWindow : inverseWindow ∈ Set.Icc (0 : ℝ) (1 / 10))
    (hposition : position ∈ Set.Icc (-5 : ℝ) 6) :
    0 < 1 + inverseWindow * position := by
  have hproduct : 0 ≤ inverseWindow * (position + 5) :=
    mul_nonneg hinverseWindow.1 (by linarith [hposition.1])
  nlinarith [hinverseWindow.2]

/-- Compactness bounds each parameter derivative uniformly on the fixed box. -/
private lemma rescaledProfileDerivative_uniform_bound {profile : ℝ → ℝ}
    (hprofileSmooth : ContDiff ℝ (⊤ : ℕ∞) profile) (derivativeOrder : ℕ) :
    ∃ derivativeConstant : ℝ, 0 ≤ derivativeConstant ∧
      ∀ inverseWindow position : ℝ,
        inverseWindow ∈ Set.Icc (0 : ℝ) (1 / 10) →
        position ∈ Set.Icc (-5 : ℝ) 6 →
        |rescaledProfileDerivative profile derivativeOrder
          (inverseWindow, position)| ≤ derivativeConstant := by
  let parameterBox : Set (ℝ × ℝ) :=
    Set.Icc (0 : ℝ) (1 / 10) ×ˢ Set.Icc (-5 : ℝ) 6
  have hsubset : parameterBox ⊆ rescaledProfileDomain := by
    intro parameters hparameters
    exact rescaledProfile_box_mem_domain parameters.1 parameters.2
      hparameters.1 hparameters.2
  have hcompact : IsCompact parameterBox := isCompact_Icc.prod isCompact_Icc
  have hcontinuous : ContinuousOn
      (fun parameters =>
        |rescaledProfileDerivative profile derivativeOrder parameters|)
      parameterBox :=
    ((rescaledProfileDerivative_smooth hprofileSmooth derivativeOrder).continuousOn.mono
      hsubset).abs
  obtain ⟨derivativeBound, hderivativeBound⟩ :=
    hcompact.bddAbove_image hcontinuous
  refine ⟨max derivativeBound 0, le_max_right _ _, ?_⟩
  intro inverseWindow position hinverseWindow hposition
  exact (hderivativeBound
    (Set.mem_image_of_mem _ ⟨hinverseWindow, hposition⟩)).trans (le_max_left _ _)

/-- Large window numbers give an admissible inverse scale and a stencil of length at most one. -/
private lemma inverse_window_box_bounds (differenceOrder windowNumber : ℕ)
    (hwindowNumber : differenceOrder + 10 ≤ windowNumber) :
    (1 / (windowNumber : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 10)) ∧
      (differenceOrder : ℝ) * (1 / (windowNumber : ℝ)) ≤ 1 := by
  have hwindowReal : (10 : ℝ) ≤ (windowNumber : ℝ) := by
    exact_mod_cast (show 10 ≤ windowNumber by omega)
  have hpositive : 0 < (windowNumber : ℝ) := by linarith
  constructor
  · constructor
    · positivity
    · apply (div_le_iff₀ hpositive).mpr
      nlinarith
  · rw [mul_one_div]
    apply (div_le_iff₀ hpositive).mpr
    have horder : (differenceOrder : ℝ) ≤ (windowNumber : ℝ) := by
      exact_mod_cast (show differenceOrder ≤ windowNumber by omega)
    simpa using horder

/-- Uniform smoothness on a fixed parameter box controls small-step profile differences. -/
private lemma rescaled_profile_positive_difference_bound
    {profile : ℝ → ℝ} (hprofileSmooth : ContDiff ℝ (⊤ : ℕ∞) profile)
    (differenceOrder : ℕ) :
    ∃ differenceConstant : ℝ, 0 ≤ differenceConstant ∧
      ∀ (windowNumber : ℕ) (position : ℝ),
        differenceOrder + 1 + 10 ≤ windowNumber →
        position ∈ Set.Icc (-5 : ℝ) 5 →
        |(fwdDiff (1 / (windowNumber : ℝ)))^[differenceOrder + 1]
          (rescaledProfile profile (1 / (windowNumber : ℝ))) position| ≤
          differenceConstant / (windowNumber : ℝ) ^ (differenceOrder + 1) := by
  obtain ⟨derivativeConstant, hconstantNonneg, hbound⟩ :=
    rescaledProfileDerivative_uniform_bound hprofileSmooth (differenceOrder + 1)
  refine ⟨derivativeConstant, hconstantNonneg, ?_⟩
  intro windowNumber position hwindowNumber hposition
  have hparameters :=
    inverse_window_box_bounds (differenceOrder + 1) windowNumber hwindowNumber
  have hinterval :
      Set.Icc position (position + ((differenceOrder + 1 : ℕ) : ℝ) *
        (1 / (windowNumber : ℝ))) ⊆ Set.Icc (-5 : ℝ) 6 := by
    intro point hpoint
    constructor
    · exact hposition.1.trans hpoint.1
    · linarith only [hpoint.2, hposition.2, hparameters.2]
  have hestimate :
      |(fwdDiff (1 / (windowNumber : ℝ)))^[differenceOrder + 1]
        (rescaledProfile profile (1 / (windowNumber : ℝ))) position| ≤
        derivativeConstant * (1 / (windowNumber : ℝ)) ^ (differenceOrder + 1) := by
    apply fwdDiff_abs_le_of_derivative_tower
      (fun derivativeOrder point =>
        rescaledProfileDerivative profile derivativeOrder
          (1 / (windowNumber : ℝ), point))
      (differenceOrder + 1) (1 / (windowNumber : ℝ)) position
      derivativeConstant hparameters.1.1
    · intro derivativeOrder hderivativeOrder point hpoint
      exact rescaledProfileDerivative_hasDerivAt hprofileSmooth derivativeOrder
        (1 / (windowNumber : ℝ)) point
        (rescaledProfile_box_mem_domain _ _ hparameters.1 (hinterval hpoint))
    · intro point hpoint
      exact hbound _ _ hparameters.1 (hinterval hpoint)
  simpa only [div_pow, one_pow, mul_one_div] using hestimate

/-- Sampling a fixed smooth supported profile along the square root gives positive-order decay. -/
private lemma compact_profile_positive_difference_bound
    {profile : ℝ → ℝ} (hprofileSmooth : ContDiff ℝ (⊤ : ℕ∞) profile)
    (hprofileSupport : ∀ position : ℝ, 2 ≤ |position| → profile position = 0)
    (differenceOrder : ℕ) :
    ∃ differenceConstant : ℝ,
      ∀ windowNumber index : ℕ, differenceOrder + 1 + 10 ≤ windowNumber →
        |(fwdDiff 1)^[differenceOrder + 1]
          (fun orbitalIndex : ℕ =>
            profile (Real.sqrt (1 + (orbitalIndex : ℝ)) - windowNumber)) index| ≤
          differenceConstant / (windowNumber : ℝ) ^ (differenceOrder + 1) := by
  obtain ⟨differenceConstant, hconstantNonneg, hbound⟩ :=
    rescaled_profile_positive_difference_bound hprofileSmooth differenceOrder
  refine ⟨differenceConstant, ?_⟩
  intro windowNumber index hwindowNumber
  by_cases hzero : ∀ shift : ℕ, shift ≤ differenceOrder + 1 →
      profile (Real.sqrt (1 + ((index + shift : ℕ) : ℝ)) - windowNumber) = 0
  · rw [fwdDiff_iter_eq_zero_on_stencil (differenceOrder + 1) index hzero]
    have hdenominator :
        (0 : ℝ) ≤ (windowNumber : ℝ) ^ (differenceOrder + 1) := by
      positivity
    simpa only [abs_zero] using div_nonneg hconstantNonneg hdenominator
  · push_neg at hzero
    obtain ⟨shift, hshift, hnonzero⟩ := hzero
    have hposition :=
      rescaledOrbital_mem_of_active_stencil hprofileSupport
        (differenceOrder + 1) windowNumber index shift
        hwindowNumber hshift hnonzero
    rw [profile_differences_rescaling profile windowNumber index
      (differenceOrder + 1) (by omega)]
    exact hbound windowNumber (rescaledOrbital windowNumber index)
      hwindowNumber hposition

/-- The analytic estimate gives uniform decay for sufficiently large window numbers. -/
private lemma window_large_difference_bound {η : ℝ → ℝ} (hη : IsCutoff η) :
    ∀ differenceOrder : ℕ, ∃ differenceConstant : ℝ,
      ∀ windowNumber index : ℕ, differenceOrder + 10 ≤ windowNumber →
        |(fwdDiff 1)^[differenceOrder] (window η windowNumber) index| ≤
          differenceConstant / (windowNumber : ℝ) ^ differenceOrder := by
  intro differenceOrder
  cases differenceOrder with
  | zero =>
      refine ⟨1, ?_⟩
      intro windowNumber index hwindowNumber
      simpa using window_abs_le_one hη windowNumber (by omega) index
  | succ differenceOrder =>
      obtain ⟨differenceConstant, hbound⟩ :=
        compact_profile_positive_difference_bound
          (windowProfile_smooth hη) (windowProfile_eq_zero hη) differenceOrder
      refine ⟨differenceConstant, ?_⟩
      intro windowNumber index hwindowNumber
      have hequal :
          window η windowNumber =
            fun orbitalIndex : ℕ =>
              windowProfile η
                (Real.sqrt (1 + (orbitalIndex : ℝ)) - windowNumber) := by
        funext orbitalIndex
        exact window_eq_profile hη windowNumber (by omega) orbitalIndex
      rw [hequal]
      exact hbound windowNumber index hwindowNumber

/-- The windows `ξ_k` of (B.1) are symbols, with constants that do not depend on `k`. -/
theorem isSymbol_window {η : ℝ → ℝ} (hη : IsCutoff η) :
    ∃ C : ℕ → ℝ, ∀ k : ℕ, 1 ≤ k → IsSymbol 2 C k (window η k) := by
  classical
  choose largeConstant hlargeConstant using window_large_difference_bound hη
  refine
    ⟨fun differenceOrder =>
      max
        ((2 : ℝ) ^ differenceOrder *
          ((differenceOrder + 10 : ℕ) : ℝ) ^ differenceOrder)
        (largeConstant differenceOrder), ?_⟩
  intro k hk
  refine ⟨?_, ?_⟩
  · intro index hnonzero
    exact window_support_bound hη k index hnonzero
  · intro differenceOrder index
    by_cases hlarge : differenceOrder + 10 ≤ k
    · exact
        (hlargeConstant differenceOrder k index hlarge).trans
          (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    · exact
        (window_small_difference_bound hη differenceOrder k index hk
          (by omega)).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end LaughlinFQHE.Plane
