/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import LaughlinFQHE.Core

/-!
# Schwarz-Reflection Liouville Lemma and Cauchy-Gaussian Clustering Filter Engine

Unconditional proofs of the Section 3 analytical engines:
- Upper-half-plane Schwarz reflection + Liouville constancy (Proposition 3.4(3));
- Exact Cauchy-Gaussian filter integral bounds for negative and positive spectral branches,
  inner logarithmic bound, outer Gaussian tail bound, and exact parameter optimization
  (Proposition 3.5).
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators
open MeasureTheory

/-! ## 1. Upper-Half-Plane Schwarz Reflection and Liouville Constancy -/

private lemma hasDerivAt_conj_comp_conj {F : ℂ → ℂ} {z c : ℂ}
    (hF : HasDerivAt F c (starRingEnd ℂ z)) :
    HasDerivAt (fun w => starRingEnd ℂ (F (starRingEnd ℂ w))) (starRingEnd ℂ c) z := by
  rw [hasDerivAt_iff_tendsto_slope] at hF ⊢
  have hcont : Continuous (fun w : ℂ => starRingEnd ℂ w) := Complex.continuous_conj
  have hmap : Filter.Tendsto (fun w : ℂ => starRingEnd ℂ w) (nhdsWithin z {z}ᶜ)
      (nhdsWithin (starRingEnd ℂ z) {starRingEnd ℂ z}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    refine eventually_nhdsWithin_of_forall fun w hw => ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
    intro heq
    apply hw
    have := congrArg (starRingEnd ℂ) heq
    simpa using this
  have hcomp := (hcont.tendsto c).comp (hF.comp hmap)
  refine hcomp.congr' (eventually_nhdsWithin_of_forall fun w _ => ?_)
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]

private lemma rect_boundary_add_vertical (G : ℂ → ℂ) (hG : Continuous G) (x₁ x₂ y₁ y₂ y₃ : ℝ) :
    (Complex.wedgeIntegral (x₁ + y₁ * Complex.I) (x₂ + y₃ * Complex.I) G +
      Complex.wedgeIntegral (x₂ + y₃ * Complex.I) (x₁ + y₁ * Complex.I) G) =
    (Complex.wedgeIntegral (x₁ + y₁ * Complex.I) (x₂ + y₂ * Complex.I) G +
      Complex.wedgeIntegral (x₂ + y₂ * Complex.I) (x₁ + y₁ * Complex.I) G) +
    (Complex.wedgeIntegral (x₁ + y₂ * Complex.I) (x₂ + y₃ * Complex.I) G +
      Complex.wedgeIntegral (x₂ + y₃ * Complex.I) (x₁ + y₂ * Complex.I) G) := by
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq, Complex.wedgeIntegral_add_wedgeIntegral_eq,
    Complex.wedgeIntegral_add_wedgeIntegral_eq]
  have hre : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).re = a := fun a b => by simp
  have him : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).im = b := fun a b => by simp
  simp only [hre, him]
  have hint : ∀ x a b : ℝ, IntervalIntegrable (fun y : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b := by
    intro x a b
    exact (hG.comp (by fun_prop)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint x₂ y₁ y₂) (hint x₂ y₂ y₃),
    ← intervalIntegral.integral_add_adjacent_intervals (hint x₁ y₁ y₂) (hint x₁ y₂ y₃),
    smul_add, smul_add]
  abel

private lemma rect_boundary_continuous (G : ℂ → ℂ) (hG : Continuous G) (x₁ x₂ : ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      Complex.wedgeIntegral (x₁ + p.1 * Complex.I) (x₂ + p.2 * Complex.I) G +
        Complex.wedgeIntegral (x₂ + p.2 * Complex.I) (x₁ + p.1 * Complex.I) G) := by
  have hrew : (fun p : ℝ × ℝ =>
      Complex.wedgeIntegral (x₁ + p.1 * Complex.I) (x₂ + p.2 * Complex.I) G +
        Complex.wedgeIntegral (x₂ + p.2 * Complex.I) (x₁ + p.1 * Complex.I) G) =
      (fun p : ℝ × ℝ =>
        (∫ x : ℝ in x₁..x₂, G ((x : ℂ) + (p.1 : ℂ) * Complex.I)) -
        (∫ x : ℝ in x₁..x₂, G ((x : ℂ) + (p.2 : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in p.1..p.2, G ((x₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in p.1..p.2, G ((x₁ : ℂ) + (y : ℂ) * Complex.I))) := by
    funext p
    rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
    simp
  rw [hrew]
  have hhoriz : Continuous (fun y : ℝ => ∫ x : ℝ in x₁..x₂, G ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    have hcont2 : Continuous (Function.uncurry (fun y x : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I))) := by
      have : Function.uncurry (fun y x : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) =
          G ∘ (fun p : ℝ × ℝ => (p.2 : ℂ) + (p.1 : ℂ) * Complex.I) := rfl
      rw [this]
      exact hG.comp (by fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 x₁ x₂
  have hvert : ∀ x : ℝ,
      Continuous (fun p : ℝ × ℝ => ∫ y : ℝ in p.1..p.2, G ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro x
    have hGx : Continuous (fun y : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      hG.comp (by fun_prop)
    have hprim : Continuous (fun t : ℝ => ∫ y : ℝ in (0 : ℝ)..t, G ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      intervalIntegral.continuous_primitive (fun a b => hGx.intervalIntegrable a b) 0
    have heq : (fun p : ℝ × ℝ => ∫ y : ℝ in p.1..p.2, G ((x : ℂ) + (y : ℂ) * Complex.I)) =
        (fun p : ℝ × ℝ =>
          (∫ y : ℝ in (0 : ℝ)..p.2, G ((x : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y : ℝ in (0 : ℝ)..p.1, G ((x : ℂ) + (y : ℂ) * Complex.I))) := by
      funext p
      have h1 := hGx.intervalIntegrable (μ := volume) (0 : ℝ) p.1
      have h2 := hGx.intervalIntegrable (μ := volume) p.1 p.2
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      exact eq_sub_of_add_eq' hadd
    rw [heq]
    exact (hprim.comp continuous_snd).sub (hprim.comp continuous_fst)
  exact (((hhoriz.comp continuous_fst).sub (hhoriz.comp continuous_snd)).add
    ((hvert x₂).const_smul Complex.I)).sub ((hvert x₁).const_smul Complex.I)

private lemma schwarz_reflection_liouville (F : ℂ → ℂ) (M : ℝ)
    (hB : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M)
    (hC : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hD : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hR : ∀ t : ℝ, (F (t : ℂ)).im = 0) :
    ∀ z : ℂ, 0 ≤ z.im → F z = F 0 := by
  let G : ℂ → ℂ := fun z => if 0 ≤ z.im then F z else starRingEnd ℂ (F (starRingEnd ℂ z))
  have hG_real : ∀ z : ℂ, z.im = 0 → starRingEnd ℂ (F (starRingEnd ℂ z)) = F z := by
    intro z hz
    have hzr : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
    rw [hzr, Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.mpr (hR z.re)
  have hG_upper : Set.EqOn G F {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    simp only [G, Set.mem_ofPred_eq] at hz ⊢
    simp [hz]
  have hG_lower : Set.EqOn G (fun z => starRingEnd ℂ (F (starRingEnd ℂ z))) {z : ℂ | z.im ≤ 0} := by
    intro z hz
    simp only [G, Set.mem_ofPred_eq] at hz ⊢
    by_cases h0 : 0 ≤ z.im
    · have hz0 : z.im = 0 := le_antisymm hz h0
      simp [h0, (hG_real z hz0).symm]
    · simp [h0]
  have hG_cont : Continuous G := by
    apply continuousOn_univ.mp
    have hunion : ({z : ℂ | 0 ≤ z.im} ∪ {z : ℂ | z.im ≤ 0} : Set ℂ) = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_total 0 z.im
    rw [← hunion]
    have hC1 : ContinuousOn G {z : ℂ | 0 ≤ z.im} := hC.congr hG_upper
    have hC2 : ContinuousOn G {z : ℂ | z.im ≤ 0} := by
      refine ContinuousOn.congr ?_ hG_lower
      have hconj_maps : Set.MapsTo (starRingEnd ℂ) {z : ℂ | z.im ≤ 0} {z : ℂ | 0 ≤ z.im} := by
        intro z hz
        simp only [Set.mem_ofPred_eq, Complex.conj_im, Left.nonneg_neg_iff] at hz ⊢
        exact hz
      exact Complex.continuous_conj.continuousOn.comp
        (hC.comp Complex.continuous_conj.continuousOn hconj_maps) (Set.mapsTo_univ _ _)
    have hcl1 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have hcl2 : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le Complex.continuous_im continuous_const
    exact hC1.union_of_isClosed hC2 hcl1 hcl2
  have hG_diff_pos : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} := by
    refine hD.congr fun z hz => ?_
    have hz' : 0 < z.im := hz
    exact hG_upper (le_of_lt hz')
  have hG_diff_neg : DifferentiableOn ℂ G {z : ℂ | z.im < 0} := by
    intro z hz
    have hz_lt : z.im < 0 := hz
    have hopen_pos : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hopen_neg : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hz' : starRingEnd ℂ z ∈ {w : ℂ | 0 < w.im} := by
      change 0 < (starRingEnd ℂ z).im
      rw [Complex.conj_im]
      linarith
    have hFz : DifferentiableAt ℂ F (starRingEnd ℂ z) :=
      (hD (starRingEnd ℂ z) hz').differentiableAt (hopen_pos.mem_nhds hz')
    have hderiv := hasDerivAt_conj_comp_conj hFz.hasDerivAt
    have hEq : (fun w => starRingEnd ℂ (F (starRingEnd ℂ w))) =ᶠ[nhds z] G := by
      filter_upwards [hopen_neg.mem_nhds hz] with w hw
      exact (hG_lower (le_of_lt hw)).symm
    exact (hderiv.congr_of_eventuallyEq hEq.symm).differentiableAt.differentiableWithinAt
  have hrect_pos : ∀ x₁ x₂ y₁ y₂ : ℝ, 0 < y₁ → 0 < y₂ →
      Complex.wedgeIntegral (x₁ + y₁ * Complex.I) (x₂ + y₂ * Complex.I) G +
        Complex.wedgeIntegral (x₂ + y₂ * Complex.I) (x₁ + y₁ * Complex.I) G = 0 := by
    intro x₁ x₂ y₁ y₂ hy₁ hy₂
    have hsub : Complex.Rectangle (x₁ + y₁ * Complex.I) (x₂ + y₂ * Complex.I) ⊆ {w : ℂ | 0 < w.im} := by
      intro w hw
      have him : w.im ∈ Set.uIcc ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I).im
          ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I).im := hw.2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, zero_add, add_zero] at him
      have hmin : min y₁ y₂ ≤ w.im := him.1
      have hpos : 0 < min y₁ y₂ := lt_min hy₁ hy₂
      exact lt_of_lt_of_le hpos hmin
    have hc := hG_diff_pos.isConservativeOn _ _ hsub
    rw [hc, neg_add_cancel]
  have hrect_neg : ∀ x₁ x₂ y₁ y₂ : ℝ, y₁ < 0 → y₂ < 0 →
      Complex.wedgeIntegral (x₁ + y₁ * Complex.I) (x₂ + y₂ * Complex.I) G +
        Complex.wedgeIntegral (x₂ + y₂ * Complex.I) (x₁ + y₁ * Complex.I) G = 0 := by
    intro x₁ x₂ y₁ y₂ hy₁ hy₂
    have hsub : Complex.Rectangle (x₁ + y₁ * Complex.I) (x₂ + y₂ * Complex.I) ⊆ {w : ℂ | w.im < 0} := by
      intro w hw
      have him : w.im ∈ Set.uIcc ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I).im
          ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I).im := hw.2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, zero_add, add_zero] at him
      have hmax : w.im ≤ max y₁ y₂ := him.2
      have hneg : max y₁ y₂ < 0 := max_lt hy₁ hy₂
      exact lt_of_le_of_lt hmax hneg
    have hc := hG_diff_neg.isConservativeOn _ _ hsub
    rw [hc, neg_add_cancel]
  have hrect_nonneg : ∀ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ y₁ → 0 ≤ y₂ →
      Complex.wedgeIntegral (x₁ + y₁ * Complex.I) (x₂ + y₂ * Complex.I) G +
        Complex.wedgeIntegral (x₂ + y₂ * Complex.I) (x₁ + y₁ * Complex.I) G = 0 := by
    intro x₁ x₂ y₁ y₂ hy₁ hy₂
    let rb : ℝ × ℝ → ℂ := fun p =>
      Complex.wedgeIntegral (x₁ + p.1 * Complex.I) (x₂ + p.2 * Complex.I) G +
        Complex.wedgeIntegral (x₂ + p.2 * Complex.I) (x₁ + p.1 * Complex.I) G
    have hcont : ContinuousAt rb (y₁, y₂) :=
      (rect_boundary_continuous G hG_cont x₁ x₂).continuousAt
    have htend : Filter.Tendsto (fun n : ℕ => (y₁ + 1 / ((n : ℝ) + 1), y₂ + 1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (y₁, y₂)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds.add h0).prodMk_nhds (tendsto_const_nhds.add h0)
    have hlim : Filter.Tendsto (fun n : ℕ => rb (y₁ + 1 / ((n : ℝ) + 1), y₂ + 1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (rb (y₁, y₂))) := hcont.tendsto.comp htend
    have hzero : (fun n : ℕ => rb (y₁ + 1 / ((n : ℝ) + 1), y₂ + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      funext n
      exact hrect_pos x₁ x₂ _ _ (by positivity) (by positivity)
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hrect_nonpos : ∀ x₁ x₂ y₁ y₂ : ℝ, y₁ ≤ 0 → y₂ ≤ 0 →
      Complex.wedgeIntegral (x₁ + y₁ * Complex.I) (x₂ + y₂ * Complex.I) G +
        Complex.wedgeIntegral (x₂ + y₂ * Complex.I) (x₁ + y₁ * Complex.I) G = 0 := by
    intro x₁ x₂ y₁ y₂ hy₁ hy₂
    let rb : ℝ × ℝ → ℂ := fun p =>
      Complex.wedgeIntegral (x₁ + p.1 * Complex.I) (x₂ + p.2 * Complex.I) G +
        Complex.wedgeIntegral (x₂ + p.2 * Complex.I) (x₁ + p.1 * Complex.I) G
    have hcont : ContinuousAt rb (y₁, y₂) :=
      (rect_boundary_continuous G hG_cont x₁ x₂).continuousAt
    have htend : Filter.Tendsto (fun n : ℕ => (y₁ - 1 / ((n : ℝ) + 1), y₂ - 1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (y₁, y₂)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds.sub h0).prodMk_nhds (tendsto_const_nhds.sub h0)
    have hlim : Filter.Tendsto (fun n : ℕ => rb (y₁ - 1 / ((n : ℝ) + 1), y₂ - 1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (rb (y₁, y₂))) := hcont.tendsto.comp htend
    have hzero : (fun n : ℕ => rb (y₁ - 1 / ((n : ℝ) + 1), y₂ - 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      funext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hrect_neg x₁ x₂ _ _ (by linarith) (by linarith)
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hcons : Complex.IsConservativeOn G Set.univ := by
    intro z w _
    rw [← add_eq_zero_iff_eq_neg]
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    conv_lhs => rw [hz, hw]
    by_cases h1 : 0 ≤ z.im
    · by_cases h2 : 0 ≤ w.im
      · exact hrect_nonneg z.re w.re z.im w.im h1 h2
      · push Not at h2
        rw [rect_boundary_add_vertical G hG_cont z.re w.re z.im 0 w.im,
          hrect_nonneg z.re w.re z.im 0 h1 le_rfl,
          hrect_nonpos z.re w.re 0 w.im le_rfl h2.le, add_zero]
    · push Not at h1
      by_cases h2 : 0 ≤ w.im
      · rw [rect_boundary_add_vertical G hG_cont z.re w.re z.im 0 w.im,
          hrect_nonpos z.re w.re z.im 0 h1.le le_rfl,
          hrect_nonneg z.re w.re 0 w.im le_rfl h2, add_zero]
      · push Not at h2
        exact hrect_nonpos z.re w.re z.im w.im h1.le h2.le
  have hdiffG : Differentiable ℂ G := by
    rw [← differentiableOn_univ]
    exact (hcons.isExactOn_univ hG_cont).differentiableOn isOpen_univ
  have hbddG : Bornology.IsBounded (Set.range G) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨w, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hw : 0 ≤ w.im
    · simp only [G, hw, ↓reduceIte]
      exact le_trans (hB w hw) (le_max_left _ _)
    · simp only [G, hw, ↓reduceIte, Complex.norm_conj]
      have hw' : 0 ≤ (starRingEnd ℂ w).im := by
        simp only [Complex.conj_im, Left.nonneg_neg_iff]
        linarith
      exact le_trans (hB (starRingEnd ℂ w) hw') (le_max_left _ _)
  intro z hz
  have hconst := hdiffG.apply_eq_apply_of_bounded hbddG z 0
  have hGz : G z = F z := hG_upper hz
  have hG0 : G 0 = F 0 := hG_upper (by simp)
  rw [← hGz, ← hG0]
  exact hconst

/-! ## 2. Cauchy-Gaussian Filter Integrals (Proposition 3.5) -/

private lemma integral_cexp_laplace_Ioi (b t : ℝ) (hb : 0 < b) :
    ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * ((b : ℂ) + Complex.I * (t : ℂ))) =
      1 / ((b : ℂ) + Complex.I * (t : ℂ)) := by
  set z : ℂ := (b : ℂ) + Complex.I * (t : ℂ)
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [z] at hre
    linarith
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(Complex.exp (-(x : ℂ) * z) / z))
        (Complex.exp (-(s : ℂ) * z)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * z) (-z) s := by
      have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      convert (h0.neg).mul_const z using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * z))
        (Complex.exp (-(s : ℂ) * z) * (-z)) s := h1.cexp
    have h3 := (h2.div_const z).neg
    convert h3 using 1
    field_simp [hz_ne]
  have hcont : ContinuousWithinAt (fun x : ℝ => -(Complex.exp (-(x : ℂ) * z) / z))
      (Set.Ici (0 : ℝ)) 0 := by
    exact (by fun_prop : Continuous (fun x : ℝ => -(Complex.exp (-(x : ℂ) * z) / z))).continuousWithinAt
  have htend : Filter.Tendsto (fun x : ℝ => -(Complex.exp (-(x : ℂ) * z) / z))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ => ‖-(Complex.exp (-(x : ℂ) * z) / z)‖) =
        fun x : ℝ => Real.exp (-b * x) / ‖z‖ := by
      funext x
      rw [norm_neg, norm_div, Complex.norm_exp]
      congr 2
      simp [z]
      ring
    rw [hnorm]
    have h0 : Filter.Tendsto (fun x : ℝ => Real.exp (-b * x)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => -b * x) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) Filter.tendsto_id
      exact Real.tendsto_exp_atBot.comp h1
    simpa using h0.div_const ‖z‖
  have hint : IntegrableOn (fun s : ℝ => Complex.exp (-(s : ℂ) * z)) (Set.Ioi (0 : ℝ)) := by
    have hreal : IntegrableOn (fun s : ℝ => Real.exp (-b * s)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
    refine hreal.mono' (by fun_prop) (Filter.Eventually.of_forall fun s => ?_)
    rw [Complex.norm_exp]
    have hre : (-(s : ℂ) * z).re = -b * s := by simp [z]; ring
    rw [hre]
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simpa using hval

private lemma cauchy_gaussian_fubini (u α b : ℝ) (hα : 0 < α) (hb : 0 < b) :
    (1 / (2 * Real.pi * Complex.I)) *
      (∫ t : ℝ, Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) *
        Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ))) =
    Complex.ofReal ((1 / (2 * Real.sqrt (Real.pi * α))) *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * b) * Real.exp (-((u - s) ^ 2 / (4 * α)))) := by
  have hpt : ∀ t : ℝ,
      (1 / Complex.I) * (Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) *
        Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ))) =
      ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) * Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(s : ℂ) * ((b : ℂ) + Complex.I * (t : ℂ))) := by
    intro t
    rw [integral_const_mul, integral_cexp_laplace_Ioi b t hb]
    have hden : Complex.I * ((t : ℂ) - Complex.I * (b : ℂ)) = (b : ℂ) + Complex.I * (t : ℂ) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -((b : ℂ)) * hI2
    have hne1 : Complex.I ≠ 0 := Complex.I_ne_zero
    have hne2 : (b : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hne3 : (t : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
      intro h0
      apply hne2
      rw [← hden, h0, mul_zero]
    field_simp [hne1, hne2, hne3]
    rw [← hden]
  have hint_prod :
      Integrable (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * (u : ℂ) * (p.1 : ℂ)) * Complex.exp (-((α * p.1 ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(p.2 : ℂ) * ((b : ℂ) + Complex.I * (p.1 : ℂ))))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have h1 : Integrable (fun t : ℝ => Real.exp (-α * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq hα
    have h2 : Integrable (fun s : ℝ => Real.exp (-b * s)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
    refine (h1.mul_prod h2).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (Complex.I * (u : ℂ) * (p.1 : ℂ)).re = 0 := by simp
    have hre2 : (-((α * p.1 ^ 2 : ℝ) : ℂ)).re = -α * p.1 ^ 2 := by
      rw [Complex.neg_re, Complex.ofReal_re]; ring
    have hre3 : (-(p.2 : ℂ) * ((b : ℂ) + Complex.I * (p.1 : ℂ))).re = -b * p.2 := by simp; ring
    rw [hre1, hre2, hre3, Real.exp_zero, one_mul]
  have hstep1 :
      (1 / (2 * Real.pi * Complex.I)) *
        (∫ t : ℝ, Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) *
          Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ))) =
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t : ℝ, ∫ s in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) * Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-(s : ℂ) * ((b : ℂ) + Complex.I * (t : ℂ)))) := by
    have hsplit : (1 / (2 * Real.pi * Complex.I)) = (1 / (2 * Real.pi : ℂ)) * (1 / Complex.I) := by
      have hpine : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpine, Complex.I_ne_zero]
    rw [hsplit, mul_assoc, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hstep1, integral_integral_swap hint_prod]
  have hinner : ∀ s : ℝ,
      (∫ t : ℝ,
        Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) * Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(s : ℂ) * ((b : ℂ) + Complex.I * (t : ℂ)))) =
      Complex.exp (-((s * b : ℝ) : ℂ)) *
        ((Real.sqrt (Real.pi / α) : ℂ) * Complex.exp (-(((u - s) ^ 2 / (4 * α) : ℝ) : ℂ))) := by
    intro s
    have hfac : ∀ t : ℝ,
        Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) * Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(s : ℂ) * ((b : ℂ) + Complex.I * (t : ℂ))) =
        Complex.exp (-((s * b : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((u - s : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2)) := by
      intro t
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfac, integral_const_mul]
    congr 1
    have hfg := fourierIntegral_gaussian (b := (α : ℂ)) (by simpa using hα) ((u - s : ℝ) : ℂ)
    rw [hfg]
    congr 1
    · have hpos : 0 ≤ Real.pi / α := by positivity
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [show ((Real.pi : ℂ) / (α : ℂ)) = ((Real.pi / α : ℝ) : ℂ) by push_cast; rfl,
        hhalf, ← Complex.ofReal_cpow hpos, ← Real.sqrt_eq_rpow]
    · congr 1
      push_cast
      ring
  simp_rw [hinner]
  have hcombine : ∀ s : ℝ,
      Complex.exp (-((s * b : ℝ) : ℂ)) *
        ((Real.sqrt (Real.pi / α) : ℂ) * Complex.exp (-(((u - s) ^ 2 / (4 * α) : ℝ) : ℂ))) =
      (Real.sqrt (Real.pi / α) : ℂ) *
        Complex.ofReal (Real.exp (-s * b) * Real.exp (-((u - s) ^ 2 / (4 * α)))) := by
    intro s
    rw [Complex.ofReal_mul (Real.exp (-s * b)), Complex.ofReal_exp, Complex.ofReal_exp]
    have hneg : ((-s * b : ℝ) : ℂ) = -((s * b : ℝ) : ℂ) := by push_cast; ring
    rw [hneg, Complex.ofReal_neg]
    ring
  simp_rw [hcombine, integral_const_mul]
  have hofR : (∫ a in Set.Ioi (0 : ℝ),
      Complex.ofReal (Real.exp (-a * b) * Real.exp (-((u - a) ^ 2 / (4 * α))))) =
      Complex.ofReal (∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-s * b) * Real.exp (-((u - s) ^ 2 / (4 * α)))) := by
    have hint_real : IntegrableOn
        (fun s : ℝ => Real.exp (-s * b) * Real.exp (-((u - s) ^ 2 / (4 * α)))) (Set.Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun s : ℝ => Real.exp (-b * s)) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
      refine hdom.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hnn : 0 ≤ (u - s) ^ 2 / (4 * α) := by positivity
      have h1 : Real.exp (-((u - s) ^ 2 / (4 * α))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have h2 : Real.exp (-s * b) = Real.exp (-b * s) := by congr 1; ring
      rw [h2]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (mul_one _).le
    exact Complex.ofRealCLM.integral_comp_comm hint_real
  rw [hofR, ← mul_assoc, Complex.ofReal_mul]
  congr 1
  have hsqrt_id :
      (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / α) = 1 / (2 * Real.sqrt (Real.pi * α)) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsa : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    field_simp [Real.pi_ne_zero, hsp, hsa]
    linarith [hsq]
  exact_mod_cast hsqrt_id

private lemma cauchy_gaussian_neg_bound (E Δ α b : ℝ)
    (hΔ : 0 < Δ) (hE : Δ ≤ E) (hα : 0 < α) (hb : 0 < b) :
    ‖(1 / (2 * Real.pi * Complex.I)) *
      (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (E : ℂ))) *
        Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ)))‖ ≤
      (1 / 2) * Real.exp (-(Δ ^ 2) / (4 * α)) := by
  have heq : (fun t : ℝ => Complex.exp (-(Complex.I * (t : ℂ) * (E : ℂ))) *
      Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ))) =
      (fun t : ℝ => Complex.exp (Complex.I * ((-E : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ))) := by
    funext t
    congr 2
    congr 1
    push_cast
    ring
  rw [heq, cauchy_gaussian_fubini (-E) α b hα hb, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ (1 / (2 * Real.sqrt (Real.pi * α))) *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * b) * Real.exp (-((-E - s) ^ 2 / (4 * α))) :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s _ => by positivity)
  rw [abs_of_nonneg hnonneg]
  have hgauss : IntegrableOn (fun s : ℝ => Real.exp (-(1 / (4 * α)) * s ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * α))).integrableOn
  have hdom : IntegrableOn (fun s : ℝ =>
      Real.exp (-(Δ ^ 2) / (4 * α)) * Real.exp (-(1 / (4 * α)) * s ^ 2)) (Set.Ioi (0 : ℝ)) :=
    hgauss.const_mul _
  have hint_lhs : IntegrableOn (fun s : ℝ =>
      Real.exp (-s * b) * Real.exp (-((-E - s) ^ 2 / (4 * α)))) (Set.Ioi (0 : ℝ)) := by
    refine hdom.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    simp only [Set.mem_Ioi] at hs
    rw [Real.norm_of_nonneg (by positivity)]
    have hb1 : Real.exp (-s * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsq : Δ ^ 2 + s ^ 2 ≤ (-E - s) ^ 2 := by nlinarith
    have hexp : Real.exp (-((-E - s) ^ 2 / (4 * α))) ≤
        Real.exp (-(Δ ^ 2) / (4 * α)) * Real.exp (-(1 / (4 * α)) * s ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : -(Δ ^ 2 + s ^ 2) / (4 * α) = -(Δ ^ 2) / (4 * α) + -(1 / (4 * α)) * s ^ 2 := by
        ring
      rw [← hdiv, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc
      Real.exp (-s * b) * Real.exp (-((-E - s) ^ 2 / (4 * α)))
        ≤ 1 * Real.exp (-((-E - s) ^ 2 / (4 * α))) :=
          mul_le_mul_of_nonneg_right hb1 (Real.exp_pos _).le
      _ = Real.exp (-((-E - s) ^ 2 / (4 * α))) := one_mul _
      _ ≤ Real.exp (-(Δ ^ 2) / (4 * α)) * Real.exp (-(1 / (4 * α)) * s ^ 2) := hexp
  have hle_int :
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * b) * Real.exp (-((-E - s) ^ 2 / (4 * α)))) ≤
      Real.exp (-(Δ ^ 2) / (4 * α)) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * s ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_lhs hdom measurableSet_Ioi fun s hs => ?_
    simp only [Set.mem_Ioi] at hs
    have hb1 : Real.exp (-s * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsq : Δ ^ 2 + s ^ 2 ≤ (-E - s) ^ 2 := by nlinarith
    have hexp : Real.exp (-((-E - s) ^ 2 / (4 * α))) ≤
        Real.exp (-(Δ ^ 2) / (4 * α)) * Real.exp (-(1 / (4 * α)) * s ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : -(Δ ^ 2 + s ^ 2) / (4 * α) = -(Δ ^ 2) / (4 * α) + -(1 / (4 * α)) * s ^ 2 := by
        ring
      rw [← hdiv, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc
      Real.exp (-s * b) * Real.exp (-((-E - s) ^ 2 / (4 * α)))
        ≤ 1 * Real.exp (-((-E - s) ^ 2 / (4 * α))) :=
          mul_le_mul_of_nonneg_right hb1 (Real.exp_pos _).le
      _ = Real.exp (-((-E - s) ^ 2 / (4 * α))) := one_mul _
      _ ≤ Real.exp (-(Δ ^ 2) / (4 * α)) * Real.exp (-(1 / (4 * α)) * s ^ 2) := hexp
  have hval_gauss : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * s ^ 2) =
      Real.sqrt (Real.pi * α) := by
    rw [integral_gaussian_Ioi (1 / (4 * α))]
    have harg : Real.pi / (1 / (4 * α)) = 4 * (Real.pi * α) := by field_simp [hα.ne']
    rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [hval_gauss] at hle_int
  have hsq_ne : Real.sqrt (Real.pi * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc
    (1 / (2 * Real.sqrt (Real.pi * α))) *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * b) * Real.exp (-((-E - s) ^ 2 / (4 * α)))
      ≤ (1 / (2 * Real.sqrt (Real.pi * α))) *
          (Real.exp (-(Δ ^ 2) / (4 * α)) * Real.sqrt (Real.pi * α)) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = (1 / 2) * Real.exp (-(Δ ^ 2) / (4 * α)) := by field_simp [hsq_ne]

private lemma cauchy_gaussian_pos_bound (E Δ α b : ℝ)
    (hΔ : 0 < Δ) (hE : Δ ≤ E) (hα : 0 < α) (hb : 0 < b)
    (h1 : 2 * α * b ≤ Δ / 2) (h2 : α * b ^ 2 ≤ 1 / 2) :
    ‖Complex.exp (-((b * E : ℝ) : ℂ)) -
      (1 / (2 * Real.pi * Complex.I)) *
        (∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) *
          Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ)))‖ ≤
      2 * α * b ^ 2 + Real.exp (-(Δ ^ 2) / (16 * α)) := by
  have heq : (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) *
      Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ))) =
      (fun t : ℝ => Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) *
        Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ))) := by
    funext t
    congr 2
    congr 1
    ring
  rw [heq, cauchy_gaussian_fubini E α b hα hb]
  rw [show Complex.exp (-((b * E : ℝ) : ℂ)) = Complex.ofReal (Real.exp (-(b * E))) by
    rw [Complex.ofReal_exp]; simp]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set c : ℝ := E - 2 * α * b
  have hc_ge : Δ / 2 ≤ c := by linarith
  have hcomplete : ∀ s : ℝ,
      Real.exp (-s * b) * Real.exp (-((E - s) ^ 2 / (4 * α))) =
      Real.exp (-(b * E) + α * b ^ 2) * Real.exp (-(1 / (4 * α)) * (s - c) ^ 2) := by
    intro s
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [c]
    field_simp [hα.ne']
    ring
  simp_rw [hcomplete, integral_const_mul]
  have hint_all : Integrable (fun s : ℝ => Real.exp (-(1 / (4 * α)) * (s - c) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * α))).comp_sub_right c
  have htot : ∫ s : ℝ, Real.exp (-(1 / (4 * α)) * (s - c) ^ 2) = 2 * Real.sqrt (Real.pi * α) := by
    rw [integral_sub_right_eq_self (fun s : ℝ => Real.exp (-(1 / (4 * α)) * s ^ 2)) c,
      integral_gaussian (1 / (4 * α))]
    have harg : Real.pi / (1 / (4 * α)) = 4 * (Real.pi * α) := by field_simp [hα.ne']
    rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsplit :
      (∫ s in Set.Iic (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2)) +
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2)) =
      ∫ s : ℝ, Real.exp (-(1 / (4 * α)) * (s - c) ^ 2) := by
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs1 hs2
    rw [← setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  set J : ℝ := (1 / (2 * Real.sqrt (Real.pi * α))) *
    ∫ s in Set.Iic (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2)
  have hJ_nonneg : 0 ≤ J :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Iic fun _ _ => by positivity)
  have hIoi_eq :
      (1 / (2 * Real.sqrt (Real.pi * α))) *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2) = 1 - J := by
    have hsq_ne : Real.sqrt (Real.pi * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hIoi : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2) =
        2 * Real.sqrt (Real.pi * α) -
        ∫ s in Set.Iic (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2) := by
      linarith [hsplit, htot]
    rw [hIoi]
    simp only [J]
    field_simp [hsq_ne]
  have hJ_le : J ≤ (1 / 2) * Real.exp (-(Δ ^ 2) / (16 * α)) := by
    have hneg_eq :
        ∫ s in Set.Iic (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2) =
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (-s - c) ^ 2) := by
      have := integral_comp_neg_Ioi (c := (0 : ℝ))
        (f := fun s : ℝ => Real.exp (-(1 / (4 * α)) * (s - c) ^ 2))
      rw [neg_zero] at this
      exact this.symm
    rw [show J = (1 / (2 * Real.sqrt (Real.pi * α))) *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (-s - c) ^ 2) by
      simp only [J, hneg_eq]]
    have hgauss : IntegrableOn (fun s : ℝ => Real.exp (-(1 / (4 * α)) * s ^ 2)) (Set.Ioi (0 : ℝ)) :=
      (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * α))).integrableOn
    have hdom := hgauss.const_mul (Real.exp (-(Δ ^ 2) / (16 * α)))
    have hint_neg : IntegrableOn (fun s : ℝ => Real.exp (-(1 / (4 * α)) * (-s - c) ^ 2))
        (Set.Ioi (0 : ℝ)) := by
      have hneg_all : Integrable (fun s : ℝ => Real.exp (-(1 / (4 * α)) * (-s - c) ^ 2)) volume :=
        hint_all.comp_neg
      exact hneg_all.integrableOn
    have hle_int :
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (-s - c) ^ 2)) ≤
        Real.exp (-(Δ ^ 2) / (16 * α)) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * s ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_neg hdom measurableSet_Ioi fun s hs => ?_
      simp only [Set.mem_Ioi] at hs
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (Δ / 2) ^ 2 + s ^ 2 ≤ (-s - c) ^ 2 := by nlinarith
      have hdiv : -(1 / (4 * α)) * ((Δ / 2) ^ 2 + s ^ 2) =
          -(Δ ^ 2) / (16 * α) + -(1 / (4 * α)) * s ^ 2 := by ring
      rw [← hdiv]
      nlinarith [show (0 : ℝ) < 1 / (4 * α) by positivity]
    have hval_gauss : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * s ^ 2) =
        Real.sqrt (Real.pi * α) := by
      rw [integral_gaussian_Ioi (1 / (4 * α))]
      have harg : Real.pi / (1 / (4 * α)) = 4 * (Real.pi * α) := by field_simp [hα.ne']
      rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    rw [hval_gauss] at hle_int
    have hsq_ne : Real.sqrt (Real.pi * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc
      (1 / (2 * Real.sqrt (Real.pi * α))) *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (-s - c) ^ 2)
        ≤ (1 / (2 * Real.sqrt (Real.pi * α))) *
            (Real.exp (-(Δ ^ 2) / (16 * α)) * Real.sqrt (Real.pi * α)) :=
          mul_le_mul_of_nonneg_left hle_int (by positivity)
      _ = (1 / 2) * Real.exp (-(Δ ^ 2) / (16 * α)) := by field_simp [hsq_ne]
  have hfactor :
      Real.exp (-(b * E)) -
        (1 / (2 * Real.sqrt (Real.pi * α))) *
          (Real.exp (-(b * E) + α * b ^ 2) *
            ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2)) =
      Real.exp (-(b * E)) * ((1 - Real.exp (α * b ^ 2)) + Real.exp (α * b ^ 2) * J) := by
    calc
      Real.exp (-(b * E)) -
          (1 / (2 * Real.sqrt (Real.pi * α))) *
            (Real.exp (-(b * E) + α * b ^ 2) *
              ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2))
        = Real.exp (-(b * E)) -
            Real.exp (-(b * E) + α * b ^ 2) *
              ((1 / (2 * Real.sqrt (Real.pi * α))) *
                ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / (4 * α)) * (s - c) ^ 2)) := by ring
      _ = Real.exp (-(b * E)) - Real.exp (-(b * E) + α * b ^ 2) * (1 - J) := by rw [hIoi_eq]
      _ = Real.exp (-(b * E)) - (Real.exp (-(b * E)) * Real.exp (α * b ^ 2)) * (1 - J) := by
          rw [Real.exp_add]
      _ = Real.exp (-(b * E)) * ((1 - Real.exp (α * b ^ 2)) + Real.exp (α * b ^ 2) * J) := by ring
  rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he_le1 : Real.exp (-(b * E)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hx0 : 0 ≤ α * b ^ 2 := by positivity
  have hexp_bound : Real.exp (α * b ^ 2) ≤ 1 + 2 * (α * b ^ 2) := by
    have h := Real.exp_bound (x := α * b ^ 2) (n := 1) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one, abs_of_nonneg hx0] at h
    have hsub := (abs_le.mp h).2
    norm_num at hsub
    nlinarith
  have hexp_le2 : Real.exp (α * b ^ 2) ≤ 2 := by linarith
  have h1_le : |1 - Real.exp (α * b ^ 2)| ≤ 2 * α * b ^ 2 := by
    have hge1 : 1 ≤ Real.exp (α * b ^ 2) := Real.one_le_exp hx0
    rw [abs_of_nonpos (by linarith)]
    linarith
  have h2_le : |Real.exp (α * b ^ 2) * J| ≤ Real.exp (-(Δ ^ 2) / (16 * α)) := by
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hJ_nonneg)]
    calc
      Real.exp (α * b ^ 2) * J ≤ 2 * ((1 / 2) * Real.exp (-(Δ ^ 2) / (16 * α))) :=
        mul_le_mul hexp_le2 hJ_le hJ_nonneg (by norm_num)
      _ = Real.exp (-(Δ ^ 2) / (16 * α)) := by ring
  calc
    Real.exp (-(b * E)) * |1 - Real.exp (α * b ^ 2) + Real.exp (α * b ^ 2) * J|
      ≤ 1 * |1 - Real.exp (α * b ^ 2) + Real.exp (α * b ^ 2) * J| :=
        mul_le_mul_of_nonneg_right he_le1 (abs_nonneg _)
    _ = |1 - Real.exp (α * b ^ 2) + Real.exp (α * b ^ 2) * J| := one_mul _
    _ ≤ |1 - Real.exp (α * b ^ 2)| + |Real.exp (α * b ^ 2) * J| := abs_add_le _ _
    _ ≤ 2 * α * b ^ 2 + Real.exp (-(Δ ^ 2) / (16 * α)) := add_le_add h1_le h2_le

/-! ## 3. Inner Log Bound, Outer Gaussian Tail Bound, and Parameter Optimization -/

private lemma inner_log_bound (S b : ℝ) (hS : 0 < S) (hb : 0 < b) :
    ∫ t in (-S)..S, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹ ≤ 2 * Real.log (2 * S / b + 2) := by
  have hpos_arg : ∀ t : ℝ, 0 < t + Real.sqrt (t ^ 2 + b ^ 2) := by
    intro t
    have hgt : |t| < Real.sqrt (t ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg t) (by nlinarith)
    have h1 : -t ≤ |t| := neg_le_abs t
    linarith
  have hderiv : ∀ t ∈ Set.uIcc (-S) S,
      HasDerivAt (fun x : ℝ => Real.log (x + Real.sqrt (x ^ 2 + b ^ 2)))
        ((Real.sqrt (t ^ 2 + b ^ 2))⁻¹) t := by
    intro t _
    have hsq_pos : 0 < t ^ 2 + b ^ 2 := by positivity
    have hd_sq : HasDerivAt (fun x : ℝ => x ^ 2 + b ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).add_const (b ^ 2))
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + b ^ 2))
        (2 * t / (2 * Real.sqrt (t ^ 2 + b ^ 2))) t :=
      hd_sq.sqrt hsq_pos.ne'
    have hd_sum : HasDerivAt (fun x : ℝ => x + Real.sqrt (x ^ 2 + b ^ 2))
        (1 + 2 * t / (2 * Real.sqrt (t ^ 2 + b ^ 2))) t :=
      (hasDerivAt_id t).add hd_sqrt
    have hd_log := hd_sum.log (hpos_arg t).ne'
    convert hd_log using 1
    have hsne : Real.sqrt (t ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    have hargne : t + Real.sqrt (t ^ 2 + b ^ 2) ≠ 0 := (hpos_arg t).ne'
    field_simp [hsne, hargne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (Real.sqrt (t ^ 2 + b ^ 2))⁻¹) volume (-S) S := by
    refine ContinuousOn.intervalIntegrable ?_
    refine Continuous.continuousOn ?_
    exact Continuous.inv₀ (by fun_prop) (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, neg_sq]
  have hprod : (S + Real.sqrt (S ^ 2 + b ^ 2)) * (-S + Real.sqrt (S ^ 2 + b ^ 2)) = b ^ 2 := by
    have hsq : Real.sqrt (S ^ 2 + b ^ 2) * Real.sqrt (S ^ 2 + b ^ 2) = S ^ 2 + b ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    linarith [hsq]
  have hlog_eq :
      Real.log (S + Real.sqrt (S ^ 2 + b ^ 2)) - Real.log (-S + Real.sqrt (S ^ 2 + b ^ 2)) =
      2 * Real.log ((S + Real.sqrt (S ^ 2 + b ^ 2)) / b) := by
    have h1 := hpos_arg S
    have h2 : 0 < -S + Real.sqrt (S ^ 2 + b ^ 2) := by
      simpa [neg_sq] using hpos_arg (-S)
    rw [← Real.log_div h1.ne' h2.ne']
    have hdiv_eq : (S + Real.sqrt (S ^ 2 + b ^ 2)) / (-S + Real.sqrt (S ^ 2 + b ^ 2)) =
        ((S + Real.sqrt (S ^ 2 + b ^ 2)) / b) ^ 2 := by
      field_simp [h2.ne', hb.ne']
      exact hprod.symm
    rw [hdiv_eq, Real.log_pow]
    push_cast
    ring
  rw [hlog_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Real.log_le_log (div_pos (hpos_arg S) hb) ?_
  have hsq : Real.sqrt (S ^ 2 + b ^ 2) ≤ S + b := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [div_le_iff₀ hb]
  calc
    S + Real.sqrt (S ^ 2 + b ^ 2) ≤ S + (S + b) := by linarith
    _ = 2 * S + b := by ring
    _ ≤ (2 * S / b + 2) * b := by field_simp [hb.ne']; linarith

private lemma outer_gaussian_tail_bound (S α b : ℝ) (hS : 0 < S) (hα : 0 < α) (hb : 0 < b) :
    ∫ t in {t : ℝ | S < |t|}, Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2) ≤
      (α * S ^ 2)⁻¹ * Real.exp (-(α * S ^ 2)) := by
  have hset : {t : ℝ | S < |t|} = Set.Ioi S ∪ Set.Iio (-S) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint (Set.Ioi S) (Set.Iio (-S)) :=
    Set.disjoint_left.mpr fun t h1 h2 => by
      simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2
      linarith
  have hdom_all : Integrable (fun t : ℝ => Real.exp (-α * t ^ 2) / b) volume :=
    (integrable_exp_neg_mul_sq hα).div_const b
  have hcont_all : Continuous (fun t : ℝ => Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hint_all : Integrable (fun t : ℝ => Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2)) volume := by
    refine hdom_all.mono' hcont_all.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity), neg_mul]
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le hb ?_
    calc
      b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ ≤ Real.sqrt (t ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [hset, setIntegral_union hdisj measurableSet_Iio hint_all.integrableOn hint_all.integrableOn]
  have hsym :
      (∫ t in Set.Iio (-S), Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2)) =
      ∫ t in Set.Ioi S, Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2) := by
    have h := integral_comp_neg_Ioi (c := S)
      (f := fun t : ℝ => Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2))
    simp only [neg_sq] at h
    rw [← integral_Iic_eq_integral_Iio]
    exact h.symm
  rw [hsym, ← two_mul]
  have hderiv : ∀ t ∈ Set.Ioi S,
      HasDerivAt (fun x : ℝ => -(1 / (2 * α)) * Real.exp (-(α * x ^ 2)))
        (t * Real.exp (-(α * t ^ 2))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(α * x ^ 2)) (-(α * (2 * t ^ (2 - 1)))) t :=
      ((hasDerivAt_pow 2 t).const_mul α).neg
    have h2 := (h1.exp).const_mul (-(1 / (2 * α)))
    convert h2 using 1
    field_simp [hα.ne']
    ring
  have hcont : ContinuousWithinAt (fun x : ℝ => -(1 / (2 * α)) * Real.exp (-(α * x ^ 2)))
      (Set.Ici S) S :=
    (by fun_prop : Continuous (fun x : ℝ => -(1 / (2 * α)) * Real.exp (-(α * x ^ 2)))).continuousWithinAt
  have htend : Filter.Tendsto (fun x : ℝ => -(1 / (2 * α)) * Real.exp (-(α * x ^ 2)))
      Filter.atTop (nhds 0) := by
    have hsq_top : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop := by
      simpa [sq] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
    have h1 : Filter.Tendsto (fun x : ℝ => α * x ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hα hsq_top
    have h2 : Filter.Tendsto (fun x : ℝ => Real.exp (-(α * x ^ 2))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h1)
    simpa using h2.const_mul (-(1 / (2 * α)))
  have hint_t : IntegrableOn (fun t : ℝ => t * Real.exp (-(α * t ^ 2))) (Set.Ioi S) := by
    have hdom2 : Integrable (fun t : ℝ => (1 + 1 / α) * Real.exp (-(α / 2) * t ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < α / 2)).const_mul (1 + 1 / α)
    refine hdom2.integrableOn.mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    simp only [Set.mem_Ioi] at ht
    have ht0 : 0 ≤ t := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : 1 + (α / 2) * t ^ 2 ≤ Real.exp ((α / 2) * t ^ 2) := by
      linarith [Real.add_one_le_exp ((α / 2) * t ^ 2)]
    have hlin : t ≤ (1 + 1 / α) * Real.exp ((α / 2) * t ^ 2) := by
      have hsq : t ≤ 1 + t ^ 2 / 2 := by nlinarith [sq_nonneg (t - 1)]
      have hA : (1 : ℝ) ≤ Real.exp ((α / 2) * t ^ 2) := Real.one_le_exp (by positivity)
      have hB : t ^ 2 / 2 ≤ (1 / α) * Real.exp ((α / 2) * t ^ 2) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hα]
        linarith
      linarith
    calc
      t * Real.exp (-(α * t ^ 2))
        ≤ ((1 + 1 / α) * Real.exp ((α / 2) * t ^ 2)) * Real.exp (-(α * t ^ 2)) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = (1 + 1 / α) * Real.exp (-(α / 2) * t ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_t htend
  have hdom_S :
      (∫ t in Set.Ioi S, Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2)) ≤
      (1 / S ^ 2) * ∫ t in Set.Ioi S, t * Real.exp (-(α * t ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_all.integrableOn (hint_t.const_mul _) measurableSet_Ioi fun t ht => ?_
    simp only [Set.mem_Ioi] at ht
    have hsqrt_ge : t ≤ Real.sqrt (t ^ 2 + b ^ 2) := by
      calc
        t = Real.sqrt (t ^ 2) := (Real.sqrt_sq (by linarith : 0 ≤ t)).symm
        _ ≤ Real.sqrt (t ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hS2 : S ^ 2 ≤ t * Real.sqrt (t ^ 2 + b ^ 2) := by nlinarith
    have hinv : (Real.sqrt (t ^ 2 + b ^ 2))⁻¹ ≤ (1 / S ^ 2) * t := by
      have hsp : 0 < Real.sqrt (t ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [one_div, inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ hsp (by positivity)]
      linarith
    calc
      Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2)
        = (Real.sqrt (t ^ 2 + b ^ 2))⁻¹ * Real.exp (-(α * t ^ 2)) := by rw [div_eq_inv_mul]
      _ ≤ ((1 / S ^ 2) * t) * Real.exp (-(α * t ^ 2)) :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      _ = (1 / S ^ 2) * (t * Real.exp (-(α * t ^ 2))) := by ring
  rw [hval] at hdom_S
  calc
    2 * ∫ t in Set.Ioi S, Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2)
      ≤ 2 * ((1 / S ^ 2) * (0 - -(1 / (2 * α)) * Real.exp (-(α * S ^ 2)))) :=
        mul_le_mul_of_nonneg_left hdom_S (by norm_num)
    _ = (α * S ^ 2)⁻¹ * Real.exp (-(α * S ^ 2)) := by
        field_simp [hα.ne', hS.ne']
        ring

private lemma parameter_optimization (Δ D d : ℝ) (hΔ : 0 < Δ) (hD : 0 < D) (hd : 1 < d) :
    let α : ℝ := Δ ^ 2 / (16 * (D + 1) * Real.log d)
    let S : ℝ := 4 * (D + 1) * Real.log d / Δ
    Real.exp (-(Δ ^ 2) / (16 * α)) = d ^ (-(D + 1)) ∧
    Real.exp (-(α * S ^ 2)) = d ^ (-(D + 1)) := by
  intro α S
  have hlog : 0 < Real.log d := Real.log_pos hd
  have hd0 : 0 < d := by linarith
  have h1 : -(Δ ^ 2) / (16 * α) = Real.log d * (-(D + 1)) := by
    simp only [α]
    field_simp [hΔ.ne', hlog.ne', (show D + 1 ≠ 0 by linarith)]
  have h2 : -(α * S ^ 2) = Real.log d * (-(D + 1)) := by
    simp only [α, S]
    field_simp [hΔ.ne', hlog.ne', (show D + 1 ≠ 0 by linarith)]
    ring
  rw [Real.rpow_def_of_pos hd0, h1, h2]
  exact ⟨rfl, rfl⟩

/-- Analysis for Propositions 3.4 (3) and 3.5: a bounded function that is continuous on the closed upper half plane,
holomorphic inside and real on the real line is constant. Bounds for the Cauchy-Gaussian filter integral on both sides of
the spectrum, for its logarithmic inner part and its Gaussian tail, and the choice of the parameters. -/
theorem sec3_gaussian_filter_and_clustering_engine :
    (∀ (F : ℂ → ℂ) (M : ℝ),
      (∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M) →
      ContinuousOn F {z : ℂ | 0 ≤ z.im} →
      DifferentiableOn ℂ F {z : ℂ | 0 < z.im} →
      (∀ t : ℝ, (F (t : ℂ)).im = 0) →
      ∀ z : ℂ, 0 ≤ z.im → F z = F 0) ∧
    (∀ (E Δ α b : ℝ), 0 < Δ → Δ ≤ E → 0 < α → 0 < b →
      ‖(1 / (2 * Real.pi * Complex.I)) *
        (∫ t : ℝ,
          Complex.exp (-(Complex.I * (t : ℂ) * (E : ℂ))) *
            Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ)))‖ ≤
        (1 / 2) * Real.exp (-(Δ ^ 2) / (4 * α))) ∧
    (∀ (E Δ α b : ℝ), 0 < Δ → Δ ≤ E → 0 < α → 0 < b →
      2 * α * b ≤ Δ / 2 → α * b ^ 2 ≤ 1 / 2 →
      ‖Complex.exp (-((b * E : ℝ) : ℂ)) -
        (1 / (2 * Real.pi * Complex.I)) *
          (∫ t : ℝ,
            Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) *
              Complex.exp (-((α * t ^ 2 : ℝ) : ℂ)) / ((t : ℂ) - Complex.I * (b : ℂ)))‖ ≤
        2 * α * b ^ 2 + Real.exp (-(Δ ^ 2) / (16 * α))) ∧
    (∀ (S b : ℝ), 0 < S → 0 < b →
      ∫ t in (-S)..S, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹ ≤ 2 * Real.log (2 * S / b + 2)) ∧
    (∀ (S α b : ℝ), 0 < S → 0 < α → 0 < b →
      ∫ t in {t : ℝ | S < |t|}, Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2) ≤
        (α * S ^ 2)⁻¹ * Real.exp (-(α * S ^ 2))) ∧
    (∀ (Δ D d : ℝ), 0 < Δ → 0 < D → 1 < d →
      let α : ℝ := Δ ^ 2 / (16 * (D + 1) * Real.log d)
      let S : ℝ := 4 * (D + 1) * Real.log d / Δ
      Real.exp (-(Δ ^ 2) / (16 * α)) = d ^ (-(D + 1)) ∧
      Real.exp (-(α * S ^ 2)) = d ^ (-(D + 1))) :=
  ⟨schwarz_reflection_liouville, cauchy_gaussian_neg_bound, cauchy_gaussian_pos_bound,
    inner_log_bound, outer_gaussian_tail_bound, parameter_optimization⟩

end LaughlinFQHE
