/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CornerTrace
public import LaughlinFQHE.Plane.DisorderLimit
public import LaughlinFQHE.Plane.HallAverage
public import LaughlinFQHE.Plane.Invariance

/-!
# The value of the Hall observable

For every disorder potential `ω(dΓ(C)) - ω(∬ [dcur χ₁ z, dcur χ₂ w]) = (1/3) Tr C`, where `C` is the corner
commutator (`hall_value`). For a potential with bounded support move the corner to `(0, b)`, `b → ∞`: there
the state is the clean one, and the average of the double integrals over `b` vanishes. A general
potential is the pointwise limit of its restrictions to disks.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology Matrix
open MeasureTheory Filter Abstract

/-- A function with a limit at infinity and bounded integrals over `[0, L]` tends to zero. -/
lemma limit_eq_zero_of_bounded_integral {f : ℝ → ℂ} {l : ℂ}
    (hf : ∀ L, 0 ≤ L → IntegrableOn f (Set.Ioc 0 L)) (h : Tendsto f atTop (𝓝 l)) {K : ℝ}
    (hb : ∀ L, 0 ≤ L → ‖∫ b in Set.Ioc 0 L, f b‖ ≤ K) : l = 0 := by
  by_contra hl
  have hl0 : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0 le_rfl)
  set δ := ‖l‖ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp h) δ hδ0)
  set b₀ := max b₁ 0 with hb₀
  have hb0 : 0 ≤ b₀ := le_max_right _ _
  set L := b₀ + (2 * K + 1) / δ with hL
  have hd : 0 < (2 * K + 1) / δ := by positivity
  have hL0 : 0 ≤ L := by linarith
  have hi : ∀ M, 0 ≤ M → IntervalIntegrable f volume 0 M := fun M hM =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM).mpr (hf M hM)
  have hi2 : IntervalIntegrable f volume b₀ L := (hi b₀ hb0).symm.trans (hi L hL0)
  have h1 : ‖∫ b in b₀..L, f b‖ ≤ 2 * K := by
    rw [← intervalIntegral.integral_interval_sub_left (hi L hL0) (hi b₀ hb0),
      intervalIntegral.integral_of_le hL0, intervalIntegral.integral_of_le hb0]
    exact (norm_sub_le _ _).trans (by linarith [hb L hL0, hb b₀ hb0])
  have h2 : ‖∫ b in b₀..L, (f b - l)‖ ≤ δ * |L - b₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun b hbm => ?_
    rw [Set.uIoc_of_le (by linarith)] at hbm
    rw [← dist_eq_norm]
    exact (hb₁ b ((le_max_left _ _).trans hbm.1.le)).le
  rw [intervalIntegral.integral_sub hi2 intervalIntegrable_const,
    intervalIntegral.integral_const] at h2
  have h3 : L - b₀ = (2 * K + 1) / δ := by rw [hL]; ring
  rw [h3, abs_of_pos hd] at h2
  have h4 : ‖((2 * K + 1) / δ) • l‖ = (2 * K + 1) * 2 := by
    rw [norm_smul, Real.norm_of_nonneg hd.le, hδ]
    field_simp
  have h5 : δ * ((2 * K + 1) / δ) = 2 * K + 1 := by field_simp
  have h6 := norm_sub_norm_le (((2 * K + 1) / δ) • l) (∫ b in b₀..L, f b)
  rw [norm_sub_rev, h4] at h6
  linarith

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-! ## 1. The corner charge -/

/-- The charge of the corner at `(0, b)` is localized at `(0, b)`, uniformly in `b`. -/
theorem cornerCharge_locBd : ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ,
    (F.roof hη).LocBd ⟨0, b⟩ 4 K (F.cornerCharge hη b : 𝔅) := by
  obtain ⟨c, hc, h1⟩ := conc_commOp 12
  obtain ⟨c₂, hc₂, h2⟩ := F.locBd_field_conc hη 4
  obtain ⟨C₀, hC₀, h3⟩ := conc_coherentState 12
  set K := 3 * (c₂ * c * (c₂ * C₀)) with hK
  have hK0 : 0 < K := by positivity
  have hdec := decayInt_nonneg
  refine ⟨(‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ + 1) * (K * decayInt + 1), by positivity, fun b => ?_⟩
  set q : ℂ := ⟨0, b⟩ with hq
  have h4 : (F.cornerCharge hη b : 𝔅) = _ := F.secondQuant_eq hη (isCohOp_cut b)
  rw [h4, ← Complex.coe_smul]
  refine LatticeSystem.LocBd.smul ?_ _
  -- the rows
  have hrow : ∀ z : ℂ, (F.roof hη).LocBd q 4 (K * ((1 + ‖z - q‖) ^ 4)⁻¹)
      (star (F.field η (commOp (cutRe 0) (cutIm b) (coherentState z))) *
        F.field η (coherentState z)) := fun z => by
    set m := (1 + |z.re|) * (1 + |z.im - b|) with hm
    have hm0 : 0 < m := by positivity
    have k1 := h1 (cutRe 0) (cutIm b) (unit_cutRe 0) (unit_cutIm b) z |z.re| |z.im - b|
      (abs_nonneg _) (abs_nonneg _) (fun v hv => cutRe_near hv) fun v hv => cutIm_near hv
    have k2 := (h2 z _ _ (by positivity) k1).star.mul (h2 z C₀ _ hC₀ (h3 z))
    have k3 := k2.recenter q
    refine k3.mono le_rfl ?_
    have hn := norm_nonneg (z - q)
    have k4 : 1 + ‖z - q‖ ≤ m := by
      have k5 := Complex.norm_le_abs_re_add_abs_im (z - q)
      have k6 : (z - q).re = z.re := by rw [hq, Complex.sub_re, sub_zero]
      have k7 : (z - q).im = z.im - b := by rw [hq, Complex.sub_im]
      rw [k6, k7] at k5
      nlinarith [mul_nonneg (abs_nonneg z.re) (abs_nonneg (z.im - b))]
    have k8 : ((1 + |z.re|) ^ 12)⁻¹ * ((1 + |z.im - b|) ^ 12)⁻¹ ≤ ((1 + ‖z - q‖) ^ 12)⁻¹ := by
      rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) k4 12)
    have k9 : ((1 + ‖z - q‖) ^ 12)⁻¹ * (1 + ‖z - q‖) ^ 4 ≤ ((1 + ‖z - q‖) ^ 4)⁻¹ := by
      have e1 : ((1 + ‖z - q‖) ^ 12)⁻¹ * (1 + ‖z - q‖) ^ 4 = ((1 + ‖z - q‖) ^ 8)⁻¹ := by
        field_simp
      rw [e1]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc 3 * (c₂ * (c * (((1 + |z.re|) ^ 12)⁻¹ * ((1 + |z.im - b|) ^ 12)⁻¹)) * (c₂ * C₀)) *
          (1 + ‖z - q‖) ^ 4
        = K * (((1 + |z.re|) ^ 12)⁻¹ * ((1 + |z.im - b|) ^ 12)⁻¹ * (1 + ‖z - q‖) ^ 4) := by
          rw [hK]; ring
      _ ≤ K * (((1 + ‖z - q‖) ^ 12)⁻¹ * (1 + ‖z - q‖) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k8 (by positivity)) hK0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left k9 hK0.le
  refine LatticeSystem.LocBd.integral_family (F.integrable_cohOp hη (isCohOp_cut b))
    ((integrable_decay q).const_mul K) (fun z => (hrow z).norm_le) (fun z r hr => (hrow z).far_le r hr)
    (by positivity) ?_
  rw [integral_const_mul, integral_decay]
  linarith

section Value

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
  (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {ω₀ : F.lllAlgebra η →L[ℂ] ℂ}
  (hst : IsState ω₀)
  (hlim : ∀ Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N),
    (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
      (1 / 25) (Ω N)) →
    ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω₀ A)))
  {lam : ℝ} (hlam : |lam| ≤ lamStar) (hlam1 : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)
  {ω : F.lllAlgebra η →L[ℂ] ℂ} (hω : F.IsGroundLimit η NStar lam φ ω) {Fil W : ℝ → ℝ}
  (hF : IsFilter (1 / 50) Fil W)

include hS hlim in
/-- The clean state of the corner charge, for every position of the corner. -/
lemma clean_cornerCharge (b : ℝ) :
    ω₀ (F.cornerCharge hη b) = 1 / 3 * -(Complex.I / (2 * (Real.pi : ℂ))) := by
  have h1 := F.secondQuant_expectation hη (isCohOp_cut b) (ω := ω₀)
    fun f g hf hg X hX => F.cleanLimit_densityMatrix hη hS hlim hf hg X hX
  rw [trace_commOp b] at h1
  exact h1

include hS hst hlim hlam hω in
/-- The value for a potential with bounded support. -/
theorem hall_value_compact {R : ℝ} (hR : ∀ z, R < ‖z‖ → φ z = 0) :
    ω (F.cornerCharge hη 0) - ω (F.cornerComm hη hlam1 hφ hF.moments 0) =
      1 / 3 * -(Complex.I / (2 * (Real.pi : ℂ))) := by
  set v : ℂ := 1 / 3 * -(Complex.I / (2 * (Real.pi : ℂ))) with hv
  set s := ω (F.cornerCharge hη 0) - ω (F.cornerComm hη hlam1 hφ hF.moments 0) with hs
  obtain ⟨K, hK, h1⟩ := F.cornerCharge_locBd hη
  obtain ⟨K', hK', h2⟩ := F.groundLimit_far hη hS hst hlim hlam hφ hω hR
  have h3 : Tendsto (fun b : ℝ => K' * K * (1 + b - R)⁻¹) atTop (𝓝 0) := by
    have h4 : Tendsto (fun b : ℝ => (1 + b - R)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ (-R)
        (tendsto_atTop_add_const_left _ 1 tendsto_id)).inv_tendsto_atTop
    simpa using h4.const_mul (K' * K)
  have h5 : Tendsto (fun b : ℝ => ω (F.cornerCharge hη b)) atTop (𝓝 v) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ h3)
    filter_upwards [eventually_ge_atTop (max R 0)] with b hb
    have hb0 : 0 ≤ b := (le_max_right _ _).trans hb
    have hn : ‖(⟨0, b⟩ : ℂ)‖ = b := by
      have h6 : (⟨0, b⟩ : ℂ) = (b : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [h6, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hb0]
    have h7 := h2 ⟨0, b⟩ (by rw [hn]; exact (le_max_left _ _).trans hb) K _ (h1 b)
    rwa [hn, F.clean_cornerCharge hη hS hlim b] at h7
  have h8 : ∀ b, 0 ≤ b → ω (F.cornerComm hη hlam1 hφ hF.moments b) =
      ω (F.cornerCharge hη b) - s := fun b hb => by
    rw [hs, ← F.corner_shift hη hlam1 hφ hω hF hb]
    ring
  have h9 : Tendsto (fun b => ω (F.cornerComm hη hlam1 hφ hF.moments b)) atTop (𝓝 (v - s)) :=
    (h5.sub_const s).congr' ((eventually_ge_atTop 0).mono fun b hb => (h8 b hb).symm)
  obtain ⟨M, hM⟩ := F.exists_average_bound hη hlam1 hφ hF.moments hR
  have h10 := limit_eq_zero_of_bounded_integral
    (fun L hL => ω.integrable_comp (F.integral_cornerComm hη hlam1 hφ hF.moments hL).1) h9
    (K := M) fun L hL => by
      rw [ω.integral_comp_comm (F.integral_cornerComm hη hlam1 hφ hF.moments hL).1]
      exact (F.norm_groundLimit_le hη hω _).trans (hM L hL)
  exact (sub_eq_zero.mp h10).symm

include hS hst hlim hlam hω in
/-- **The value of the Hall observable before normalization**, for every disorder potential. -/
theorem hall_value : ω (F.cornerCharge hη 0) - ω (F.cornerComm hη hlam1 hφ hF.moments 0) =
    1 / 3 * -(Complex.I / (2 * (Real.pi : ℂ))) := by
  classical
  set φs : ℕ → ℂ → ℝ := fun n z => if ‖z‖ ≤ n then φ z else 0 with hφs
  have hd : ∀ n, Sphere.IsDisorder (φs n) := fun n =>
    ⟨Measurable.ite (measurableSet_le measurable_norm measurable_const) hφ.1 measurable_const,
      fun z => by
        rw [hφs]
        simp only
        split_ifs
        · exact hφ.2 z
        · simp⟩
  have hconv : ∀ z, Tendsto (fun n => φs n z) atTop (𝓝 (φ z)) := fun z => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖z‖] with n hn
    exact (ite_eq_left hn).symm
  have hex : ∀ n, ∃ ω' : F.lllAlgebra η →L[ℂ] ℂ, F.IsGroundLimit η NStar lam (φs n) ω' := fun n => by
    obtain ⟨α, hα, _⟩ := F.exists_flow hη hF (hd n) hlam1
    exact ⟨_, F.isGroundLimit_of_flow hη hS hst hlim hF (hd n) hlam hα⟩
  choose ωs hωs using hex
  have h1 : ∀ n, ωs n (F.cornerCharge hη 0) - ωs n (F.cornerComm hη hlam1 (hd n) hF.moments 0) =
      1 / 3 * -(Complex.I / (2 * (Real.pi : ℂ))) := fun n =>
    F.hall_value_compact hη hS hst hlim hlam hlam1 (hd n) (hωs n) hF (R := n)
      fun z hz => ite_eq_right (not_le.mpr hz)
  have h2 := fun A => F.tendsto_groundLimit hη hS hst hlim hlam hφ hd hconv hω hωs A
  have h3 := F.tendsto_cornerComm hη hlam1 hφ hd hconv hF.moments 0
  have h4 : Tendsto (fun n => ωs n (F.cornerComm hη hlam1 (hd n) hF.moments 0 -
      F.cornerComm hη hlam1 hφ hF.moments 0)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => F.norm_groundLimit_le hη (hωs n) _)
      (tendsto_iff_norm_sub_tendsto_zero.mp h3)
  have h5 := (h2 (F.cornerCharge hη 0)).sub (h4.add (h2 (F.cornerComm hη hlam1 hφ hF.moments 0)))
  rw [zero_add] at h5
  refine tendsto_nhds_unique h5 (tendsto_const_nhds.congr fun n => ?_)
  rw [← h1 n, map_sub]
  ring

end Value

end SlotFermions

end LaughlinFQHE.Plane
