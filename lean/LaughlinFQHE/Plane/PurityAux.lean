/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.GaussianFilter

/-! # A real matrix element of a unitary group with positive generator is constant

`U_t = e^{itG}` with `G ≥ 0` is given by the resolvent `R = (1 + G)^{-1}`. For `Im z ≥ 0` the
operator `R² e^{izG}` is the continuous functional calculus of `R` at the function
`r² e^{iz(1/r - 1)}` on `[0, 1]`. So `t ↦ ⟨η, U_t ξ⟩` is the boundary value of a bounded holomorphic
function on the upper half-plane, and it is constant as soon as it is real. -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped InnerProductSpace ComplexConjugate Topology
open Filter

/-! ## 1. The functions `r^n e^{iz(1/r - 1)}` on `[0, 1]` -/

/-- The function `r^n e^{iz(1/r - 1)}`. -/
private noncomputable def halfKernel (n : ℕ) (z w : ℂ) : ℂ :=
  w ^ n * Complex.exp (Complex.I * z * (w⁻¹ - 1))

/-- The interval `[0, 1]` in `ℂ`. -/
private def unitSegment : Set ℂ := (fun r : ℝ => (r : ℂ)) '' Set.Icc 0 1

/-- `|e^{iza}| ≤ 1` for `Im z ≥ 0` and `a ≥ 0`. -/
private lemma norm_exp_half {z : ℂ} (hz : 0 ≤ z.im) {a : ℝ} (ha : 0 ≤ a) :
    ‖Complex.exp (Complex.I * z * a)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have h : (Complex.I * z * a).re = -(z.im * a) := by simp
  rw [h]
  exact neg_nonpos.2 (mul_nonneg hz ha)

/-- First-order Taylor formula for `z ↦ e^{iza}` on the closed upper half-plane. -/
private lemma norm_exp_taylor {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) {a : ℝ} (ha : 0 ≤ a) :
    ‖Complex.exp (Complex.I * w * a) - Complex.exp (Complex.I * z * a) -
      (w - z) * (Complex.I * a * Complex.exp (Complex.I * z * a))‖ ≤ a ^ 2 * ‖w - z‖ ^ 2 := by
  have hconv : Convex ℝ {z : ℂ | 0 ≤ z.im} := convex_halfSpace_im_ge 0
  have hd : ∀ u : ℂ, HasDerivAt (fun u : ℂ => Complex.exp (Complex.I * u * a))
      (Complex.I * a * Complex.exp (Complex.I * u * a)) u := fun u => by
    have h := (((hasDerivAt_id u).const_mul Complex.I).mul_const (a : ℂ)).cexp
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hnorm : ∀ x : ℂ, ‖Complex.I * a * x‖ = a * ‖x‖ := fun x => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  have h1 : ∀ u : ℂ, 0 ≤ u.im →
      ‖Complex.exp (Complex.I * u * a) - Complex.exp (Complex.I * z * a)‖ ≤ a * ‖u - z‖ :=
    fun u hu => hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => by
        rw [hnorm]
        exact mul_le_of_le_one_right ha (norm_exp_half hx ha)) hz hu
  have hsub : segment ℝ z w ⊆ {z : ℂ | 0 ≤ z.im} := hconv.segment_subset hz hw
  have h2 := (convex_segment (𝕜 := ℝ) z w).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℂ => Complex.exp (Complex.I * u * a) -
      u * (Complex.I * a * Complex.exp (Complex.I * z * a)))
    (f' := fun u : ℂ => Complex.I * a * Complex.exp (Complex.I * u * a) -
      1 * (Complex.I * a * Complex.exp (Complex.I * z * a)))
    (C := a * (a * ‖w - z‖))
    (fun x _ => ((hd x).sub ((hasDerivAt_id x).mul_const _)).hasDerivWithinAt)
    (fun x hx => by
      rw [one_mul, ← mul_sub, hnorm]
      exact mul_le_mul_of_nonneg_left ((h1 x (hsub hx)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) ha)) ha)
    (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
  calc _ = _ := by congr 1; ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- `|r^{n+1} e^{iz(1/r-1)}| ≤ r^{n+1}` on `[0, 1]` for `Im z ≥ 0`. -/
private lemma norm_halfKernel_le (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) {w : ℂ} (hw : w ∈ unitSegment) :
    ‖halfKernel (n + 1) z w‖ ≤ ‖w‖ ^ (n + 1) := by
  obtain ⟨r, hr, rfl⟩ := hw
  rcases hr.1.eq_or_lt with h0 | h0
  · simp [halfKernel, ← h0]
  · have ha : 0 ≤ r⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ h0).2 hr.2)
    have h := norm_exp_half hz ha
    push_cast at h
    simp only [halfKernel, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) h

/-- First-order Taylor formula for `z ↦ r² e^{iz(1/r-1)}`, uniform on `[0, 1]`. -/
private lemma norm_halfKernel_taylor {z z' : ℂ} (hz : 0 ≤ z.im) (hz' : 0 ≤ z'.im) {w : ℂ}
    (hw : w ∈ unitSegment) :
    ‖halfKernel 2 z' w - halfKernel 2 z w -
      (z' - z) * (Complex.I * ((1 - w) * halfKernel 1 z w))‖ ≤ ‖z' - z‖ ^ 2 := by
  obtain ⟨r, hr, rfl⟩ := hw
  rcases hr.1.eq_or_lt with h0 | h0
  · simp [halfKernel, ← h0]
  · have ha : 0 ≤ r⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ h0).2 hr.2)
    have h := norm_exp_taylor hz hz' ha
    push_cast at h
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    have he : halfKernel 2 z' r - halfKernel 2 z r -
        (z' - z) * (Complex.I * ((1 - r) * halfKernel 1 z r)) =
        (r : ℂ) ^ 2 * (Complex.exp (Complex.I * z' * ((r : ℂ)⁻¹ - 1)) -
          Complex.exp (Complex.I * z * ((r : ℂ)⁻¹ - 1)) -
          (z' - z) * (Complex.I * ((r : ℂ)⁻¹ - 1) *
            Complex.exp (Complex.I * z * ((r : ℂ)⁻¹ - 1)))) := by
      have h3 : (r : ℂ) ^ 2 * ((r : ℂ)⁻¹ - 1) = (1 - r) * r := by field_simp
      simp only [halfKernel, pow_one]
      linear_combination ((z' - z) * Complex.I *
        Complex.exp (Complex.I * z * ((r : ℂ)⁻¹ - 1))) * h3
    have hb : r ^ 2 * (r⁻¹ - 1) ^ 2 ≤ 1 := by
      have h3 : r ^ 2 * (r⁻¹ - 1) ^ 2 = (1 - r) ^ 2 := by field_simp
      rw [h3]
      exact pow_le_one₀ (sub_nonneg.2 hr.2) (by linarith [hr.1])
    have hn : ‖(r : ℂ) ^ 2‖ = r ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1]
    calc _ = r ^ 2 * _ := by rw [he, norm_mul, hn]
      _ ≤ r ^ 2 * ((r⁻¹ - 1) ^ 2 * ‖z' - z‖ ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = r ^ 2 * (r⁻¹ - 1) ^ 2 * ‖z' - z‖ ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hb

/-- `r ↦ r^{n+1} e^{iz(1/r-1)}` is continuous on `[0, 1]` for `Im z ≥ 0`. -/
private lemma continuousOn_halfKernel (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    ContinuousOn (halfKernel (n + 1) z) unitSegment := by
  intro w hw
  by_cases h0 : w = 0
  · subst h0
    have hv : halfKernel (n + 1) z 0 = 0 := by simp [halfKernel]
    rw [ContinuousWithinAt, hv]
    refine squeeze_zero_norm' (a := fun w : ℂ => ‖w‖ ^ (n + 1)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw using norm_halfKernel_le n hz hw
    · have h : Tendsto (fun w : ℂ => ‖w‖ ^ (n + 1)) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ (n + 1))) :=
        (continuous_norm.pow (n + 1)).tendsto 0
      rw [norm_zero, zero_pow (Nat.succ_ne_zero n)] at h
      exact h.mono_left nhdsWithin_le_nhds
  · refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_id.pow _).mul (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul ((continuousAt_inv₀ h0).sub continuousAt_const)))

/-! ## 2. The operators `R^n e^{izG}` -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : H →L[ℂ] H}

/-- The spectrum of `0 ≤ R ≤ 1` lies in `[0, 1]`. -/
private lemma spectrum_subset_unitSegment (hs : IsSelfAdjoint R)
    (hp : ∀ ξ, 0 ≤ (⟪ξ, R ξ⟫_ℂ).re) (h1 : ‖R‖ ≤ 1) : spectrum ℂ R ⊆ unitSegment := by
  intro w hw
  have hre : w = w.re := hs.mem_spectrum_eq_re hw
  refine ⟨w.re, ⟨?_, ?_⟩, hre.symm⟩
  · have hpos : R.IsPositive := ContinuousLinearMap.isPositive_def'.2 ⟨hs, fun x => by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
      exact hp x⟩
    have hmem : w.re ∈ spectrum ℝ R := by
      rw [← spectrum.algebraMap_mem_iff ℂ]
      rw [hre] at hw
      exact hw
    exact spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hpos) hmem
  · have h2 := spectrum.norm_le_norm_mul_of_mem hw
    have h3 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc w.re ≤ ‖w‖ := Complex.re_le_norm w
      _ ≤ ‖R‖ * ‖(1 : H →L[ℂ] H)‖ := h2
      _ ≤ 1 * 1 := mul_le_mul h1 h3 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- `R² e^{izG} = R · R e^{izG}`. -/
private lemma cfc_halfKernel_two (hs : IsSelfAdjoint R) (hsp : spectrum ℂ R ⊆ unitSegment) {z : ℂ}
    (hz : 0 ≤ z.im) : cfc (halfKernel 2 z) R = R * cfc (halfKernel 1 z) R := by
  have hn : IsStarNormal R := hs.isStarNormal
  have hc := (continuousOn_halfKernel 0 hz).mono hsp
  calc cfc (halfKernel 2 z) R = cfc (fun w => w * halfKernel 1 z w) R :=
        cfc_congr fun w _ => by simp only [halfKernel]; ring
    _ = cfc (fun w : ℂ => w) R * cfc (halfKernel 1 z) R :=
        cfc_mul (fun w : ℂ => w) (halfKernel 1 z) R continuousOn_id hc
    _ = _ := by rw [cfc_id' ℂ R]

/-- At `z = 0` the operator is `R²`. -/
private lemma cfc_halfKernel_zero (hs : IsSelfAdjoint R) : cfc (halfKernel 2 0) R = R * R := by
  have hn : IsStarNormal R := hs.isStarNormal
  rw [← sq, ← cfc_pow_id (R := ℂ) R 2]
  exact cfc_congr fun w _ => by simp [halfKernel]

/-- First-order Taylor formula for `z ↦ R² e^{izG}` on the closed upper half-plane. -/
private lemma norm_cfc_halfKernel_taylor (hs : IsSelfAdjoint R)
    (hsp : spectrum ℂ R ⊆ unitSegment) {z z' : ℂ} (hz : 0 ≤ z.im) (hz' : 0 ≤ z'.im) :
    ‖cfc (halfKernel 2 z') R - cfc (halfKernel 2 z) R -
      (z' - z) • (Complex.I • ((1 - R) * cfc (halfKernel 1 z) R))‖ ≤ ‖z' - z‖ ^ 2 := by
  have hn : IsStarNormal R := hs.isStarNormal
  have hc1 := (continuousOn_halfKernel 0 hz).mono hsp
  have hc2 := (continuousOn_halfKernel 1 hz).mono hsp
  have hc3 := (continuousOn_halfKernel 1 hz').mono hsp
  have hcs : ContinuousOn (fun w : ℂ => 1 - w) (spectrum ℂ R) :=
    (continuous_const.sub continuous_id).continuousOn
  have hm : cfc (fun w => (1 - w) * halfKernel 1 z w) R = (1 - R) * cfc (halfKernel 1 z) R := by
    rw [cfc_mul (fun w : ℂ => 1 - w) (halfKernel 1 z) R hcs hc1,
      cfc_sub (fun _ : ℂ => (1 : ℂ)) (fun w => w) R continuousOn_const continuousOn_id,
      cfc_id' ℂ R, cfc_const_one ℂ R]
  have he : cfc (halfKernel 2 z') R - cfc (halfKernel 2 z) R -
      (z' - z) • (Complex.I • ((1 - R) * cfc (halfKernel 1 z) R)) =
      cfc (fun w => halfKernel 2 z' w - halfKernel 2 z w -
        (z' - z) * (Complex.I * ((1 - w) * halfKernel 1 z w))) R := by
    rw [cfc_sub (fun w => halfKernel 2 z' w - halfKernel 2 z w)
        (fun w => (z' - z) * (Complex.I * ((1 - w) * halfKernel 1 z w))) R (hc3.sub hc2)
        (continuousOn_const.mul (continuousOn_const.mul (hcs.mul hc1))),
      cfc_sub (halfKernel 2 z') (halfKernel 2 z) R hc3 hc2,
      cfc_const_mul (z' - z) (fun w => Complex.I * ((1 - w) * halfKernel 1 z w)) R
        (continuousOn_const.mul (hcs.mul hc1)),
      cfc_const_mul Complex.I (fun w => (1 - w) * halfKernel 1 z w) R (hcs.mul hc1), hm]
  rw [he]
  exact norm_cfc_le (by positivity) fun w hw => norm_halfKernel_taylor hz hz' (hsp hw)

/-- `‖R² e^{izG} χ‖ ≤ ‖R² χ‖` for `Im z ≥ 0`. -/
private lemma norm_cfc_halfKernel_apply_le (hs : IsSelfAdjoint R)
    (hsp : spectrum ℂ R ⊆ unitSegment) {z : ℂ} (hz : 0 ≤ z.im) (χ : H) :
    ‖cfc (halfKernel 2 z) R χ‖ ≤ ‖(R * R) χ‖ := by
  have hn : IsStarNormal R := hs.isStarNormal
  have hc := (continuousOn_halfKernel 1 hz).mono hsp
  let b : ℂ → ℂ := fun w => (Real.sqrt (‖w‖ ^ 4 - ‖halfKernel 2 z w‖ ^ 2) : ℂ)
  have hb : ContinuousOn b (spectrum ℂ R) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
      ((continuous_norm.pow 4).continuousOn.sub (hc.norm.pow 2)))
  have hstar : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ R) →
      star (cfc f R) * cfc f R = cfc (fun w => star (f w) * f w) R := fun f hf => by
    rw [cfc_mul _ f R hf.star hf, cfc_star]
  have hkey : star (cfc (halfKernel 2 z) R) * cfc (halfKernel 2 z) R + star (cfc b R) * cfc b R =
      star (R * R) * (R * R) := by
    have hsq : R * R = cfc (fun w : ℂ => w ^ 2) R := by
      rw [cfc_pow_id (R := ℂ) R 2, sq]
    rw [hsq, hstar (halfKernel 2 z) hc, hstar b hb,
      hstar (fun w => w ^ 2) (continuous_id.pow 2).continuousOn,
      ← cfc_add R (fun w => star (halfKernel 2 z w) * halfKernel 2 z w) (fun w => star (b w) * b w)
        (hc.star.mul hc) (hb.star.mul hb)]
    refine cfc_congr fun w hw => ?_
    have hle : ‖halfKernel 2 z w‖ ^ 2 ≤ ‖w‖ ^ 4 := by
      calc _ ≤ (‖w‖ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_halfKernel_le 1 hz (hsp hw)) 2
        _ = _ := by ring
    have hstar_mul : ∀ u : ℂ, star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := fun u => by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have hbn : ‖b w‖ ^ 2 = ‖w‖ ^ 4 - ‖halfKernel 2 z w‖ ^ 2 := by
      simp only [b]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (sub_nonneg.2 hle)]
    simp only [hstar_mul, hbn, ← Complex.ofReal_add]
    congr 1
    rw [norm_pow]
    ring
  have hnorm : ∀ A : H →L[ℂ] H, ‖A χ‖ ^ 2 = (⟪(star A * A) χ, χ⟫_ℂ).re := fun A =>
    ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left A χ
  have h2 : ‖cfc (halfKernel 2 z) R χ‖ ^ 2 + ‖cfc b R χ‖ ^ 2 = ‖(R * R) χ‖ ^ 2 := by
    rw [hnorm, hnorm, hnorm (R * R), ← hkey, add_apply, inner_add_left,
      Complex.add_re]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖cfc b R χ‖])

/-- A quadratic Taylor bound gives the derivative. -/
private lemma hasDerivWithinAt_of_norm_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {f' : E} {s : Set 𝕜} {x : 𝕜} {C : ℝ}
    (h : ∀ y ∈ s, ‖f y - f x - (y - x) • f'‖ ≤ C * ‖y - x‖ ^ 2) : HasDerivWithinAt f f' s x := by
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun y => ‖y - x‖ ^ 2) ?_
    ((Asymptotics.isLittleO_pow_sub_sub x one_lt_two).mono nhdsWithin_le_nhds)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖y - x‖ ^ 2)]
  exact h y hy

/-- The Taylor bound for the vectors `R² e^{izG} χ`. -/
private lemma norm_cfc_apply_taylor (hs : IsSelfAdjoint R) (hsp : spectrum ℂ R ⊆ unitSegment)
    {z z' : ℂ} (hz : 0 ≤ z.im) (hz' : 0 ≤ z'.im) (χ : H) :
    ‖cfc (halfKernel 2 z') R χ - cfc (halfKernel 2 z) R χ -
      (z' - z) • (Complex.I • (cfc (halfKernel 1 z) R χ - R (cfc (halfKernel 1 z) R χ)))‖ ≤
      ‖χ‖ * ‖z' - z‖ ^ 2 := by
  have h := (ContinuousLinearMap.le_opNorm _ χ).trans
    (mul_le_mul_of_nonneg_right (norm_cfc_halfKernel_taylor hs hsp hz hz') (norm_nonneg χ))
  rw [mul_comm ‖χ‖]
  simpa [sub_mul] using h

/-! ## 3. The unitary group -/

variable {U : ℝ → H ≃ₗᵢ[ℂ] H}

/-- For real `t` the operator `R² e^{itG}` of the functional calculus is `U_t R²`. -/
private lemma unitary_apply_eq_cfc (h0 : ∀ ξ, U 0 ξ = ξ)
    (hadd : ∀ s t ξ, U (s + t) ξ = U s (U t ξ)) (hs : IsSelfAdjoint R)
    (hsp : spectrum ℂ R ⊆ unitSegment) (hcomm : ∀ t ξ, U t (R ξ) = R (U t ξ))
    (hder : ∀ ξ, HasDerivAt (fun t => U t (R ξ)) (Complex.I • (ξ - R ξ)) 0) (t : ℝ) (χ : H) :
    U t (R (R χ)) = cfc (halfKernel 2 t) R χ := by
  let δ : ℝ → H := fun t => U t (R χ) - cfc (halfKernel 1 t) R χ
  let D : ℝ → H := fun t => U t (R (R χ)) - cfc (halfKernel 2 t) R χ
  have him : ∀ t : ℝ, 0 ≤ (t : ℂ).im := fun t => (Complex.ofReal_im t).ge
  have hD : ∀ t, D t = R (δ t) := fun t => by
    simp only [D, δ]
    rw [cfc_halfKernel_two hs hsp (him t), map_sub, hcomm t (R χ)]
    rfl
  have hA : ∀ t, HasDerivAt (fun s => U s (R (R χ)))
      (Complex.I • (U t (R χ) - R (U t (R χ)))) t := fun t => by
    have h := hder (U t (R χ))
    rw [← sub_self t] at h
    refine (h.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change U s (R (R χ)) = U (s - t) (R (U t (R χ)))
    rw [← hcomm, ← hadd, sub_add_cancel]
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => cfc (halfKernel 2 s) R χ)
      (Complex.I • (cfc (halfKernel 1 t) R χ - R (cfc (halfKernel 1 t) R χ))) t := fun t => by
    rw [← hasDerivWithinAt_univ]
    refine hasDerivWithinAt_of_norm_le (C := ‖χ‖) fun s _ => ?_
    have h := norm_cfc_apply_taylor hs hsp (him t) (him s) χ
    rw [← Complex.ofReal_sub, Complex.norm_real] at h
    exact h
  have hD' : ∀ t, HasDerivAt D (Complex.I • (δ t - R (δ t))) t := fun t => by
    refine ((hA t).sub (hB t)).congr_deriv ?_
    simp only [δ]
    rw [← smul_sub, map_sub]
    congr 1
    abel
  have hsym : ∀ x y : H, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := fun x y =>
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hs) x y
  have hzero : ∀ t, HasDerivAt (fun t => ⟪D t, D t⟫_ℂ) 0 t := fun t => by
    refine ((hD' t).inner ℂ (hD' t)).congr_deriv ?_
    rw [hD, inner_smul_right, inner_smul_left, inner_sub_right, inner_sub_left, hsym (δ t) (δ t),
      Complex.conj_I]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hzero t).differentiableAt)
    (fun t => (hzero t).deriv) t 0
  have hD0 : D 0 = 0 := by
    simp only [D, Complex.ofReal_zero]
    rw [h0, cfc_halfKernel_zero hs]
    exact sub_self _
  simp only [hD0, inner_zero_left] at hconst
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hconst)

/-- An injective self-adjoint operator has a dense range, and so has its square. -/
private lemma denseRange_sq (hs : IsSelfAdjoint R) (hinj : Function.Injective R) :
    DenseRange (fun χ => R (R χ)) := by
  have h : DenseRange R := by
    have h1 : (LinearMap.range (R : H →ₗ[ℂ] H))ᗮ = ⊥ := by
      rw [ContinuousLinearMap.IsStarNormal.orthogonal_range hs.isStarNormal]
      exact LinearMap.ker_eq_bot.2 hinj
    have h2 := (Submodule.topologicalClosure_eq_top_iff).2 h1
    exact (Submodule.dense_iff_topologicalClosure_eq_top).2 h2
  exact h.comp h R.continuous

/-- Let `U_t = e^{itG}` with resolvent `R = (1 + G)^{-1}`, `0 ≤ R ≤ 1`. If `⟨η, U_t ξ⟩` is real for
every `t`, it does not depend on `t`. -/
theorem inner_unitary_eq_of_real (h0 : ∀ ξ, U 0 ξ = ξ)
    (hadd : ∀ s t ξ, U (s + t) ξ = U s (U t ξ)) (hs : IsSelfAdjoint R)
    (hp : ∀ ξ, 0 ≤ (⟪ξ, R ξ⟫_ℂ).re) (h1 : ‖R‖ ≤ 1) (hinj : Function.Injective R)
    (hcomm : ∀ t ξ, U t (R ξ) = R (U t ξ))
    (hder : ∀ ξ, HasDerivAt (fun t => U t (R ξ)) (Complex.I • (ξ - R ξ)) 0) {η ξ : H}
    (hreal : ∀ t, (⟪η, U t ξ⟫_ℂ).im = 0) (t : ℝ) : ⟪η, U t ξ⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  have hsp := spectrum_subset_unitSegment hs hp h1
  let e : H →ₗ[ℂ] H := ((R * R : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hdense : DenseRange e := denseRange_sq hs hinj
  let E : ℂ → H →L[ℂ] H := fun z =>
    LinearMap.extendOfNorm ((cfc (halfKernel 2 z) R : H →L[ℂ] H) : H →ₗ[ℂ] H) e
  have hbd : ∀ z : ℂ, 0 ≤ z.im → ∀ χ : H,
      ‖((cfc (halfKernel 2 z) R : H →L[ℂ] H) : H →ₗ[ℂ] H) χ‖ ≤ 1 * ‖e χ‖ := fun z hz χ => by
    rw [one_mul]
    exact norm_cfc_halfKernel_apply_le hs hsp hz χ
  have hE : ∀ z : ℂ, 0 ≤ z.im → ∀ χ : H, E z (R (R χ)) = cfc (halfKernel 2 z) R χ :=
    fun z hz χ => LinearMap.extendOfNorm_eq hdense ⟨1, hbd z hz⟩ χ
  have hEn : ∀ z : ℂ, 0 ≤ z.im → ∀ x : H, ‖E z x‖ ≤ ‖x‖ := fun z hz x => by
    simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le hdense 1 (hbd z hz) x
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense ξ)
  choose χ hχ using hx
  have hlim' : Tendsto (fun n => R (R (χ n))) atTop (𝓝 ξ) := by
    refine hlim.congr fun n => ?_
    rw [← hχ n]
    rfl
  let F : ℂ → ℂ := fun z => ⟪η, E z ξ⟫_ℂ
  have hunif : TendstoUniformlyOn (fun n z => ⟪η, cfc (halfKernel 2 z) R (χ n)⟫_ℂ) F atTop
      {z : ℂ | 0 ≤ z.im} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hsmall : Tendsto (fun n => ‖η‖ * ‖ξ - R (R (χ n))‖) atTop (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := ξ)).sub hlim').norm.const_mul ‖η‖
      simpa using h
    filter_upwards [hsmall.eventually_lt_const hε] with n hn z hz
    rw [dist_eq_norm, ← hE z hz, ← inner_sub_right, ← map_sub]
    exact ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hEn z hz _) (norm_nonneg _))).trans_lt hn
  have hdiffn : ∀ n, DifferentiableOn ℂ (fun z => ⟪η, cfc (halfKernel 2 z) R (χ n)⟫_ℂ)
      {z : ℂ | 0 ≤ z.im} := fun n z hz => by
    have h : HasDerivWithinAt (fun z => cfc (halfKernel 2 z) R (χ n)) _ {z : ℂ | 0 ≤ z.im} z :=
      hasDerivWithinAt_of_norm_le (C := ‖χ n‖) fun y hy =>
        norm_cfc_apply_taylor hs hsp hz hy (χ n)
    exact (innerSL ℂ η).differentiableAt.comp_differentiableWithinAt z h.differentiableWithinAt
  have hFcont : ContinuousOn F {z : ℂ | 0 ≤ z.im} :=
    hunif.continuousOn (Frequently.of_forall fun n => (hdiffn n).continuousOn)
  have hsub : {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz =>
    le_of_lt (show 0 < z.im from hz)
  have hFdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} :=
    (hunif.mono hsub).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hdiffn n).mono hsub)
      (isOpen_lt continuous_const Complex.continuous_im)
  have hFreal : ∀ t : ℝ, F t = ⟪η, U t ξ⟫_ℂ := fun t => by
    have him : 0 ≤ (t : ℂ).im := (Complex.ofReal_im t).ge
    have ha : Tendsto (fun n => E t (R (R (χ n)))) atTop (𝓝 (E t ξ)) :=
      ((E t).continuous.tendsto ξ).comp hlim'
    have hb : Tendsto (fun n => E t (R (R (χ n)))) atTop (𝓝 (U t ξ)) := by
      refine (((U t).continuous.tendsto ξ).comp hlim').congr fun n => ?_
      rw [hE t him]
      exact unitary_apply_eq_cfc h0 hadd hs hsp hcomm hder t (χ n)
    simp only [F]
    rw [tendsto_nhds_unique ha hb]
  have hconst := sec3_gaussian_filter_and_clustering_engine.1 F (‖η‖ * ‖ξ‖)
    (fun z hz => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hEn z hz ξ) (norm_nonneg _)))
    hFcont hFdiff (fun t => by rw [hFreal]; exact hreal t) t (Complex.ofReal_im t).ge
  have hz0 := hFreal 0
  rw [Complex.ofReal_zero, h0] at hz0
  rw [← hFreal, hconst, hz0]

end LaughlinFQHE.Plane
