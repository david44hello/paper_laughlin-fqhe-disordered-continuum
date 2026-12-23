/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.HallShift
public import LaughlinFQHE.Plane.TotalDerivative
public import LaughlinFQHE.Plane.FlowPlane

/-!
# The average over the position of the corner

For a disorder potential with bounded support the integrals `∫_0^L ∬ [dcur χ₁ z, dcur χ₂^{(b)} w] db` are
bounded uniformly in `L` (`exists_average_bound`). The average of the half planes `{x₂ ≥ b}` over
`b ∈ [0, L]` is the clamp of `x₂`. Inside of the strip the clamp is the linear function `x₂`, whose current
is the total derivative `-∂h_w/∂w₁`, so its commutators with a localized observable integrate to zero along
the lines `w₂ = const`. What is left lives near the lines `w₂ = 0`, `w₂ = L` and near the support of the
potential.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract

/-! ## 1. Majorants -/

/-- The weight `(1 + |x|)^{-2}` on the line. -/
noncomputable def lineWt (x : ℝ) : ℝ := ((1 + |x|) ^ 2)⁻¹

lemma lineWt_pos (x : ℝ) : 0 < lineWt x := by unfold lineWt; positivity

lemma integrable_lineWt : Integrable lineWt := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine h.congr (.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(2 : ℝ)) = _
  rw [Real.rpow_neg (by positivity), Real.rpow_two, Real.norm_eq_abs]
  rfl

lemma tendsto_lineWt (a : ℝ) : Tendsto (fun x => lineWt (x - a)) atTop (𝓝 0) ∧
    Tendsto (fun x => lineWt (x - a)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => ((1 + u) ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).inv_tendsto_atTop
  exact ⟨h1.comp (tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)),
    h1.comp (tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id))⟩

/-- The weight near the lines `w₂ = 0` and `w₂ = L`. -/
noncomputable def edgeWt (L y : ℝ) : ℝ := lineWt y + lineWt (y - L)

lemma edgeWt_pos (L y : ℝ) : 0 < edgeWt L y := add_pos (lineWt_pos _) (lineWt_pos _)

/-- The weight near the points `0` and `iL`. -/
noncomputable def planeWt (L : ℝ) (w : ℂ) : ℝ := lineWt w.re * edgeWt L w.im

lemma integral_planeWt (L : ℝ) : Integrable (planeWt L) ∧
    ∫ w, planeWt L w = (∫ x, lineWt x) * (2 * ∫ x, lineWt x) := by
  have h1 : Integrable (edgeWt L) := integrable_lineWt.add (integrable_lineWt.comp_sub_right L)
  have h2 : ∫ y, edgeWt L y = 2 * ∫ x, lineWt x := by
    unfold edgeWt
    rw [integral_add integrable_lineWt (integrable_lineWt.comp_sub_right L),
      integral_sub_right_eq_self lineWt L]
    ring
  have h3 := Complex.volume_preserving_equiv_real_prod
  have h4 : Integrable (fun p : ℝ × ℝ => lineWt p.1 * edgeWt L p.2) (volume.prod volume) :=
    integrable_lineWt.mul_prod h1
  refine ⟨(h3.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mpr h4, ?_⟩
  refine (h3.integral_comp' (fun p : ℝ × ℝ => lineWt p.1 * edgeWt L p.2)).trans ?_
  exact (integral_prod_mul lineWt (edgeWt L)).trans (by rw [h2])

/-- The majorant on `ℂ × ℂ`. -/
noncomputable def pairWt (L : ℝ) (p : ℂ × ℂ) : ℝ := planeWt L p.2 * ((1 + ‖p.1 - p.2‖) ^ 4)⁻¹

lemma pairWt_nonneg (L : ℝ) (p : ℂ × ℂ) : 0 ≤ pairWt L p := by
  have h1 := lineWt_pos p.2.re
  have h2 := edgeWt_pos L p.2.im
  unfold pairWt planeWt
  positivity

lemma integral_pairWt (L : ℝ) : Integrable (pairWt L) ∧
    ∫ p, pairWt L p = (∫ x, lineWt x) * (2 * ∫ x, lineWt x) * decayInt := by
  have h0 := integrable_decay_zero 1
  simp only [one_mul] at h0
  obtain ⟨h1, h2⟩ := integral_planeWt L
  have h3 : Integrable (pairWt L) := h1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h0
  refine ⟨h3, (integral_prod_symm _ h3).trans ?_⟩
  have h4 : ∀ w : ℂ, ∫ z : ℂ, pairWt L (z, w) = planeWt L w * decayInt := fun w => by
    refine (integral_const_mul (planeWt L w) fun z : ℂ => ((1 + ‖z - w‖) ^ 4)⁻¹).trans ?_
    rw [integral_decay]
  simp only [h4]
  rw [integral_mul_const, h2]

lemma weight_le (z w : ℂ) : ((1 + |z.re|) ^ 6)⁻¹ * ((1 + ‖z - w‖) ^ 6)⁻¹ ≤
    lineWt w.re * ((1 + ‖z - w‖) ^ 4)⁻¹ := by
  have h1 := (abs_coord_le z w).1
  have h2 : 1 + |w.re| ≤ (1 + |z.re|) * (1 + ‖z - w‖) := by
    have h3 := abs_sub_abs_le_abs_sub w.re z.re
    rw [abs_sub_comm] at h3
    nlinarith [mul_nonneg (abs_nonneg z.re) (norm_nonneg (z - w))]
  have h3 := norm_nonneg (z - w)
  have h4 := abs_nonneg z.re
  unfold lineWt
  rw [← mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc (1 + |w.re|) ^ 2 * (1 + ‖z - w‖) ^ 4
      ≤ ((1 + |z.re|) * (1 + ‖z - w‖)) ^ 2 * (1 + ‖z - w‖) ^ 4 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) (by positivity)
    _ = (1 + |z.re|) ^ 2 * (1 + ‖z - w‖) ^ 6 := by ring
    _ ≤ (1 + |z.re|) ^ 6 * (1 + ‖z - w‖) ^ 6 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)

/-- An integral over the plane vanishes if the integrals over the lines `y = const` vanish. -/
lemma integral_eq_zero_of_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : Integrable f) (h : ∀ y : ℝ, ∫ x : ℝ, f ⟨x, y⟩ = 0) : ∫ w, f w = 0 := by
  have h3 := Complex.volume_preserving_equiv_real_prod.symm
  have h4 : Integrable (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) (volume.prod volume) :=
    (h3.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hf
  refine (h3.integral_comp' f).symm.trans ?_
  refine (integral_prod_symm (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) h4).trans ?_
  simp only [h, integral_zero]

/-! ## 2. The symbols -/

lemma tame_im : Tame fun u : ℂ => u.im where
  measurable := Complex.measurable_im
  growth u w := by linarith [(abs_coord_le u w).2, norm_nonneg (u - w)]

lemma abs_clampIm_sub_le (L : ℝ) (u w : ℂ) : |clampIm L u - clampIm L w| ≤ ‖u - w‖ := by
  unfold clampIm
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le ((abs_max_sub_max_le_max _ _ _ _).trans ?_) (norm_nonneg _)
  rw [sub_self, abs_zero]
  exact max_le (abs_coord_le u w).2 (norm_nonneg _)

lemma measurable_clampIm (L : ℝ) : Measurable (clampIm L) :=
  (Complex.measurable_im.max measurable_const).min measurable_const

lemma tame_clampIm (L : ℝ) : Tame (clampIm L) where
  measurable := measurable_clampIm L
  growth u w := by linarith [abs_clampIm_sub_le L u w, norm_nonneg (u - w)]

lemma tame_clampIm_sub (L : ℝ) : Tame fun u => clampIm L u - u.im where
  measurable := (measurable_clampIm L).sub Complex.measurable_im
  growth u w := by
    have h1 := abs_clampIm_sub_le L u w
    have h2 := (abs_coord_le u w).2
    have h3 := abs_sub (clampIm L u - clampIm L w) (u.im - w.im)
    have h4 : clampIm L u - u.im - (clampIm L w - w.im) =
      clampIm L u - clampIm L w - (u.im - w.im) := by ring
    rw [h4]
    linarith

lemma clampIm_mid {L : ℝ} {w : ℂ} (h0 : 0 ≤ w.im) (hL : w.im ≤ L) : clampIm L w = w.im := by
  unfold clampIm
  rw [max_eq_left h0, min_eq_left hL]

lemma clampIm_low {L : ℝ} (hL : 0 ≤ L) {w : ℂ} (h0 : w.im ≤ 0) : clampIm L w = 0 := by
  unfold clampIm
  rw [max_eq_right h0, min_eq_left hL]

lemma clampIm_high {L : ℝ} {w : ℂ} (h0 : L ≤ w.im) : clampIm L w = L := by
  unfold clampIm
  exact min_eq_right (le_max_of_le_left h0)

lemma cutRe_near {z w : ℂ} (h : ‖w - z‖ < |z.re|) : cutRe 0 w = cutRe 0 z := by
  have h1 := (abs_coord_le w z).1.trans_lt h
  unfold cutRe
  rw [abs_lt] at h1
  rcases le_or_gt 0 z.re with h2 | h2
  · rw [abs_of_nonneg h2] at h1
    rw [ite_eq_left h2, ite_eq_left (by linarith [h1.1])]
  · rw [abs_of_neg h2] at h1
    rw [ite_eq_right (not_le.mpr h2), ite_eq_right (not_le.mpr (by linarith [h1.2]))]

lemma cutIm_near {b : ℝ} {z w : ℂ} (h : ‖w - z‖ < |z.im - b|) : cutIm b w = cutIm b z := by
  have h1 := (abs_coord_le w z).2.trans_lt h
  unfold cutIm
  rw [abs_lt] at h1
  rcases le_or_gt b z.im with h2 | h2
  · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h1
    rw [ite_eq_left h2, ite_eq_left (by linarith [h1.1])]
  · rw [abs_of_neg (sub_neg.mpr h2)] at h1
    rw [ite_eq_right (not_le.mpr h2), ite_eq_right (not_le.mpr (by linarith [h1.2]))]

lemma inv_six_le {d : ℝ} (hd : 0 ≤ d) : ((1 + d) ^ 6)⁻¹ ≤ ((1 + d) ^ 2)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))

lemma lineWt_neg (x : ℝ) : lineWt (-x) = lineWt x := by unfold lineWt; rw [abs_neg]

/-- A distance `d` to one of the two lines is dominated by the weight. -/
lemma inv_six_le_edgeWt {L y d : ℝ} (hd : 0 ≤ d) (h : d = |y| ∨ d = |y - L|) :
    ((1 + d) ^ 6)⁻¹ ≤ edgeWt L y := by
  refine (inv_six_le hd).trans ?_
  unfold edgeWt
  rcases h with rfl | rfl
  · exact le_add_of_nonneg_right (lineWt_pos _).le
  · exact le_add_of_nonneg_left (lineWt_pos _).le

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-! ## 3. The clean density -/

lemma density_zero (φ : ℂ → ℝ) (z : ℂ) : F.density η 0 φ z =
    ((1 / Real.pi : ℝ) : ℂ) • (star (F.pairField η z) * F.pairField η z) := by
  unfold density
  rw [zero_div, zero_mul, Complex.ofReal_zero, zero_smul, add_zero]

lemma density_locBd (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (φ : ℂ → ℝ) (z : ℂ),
    (F.roof hη).LocBd z D c (F.density η 0 φ z) := by
  obtain ⟨c, hc, h1⟩ := F.locBd_field_conc hη D
  obtain ⟨C₁, hC₁, k1⟩ := conc_magTrans 1 (D + 8)
  obtain ⟨C₀, hC₀, k0⟩ := conc_magTrans 0 (D + 8)
  set K := 3 * (c * C₁ * (c * C₀)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨(‖((1 / Real.pi : ℝ) : ℂ)‖ + 1) * (3 * (K * K)), by positivity, fun φ z => ?_⟩
  have h2 := (h1 z C₁ _ hC₁ (k1 z)).mul (h1 z C₀ _ hC₀ (k0 z))
  rw [F.density_zero]
  exact (h2.star.mul h2).smul _

include hη in
lemma density_neutral (φ : ℂ → ℝ) (z : ℂ) : F.IsNeutral (F.density η 0 φ z) := fun θ => by
  have h1 : F.gauge θ (F.pairField η z) = (Complex.exp (-(θ : ℂ) * Complex.I) *
      Complex.exp (-(θ : ℂ) * Complex.I)) • F.pairField η z := by
    unfold pairField
    rw [map_mul, F.gauge_field hη (isLLL_magTrans (isLLL_fockBargmann 1) z),
      F.gauge_field hη (isLLL_magTrans (isLLL_fockBargmann 0) z), smul_mul_smul_comm]
  have h2 := phase_mul θ
  rw [F.density_zero, map_smul, F.gauge_star_mul_self θ ?_ h1]
  rw [map_mul]
  linear_combination (conj (Complex.exp (-(θ : ℂ) * Complex.I)) * Complex.exp (-(θ : ℂ) * Complex.I)
    + 1) * h2

/-! ## 4. The current of the linear function -/

variable {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {W : ℝ → ℝ}
  (hW : HasMoments W)

/-- The clean current of the linear function `x₂`, dressed with the disordered dynamics. -/
noncomputable def linCur (w : ℂ) : F.lllAlgebra η := F.dressL hη hlam hφ hW.integrable
  ⟨F.current η 0 φ (fun u => u.im) w, (F.current_mem hη 0 φ tame_im w).1⟩

lemma linCur_neutral (w : ℂ) : F.IsNeutral (F.linCur hη hlam hφ hW w : 𝔅) :=
  F.dressL_neutral hη hlam hφ hW.integrable (F.current_mem hη 0 φ tame_im w).2.1

lemma linCur_locBd : ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ,
    (F.roof hη).LocBd w 6 c (F.linCur hη hlam hφ hW w : 𝔅) := by
  obtain ⟨c, hc, h⟩ := F.current_locBd hη 6
  have h0 := F.dressConst_pos hη W 6
  refine ⟨F.dressConst hη W 6 * c, by positivity, fun w => ?_⟩
  refine F.dressL_locBd hη hlam hφ hW (by norm_num) ?_
  have h1 := h 0 φ (by norm_num) hφ _ tame_im w 0 le_rfl
    fun v hv => absurd hv (not_lt.mpr (norm_nonneg _))
  simpa using h1

lemma stronglyMeasurable_linCur : StronglyMeasurable (F.linCur hη hlam hφ hW) := by
  refine (F.dressL hη hlam hφ hW.integrable).continuous.comp_stronglyMeasurable ?_
  exact (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
    (F.stronglyMeasurable_current hη 0 hφ.1 (f := fun _ => fun u : ℂ => u.im)
      (Complex.measurable_im.comp measurable_snd) (fun _ => tame_im) measurable_id)

/-- **The commutators with the current of the linear function integrate to zero along a line.** -/
theorem integral_comm_linCur {A : F.lllAlgebra η} (hA : F.IsNeutral (A : 𝔅)) {z : ℂ} {K : ℝ}
    (hAz : (F.roof hη).LocBd z 6 K (A : 𝔅)) (y : ℝ) :
    ∫ x : ℝ, (A * F.linCur hη hlam hφ hW ⟨x, y⟩ - F.linCur hη hlam hφ hW ⟨x, y⟩ * A) = 0 := by
  set I := F.dressL hη hlam hφ hW.integrable with hI
  set Φ : F.lllAlgebra η →L[ℂ] F.lllAlgebra η :=
    (ContinuousLinearMap.mul ℂ (F.lllAlgebra η) A -
      (ContinuousLinearMap.mul ℂ (F.lllAlgebra η)).flip A) ∘L I with hΦ
  have hΦa : ∀ B, Φ B = A * I B - I B * A := fun _ => rfl
  set dn : ℝ → F.lllAlgebra η := fun x => ⟨F.density η 0 φ ⟨x, y⟩, F.density_mem 0 φ _⟩ with hdn
  set J : ℝ → F.lllAlgebra η := fun x =>
    ⟨F.current η 0 φ (fun u => u.im) ⟨x, y⟩, (F.current_mem hη 0 φ tame_im _).1⟩ with hJ
  -- the density has the current as its derivative
  have hder : ∀ x, HasDerivAt dn (-J x) x := fun x => by
    have h1 := F.hasDerivAt_density hη φ ⟨x, y⟩
    have h2 : HasDerivAt (fun s : ℝ => F.density η 0 φ ⟨s, y⟩)
        (-F.current η 0 φ (fun u => u.im) ⟨x, y⟩) x := by
      have h4 : HasDerivAt (fun t : ℝ => F.density η 0 φ (⟨x, y⟩ + (t : ℂ)))
          (-F.current η 0 φ (fun u => u.im) ⟨x, y⟩) (x - x) := by rwa [sub_self]
      have h5 := h4.comp_sub_const x x
      have h7 : ∀ s : ℝ, (⟨s, y⟩ : ℂ) = ⟨x, y⟩ + ((s - x : ℝ) : ℂ) := fun s => by
        apply Complex.ext <;> simp
      have h8 : (fun s : ℝ => F.density η 0 φ ⟨s, y⟩) =
          fun s : ℝ => F.density η 0 φ (⟨x, y⟩ + ((s - x : ℝ) : ℂ)) :=
        funext fun s => congrArg (F.density η 0 φ) (h7 s)
      rw [h8]
      exact h5
    obtain ⟨d, hd, hd'⟩ := hasDerivAt_subalgebra (f := dn) (isClosed_lllAlgebra F η) h2
    have h6 : d = -J x := Subtype.ext hd
    rwa [h6] at hd'
  have hderΦ : ∀ x, HasDerivAt (fun x => Φ (dn x)) (-Φ (J x)) x := fun x => by
    have h1 := (Φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (hder x)
    rw [ContinuousLinearMap.coe_restrictScalars', map_neg] at h1
    exact h1
  -- decay along the line
  have hdist : ∀ x : ℝ, ((1 + ‖z - ⟨x, y⟩‖) ^ 6)⁻¹ ≤ lineWt (x - z.re) := fun x => by
    refine (inv_six_le (norm_nonneg _)).trans ?_
    unfold lineWt
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    have := (abs_coord_le z ⟨x, y⟩).1
    rw [abs_sub_comm] at this
    linarith
  obtain ⟨c₁, hc₁, k1⟩ := F.linCur_locBd hη hlam hφ hW
  obtain ⟨c₂, hc₂, k2⟩ := F.density_locBd hη 6
  have hdc := F.dressConst_pos hη W 6
  have hK := hAz.pos
  have hb1 : ∀ x, ‖Φ (J x)‖ ≤ 32 * 4 ^ 6 * (K * c₁) * lineWt (x - z.re) := fun x =>
    (F.norm_comm_le_of_neutral hη 6 hAz (k1 ⟨x, y⟩) hA (F.linCur_neutral hη hlam hφ hW _)).trans
      (mul_le_mul_of_nonneg_left (hdist x) (by positivity))
  have hb2 : ∀ x, ‖Φ (dn x)‖ ≤ 32 * 4 ^ 6 * (K * (F.dressConst hη W 6 * c₂)) *
      lineWt (x - z.re) := fun x =>
    (F.norm_comm_le_of_neutral hη 6 hAz (F.dressL_locBd hη hlam hφ hW (by norm_num) (A := dn x)
      (k2 φ ⟨x, y⟩)) hA (F.dressL_neutral hη hlam hφ hW.integrable
        (F.density_neutral hη φ ⟨x, y⟩))).trans
      (mul_le_mul_of_nonneg_left (hdist x) (by positivity))
  have hline : Measurable fun x : ℝ => (⟨x, y⟩ : ℂ) :=
    Complex.measurableEquivRealProd.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hint : Integrable fun x => Φ (J x) := by
    refine ((integrable_lineWt.comp_sub_right z.re).const_mul _).mono' ?_ (.of_forall hb1)
    have h1 : StronglyMeasurable fun x : ℝ => F.linCur hη hlam hφ hW ⟨x, y⟩ :=
      (F.stronglyMeasurable_linCur hη hlam hφ hW).comp_measurable hline
    exact ((stronglyMeasurable_const.mul h1).sub (h1.mul stronglyMeasurable_const)).aestronglyMeasurable
  have hz : ∀ {l : Filter ℝ}, Tendsto (fun x => lineWt (x - z.re)) l (𝓝 0) →
      Tendsto (fun x => Φ (dn x)) l (𝓝 0) := fun h => by
    refine squeeze_zero_norm hb2 ?_
    simpa using h.const_mul (32 * 4 ^ 6 * (K * (F.dressConst hη W 6 * c₂)))
  have hfin := integral_of_hasDerivAt_of_tendsto hderΦ hint.neg (hz (tendsto_lineWt z.re).2)
    (hz (tendsto_lineWt z.re).1)
  rw [integral_neg, sub_self, neg_eq_zero] at hfin
  exact hfin

/-! ## 5. What is left near the lines and near the potential -/

omit [CStarAlgebra 𝔅] in
lemma _root_.LaughlinFQHE.Abstract.LatticeSystem.locBd_zero {𝔅 : Type*} [CStarAlgebra 𝔅]
    {ι I : Type*} [DecidableEq ι] (Λ : LatticeSystem ι I 𝔅) (p : ℂ) (D : ℕ) {C : ℝ} (hC : 0 < C) :
    Λ.LocBd p D C (0 : 𝔅) := by
  refine ⟨hC, by rw [norm_zero]; exact hC.le, fun r hr => ?_⟩
  refine (Λ.far_le_of_mem (zero_mem _)).trans ?_
  rw [sub_zero, norm_zero]
  positivity

/-- The current of the clamp without that of the linear function inside of the strip. -/
noncomputable def restCur (L : ℝ) (w : ℂ) : F.lllAlgebra η :=
  F.dcur hη hlam hφ hW (tame_clampIm L) w -
    if 0 < w.im ∧ w.im < L then F.linCur hη hlam hφ hW w else 0

lemma restCur_neutral (L : ℝ) (w : ℂ) : F.IsNeutral (F.restCur hη hlam hφ hW L w : 𝔅) := by
  have h1 := F.dcur_neutral hη hlam hφ hW (tame_clampIm L) w
  have h2 := F.linCur_neutral hη hlam hφ hW w
  unfold restCur
  split_ifs
  · exact fun θ => by
      change F.gauge θ ((F.dcur hη hlam hφ hW (tame_clampIm L) w : 𝔅) -
        (F.linCur hη hlam hφ hW w : 𝔅)) = _
      rw [map_sub, h1 θ, h2 θ]
      rfl
  · rw [sub_zero]
    exact h1

theorem restCur_locBd {R : ℝ} (hR : ∀ z, R < ‖z‖ → φ z = 0) : ∃ c : ℝ, 0 < c ∧
    ∀ L : ℝ, 0 ≤ L → ∀ w : ℂ, (F.roof hη).LocBd w 6 (c * edgeWt L w.im)
      (F.restCur hη hlam hφ hW L w : 𝔅) := by
  obtain ⟨c₁, hc₁, k1⟩ := F.current_locBd hη 6
  obtain ⟨c₂, hc₂, k2⟩ := F.dcur_locBd hη hW (D := 6) (by norm_num)
  have hdc := F.dressConst_pos hη W 6
  set c₃ := F.dressConst hη W 6 * (4 * c₁ * (1 + |R|) ^ 2 + c₁) with hc₃
  have hc₃0 : 0 < c₃ := by positivity
  refine ⟨c₃ + c₂, by positivity, fun L hL w => ?_⟩
  have hg := edgeWt_pos L w.im
  unfold restCur
  split_ifs with hw
  · -- inside of the strip
    set d := min w.im (L - w.im) with hd
    have hd0 : 0 ≤ d := le_min hw.1.le (by linarith [hw.2])
    have hE : (F.roof hη).LocBd w 6 (c₁ * edgeWt L w.im)
        (F.current η 0 φ (fun u => clampIm L u - u.im) w) := by
      refine (k1 0 φ (by norm_num) hφ _ (tame_clampIm_sub L) w d hd0 fun v hv => ?_).mono le_rfl
        (mul_le_mul_of_nonneg_left (inv_six_le_edgeWt hd0 ?_) hc₁.le)
      · have h1 := (abs_coord_le v w).2.trans_lt hv
        rw [abs_lt] at h1
        have h2 := min_le_left w.im (L - w.im)
        have h3 := min_le_right w.im (L - w.im)
        rw [clampIm_mid (w := v) (by linarith [h1.1]) (by linarith [h1.2]),
          clampIm_mid hw.1.le hw.2.le, sub_self, sub_self]
      · rcases min_choice w.im (L - w.im) with h | h
        · exact .inl (by rw [hd, h, abs_of_pos hw.1])
        · exact .inr (by rw [hd, h, abs_sub_comm, abs_of_pos (by linarith [hw.2])])
    have hP : (F.roof hη).LocBd w 6 (4 * c₁ * (1 + |R|) ^ 2 * edgeWt L w.im)
        (F.current η lam φ (clampIm L) w - F.current η 0 φ (clampIm L) w) := by
      rcases le_or_gt ‖w‖ R with h | h
      · have h1 : ∀ s : ℝ, |s| ≤ 1 → (F.roof hη).LocBd w 6 c₁ (F.current η s φ (clampIm L) w) :=
          fun s hs => by
            simpa using k1 s φ hs hφ _ (tame_clampIm L) w 0 le_rfl
              fun v hv => absurd hv (not_lt.mpr (norm_nonneg _))
        refine ((h1 lam hlam).sub (h1 0 (by norm_num))).mono le_rfl ?_
        have h2 : 1 ≤ (1 + |R|) ^ 2 * edgeWt L w.im := by
          have h3 : ((1 + |R|) ^ 2)⁻¹ ≤ edgeWt L w.im := by
            refine le_trans ?_ (le_add_of_nonneg_right (lineWt_pos _).le)
            refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
            linarith [Complex.abs_im_le_norm w, le_abs_self R]
          calc (1 : ℝ) = (1 + |R|) ^ 2 * ((1 + |R|) ^ 2)⁻¹ :=
                (mul_inv_cancel₀ (by positivity)).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        nlinarith
      · have h1 : F.current η lam φ (clampIm L) w = F.current η 0 φ (clampIm L) w := by
          unfold current
          rw [hR w h, mul_zero, mul_zero]
        rw [h1, sub_self]
        exact (F.roof hη).locBd_zero w 6 (by positivity)
    have hsum : F.current η lam φ (clampIm L) w - F.current η 0 φ (fun u => u.im) w =
        (F.current η lam φ (clampIm L) w - F.current η 0 φ (clampIm L) w) +
          F.current η 0 φ (fun u => clampIm L u - u.im) w := by
      rw [F.current_sub hη 0 φ (tame_clampIm L) tame_im w]
      abel
    have h1 := hP.add hE
    rw [← hsum] at h1
    have h2 := F.dressL_locBd hη hlam hφ hW (D := 6) (by norm_num) (A :=
      (⟨F.current η lam φ (clampIm L) w, (F.current_mem hη lam φ (tame_clampIm L) w).1⟩ -
        ⟨F.current η 0 φ (fun u => u.im) w, (F.current_mem hη 0 φ tame_im w).1⟩ : F.lllAlgebra η)) h1
    rw [map_sub] at h2
    refine h2.mono le_rfl ?_
    have h3 : 0 ≤ c₂ * edgeWt L w.im := by positivity
    calc _ = c₃ * edgeWt L w.im := by rw [hc₃]; ring
      _ ≤ _ := by linarith
  · -- outside of the strip
    rw [sub_zero]
    have h0 : 0 ≤ c₃ * edgeWt L w.im := by positivity
    rcases le_or_gt w.im 0 with h | h
    · refine (k2 hlam hφ (tame_clampIm L) w |w.im| (abs_nonneg _) fun v hv => ?_).mono le_rfl
        ((mul_le_mul_of_nonneg_left (inv_six_le_edgeWt (abs_nonneg _) (.inl rfl)) hc₂.le).trans
          (by linarith))
      have h1 := (abs_coord_le v w).2.trans_lt hv
      rw [abs_of_nonpos h, abs_lt] at h1
      rw [clampIm_low hL h, clampIm_low hL (by linarith [h1.2])]
    · have hw' : L ≤ w.im := not_lt.mp fun h2 => hw ⟨h, h2⟩
      refine (k2 hlam hφ (tame_clampIm L) w |w.im - L| (abs_nonneg _) fun v hv => ?_).mono le_rfl
        ((mul_le_mul_of_nonneg_left (inv_six_le_edgeWt (abs_nonneg _) (.inr rfl)) hc₂.le).trans
          (by linarith))
      have h1 := (abs_coord_le v w).2.trans_lt hv
      rw [abs_of_nonneg (sub_nonneg.mpr hw'), abs_lt] at h1
      rw [clampIm_high hw', clampIm_high (by linarith [h1.1])]

/-! ## 6. The average -/

/-- The average of the dressed currents of the half planes is the dressed current of the clamp. -/
lemma integral_dcur_cutIm {L : ℝ} (hL : 0 ≤ L) (w : ℂ) :
    IntegrableOn (fun b => F.dcur hη hlam hφ hW (unit_cutIm b).tame w) (Set.Ioc 0 L) ∧
    ∫ b in Set.Ioc 0 L, F.dcur hη hlam hφ hW (unit_cutIm b).tame w =
      F.dcur hη hlam hφ hW (tame_clampIm L) w := by
  obtain ⟨c, hc, k⟩ := F.current_locBd hη 4
  have hm : Measurable (Function.uncurry fun (b : ℝ) (u : ℂ) => cutIm b u) :=
    Measurable.ite (measurableSet_le measurable_fst (Complex.measurable_im.comp measurable_snd))
      measurable_const measurable_const
  have hi : IntegrableOn (fun b => (⟨F.current η lam φ (cutIm b) w,
      (F.current_mem hη lam φ (unit_cutIm b).tame w).1⟩ : F.lllAlgebra η)) (Set.Ioc 0 L) := by
    refine (integrable_const c).mono' ((Embedding.comp_stronglyMeasurable_iff
      Topology.IsEmbedding.subtypeVal).mp (F.stronglyMeasurable_current hη lam hφ.1
        (f := fun b => cutIm b) hm (fun b => (unit_cutIm b).tame)
          measurable_const)).aestronglyMeasurable (.of_forall fun b => ?_)
    have h1 := (k lam φ hlam hφ _ (unit_cutIm b).tame w 0 le_rfl
      fun v hv => absurd hv (not_lt.mpr (norm_nonneg _))).norm_le
    simpa using h1
  refine ⟨(F.dressL hη hlam hφ hW.integrable).integrable_comp hi, ?_⟩
  refine ((F.dressL hη hlam hφ hW.integrable).integral_comp_comm hi).trans (congrArg _ ?_)
  refine Subtype.ext ?_
  rw [coe_integral_lll, ← intervalIntegral.integral_of_le hL]
  exact F.integral_current_cutIm hη lam φ hL w

/-- The average of the double integrals is the double integral with the clamp. -/
lemma integral_cornerComm {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (F.cornerComm hη hlam hφ hW) (Set.Ioc 0 L) ∧
    ∫ b in Set.Ioc 0 L, F.cornerComm hη hlam hφ hW b =
      ∫ p, F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (tame_clampIm L) p := by
  obtain ⟨C, hC, h1⟩ := F.exists_majorant hη hW (a := 4) (M := 2 * L) (by norm_num) (by positivity)
  have hm : Measurable (Function.uncurry fun (a : ℝ × (ℂ × ℂ)) (u : ℂ) => cutIm a.1 u) :=
    Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst)
      (Complex.measurable_im.comp measurable_snd)) measurable_const measurable_const
  have m1 : StronglyMeasurable fun a : ℝ × (ℂ × ℂ) =>
      F.dcur hη hlam hφ hW (unit_cutRe 0).tame a.2.1 :=
    F.stronglyMeasurable_dcur hη hlam hφ hW (f := fun _ => cutRe 0)
      ((unit_cutRe 0).measurable.comp measurable_snd) (fun _ => (unit_cutRe 0).tame)
        (measurable_fst.comp measurable_snd)
  have m2 : StronglyMeasurable fun a : ℝ × (ℂ × ℂ) =>
      F.dcur hη hlam hφ hW (unit_cutIm a.1).tame a.2.2 :=
    F.stronglyMeasurable_dcur hη hlam hφ hW (f := fun a : ℝ × (ℂ × ℂ) => cutIm a.1) hm
      (fun a => (unit_cutIm a.1).tame) (measurable_snd.comp measurable_snd)
  have hint : Integrable (Function.uncurry fun (b : ℝ) (p : ℂ × ℂ) =>
      F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (unit_cutIm b).tame p)
        ((volume.restrict (Set.Ioc 0 L)).prod volume) := by
    refine ((integrable_majorant C).comp_snd (volume.restrict (Set.Ioc 0 L))).mono'
      ((m1.mul m2).sub (m2.mul m1)).aestronglyMeasurable ?_
    have h2 : ∀ᵐ a ∂((volume.restrict (Set.Ioc 0 L)).prod (volume : Measure (ℂ × ℂ))),
        a.1 ∈ Set.Ioc 0 L :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h2] with a ha
    refine (h1 hlam hφ (unit_cutRe 0).tame (unit_cutIm a.1).tame ((corner_cutIm a.1).mono le_rfl
      ?_)).1 a.2
    rw [abs_of_pos ha.1]
    linarith [ha.2]
  refine ⟨hint.integral_prod_left, (integral_integral_swap hint).trans
    (integral_congr_ae (.of_forall fun p => ?_))⟩
  obtain ⟨hi, he⟩ := F.integral_dcur_cutIm hη hlam hφ hW hL p.2
  set X := F.dcur hη hlam hφ hW (unit_cutRe 0).tame p.1 with hX
  have h3 := (ContinuousLinearMap.mul ℂ (F.lllAlgebra η) X).integral_comp_comm hi
  have h4 := ((ContinuousLinearMap.mul ℂ (F.lllAlgebra η)).flip X).integral_comp_comm hi
  have h5 := integral_sub ((ContinuousLinearMap.mul ℂ (F.lllAlgebra η) X).integrable_comp hi)
    (((ContinuousLinearMap.mul ℂ (F.lllAlgebra η)).flip X).integrable_comp hi)
  rw [h3, h4, he] at h5
  exact h5

/-- **The integrals over the position of the corner are bounded**, for a potential with bounded
support. -/
theorem exists_average_bound {R : ℝ} (hR : ∀ z, R < ‖z‖ → φ z = 0) : ∃ K : ℝ,
    ∀ L : ℝ, 0 ≤ L → ‖∫ b in Set.Ioc 0 L, F.cornerComm hη hlam hφ hW b‖ ≤ K := by
  obtain ⟨c₁, hc₁, k1⟩ := F.dcur_locBd hη hW (D := 6) (by norm_num)
  obtain ⟨c₂, hc₂, k2⟩ := F.restCur_locBd hη hlam hφ hW hR
  obtain ⟨c₃, hc₃, k3⟩ := F.linCur_locBd hη hlam hφ hW
  set X := F.dcur hη hlam hφ hW (unit_cutRe 0).tame with hX
  have hXn : ∀ z, F.IsNeutral (X z : 𝔅) := F.dcur_neutral hη hlam hφ hW (unit_cutRe 0).tame
  have hXl : ∀ z, (F.roof hη).LocBd z 6 (c₁ * ((1 + |z.re|) ^ 6)⁻¹) (X z : 𝔅) := fun z =>
    k1 hlam hφ (unit_cutRe 0).tame z |z.re| (abs_nonneg _) fun w hw => cutRe_near hw
  have hXm : StronglyMeasurable X := F.stronglyMeasurable_dcur hη hlam hφ hW (f := fun _ => cutRe 0)
    ((unit_cutRe 0).measurable.comp measurable_snd) (fun _ => (unit_cutRe 0).tame) measurable_id
  -- commutators with `X z`
  have hcomm : ∀ (z w : ℂ) (c g : ℝ) (Y : F.lllAlgebra η), 0 < c → 0 < g →
      (F.roof hη).LocBd w 6 (c * g) (Y : 𝔅) → F.IsNeutral (Y : 𝔅) → ‖X z * Y - Y * X z‖ ≤
        32 * 4 ^ 6 * (c₁ * c) * (lineWt w.re * g * ((1 + ‖z - w‖) ^ 4)⁻¹) :=
    fun z w c g Y hc hg hY hYn => by
      refine (F.norm_comm_le_of_neutral hη 6 (hXl z) hY (hXn z) hYn).trans ?_
      calc 32 * 4 ^ 6 * (c₁ * ((1 + |z.re|) ^ 6)⁻¹ * (c * g)) * ((1 + ‖z - w‖) ^ 6)⁻¹
          = 32 * 4 ^ 6 * (c₁ * c) * g * (((1 + |z.re|) ^ 6)⁻¹ * ((1 + ‖z - w‖) ^ 6)⁻¹) := by ring
        _ ≤ 32 * 4 ^ 6 * (c₁ * c) * g * (lineWt w.re * ((1 + ‖z - w‖) ^ 4)⁻¹) :=
            mul_le_mul_of_nonneg_left (weight_le z w) (by positivity)
        _ = _ := by ring
  set K₁ := 32 * 4 ^ 6 * (c₁ * c₂) with hK₁
  refine ⟨K₁ * ((∫ x, lineWt x) * (2 * ∫ x, lineWt x) * decayInt), fun L hL => ?_⟩
  obtain ⟨g1, g2⟩ := integral_pairWt L
  rw [(F.integral_cornerComm hη hlam hφ hW hL).2]
  -- the part of the linear function
  set S : Set (ℂ × ℂ) := {p | 0 < p.2.im ∧ p.2.im < L} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_snd)).inter
      (measurableSet_lt (Complex.measurable_im.comp measurable_snd) measurable_const)
  set J := F.linCur hη hlam hφ hW with hJ
  have hJm : StronglyMeasurable J := F.stronglyMeasurable_linCur hη hlam hφ hW
  set T : ℂ × ℂ → F.lllAlgebra η := S.indicator fun p => X p.1 * J p.2 - J p.2 * X p.1 with hT
  have hTi : Integrable T := by
    have m1 : StronglyMeasurable fun p : ℂ × ℂ => X p.1 := hXm.comp_measurable measurable_fst
    have m2 : StronglyMeasurable fun p : ℂ × ℂ => J p.2 := hJm.comp_measurable measurable_snd
    refine (g1.const_mul (32 * 4 ^ 6 * (c₁ * (c₃ * (1 + L) ^ 2)))).mono'
      (((m1.mul m2).sub (m2.mul m1)).indicator hSm).aestronglyMeasurable (.of_forall fun p => ?_)
    by_cases hp : p ∈ S
    · rw [hT, Set.indicator_of_mem hp]
      have hg := edgeWt_pos L p.2.im
      refine hcomm p.1 p.2 (c₃ * (1 + L) ^ 2) (edgeWt L p.2.im) (J p.2) (by positivity) hg
        ((k3 p.2).mono le_rfl ?_) (F.linCur_neutral hη hlam hφ hW p.2)
      have h3 : ((1 + L) ^ 2)⁻¹ ≤ edgeWt L p.2.im := by
        refine le_trans ?_ (le_add_of_nonneg_right (lineWt_pos _).le)
        refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
        rw [abs_of_pos hp.1]
        linarith [hp.2]
      calc c₃ = c₃ * (1 + L) ^ 2 * ((1 + L) ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    · rw [hT, Set.indicator_of_notMem hp, norm_zero]
      have := pairWt_nonneg L p
      positivity
  have hT0 : ∫ p, T p = 0 := by
    refine (integral_prod _ hTi).trans (integral_eq_zero_of_ae ?_)
    filter_upwards [hTi.prod_right_ae] with z hz
    refine integral_eq_zero_of_lines hz fun y => ?_
    by_cases hy : 0 < y ∧ y < L
    · have h1 : ∀ x : ℝ, T (z, ⟨x, y⟩) = X z * J ⟨x, y⟩ - J ⟨x, y⟩ * X z := fun x =>
        Set.indicator_of_mem (s := S) (a := (z, (⟨x, y⟩ : ℂ))) hy _
      simp only [h1]
      exact F.integral_comm_linCur hη hlam hφ hW (hXn z) (hXl z) y
    · have h1 : ∀ x : ℝ, T (z, ⟨x, y⟩) = 0 := fun x =>
        Set.indicator_of_notMem (s := S) (a := (z, (⟨x, y⟩ : ℂ))) hy _
      simp only [h1, integral_zero]
  -- the rest
  have hsplit : ∀ p, F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (tame_clampIm L) p =
      (X p.1 * F.restCur hη hlam hφ hW L p.2 - F.restCur hη hlam hφ hW L p.2 * X p.1) + T p :=
    fun p => by
      unfold dcomm restCur
      by_cases hp : p ∈ S
      · have hp' : 0 < p.2.im ∧ p.2.im < L := hp
        rw [hT, Set.indicator_of_mem hp, ite_eq_left hp', mul_sub, sub_mul]
        abel
      · have hp' : ¬ (0 < p.2.im ∧ p.2.im < L) := hp
        rw [hT, Set.indicator_of_notMem hp, ite_eq_right hp', sub_zero, add_zero]
  have hrest : ∀ p : ℂ × ℂ, ‖X p.1 * F.restCur hη hlam hφ hW L p.2 -
      F.restCur hη hlam hφ hW L p.2 * X p.1‖ ≤ K₁ * pairWt L p := fun p =>
    hcomm p.1 p.2 c₂ (edgeWt L p.2.im) _ hc₂ (edgeWt_pos _ _) (k2 L hL p.2)
      (F.restCur_neutral hη hlam hφ hW L p.2)
  have hri : Integrable fun p : ℂ × ℂ => X p.1 * F.restCur hη hlam hφ hW L p.2 -
      F.restCur hη hlam hφ hW L p.2 * X p.1 := by
    refine (g1.const_mul K₁).mono' ?_ (.of_forall hrest)
    have h1 := (F.stronglyMeasurable_dcomm hη hlam hφ hW (unit_cutRe 0).tame
      (tame_clampIm L)).aestronglyMeasurable (μ := volume)
    exact (h1.sub hTi.aestronglyMeasurable).congr (.of_forall fun p => by
      change F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (tame_clampIm L) p - T p = _
      rw [hsplit p, add_sub_cancel_right])
  simp only [hsplit]
  rw [integral_add hri hTi, hT0, add_zero]
  refine (norm_integral_le_of_norm_le (g1.const_mul K₁) (.of_forall hrest)).trans ?_
  rw [integral_const_mul, g2]

end SlotFermions

end LaughlinFQHE.Plane
