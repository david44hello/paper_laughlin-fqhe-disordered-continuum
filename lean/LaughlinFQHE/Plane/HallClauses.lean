/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.HallAverage
public import LaughlinFQHE.Plane.StarQuant
public import LaughlinFQHE.Defs.Model

/-!
# The Hall observable is well defined

The line integrals of the boundary currents converge, the double integral (4.7) of the commutators of
the dressed line currents converges in every seminorm and is the integral of the commutators of the
dressed current densities over `ℂ × ℂ` (`integral_dressComm`), and `Σ(λ, φ)` is neutral, Hermitian and
rapidly local (`hasHallObservable`).
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology ENNReal
open MeasureTheory Filter Abstract

/-! ## 1. Four real variables -/

/-- `((x₁, y₂), (x', y')) ↦ (x' + i y₂, x₁ + i y')`. -/
noncomputable def lineMap (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ × ℂ := (⟨e.2.1, e.1.2⟩, ⟨e.1.1, e.2.2⟩)

lemma measurePreserving_lineMap :
    MeasurePreserving lineMap ((volume.prod volume).prod (volume.prod volume)) volume := by
  have hid : MeasurePreserving (id : ℝ → ℝ) volume volume := MeasurePreserving.id _
  have hid2 : MeasurePreserving (id : ℝ × ℝ → ℝ × ℝ) (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.id _
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.prod volume)
    (volume.prod volume) := Measure.measurePreserving_swap
  have s1 := hsw.prod hid2
  have s2 := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have s3 := hid.prod ((measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure ℝ)).symm)
  have s4 := hid.prod (hsw.prod hid)
  have s5 := hid.prod (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure ℝ))
  have s6 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    ((volume : Measure ℝ).prod (volume : Measure ℝ))).symm
  have s7 := hsw.prod hid2
  have hc : MeasurePreserving Complex.measurableEquivRealProd.symm (volume.prod volume) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  exact (hc.prod hc).comp (s7.comp (s6.comp (s5.comp (s4.comp (s3.comp (s2.comp s1))))))

/-- The double integral of a commutator is the commutator of the integrals. -/
lemma integral_prod_comm' {E X Y : Type*} [CStarAlgebra E] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {k : X → E} {l : Y → E}
    (hk : Integrable k μ) (hl : Integrable l ν) :
    ∫ p : X × Y, (k p.1 * l p.2 - l p.2 * k p.1) ∂(μ.prod ν) =
      (∫ z, k z ∂μ) * (∫ w, l w ∂ν) - (∫ w, l w ∂ν) * ∫ z, k z ∂μ := by
  have h1 : Integrable (fun p : X × Y => k p.1 * l p.2) (μ.prod ν) :=
    (hk.norm.mul_prod hl.norm).mono' (hk.aestronglyMeasurable.comp_fst.mul
      hl.aestronglyMeasurable.comp_snd) (.of_forall fun p => norm_mul_le _ _)
  have h2 : Integrable (fun p : X × Y => l p.2 * k p.1) (μ.prod ν) :=
    (hk.norm.mul_prod hl.norm).mono' (hl.aestronglyMeasurable.comp_snd.mul
      hk.aestronglyMeasurable.comp_fst) (.of_forall fun p =>
        (norm_mul_le _ _).trans_eq (mul_comm _ _))
  rw [integral_sub h1 h2]
  congr 1
  · refine (integral_prod _ h1).trans ?_
    have h3 : ∀ z, ∫ w, k z * l w ∂ν = k z * ∫ w, l w ∂ν := fun z =>
      (ContinuousLinearMap.mul ℂ E (k z)).integral_comp_comm hl
    simp only [h3]
    exact ((ContinuousLinearMap.mul ℂ E).flip (∫ w, l w ∂ν)).integral_comp_comm hk
  · refine (integral_prod _ h2).trans ?_
    have h3 : ∀ z, ∫ w, l w * k z ∂ν = (∫ w, l w ∂ν) * k z := fun z =>
      ((ContinuousLinearMap.mul ℂ E).flip (k z)).integral_comp_comm hl
    simp only [h3]
    exact (ContinuousLinearMap.mul ℂ E (∫ w, l w ∂ν)).integral_comp_comm hk

/-- The weight of a pair of points, in the coordinates of the lines. -/
lemma lineMap_weight (p q : ℝ × ℝ) :
    ((1 + ‖(lineMap (p, q)).1‖ + ‖(lineMap (p, q)).2‖) ^ 8)⁻¹ ≤
      lineWt q.1 * lineWt q.2 * ((1 + ‖p‖) ^ 3)⁻¹ := by
  set s := 1 + ‖(lineMap (p, q)).1‖ + ‖(lineMap (p, q)).2‖ with hs
  have n1 := norm_nonneg (lineMap (p, q)).1
  have n2 := norm_nonneg (lineMap (p, q)).2
  have a1 : |q.1| ≤ ‖(lineMap (p, q)).1‖ := Complex.abs_re_le_norm (lineMap (p, q)).1
  have a2 : |p.2| ≤ ‖(lineMap (p, q)).1‖ := Complex.abs_im_le_norm (lineMap (p, q)).1
  have a3 : |p.1| ≤ ‖(lineMap (p, q)).2‖ := Complex.abs_re_le_norm (lineMap (p, q)).2
  have a4 : |q.2| ≤ ‖(lineMap (p, q)).2‖ := Complex.abs_im_le_norm (lineMap (p, q)).2
  have hp : ‖p‖ ≤ ‖(lineMap (p, q)).1‖ + ‖(lineMap (p, q)).2‖ := by
    rw [Prod.norm_def]
    exact max_le (by rw [Real.norm_eq_abs]; linarith) (by rw [Real.norm_eq_abs]; linarith)
  have hs1 : 1 ≤ s := by linarith
  unfold lineWt
  rw [← mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc (1 + |q.1|) ^ 2 * (1 + |q.2|) ^ 2 * (1 + ‖p‖) ^ 3 ≤ s ^ 2 * s ^ 2 * s ^ 3 := by
        gcongr <;> linarith
    _ = s ^ 7 := by ring
    _ ≤ s ^ 8 := pow_le_pow_right₀ hs1 (by norm_num)

lemma integrable_lineWt_mul (c : ℝ) :
    Integrable (fun q : ℝ × ℝ => lineWt q.1 * lineWt q.2 * c) (volume.prod volume) :=
  (integrable_lineWt.mul_prod integrable_lineWt).mul_const c

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {W : ℝ → ℝ}
  (hW : HasMoments W)

/-! ## 2. Locality of the commutators -/

/-- The commutators of a corner pair decay in every localization norm around the origin. -/
theorem dcomm_locBd (D : ℕ) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧
    ∀ {f g : ℂ → ℝ} (hf : Tame f) (hg : Tame g), Corner a M f g → ∀ p : ℂ × ℂ,
      (F.roof hη).LocBd 0 D (C * ((1 + ‖p.1‖ + ‖p.2‖) ^ 8)⁻¹)
        (F.dcomm hη hlam hφ hW hf hg p : 𝔅) := by
  obtain ⟨c, hc, h1⟩ := F.dcur_locBd hη hW (D := 2 * D + 1) (by omega)
  obtain ⟨C₁, hC₁, h2⟩ := F.norm_dcomm_le hη hW (D := 4 * D + 16) (by omega) ha hM
  refine ⟨Real.sqrt (C₁ * (12 * (c * c))), by positivity, fun {f g} hf hg hcor p => ?_⟩
  set s := 1 + ‖p.1‖ + ‖p.2‖ with hs
  have n1 := norm_nonneg p.1
  have n2 := norm_nonneg p.2
  have hs0 : 0 < s := by positivity
  have h3 : ∀ {k : ℂ → ℝ} (hk : Tame k) (z : ℂ), ‖z‖ ≤ ‖p.1‖ + ‖p.2‖ →
      (F.roof hη).LocBd 0 (2 * D) (c * s ^ (2 * D)) (F.dcur hη hlam hφ hW hk z : 𝔅) :=
    fun hk z hz => by
      have h4 := (h1 hlam hφ hk z 0 le_rfl fun v hv => absurd hv (not_lt.mpr (norm_nonneg _))).mono
        (D' := 2 * D) (by omega) le_rfl
      refine (h4.recenter 0).mono le_rfl ?_
      rw [add_zero, one_pow, inv_one, mul_one, sub_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hc.le
  have k1 := h3 hf p.1 (by linarith)
  have k2 := h3 hg p.2 (by linarith)
  have h5 : (F.roof hη).LocBd 0 (2 * D) (12 * (c * c) * s ^ (4 * D))
      (F.dcomm hη hlam hφ hW hf hg p : 𝔅) := by
    refine ((k1.mul k2).sub (k2.mul k1)).mono le_rfl (le_of_eq ?_)
    ring
  have h6 : ‖(F.dcomm hη hlam hφ hW hf hg p : 𝔅)‖ ≤ C₁ * (s ^ (4 * D + 16))⁻¹ :=
    h2 hlam hφ hf hg hcor p
  refine (LatticeSystem.LocBd.interpolate (by positivity) h6 h5).mono le_rfl ?_
  have h7 : C₁ * (s ^ (4 * D + 16))⁻¹ * (12 * (c * c) * s ^ (4 * D)) =
      C₁ * (12 * (c * c)) * ((s ^ 8)⁻¹) ^ 2 := by
    rw [pow_add]
    field_simp
  rw [h7, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-! ## 3. The line integrals -/

/-- The current density as an element of `A_LLL`. -/
noncomputable def lcur (lam : ℝ) (φ : ℂ → ℝ) {f : ℂ → ℝ} (hf : Tame f) (z : ℂ) : F.lllAlgebra η :=
  ⟨F.current η lam φ f z, (F.current_mem hη lam φ hf z).1⟩

include hlam hφ in
/-- The current is integrable along a curve on which the distance to the jump of the symbol grows. -/
lemma integrable_lcur {f : ℂ → ℝ} (hf : Tame f) {c : ℝ → ℂ} (hc : Measurable c)
    (h : ∀ x w, ‖w - c x‖ < |x| → f w = f (c x)) :
    Integrable fun x => F.lcur hη lam φ hf (c x) := by
  obtain ⟨C, hC, h1⟩ := F.current_locBd hη 2
  refine (integrable_lineWt.const_mul C).mono' ((Embedding.comp_stronglyMeasurable_iff
    Topology.IsEmbedding.subtypeVal).mp (F.stronglyMeasurable_current hη lam hφ.1 (f := fun _ => f)
      (hf.measurable.comp measurable_snd) (fun _ => hf) hc)).aestronglyMeasurable
    (.of_forall fun x => (h1 lam φ hlam hφ f hf (c x) |x| (abs_nonneg _) (h x)).norm_le)

lemma measurable_mk (b : ℝ) : Measurable (fun x : ℝ => (⟨x, b⟩ : ℂ)) ∧
    Measurable fun y : ℝ => (⟨b, y⟩ : ℂ) :=
  ⟨Complex.measurableEquivRealProd.symm.measurable.comp (measurable_id.prodMk measurable_const),
    Complex.measurableEquivRealProd.symm.measurable.comp (measurable_const.prodMk measurable_id)⟩

include hlam hφ in
lemma integrable_line_re (y : ℝ) :
    Integrable fun x : ℝ => F.lcur hη lam φ (unit_cutRe 0).tame ⟨x, y⟩ :=
  F.integrable_lcur hη hlam hφ (unit_cutRe 0).tame (measurable_mk y).1 fun _ _ hw => cutRe_near hw

include hlam hφ in
lemma integrable_line_im (x : ℝ) :
    Integrable fun y : ℝ => F.lcur hη lam φ (unit_cutIm 0).tame ⟨x, y⟩ :=
  F.integrable_lcur hη hlam hφ (unit_cutIm 0).tame (measurable_mk x).2 fun y w hw =>
    cutIm_near (by rwa [sub_zero])

/-- An integral over a curve in `A_LLL`, seen in `𝔅`. -/
lemma integrable_coe_lll {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : X → F.lllAlgebra η}
    (hk : Integrable k μ) : Integrable (fun x => (k x : 𝔅)) μ :=
  (Subalgebra.toSubmodule (F.lllAlgebra η).toSubalgebra).subtypeL.integrable_comp hk

lemma lineCurrentRe_eq (y : ℝ) : F.lineCurrentRe η lam φ y =
    ((∫ x : ℝ, F.lcur hη lam φ (unit_cutRe 0).tame ⟨x, y⟩ : F.lllAlgebra η) : 𝔅) :=
  (F.coe_integral_lll (η := η) (μ := volume)
    fun x : ℝ => F.lcur hη lam φ (unit_cutRe 0).tame ⟨x, y⟩).symm

lemma lineCurrentIm_eq (x : ℝ) : F.lineCurrentIm η lam φ x =
    ((∫ y : ℝ, F.lcur hη lam φ (unit_cutIm 0).tame ⟨x, y⟩ : F.lllAlgebra η) : 𝔅) :=
  (F.coe_integral_lll (η := η) (μ := volume)
    fun y : ℝ => F.lcur hη lam φ (unit_cutIm 0).tame ⟨x, y⟩).symm

/-- `[k₁(y₂), k₂(x₁)]` is the integral of the commutators of the dressed densities over the two lines. -/
lemma dressComm_eq (p : ℝ × ℝ) :
    F.dressComm η lam φ W (F.dynamics hη hlam hφ 0) p =
      ((∫ q : ℝ × ℝ, F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (unit_cutIm 0).tame
        (lineMap (p, q)) ∂(volume.prod volume) : F.lllAlgebra η) : 𝔅) := by
  have h1 := F.integrable_line_re hη hlam hφ p.2
  have h2 := F.integrable_line_im hη hlam hφ p.1
  set I := F.dressL hη hlam hφ hW.integrable with hI
  have h3 := integral_prod_comm' (I.integrable_comp h1) (I.integrable_comp h2)
  rw [I.integral_comp_comm h1, I.integral_comp_comm h2] at h3
  unfold dressComm
  rw [F.lineCurrentRe_eq hη, F.lineCurrentIm_eq hη, F.dress_eq hη hlam hφ hW.integrable,
    F.dress_eq hη hlam hφ hW.integrable]
  exact congrArg Subtype.val h3.symm

/-- The integrand of (4.7) in the four real variables is integrable. -/
lemma integrable_lineMap : Integrable (fun e => F.dcomm hη hlam hφ hW (unit_cutRe 0).tame
    (unit_cutIm 0).tame (lineMap e)) ((volume.prod volume).prod (volume.prod volume)) :=
  (measurePreserving_lineMap.integrable_comp (F.stronglyMeasurable_dcomm hη hlam hφ hW
    (unit_cutRe 0).tame (unit_cutIm 0).tame).aestronglyMeasurable).mpr
      (F.integrable_cut hη hlam hφ hW 0)

/-- **(4.7)** as an integral over pairs of points of the plane. -/
theorem integral_dressComm : Integrable (F.dressComm η lam φ W (F.dynamics hη hlam hφ 0)) ∧
    ∫ p, F.dressComm η lam φ W (F.dynamics hη hlam hφ 0) p = (F.cornerComm hη hlam hφ hW 0 : 𝔅) := by
  have h1 := F.integrable_lineMap hη hlam hφ hW
  have h2 : F.dressComm η lam φ W (F.dynamics hη hlam hφ 0) = fun p : ℝ × ℝ =>
      ((∫ q : ℝ × ℝ, F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (unit_cutIm 0).tame
        (lineMap (p, q)) ∂(volume.prod volume) : F.lllAlgebra η) : 𝔅) :=
    funext fun p => F.dressComm_eq hη hlam hφ hW p
  rw [h2]
  refine ⟨F.integrable_coe_lll h1.integral_prod_left, ?_⟩
  rw [← F.coe_integral_lll]
  refine congrArg Subtype.val ((integral_prod _ h1).symm.trans ?_)
  have h3 := integral_map (φ := lineMap) measurePreserving_lineMap.measurable.aemeasurable
    (μ := (volume.prod volume).prod (volume.prod volume))
    (f := F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (unit_cutIm 0).tame)
    (F.stronglyMeasurable_dcomm hη hlam hφ hW (unit_cutRe 0).tame
      (unit_cutIm 0).tame).aestronglyMeasurable
  rw [measurePreserving_lineMap.map_eq] at h3
  exact h3.symm

include hW in
/-- The commutators `[k₁(y₂), k₂(x₁)]` decay in every localization norm. -/
theorem dressComm_locBd (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ × ℝ,
    (F.roof hη).LocBd 0 D (C * ((1 + ‖p‖) ^ 3)⁻¹)
      (F.dressComm η lam φ W (F.dynamics hη hlam hφ 0) p) := by
  obtain ⟨C, hC, h1⟩ := F.dcomm_locBd hη hlam hφ hW D (a := 4) (M := 2 * |(0 : ℝ)|) (by norm_num)
    (by positivity)
  set c₀ := ∫ q : ℝ × ℝ, lineWt q.1 * lineWt q.2 ∂(volume.prod volume) with hc₀
  have hc₀0 : 0 ≤ c₀ := integral_nonneg fun q =>
    mul_nonneg (lineWt_pos _).le (lineWt_pos _).le
  refine ⟨C * (c₀ + 1), by positivity, fun p => ?_⟩
  have h2 : ∀ q : ℝ × ℝ, (F.roof hη).LocBd 0 D
      (C * (lineWt q.1 * lineWt q.2 * ((1 + ‖p‖) ^ 3)⁻¹))
      (F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (unit_cutIm 0).tame (lineMap (p, q)) : 𝔅) :=
    fun q => (h1 (unit_cutRe 0).tame (unit_cutIm 0).tame (corner_cutIm 0) (lineMap (p, q))).mono
      le_rfl (mul_le_mul_of_nonneg_left (lineMap_weight p q) hC.le)
  have h3 : Integrable (fun q : ℝ × ℝ => C * (lineWt q.1 * lineWt q.2 * ((1 + ‖p‖) ^ 3)⁻¹))
    (volume.prod volume) := (integrable_lineWt_mul _).const_mul C
  have hlm : Measurable fun q : ℝ × ℝ => lineMap (p, q) :=
    measurePreserving_lineMap.measurable.comp (measurable_const.prodMk measurable_id)
  have h4 : Integrable (fun q : ℝ × ℝ => F.dcomm hη hlam hφ hW (unit_cutRe 0).tame
      (unit_cutIm 0).tame (lineMap (p, q))) (volume.prod volume) :=
    h3.mono' ((F.stronglyMeasurable_dcomm hη hlam hφ hW (unit_cutRe 0).tame
      (unit_cutIm 0).tame).comp_measurable hlm).aestronglyMeasurable
        (.of_forall fun q => (h2 q).norm_le)
  rw [F.dressComm_eq hη hlam hφ hW p, F.coe_integral_lll]
  refine LatticeSystem.LocBd.integral_family (F.integrable_coe_lll h4) h3 (fun q => (h2 q).norm_le)
    (fun q r hr => (h2 q).far_le r hr) (by positivity) ?_
  rw [integral_const_mul, integral_mul_const, ← hc₀]
  have h5 : 0 < ((1 + ‖p‖) ^ 3)⁻¹ := by positivity
  nlinarith

/-! ## 4. The observable -/

include hη in
/-- The commutator of two Toeplitz operators changes its sign with the order. -/
lemma secondQuant_commOp_swap {f g : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g)
    (h : IsCohOp (commOp f g) (commOp g f)) (h' : IsCohOp (commOp g f) (commOp f g)) :
    F.secondQuant η (commOp g f) = -F.secondQuant η (commOp f g) := by
  refine (F.hasSum_rows hη h').unique (((F.hasSum_rows hη h).neg).congr_fun fun j => ?_)
  have hj := isLLL_fockBargmann j
  have h1 := (isLLLOp_toeplitz hf).lll _ ((isLLLOp_toeplitz hg).lll _ hj)
  have h2 := (isLLLOp_toeplitz hg).lll _ ((isLLLOp_toeplitz hf).lll _ hj)
  have h3 : F.field η (commOp g f (fockBargmann j)) = -F.field η (commOp f g (fockBargmann j)) := by
    have e1 := F.field_sub hη h1 h2
    have e2 := F.field_sub hη h2 h1
    calc _ = _ := e2
      _ = -(F.field η (toeplitz f (toeplitz g (fockBargmann j))) -
          F.field η (toeplitz g (toeplitz f (fockBargmann j)))) := (neg_sub _ _).symm
      _ = _ := congrArg _ e1.symm
  rw [h3, star_neg, neg_mul]

/-- The corner charge is anti-Hermitian. -/
lemma star_cornerCharge : star (F.cornerCharge hη 0) = -F.cornerCharge hη 0 := by
  have h' : IsCohOp (commOp (cutIm 0) (cutRe 0)) (commOp (cutRe 0) (cutIm 0)) :=
    isCohOp_commOp (unit_cutIm 0) (unit_cutRe 0) (a := 4) (M := 2 * |(0 : ℝ)|) (by norm_num)
      (by positivity) fun z z' w w' h1 h2 => by
        have h3 := corner_cutIm 0 w w' z z' h2 h1
        rw [norm_sub_rev w z] at h3
        linarith
  refine Subtype.ext ?_
  change star (F.secondQuant η (commOp (cutRe 0) (cutIm 0))) =
    -F.secondQuant η (commOp (cutRe 0) (cutIm 0))
  rw [F.star_secondQuant hη (isCohOp_cut 0) h',
    F.secondQuant_commOp_swap hη (unit_cutRe 0) (unit_cutIm 0) (isCohOp_cut 0) h']

lemma dcur_star {f : ℂ → ℝ} (hf : Tame f) (z : ℂ) :
    star (F.dcur hη hlam hφ hW hf z) = F.dcur hη hlam hφ hW hf z := by
  unfold dcur
  rw [← F.dressL_star]
  exact congrArg _ (Subtype.ext (F.current_mem hη lam φ hf z).2.2)

/-- The commutators of the dressed currents are anti-Hermitian. -/
lemma star_cornerComm : star (F.cornerComm hη hlam hφ hW 0) = -F.cornerComm hη hlam hφ hW 0 := by
  have h1 := (starL' ℝ : F.lllAlgebra η ≃L[ℝ] F.lllAlgebra η).toContinuousLinearMap.integral_comp_comm
    (F.integrable_cut hη hlam hφ hW 0)
  unfold cornerComm
  rw [← integral_neg]
  refine h1.symm.trans (integral_congr_ae (.of_forall fun p => ?_))
  change star (F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (unit_cutIm 0).tame p) = _
  unfold dcomm
  rw [star_sub, star_mul, star_mul, F.dcur_star, F.dcur_star]
  exact (neg_sub _ _).symm

/-- The Hall observable `Σ(λ, φ)` as an element of `A_LLL`. -/
noncomputable def hallObs : F.lllAlgebra η := (2 * Real.pi * Complex.I : ℂ) •
  (F.cornerCharge hη 0 - F.cornerComm hη hlam hφ hW 0)

lemma cornerCharge_neutral (b : ℝ) : F.IsNeutral (F.cornerCharge hη b : 𝔅) :=
  F.secondQuant_neutral hη (isCohOp_cut b)

lemma cornerComm_neutral : F.IsNeutral (F.cornerComm hη hlam hφ hW 0 : 𝔅) :=
  F.integral_neutral (F.integrable_cut hη hlam hφ hW 0) fun p θ => by
    have h1 := F.dcur_neutral hη hlam hφ hW (unit_cutRe 0).tame p.1 θ
    have h2 := F.dcur_neutral hη hlam hφ hW (unit_cutIm 0).tame p.2 θ
    change F.gauge θ ((F.dcur hη hlam hφ hW (unit_cutRe 0).tame p.1 : 𝔅) *
      (F.dcur hη hlam hφ hW (unit_cutIm 0).tame p.2 : 𝔅) -
        (F.dcur hη hlam hφ hW (unit_cutIm 0).tame p.2 : 𝔅) *
          (F.dcur hη hlam hφ hW (unit_cutRe 0).tame p.1 : 𝔅)) = _
    rw [map_sub, map_mul, map_mul, h1, h2]
    rfl

lemma cornerComm_locBd (D : ℕ) : ∃ C, (F.roof hη).LocBd 0 D C (F.cornerComm hη hlam hφ hW 0 : 𝔅) := by
  obtain ⟨C, hC, h1⟩ := F.dcomm_locBd hη hlam hφ hW D (a := 4) (M := 2 * |(0 : ℝ)|) (by norm_num)
    (by positivity)
  have h2 : ∀ p : ℂ × ℂ, (F.roof hη).LocBd 0 D
      (C * (((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹))
      (F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (unit_cutIm 0).tame p : 𝔅) := fun p =>
    (h1 (unit_cutRe 0).tame (unit_cutIm 0).tame (corner_cutIm 0) p).mono le_rfl
      (mul_le_mul_of_nonneg_left (majorant_le p) hC.le)
  have h3 : 0 ≤ ∫ p : ℂ × ℂ, C * (((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹) :=
    integral_nonneg fun p => by positivity
  refine ⟨(∫ p : ℂ × ℂ, C * (((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹)) + 1, ?_⟩
  unfold cornerComm
  rw [F.coe_integral_lll]
  exact LatticeSystem.LocBd.integral_family (F.integrable_coe_lll (F.integrable_cut hη hlam hφ hW 0))
    (integrable_majorant C) (fun p => (h2 p).norm_le) (fun p r hr => (h2 p).far_le r hr)
    (by positivity) (le_add_of_nonneg_right zero_le_one)

/-- **Theorem 1.2 (1), first part.** -/
theorem hasHallObservable : F.HasHallObservable η lam φ W (F.dynamics hη hlam hφ 0)
    (F.hallObs hη hlam hφ hW) where
  line_re y := ⟨F.integrable_coe_lll (F.integrable_line_re hη hlam hφ y), by
    rw [F.lineCurrentRe_eq hη]; exact Subtype.property _⟩
  line_im x := ⟨F.integrable_coe_lll (F.integrable_line_im hη hlam hφ x), by
    rw [F.lineCurrentIm_eq hη]; exact Subtype.property _⟩
  integrable := (F.integral_dressComm hη hlam hφ hW).1
  converges l hl := by
    obtain ⟨D, hD⟩ := exists_nat_ge l
    obtain ⟨C, hC, h1⟩ := F.dressComm_locBd hη hlam hφ hW D
    refine ⟨2 * C, fun p => ?_⟩
    have h2 : (F.planeLattice hη hlam hφ).LocBd 0 D (C * ((1 + ‖p‖) ^ 3)⁻¹)
        (F.dressComm η lam φ W (F.dynamics hη hlam hφ 0) p) :=
      ⟨(h1 p).pos, (h1 p).norm_le, (h1 p).far_le⟩
    refine (F.locNorm_le_of_locBd hη hlam hφ h2 hD).trans (le_of_eq (congrArg _ ?_))
    have h3 : (1 + ‖p‖) ^ (-3 : ℝ) = ((1 + ‖p‖) ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [h3]
    ring
  trace_class := by
    rw [cornerOp_eq]
    exact rowSummable_cohOp hη F (isCohOp_cut 0)
  eq := by
    unfold hallObservable
    rw [(F.integral_dressComm hη hlam hφ hW).2, cornerOp_eq]
    rfl
  neutral θ := by
    have h1 := F.cornerCharge_neutral hη 0 θ
    have h2 := F.cornerComm_neutral hη hlam hφ hW θ
    change F.gauge θ ((2 * Real.pi * Complex.I : ℂ) • ((F.cornerCharge hη 0 : 𝔅) -
      (F.cornerComm hη hlam hφ hW 0 : 𝔅))) = _
    rw [map_smul, map_sub, h1, h2]
    rfl
  hermitian := by
    unfold hallObs
    rw [IsSelfAdjoint, star_smul, star_sub, F.star_cornerCharge hη, F.star_cornerComm hη hlam hφ hW]
    have h1 : star (2 * Real.pi * Complex.I : ℂ) = -(2 * Real.pi * Complex.I) := by
      rw [Complex.star_def, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    rw [h1, neg_smul, ← smul_neg]
    congr 1
    abel
  rapid := by
    refine (F.isRapid_iff hη hlam hφ).mpr ⟨Subtype.property _, fun D => ?_⟩
    obtain ⟨C₁, h1⟩ := F.locBd_secondQuant hη (isCohOp_cut 0) D
    obtain ⟨C₂, h2⟩ := F.cornerComm_locBd hη hlam hφ hW D
    have h3 := (LatticeSystem.LocBd.sub h1 h2).smul (2 * Real.pi * Complex.I : ℂ)
    exact ⟨_, h3.pos, h3.norm_le, h3.far_le⟩

end SlotFermions

end LaughlinFQHE.Plane
