/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.ContactOp
public import LaughlinFQHE.Plane.HallClauses
public import LaughlinFQHE.Plane.Response

/-!
# The limits of the linear response

`ω(Jc(R, M)) - ω([Y_M, Js_R])` converges for `M → ∞` and then `R → ∞`, and `2π` times the limit is the
expectation of the Hall observable (`hasLinearResponse`). The commutator with `Y_M = -i I(Q_{1,M})` is the
integral of the commutators of dressed currents over `w` in the strip `|w₁| ≤ R`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology InnerProductSpace
open MeasureTheory Filter Abstract

/-! ## 1. The contact operator -/

lemma Conc.mono {D D' : ℕ} {C C' : ℝ} {z : ℂ} {u : ℂ → ℂ} (h : Conc D C z u) (hC : 0 ≤ C)
    (hD : D' ≤ D) (hCC : C ≤ C') : Conc D' C' z u := fun w =>
  (h w).trans (mul_le_mul hCC (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by linarith [norm_nonneg (w - z)]) hD)) (by positivity) (hC.trans hCC))

lemma stripRe_near {R : ℝ} {z v : ℂ} (h : ‖v - z‖ < max (|z.re| - |R|) 0) : stripRe R v = 0 := by
  have h1 := norm_nonneg (v - z)
  rcases max_choice (|z.re| - |R|) 0 with h2 | h2
  · rw [h2] at h
    have h3 := (abs_coord_le v z).1
    have h4 := abs_sub_abs_le_abs_sub z.re v.re
    rw [abs_sub_comm] at h4
    unfold stripRe
    exact ite_eq_right (not_le.mpr (by linarith [le_abs_self R]))
  · rw [h2] at h
    linarith

/-- The contact operator is localized, uniformly in the first function, by the strip and the jump of
`χ₂`. -/
lemma contact_strip_decay (D : ℕ) (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℝ, IsUnitSymbol f → ∀ z : ℂ,
    Conc D (C * ((1 + ‖z‖) ^ D)⁻¹) z (contactGen f (cutIm 0) (stripRe R) (coherentState z)) := by
  obtain ⟨c, hc, h1⟩ := conc_contactGen D
  refine ⟨c * (1 + |R|) ^ D, by positivity, fun f hf z => ?_⟩
  set s := max (|z.re| - |R|) 0 with hs
  have hs0 : 0 ≤ s := le_max_right _ _
  have hs1 : |z.re| ≤ |R| + s := by linarith [le_max_left (|z.re| - |R|) 0]
  have h2 := h1 f (cutIm 0) (stripRe R) hf (unit_cutIm 0) (unit_stripRe R) z 0 |z.im| s le_rfl
    (abs_nonneg _) hs0 (fun v hv => absurd hv (not_lt.mpr (norm_nonneg _)))
    (fun v hv => cutIm_near (by rwa [sub_zero])) fun v hv => stripRe_near hv
  refine h2.mono (by positivity) le_rfl ?_
  have hR := abs_nonneg R
  have hi := abs_nonneg z.im
  have h3 : 1 + ‖z‖ ≤ (1 + |R|) * ((1 + |z.im|) * (1 + s)) := by
    have h4 := Complex.norm_le_abs_re_add_abs_im z
    have h5 : 0 ≤ |R| * |z.im| := by positivity
    have h6 : 0 ≤ |R| * s := by positivity
    have h7 : 0 ≤ |z.im| * s := by positivity
    have h8 : 0 ≤ |R| * (|z.im| * s) := by positivity
    nlinarith
  have h4 := inv_pow_le_of_le_mul (by positivity) (by positivity) h3 D
  rw [mul_pow, mul_inv] at h4
  calc c * (((1 + 0) ^ D)⁻¹ * ((1 + |z.im|) ^ D)⁻¹ * ((1 + s) ^ D)⁻¹)
      = c * (((1 + |z.im|) ^ D)⁻¹ * ((1 + s) ^ D)⁻¹) := by rw [add_zero, one_pow, inv_one, one_mul]
    _ ≤ c * ((1 + |R|) ^ D * ((1 + ‖z‖) ^ D)⁻¹) := mul_le_mul_of_nonneg_left h4 hc.le
    _ = _ := by ring

/-- At the corner the contact operator is localized without the help of the strip. -/
lemma contact_corner_decay (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ e : ℂ → ℝ, IsUnitSymbol e → ∀ z : ℂ,
    Conc D (C * ((1 + ‖z‖) ^ D)⁻¹) z (contactGen (cutRe 0) (cutIm 0) e (coherentState z)) := by
  obtain ⟨c, hc, h1⟩ := conc_contactGen D
  refine ⟨c, hc, fun e he z => ?_⟩
  have h2 := h1 (cutRe 0) (cutIm 0) e (unit_cutRe 0) (unit_cutIm 0) he z |z.re| |z.im| 0
    (abs_nonneg _) (abs_nonneg _) le_rfl (fun v hv => cutRe_near hv)
    (fun v hv => cutIm_near (by rwa [sub_zero])) fun v hv => absurd hv (not_lt.mpr (norm_nonneg _))
  refine h2.mono (by positivity) le_rfl (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [add_zero, one_pow, inv_one, mul_one, ← mul_inv, ← mul_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ D)
  have h4 := Complex.norm_le_abs_re_add_abs_im z
  nlinarith [mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im)]

lemma isCohOp_contact_strip {f : ℂ → ℝ} (hf : IsUnitSymbol f) (R : ℝ) :
    IsCohOp (contactGen f (cutIm 0) (stripRe R)) (contactGen (cutIm 0) f (stripRe R)) := by
  obtain ⟨K, h⟩ := isLLLOp_contactGen hf (unit_cutIm 0) (unit_stripRe R)
  exact ⟨h.lll, h.lll', h.adj, fun D => (contact_strip_decay D R).imp fun C hC => ⟨hC.1, hC.2 f hf⟩⟩

lemma isCohOp_contact_corner {e : ℂ → ℝ} (he : IsUnitSymbol e) :
    IsCohOp (contactGen (cutRe 0) (cutIm 0) e) (contactGen (cutIm 0) (cutRe 0) e) := by
  obtain ⟨K, h⟩ := isLLLOp_contactGen (unit_cutRe 0) (unit_cutIm 0) he
  exact ⟨h.lll, h.lll', h.adj, fun D => (contact_corner_decay D).imp fun C hC => ⟨hC.1, hC.2 e he⟩⟩

lemma unit_one : IsUnitSymbol fun _ => (1 : ℝ) := ⟨measurable_const, fun _ => by simp⟩

/-! ## 2. Strips -/

/-- The strip `-R < w₁ ≤ R`. -/
def strip (R : ℝ) : Set ℂ := {w | w.re ∈ Set.Ioc (-R) R}

lemma measurableSet_strip (R : ℝ) : MeasurableSet (strip R) := Complex.measurable_re measurableSet_Ioc

lemma strip_weight {R : ℝ} {w : ℂ} (hw : w ∈ strip R) : 1 + ‖w‖ ≤ (1 + |R|) * (1 + |w.im|) := by
  have h1 : |w.re| ≤ |R| := (abs_le.mpr ⟨hw.1.le, hw.2⟩).trans (le_abs_self R)
  have h2 := Complex.norm_le_abs_re_add_abs_im w
  nlinarith [mul_nonneg (abs_nonneg R) (abs_nonneg w.im)]

/-- An integral over the strip as an iterated integral. -/
lemma integral_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℂ → E} {R : ℝ}
    (hR : 0 ≤ R) (hG : IntegrableOn G (strip R)) :
    ∫ w in strip R, G w = ∫ x in (-R)..R, ∫ y : ℝ, G ⟨x, y⟩ := by
  have h3 := Complex.volume_preserving_equiv_real_prod.symm
  have hemb := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have h4 : (Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) ⁻¹' strip R =
      Set.Ioc (-R) R ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  have h5 := h3.setIntegral_preimage_emb hemb G (strip R)
  rw [h4] at h5
  have h6 : IntegrableOn (fun p : ℝ × ℝ => G ⟨p.1, p.2⟩) (Set.Ioc (-R) R ×ˢ (Set.univ : Set ℝ))
      (volume.prod volume) := by
    have h7 := (h3.integrableOn_comp_preimage hemb (f := G) (s := strip R)).mpr hG
    rw [h4] at h7
    exact h7
  rw [← h5, intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_prod (fun p : ℝ × ℝ => G ⟨p.1, p.2⟩) h6).trans ?_
  simp only [Measure.restrict_univ]

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-! ## 3. Limits of the contact current -/

include hη in
/-- The contact charge for `M → ∞`. -/
lemma tendsto_contact_box (R : ℝ) {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => F.secondQuant η (contactOp R (M n))) atTop
      (𝓝 (F.secondQuant η (contactGen (cutRe 0) (cutIm 0) (stripRe R)))) := by
  obtain ⟨C, hC, h1⟩ := contact_strip_decay 12 R
  refine F.tendsto_secondQuant hη (fun n => isCohOp_contact_strip (unit_boxOne (M n)) R)
    (isCohOp_contact_strip (unit_cutRe 0) R) hC (fun n z => ?_) fun z => ?_
  · refine (h1 _ (unit_boxOne (M n)) z).mono (by positivity) le_rfl (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by norm_num))
  · exact tendsto_field_contactGen F hη (fun n => unit_boxOne (M n)) (fun _ => unit_cutIm 0)
      (fun _ => unit_stripRe R) (unit_cutRe 0) (unit_cutIm 0) (unit_stripRe R) (tendsto_boxOne hM)
      (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) z

/-- The contact charge for `R → ∞` is the charge of the corner commutator. -/
lemma tendsto_contact_strip {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => F.secondQuant η (contactGen (cutRe 0) (cutIm 0) (stripRe (R n)))) atTop
      (𝓝 (F.cornerCharge hη 0 : 𝔅)) := by
  obtain ⟨C, hC, h1⟩ := contact_corner_decay 12
  have h2 : F.secondQuant η (contactGen (cutRe 0) (cutIm 0) fun _ => 1) =
      (F.cornerCharge hη 0 : 𝔅) :=
    tsum_congr fun j => by
      rw [contactGen_one (unit_cutRe 0) (unit_cutIm 0) (isLLL_fockBargmann j)]
  rw [← h2]
  refine F.tendsto_secondQuant hη (fun n => isCohOp_contact_corner (unit_stripRe (R n)))
    (isCohOp_contact_corner unit_one) hC (fun n z => ?_) fun z => ?_
  · refine (h1 _ (unit_stripRe (R n)) z).mono (by positivity) le_rfl
      (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by norm_num))
  · refine tendsto_field_contactGen F hη (fun _ => unit_cutRe 0) (fun _ => unit_cutIm 0)
      (fun n => unit_stripRe (R n)) (unit_cutRe 0) (unit_cutIm 0) unit_one
      (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) (fun w => ?_) z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR.eventually_ge_atTop |w.re|] with n hn
    exact (ite_eq_left hn).symm

/-! ## 4. The segment current -/

variable {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {W : ℝ → ℝ}
  (hW : HasMoments W)

include hlam hφ in
lemma lcur_im_bound : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ,
    ‖F.lcur hη lam φ (unit_cutIm 0).tame w‖ ≤ C * ((1 + |w.im|) ^ 4)⁻¹ := by
  obtain ⟨C, hC, h1⟩ := F.current_locBd hη 4
  exact ⟨C, hC, fun w => (h1 lam φ hlam hφ _ (unit_cutIm 0).tame w |w.im| (abs_nonneg _)
    fun v hv => cutIm_near (by rwa [sub_zero])).norm_le⟩

include hφ in
lemma stronglyMeasurable_lcur {f : ℂ → ℝ} (hf : Tame f) :
    StronglyMeasurable (F.lcur hη lam φ hf) :=
  (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
    (F.stronglyMeasurable_current hη lam hφ.1 (f := fun _ => f) (hf.measurable.comp measurable_snd)
      (fun _ => hf) measurable_id)

include hlam hφ in
/-- The current across `{x₂ = 0}` is integrable over a strip. -/
lemma integrable_lcur_strip (R : ℝ) :
    IntegrableOn (F.lcur hη lam φ (unit_cutIm 0).tame) (strip R) := by
  obtain ⟨C, hC, h1⟩ := F.lcur_im_bound hη hlam hφ
  refine ((integrable_decay_zero (C * (1 + |R|) ^ 4)).integrableOn (s := strip R)).mono'
    (F.stronglyMeasurable_lcur hη hφ (unit_cutIm 0).tame).aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_strip R)).mpr (.of_forall fun w hw => ?_)
  refine (h1 w).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (inv_pow_le_of_le_mul (by positivity) (by positivity) (strip_weight hw) 4) hC.le

/-- The line current across `{x₂ = 0}` as an element of `A_LLL`. -/
noncomputable def lineIm (lam : ℝ) (φ : ℂ → ℝ) (x : ℝ) : F.lllAlgebra η :=
  ∫ y : ℝ, F.lcur hη lam φ (unit_cutIm 0).tame ⟨x, y⟩

include hlam hφ in
lemma intervalIntegrable_lineIm (a b : ℝ) :
    IntervalIntegrable (F.lineIm hη lam φ) volume a b := by
  obtain ⟨C, hC, h1⟩ := F.lcur_im_bound hη hlam hφ
  have hm : StronglyMeasurable (F.lineIm hη lam φ) := by
    refine StronglyMeasurable.integral_prod_right (f := fun x y : ℝ =>
      F.lcur hη lam φ (unit_cutIm 0).tame ⟨x, y⟩) ?_
    exact (F.stronglyMeasurable_lcur hη hφ (unit_cutIm 0).tame).comp_measurable
      Complex.measurableEquivRealProd.symm.measurable
  have hb : ∀ x, ‖F.lineIm hη lam φ x‖ ≤ ∫ y, C * lineWt y := fun x =>
    norm_integral_le_of_norm_le (integrable_lineWt.const_mul C) (.of_forall fun y => (h1 ⟨x, y⟩).trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by norm_num))) hC.le))
  exact (intervalIntegrable_const (c := ∫ y, C * lineWt y)).mono_fun' hm.aestronglyMeasurable
    (.of_forall hb)

/-- The current through the segment, as an element of `A_LLL`. -/
noncomputable def segment (lam : ℝ) (φ : ℂ → ℝ) (R : ℝ) : F.lllAlgebra η :=
  ∫ x in (-R)..R, F.lineIm hη lam φ x

lemma coe_segment (R : ℝ) : (F.segment hη lam φ R : 𝔅) = F.segmentCurrent η lam φ R := by
  have h1 : F.lineCurrentIm η lam φ = fun x => (F.lineIm hη lam φ x : 𝔅) :=
    funext fun x => F.lineCurrentIm_eq hη x
  unfold segment segmentCurrent
  rw [h1]
  unfold intervalIntegral
  rw [← F.coe_integral_lll, ← F.coe_integral_lll]
  rfl

include hlam hφ in
lemma segment_neutral (R : ℝ) : F.IsNeutral (F.segment hη lam φ R : 𝔅) := by
  have h0 : ∀ x, F.IsNeutral (F.lineIm hη lam φ x : 𝔅) := fun x =>
    F.integral_neutral (F.integrable_line_im hη hlam hφ x)
      fun y => (F.current_mem hη lam φ (unit_cutIm 0).tame ⟨x, y⟩).2.1
  have h1 := F.integral_neutral (F.intervalIntegrable_lineIm hη hlam hφ (-R) R).1 h0
  have h2 := F.integral_neutral (F.intervalIntegrable_lineIm hη hlam hφ (-R) R).2 h0
  intro θ
  change F.gauge θ (((∫ x in Set.Ioc (-R) R, F.lineIm hη lam φ x : F.lllAlgebra η) : 𝔅) -
    ((∫ x in Set.Ioc R (-R), F.lineIm hη lam φ x : F.lllAlgebra η) : 𝔅)) = _
  rw [map_sub, h1 θ, h2 θ]
  rfl

/-- The dressed segment current is the integral of the dressed densities over the strip. -/
lemma dressL_segment {R : ℝ} (hR : 0 ≤ R) : IntegrableOn (F.dcur hη hlam hφ hW (unit_cutIm 0).tame)
      (strip R) ∧ F.dressL hη hlam hφ hW.integrable (F.segment hη lam φ R) =
    ∫ w in strip R, F.dcur hη hlam hφ hW (unit_cutIm 0).tame w := by
  have h1 := F.integrable_lcur_strip hη hlam hφ R
  have h2 := (F.dressL hη hlam hφ hW.integrable).integral_comp_comm h1
  rw [integral_strip hR h1] at h2
  exact ⟨(F.dressL hη hlam hφ hW.integrable).integrable_comp h1, h2.symm⟩

/-! ## 5. The commutator with the dressed box charge -/

/-- The pairs `(z, w)` with `w` in the strip. -/
def stripPairs (R : ℝ) : Set (ℂ × ℂ) := Set.univ ×ˢ strip R

include hlam hφ in
/-- A majorant over the strip that does not depend on the first symbol. -/
lemma exists_strip_majorant (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℝ} (hf : Tame f) (p : ℂ × ℂ),
    p ∈ stripPairs R → ‖F.dcomm hη hlam hφ hW hf (unit_cutIm 0).tame p‖ ≤
      C * (((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹) := by
  obtain ⟨c, hc, h1⟩ := F.dcur_locBd hη hW (D := 8) (by norm_num)
  refine ⟨32 * 4 ^ 8 * (c * c) * (1 + |R|) ^ 8, by positivity, fun {f} hf p hp => ?_⟩
  have hw := strip_weight hp.2
  have k1 := h1 hlam hφ hf p.1 0 le_rfl fun v hv => absurd hv (not_lt.mpr (norm_nonneg _))
  have k2 := h1 hlam hφ (unit_cutIm 0).tame p.2 |p.2.im| (abs_nonneg _)
    fun v hv => cutIm_near (by rwa [sub_zero])
  refine (F.norm_comm_le_of_neutral hη 8 k1 k2 (F.dcur_neutral hη hlam hφ hW hf p.1)
    (F.dcur_neutral hη hlam hφ hW (unit_cutIm 0).tame p.2)).trans ?_
  have n1 := norm_nonneg p.1
  have n2 := norm_nonneg p.2
  have n3 := norm_nonneg (p.1 - p.2)
  have h2 : 1 + ‖p.1‖ ≤ (1 + ‖p.2‖) * (1 + ‖p.1 - p.2‖) := by
    have h3 := norm_le_norm_add_norm_sub' p.1 p.2
    nlinarith [mul_nonneg n2 n3]
  have h4 : ((1 + |p.2.im|) ^ 8)⁻¹ * ((1 + ‖p.1 - p.2‖) ^ 8)⁻¹ ≤
      (1 + |R|) ^ 8 * (((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹) := by
    have h5 := inv_pow_le_of_le_mul (by positivity) (by positivity) hw 8
    have h6 : ((1 + ‖p.2‖) ^ 8)⁻¹ * ((1 + ‖p.1 - p.2‖) ^ 8)⁻¹ ≤
        ((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹ := by
      rw [← mul_inv, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      calc (1 + ‖p.1‖) ^ 4 * (1 + ‖p.2‖) ^ 4
          ≤ ((1 + ‖p.2‖) * (1 + ‖p.1 - p.2‖)) ^ 4 * (1 + ‖p.2‖) ^ 4 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 4) (by positivity)
        _ = (1 + ‖p.2‖) ^ 8 * (1 + ‖p.1 - p.2‖) ^ 4 := by ring
        _ ≤ (1 + ‖p.2‖) ^ 8 * (1 + ‖p.1 - p.2‖) ^ 8 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
    calc _ ≤ (1 + |R|) ^ 8 * ((1 + ‖p.2‖) ^ 8)⁻¹ * ((1 + ‖p.1 - p.2‖) ^ 8)⁻¹ :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (1 + |R|) ^ 8 * (((1 + ‖p.2‖) ^ 8)⁻¹ * ((1 + ‖p.1 - p.2‖) ^ 8)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  calc 32 * 4 ^ 8 * (c * ((1 + 0) ^ 8)⁻¹ * (c * ((1 + |p.2.im|) ^ 8)⁻¹)) *
        ((1 + ‖p.1 - p.2‖) ^ 8)⁻¹
      = 32 * 4 ^ 8 * (c * c) * (((1 + |p.2.im|) ^ 8)⁻¹ * ((1 + ‖p.1 - p.2‖) ^ 8)⁻¹) := by
        rw [add_zero, one_pow, inv_one]; ring
    _ ≤ 32 * 4 ^ 8 * (c * c) * ((1 + |R|) ^ 8 * (((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- The integral of the commutators over the strip, for the first symbol `f`. -/
noncomputable def stripComm {f : ℂ → ℝ} (hf : Tame f) (R : ℝ) : F.lllAlgebra η :=
  ∫ p in stripPairs R, F.dcomm hη hlam hφ hW hf (unit_cutIm 0).tame p

lemma measurableSet_stripPairs (R : ℝ) : MeasurableSet (stripPairs R) :=
  MeasurableSet.univ.prod (measurableSet_strip R)

/-- `M → ∞` in the strip. -/
lemma tendsto_stripComm_box (R : ℝ) {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => F.stripComm hη hlam hφ hW (unit_boxOne (M n)).tame R) atTop
      (𝓝 (F.stripComm hη hlam hφ hW (unit_cutRe 0).tame R)) := by
  obtain ⟨C, hC, h1⟩ := F.exists_strip_majorant hη hlam hφ hW R
  refine tendsto_integral_of_dominated_convergence _ (fun n => (F.stronglyMeasurable_dcomm hη hlam hφ
    hW (unit_boxOne (M n)).tame (unit_cutIm 0).tame).aestronglyMeasurable)
    (integrable_majorant C).integrableOn (fun n => ?_) (.of_forall fun p => ?_)
  · exact (ae_restrict_iff' (measurableSet_stripPairs R)).mpr
      (.of_forall fun p hp => h1 (unit_boxOne (M n)).tame p hp)
  · have k1 := F.tendsto_dcur hη hlam hφ hW (fun n => (unit_boxOne (M n)).tame) (unit_cutRe 0).tame
      (tendsto_boxOne hM) p.1
    exact (k1.mul_const _).sub (k1.const_mul _)

/-- `R → ∞`. -/
lemma tendsto_stripComm_strip {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => F.stripComm hη hlam hφ hW (unit_cutRe 0).tame (R n)) atTop
      (𝓝 (F.cornerComm hη hlam hφ hW 0)) := by
  have hi := F.integrable_cut hη hlam hφ hW 0
  unfold stripComm cornerComm
  simp only [← integral_indicator (measurableSet_stripPairs _)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (hi.aestronglyMeasurable.indicator (measurableSet_stripPairs (R n)))) hi.norm
    (fun n => .of_forall fun p => norm_indicator_le_norm_self _ _) (.of_forall fun p => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hR.eventually_gt_atTop |p.2.re|] with n hn
  rw [abs_lt] at hn
  exact (Set.indicator_of_mem (s := stripPairs (R n)) ⟨Set.mem_univ _, hn.1, hn.2.le⟩ _).symm

variable {NStar : ℕ} {ω : F.lllAlgebra η →L[ℂ] ℂ} (hω : F.IsGroundLimit η NStar lam φ ω)
  {Fil : ℝ → ℝ} (hF : IsFilter (1 / 50) Fil W)

/-- The charge of the box as an element of `A_LLL`. -/
noncomputable def boxCh (M : ℝ) : F.lllAlgebra η :=
  F.charge hη (unit_boxOne M) (R := 4 * M) fun _ hz => boxOne_support hz

include hω in
/-- `ω([Y_M, Js_R]) = i ω(∬_{|w₁| ≤ R} [dcur 1_{B₁(M)} z, dcur χ₂ w])`. -/
theorem response_commutator (M : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ω ((-Complex.I • F.dressL hη hlam hφ (HasMoments.integrable hF.moments) (F.boxCh hη M)) *
        F.segment hη lam φ R - F.segment hη lam φ R *
          (-Complex.I • F.dressL hη hlam hφ (HasMoments.integrable hF.moments) (F.boxCh hη M))) =
      Complex.I * ω (F.stripComm hη hlam hφ hF.moments (unit_boxOne M).tame R) := by
  have hm : HasMoments W := hF.moments
  set I := F.dressL hη hlam hφ (HasMoments.integrable hF.moments) with hI
  set Q := F.boxCh hη M with hQ
  set J := F.segment hη lam φ R with hJ
  have hQn : F.IsNeutral (Q : 𝔅) := F.secondQuant_neutral hη (isCohOp_toeplitz (unit_boxOne M)
    (R := 4 * M) fun _ hz => boxOne_support hz)
  have hJn : F.IsNeutral (J : 𝔅) := F.segment_neutral hη hlam hφ R
  obtain ⟨hi, hs⟩ := F.dressL_segment hη hlam hφ hm hR
  have hk := F.integrable_dcur hη hlam hφ hm (unit_boxOne M) (R := 4 * M) fun _ hz => boxOne_support hz
  obtain ⟨B, hB, hB'⟩ := F.exists_derivative_charge hη hlam hφ hm (unit_boxOne M) (R := 4 * M)
    fun _ hz => boxOne_support hz
  have h1 := F.filter_identity hη hlam hφ hω hF (A := I J) (F.dressL_neutral hη hlam hφ _ hJn) hQn hB
  have h2 := F.dress_antisymm hη hlam hφ hω hF hQn hJn
  have e1 : F.dressL hη hlam hφ (HasMoments.integrable hF.moments) B =
      ∫ z, F.dcur hη hlam hφ hm (unit_boxOne M).tame z := hB'
  rw [e1] at h1
  have e2 : I J = ∫ w in strip R, F.dcur hη hlam hφ hm (unit_cutIm 0).tame w := hs
  -- the double integral
  have h3 : F.stripComm hη hlam hφ hm (unit_boxOne M).tame R =
      (∫ z, F.dcur hη hlam hφ hm (unit_boxOne M).tame z) * I J -
        I J * ∫ z, F.dcur hη hlam hφ hm (unit_boxOne M).tame z := by
    rw [e2]
    refine Eq.trans ?_ (integral_prod_comm' (μ := volume) (ν := volume.restrict (strip R)) hk hi)
    unfold stripComm
    have h4 : (volume : Measure (ℂ × ℂ)).restrict (stripPairs R) =
        volume.prod (volume.restrict (strip R)) := by
      have h5 := Measure.prod_restrict (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
        Set.univ (strip R)
      rw [Measure.restrict_univ] at h5
      exact h5.symm
    rw [h4]
    rfl
  have h6 : ω (I Q * J - J * I Q) = -ω (Q * I J - I J * Q) := h2
  have h7 : ω (F.stripComm hη hlam hφ hm (unit_boxOne M).tame R) = ω (Q * I J - I J * Q) := by
    rw [h3, map_sub, map_sub, h1.1, h1.2]
    ring
  rw [h7, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, h6, smul_eq_mul]
  ring

/-! ## 6. Theorem 1.2 (1), second part -/

/-- The contact charge as an element of `A_LLL`. -/
noncomputable def contactCh {f : ℂ → ℝ} (hf : IsUnitSymbol f) (R : ℝ) : F.lllAlgebra η :=
  ⟨F.secondQuant η (contactGen f (cutIm 0) (stripRe R)),
    F.secondQuant_mem hη (isCohOp_contact_strip hf R)⟩

include hω hF in
/-- **Theorem 1.2 (1), second part: the linear response identity (4.11).** -/
theorem hasLinearResponse : F.HasLinearResponse η ω lam φ W (F.dynamics hη hlam hφ 0)
    (ω (F.hallObs hη hlam hφ hF.moments)) := by
  have hm : HasMoments W := hF.moments
  have hW1 : Integrable W := HasMoments.integrable hF.moments
  have hco : ∀ M, IsCohOp (toeplitz (boxOne M)) (toeplitz (boxOne M)) := fun M =>
    isCohOp_toeplitz (unit_boxOne M) (R := 4 * M) fun _ hz => boxOne_support hz
  have hcc : ∀ R M, IsCohOp (contactOp R M) (contactGen (cutIm 0) (boxOne M) (stripRe R)) :=
    fun R M => isCohOp_contact_strip (unit_boxOne M) R
  set Q : ℝ → F.neutralAlgebra η := fun M =>
    ⟨F.boxCharge η M, F.secondQuant_mem hη (hco M), F.secondQuant_neutral hη (hco M)⟩ with hQ
  set Js : ℝ → F.neutralAlgebra η := fun R =>
    ⟨F.segment hη lam φ R, Subtype.property _, F.segment_neutral hη hlam hφ R⟩ with hJs
  set Jc : ℝ → ℝ → F.neutralAlgebra η := fun R M => Complex.I •
    ⟨F.secondQuant η (contactOp R M), F.secondQuant_mem hη (hcc R M),
      F.secondQuant_neutral hη (hcc R M)⟩ with hJc
  set Y : ℝ → F.neutralAlgebra η := fun M => -Complex.I • F.dressN hη hlam hφ hW1 (Q M) with hY
  set L : ℝ → ℂ := fun R => (2 * Real.pi : ℂ) *
    (Complex.I * ω (F.contactCh hη (unit_cutRe 0) R) -
      Complex.I * ω (F.stripComm hη hlam hφ hm (unit_cutRe 0).tame R)) with hL
  -- the values
  have hval : ∀ R M, 0 ≤ R → F.restrictNeutral η ω (Jc R M) -
      F.restrictNeutral η ω (Y M * Js R - Js R * Y M) =
        Complex.I * ω (F.contactCh hη (unit_boxOne M) R) -
          Complex.I * ω (F.stripComm hη hlam hφ hm (unit_boxOne M).tame R) := fun R M hR => by
    have h1 : F.restrictNeutral η ω (Jc R M) = Complex.I * ω (F.contactCh hη (unit_boxOne M) R) := by
      rw [hJc, map_smul]
      rfl
    rw [h1]
    congr 1
    exact F.response_commutator hη hlam hφ hω hF M hR
  refine ⟨Q, Y, Js, Jc, F.neutralFlow hη hlam hφ, L, fun M => rowSummable_cohOp hη F (hco M),
    fun R M => rowSummable_cohOp hη F (hcc R M), fun R => ?_, fun _ => rfl, fun M => ?_,
    fun R => F.coe_segment hη R, fun R M => rfl, fun t A B hAB => ?_, ?_, fun R hR => ?_, ?_⟩
  · have h1 : F.lineCurrentIm η lam φ = fun x => (F.lineIm hη lam φ x : 𝔅) :=
      funext fun x => F.lineCurrentIm_eq hη x
    rw [h1]
    have h2 := F.intervalIntegrable_lineIm hη hlam hφ (-R) R
    exact ⟨F.integrable_coe_lll h2.1, F.integrable_coe_lll h2.2⟩
  · have h1 := F.dress_eq hη hlam hφ hW1 (F.boxCh hη M)
    exact congrArg (fun X : 𝔅 => -Complex.I • X) h1.symm
  · rw [F.dynamics_apply, ← hAB]
    exact congrArg ((F.planeLattice hη hlam hφ).flow t) (A.2.2 _).symm
  · intro H _ _ _ G
    obtain ⟨U, h1, h2, h3⟩ := F.exists_response hη hlam hφ hω hF H G
    refine ⟨U, h1, h2, fun R M _ _ => ?_⟩
    have hsa : IsSelfAdjoint (Q M) := Subtype.ext (F.star_secondQuant hη (hco M) (hco M))
    exact h3 (Q M) (Js R) (Jc R M) hsa
  · refine tendsto_of_seq_tendsto fun M hM => ?_
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    have h1 : Tendsto (fun n => F.contactCh hη (unit_boxOne (M n)) R) atTop
        (𝓝 (F.contactCh hη (unit_cutRe 0) R)) :=
      tendsto_subtype_rng.mpr (F.tendsto_contact_box hη R hM)
    have h2 := F.tendsto_stripComm_box hη hlam hφ hm R hM
    have h3 := ((((ω.continuous.tendsto _).comp h1).const_mul Complex.I).sub
      (((ω.continuous.tendsto _).comp h2).const_mul Complex.I)).const_mul (2 * Real.pi : ℂ)
    exact h3.congr fun n => by
      simp only [Function.comp_apply]
      rw [hval R (M n) hR0]
  · refine tendsto_of_seq_tendsto fun R hR => ?_
    have h1 : Tendsto (fun n => F.contactCh hη (unit_cutRe 0) (R n)) atTop
        (𝓝 (F.cornerCharge hη 0)) := tendsto_subtype_rng.mpr (F.tendsto_contact_strip hη hR)
    have h2 := F.tendsto_stripComm_strip hη hlam hφ hm hR
    have h3 := ((((ω.continuous.tendsto _).comp h1).const_mul Complex.I).sub
      (((ω.continuous.tendsto _).comp h2).const_mul Complex.I)).const_mul (2 * Real.pi : ℂ)
    have h4 : ω (F.hallObs hη hlam hφ hF.moments) = (2 * Real.pi : ℂ) *
        (Complex.I * ω (F.cornerCharge hη 0) - Complex.I * ω (F.cornerComm hη hlam hφ hm 0)) := by
      unfold hallObs
      rw [map_smul, map_sub, smul_eq_mul]
      ring
    rw [h4]
    exact h3

end SlotFermions

end LaughlinFQHE.Plane
