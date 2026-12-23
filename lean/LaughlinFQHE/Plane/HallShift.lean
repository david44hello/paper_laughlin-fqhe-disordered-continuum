/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Corner

/-!
# The position of the corner does not matter

Let `D(b) = ω(dΓ([Π χ₁ Π, Π χ₂^{(b)} Π])) - ω(∬ [dcur χ₁ z, dcur χ₂^{(b)} w])`. By (4.10) for the boxes
`B₁(L)` and `{|x₁| ≤ L, 0 ≤ x₂ < b}`, in the limit `L → ∞`, it is the same for every `b ≥ 0`. This holds for
every disorder potential.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract

lemma Corner.mono {a a' M M' : ℝ} {f g : ℂ → ℝ} (h : Corner a M f g) (ha : a ≤ a') (hM : M ≤ M') :
    Corner a' M' f g := fun z z' w w' h1 h2 => by
  have h3 : 0 ≤ ‖z' - z‖ + ‖w' - w‖ + ‖z - w‖ := by positivity
  linarith [h z z' w w' h1 h2, mul_le_mul_of_nonneg_right ha h3]

lemma unit_cutRe (a : ℝ) : IsUnitSymbol (cutRe a) where
  measurable := Measurable.ite (measurableSet_le measurable_const Complex.measurable_re)
    measurable_const measurable_const
  le_one z := by unfold cutRe; split_ifs <;> norm_num

lemma unit_cutIm (b : ℝ) : IsUnitSymbol (cutIm b) where
  measurable := Measurable.ite (measurableSet_le measurable_const Complex.measurable_im)
    measurable_const measurable_const
  le_one z := by unfold cutIm; split_ifs <;> norm_num

lemma unit_stripRe (R : ℝ) : IsUnitSymbol (stripRe R) where
  measurable := Measurable.ite (measurableSet_le (Complex.measurable_re.abs) measurable_const)
    measurable_const measurable_const
  le_one z := by unfold stripRe; split_ifs <;> norm_num

lemma unit_boxOne (M : ℝ) : IsUnitSymbol (boxOne M) where
  measurable := by
    refine Measurable.ite (((measurableSet_le measurable_const Complex.measurable_re).inter
      (measurableSet_le Complex.measurable_re measurable_const)).inter
        (measurableSet_le Complex.measurable_im.abs measurable_const)) measurable_const
          measurable_const
  le_one z := by unfold boxOne; split_ifs <;> norm_num

lemma unit_stripIm {b : ℝ} (hb : 0 ≤ b) : IsUnitSymbol (stripIm b) where
  measurable := (unit_cutIm 0).measurable.sub (unit_cutIm b).measurable
  le_one z := by rw [stripIm_eq b z hb]; split_ifs <;> norm_num

lemma unit_boxTwo (L : ℝ) {b : ℝ} (hb : 0 ≤ b) : IsUnitSymbol (boxTwo L b) where
  measurable := (unit_stripRe L).measurable.mul (unit_stripIm hb).measurable
  le_one z := by rw [boxTwo_eq L b z hb]; split_ifs <;> norm_num

lemma boxOne_support {M : ℝ} {z : ℂ} (hz : 4 * M < ‖z‖) : boxOne M z = 0 := by
  unfold boxOne
  refine ite_eq_right fun h => ?_
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg h.1.1] at h1
  linarith [h.1.2, h.2]

lemma boxTwo_support {L b : ℝ} (hb : 0 ≤ b) (hL : b ≤ L) {z : ℂ} (hz : 4 * L < ‖z‖) :
    boxTwo L b z = 0 := by
  rw [boxTwo_eq L b z hb]
  refine ite_eq_right fun h => ?_
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg h.2.1] at h1
  linarith [h.1, h.2.2]

lemma tendsto_boxOne {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) (z : ℂ) :
    Tendsto (fun n => boxOne (M n) z) atTop (𝓝 (cutRe 0 z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hM.eventually_ge_atTop ‖z‖] with n hn
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_im_le_norm z
  have h3 := norm_nonneg z
  have h4 := le_abs_self z.re
  unfold cutRe boxOne
  by_cases h : 0 ≤ z.re
  · rw [ite_eq_left h, ite_eq_left ⟨⟨h, by linarith⟩, by linarith⟩]
  · rw [ite_eq_right h, ite_eq_right fun h5 => h h5.1.1]

lemma tendsto_boxTwo {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (b : ℝ) (z : ℂ) :
    Tendsto (fun n => boxTwo (L n) b z) atTop (𝓝 (stripIm b z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hL.eventually_ge_atTop ‖z‖] with n hn
  unfold boxTwo stripRe
  rw [ite_eq_left ((Complex.abs_re_le_norm z).trans hn), one_mul]

lemma corner_cutIm (b : ℝ) : Corner 4 (2 * |b|) (cutRe 0) (cutIm b) :=
  corner_cutRe (abs_nonneg b) fun _ _ h => cutIm_change h

lemma corner_stripIm {b : ℝ} (hb : 0 ≤ b) : Corner 4 (2 * b) (cutRe 0) (stripIm b) :=
  corner_cutRe hb fun w w' h => by
    by_cases h1 : cutIm 0 w' = cutIm 0 w
    · have h2 : cutIm b w' ≠ cutIm b w := fun h3 => h (by unfold stripIm; rw [h1, h3])
      simpa [abs_of_nonneg hb] using cutIm_change h2
    · have h2 := cutIm_change h1
      rw [abs_zero] at h2
      linarith

lemma isCohOp_cut (b : ℝ) :
    IsCohOp (commOp (cutRe 0) (cutIm b)) (commOp (cutIm b) (cutRe 0)) :=
  isCohOp_commOp (unit_cutRe 0) (unit_cutIm b) (by norm_num) (by positivity) (corner_cutIm b)

lemma toeplitz_sub {f g : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) {u : ℂ → ℂ} (hu : MemLp u 2 volume) :
    toeplitz (fun v => f v - g v) u = fun w => toeplitz f u w - toeplitz g u w := by
  have h1 := bergProj_add_smul (hf.memLp hu) (hg.memLp hu) (-1)
  have h2 : (fun x => (f x : ℂ) * u x + -1 * ((g x : ℂ) * u x)) =
      fun x => ((f x - g x : ℝ) : ℂ) * u x := by
    funext x
    push_cast
    ring
  rw [h2] at h1
  unfold toeplitz
  rw [h1]
  funext w
  ring

lemma commOp_sub_right {f g h : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) (hh : IsUnitSymbol h) {u : ℂ → ℂ}
    (hu : IsLLL u) : commOp f (fun v => g v - h v) u = fun w => commOp f g u w - commOp f h u w := by
  have h1 := toeplitz_sub hg hh hu.2
  have h2 := toeplitz_sub hg hh ((isLLLOp_toeplitz hf).lll u hu).2
  have h3 := toeplitz_add_smul hf ((isLLLOp_toeplitz hg).lll u hu).2
    ((isLLLOp_toeplitz hh).lll u hu).2 (-1)
  have h4 : (fun w => toeplitz g u w - toeplitz h u w) =
      fun w => toeplitz g u w + -1 * toeplitz h u w := by
    funext w
    ring
  funext w
  unfold commOp
  rw [h1, h2, h4, h3]
  ring

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {W : ℝ → ℝ}
  (hW : HasMoments W)

include hη in
/-- `dΓ` is additive on operators that are given by coherent rows. -/
lemma secondQuant_sub {A A' B B' C C' : (ℂ → ℂ) → ℂ → ℂ} (hA : IsCohOp A A') (hB : IsCohOp B B')
    (hC : IsCohOp C C') (h : ∀ u, IsLLL u → C u = fun w => A u w - B u w) :
    F.secondQuant η C = F.secondQuant η A - F.secondQuant η B := by
  refine (F.hasSum_rows hη hC).unique (((F.hasSum_rows hη hA).sub (F.hasSum_rows hη hB)).congr_fun ?_)
  intro j
  have hj := isLLL_fockBargmann j
  rw [h _ hj, F.field_sub hη (hA.lll _ hj) (hB.lll _ hj), star_sub, sub_mul]

/-- `dΓ` of the corner commutator with the corner at `(0, b)`, as an element of `A_LLL`. -/
noncomputable def cornerCharge (b : ℝ) : F.lllAlgebra η :=
  ⟨F.secondQuant η (commOp (cutRe 0) (cutIm b)), F.secondQuant_mem hη (isCohOp_cut b)⟩

/-- The double integral of the dressed currents with the corner at `(0, b)`. -/
noncomputable def cornerComm (b : ℝ) : F.lllAlgebra η :=
  ∫ p, F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (unit_cutIm b).tame p

lemma integrable_cut (b : ℝ) :
    Integrable (F.dcomm hη hlam hφ hW (unit_cutRe 0).tame (unit_cutIm b).tame) := by
  obtain ⟨C, _, h1⟩ := F.exists_majorant hη hW (a := 4) (M := 2 * |b|) (by norm_num) (by positivity)
  exact (h1 hlam hφ (unit_cutRe 0).tame (unit_cutIm b).tame (corner_cutIm b)).2

/-- **The position of the corner does not matter.** -/
theorem corner_shift {NStar : ℕ} {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hω : F.IsGroundLimit η NStar lam φ ω) {Fil : ℝ → ℝ} (hF : IsFilter (1 / 50) Fil W) {b : ℝ}
    (hb : 0 ≤ b) :
    ω (F.cornerCharge hη b) - ω (F.cornerComm hη hlam hφ hF.moments b) =
      ω (F.cornerCharge hη 0) - ω (F.cornerComm hη hlam hφ hF.moments 0) := by
  have hL : Tendsto (fun n : ℕ => (n : ℝ) + b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hbn : ∀ n : ℕ, b ≤ (n : ℝ) + b := fun n => by linarith [n.cast_nonneg (α := ℝ)]
  have h0 : Corner 20 (4 * b) (cutRe 0) (stripIm b) :=
    (corner_stripIm hb).mono (by norm_num) (by linarith)
  have h1 := F.corner_identity hη hlam hφ hω hF (f := fun n : ℕ => boxOne ((n : ℝ) + b))
    (g := fun n : ℕ => boxTwo ((n : ℝ) + b) b) (R := fun n : ℕ => 4 * ((n : ℝ) + b))
    (fun n => unit_boxOne _) (fun n => unit_boxTwo _ hb) (unit_cutRe 0) (unit_stripIm hb)
    (fun n z hz => boxOne_support hz) (fun n z hz => boxTwo_support hb (hbn n) hz)
    (by norm_num) (by positivity) (fun n => corner_boxes hb (hbn n)) h0
    (tendsto_boxOne hL) (tendsto_boxTwo hL b)
  have h2 : (⟨F.secondQuant η (commOp (cutRe 0) (stripIm b)), F.secondQuant_mem hη
      (isCohOp_commOp (unit_cutRe 0) (unit_stripIm hb) (by norm_num) (by positivity) h0)⟩ :
        F.lllAlgebra η) = F.cornerCharge hη 0 - F.cornerCharge hη b :=
    Subtype.ext (F.secondQuant_sub hη (isCohOp_cut 0) (isCohOp_cut b)
      (isCohOp_commOp (unit_cutRe 0) (unit_stripIm hb) (by norm_num) (by positivity) h0)
      fun u hu => commOp_sub_right (unit_cutRe 0) (unit_cutIm 0) (unit_cutIm b) hu)
  have h3 : ∫ p, F.dcomm hη hlam hφ hF.moments (unit_cutRe 0).tame (unit_stripIm hb).tame p =
      F.cornerComm hη hlam hφ hF.moments 0 - F.cornerComm hη hlam hφ hF.moments b := by
    unfold cornerComm
    rw [← integral_sub (F.integrable_cut hη hlam hφ hF.moments 0)
      (F.integrable_cut hη hlam hφ hF.moments b)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have h4 : F.dcur hη hlam hφ hF.moments (unit_stripIm hb).tame p.2 =
        F.dcur hη hlam hφ hF.moments (unit_cutIm 0).tame p.2 -
          F.dcur hη hlam hφ hF.moments (unit_cutIm b).tame p.2 :=
      F.dcur_sub hη hlam hφ hF.moments (unit_cutIm 0).tame (unit_cutIm b).tame
        (unit_stripIm hb).tame p.2
    unfold dcomm
    rw [h4, mul_sub, sub_mul]
    abel
  rw [h2, h3, map_sub, map_sub] at h1
  linear_combination h1

end SlotFermions

end LaughlinFQHE.Plane
