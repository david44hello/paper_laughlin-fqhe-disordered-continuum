/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CornerOps
public import LaughlinFQHE.Plane.Dressing

/-!
# Dressed currents and the corner identity

`dcur f z = I(j_z^f)` is the dressed current density. For a corner pair `f, g` the commutators
`[dcur f z, dcur g w]` are absolutely integrable over `ℂ × ℂ`, with a majorant that depends only on the
constants of the corner. For symbols of bounded support
`ω(∬ [dcur f z, dcur g w]) = ω(dΓ([Π f Π, Π g Π]))`, (4.10), and this passes to limits of symbols with a
common corner.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {W : ℝ → ℝ}
  (hW : HasMoments W) {f g : ℂ → ℝ}

/-! ## 1. Dressed currents -/

/-- The dressed current density `I(j_z^f)`. -/
noncomputable def dcur (hf : Tame f) (z : ℂ) : F.lllAlgebra η :=
  F.dressL hη hlam hφ hW.integrable ⟨F.current η lam φ f z, (F.current_mem hη lam φ hf z).1⟩

lemma dcur_neutral (hf : Tame f) (z : ℂ) : F.IsNeutral (F.dcur hη hlam hφ hW hf z : 𝔅) :=
  F.dressL_neutral hη hlam hφ hW.integrable (F.current_mem hη lam φ hf z).2.1

/-- Locality of the dressed currents, uniformly in `λ`, `φ` and the symbol. -/
theorem dcur_locBd {D : ℕ} (hD : 1 ≤ D) : ∃ c : ℝ, 0 < c ∧ ∀ {lam : ℝ} (hlam : |lam| ≤ 1)
    {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {f : ℂ → ℝ} (hf : Tame f) (z : ℂ) (d : ℝ), 0 ≤ d →
      (∀ w, ‖w - z‖ < d → f w = f z) →
        (F.roof hη).LocBd z D (c * ((1 + d) ^ D)⁻¹) (F.dcur hη hlam hφ hW hf z : 𝔅) := by
  obtain ⟨c, hc, h⟩ := F.current_locBd hη D
  have h0 := F.dressConst_pos hη W D
  refine ⟨F.dressConst hη W D * c, by positivity, fun hlam φ hφ f hf z d hd h1 => ?_⟩
  exact (F.dressL_locBd hη hlam hφ hW hD (h _ φ hlam hφ f hf z d hd h1)).mono le_rfl
    (le_of_eq (by ring))

/-- Measurability in the point and in a parameter of the symbol. -/
lemma stronglyMeasurable_dcur {α : Type*} [MeasurableSpace α] {f : α → ℂ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hf' : ∀ a, Tame (f a)) {z : α → ℂ}
    (hz : Measurable z) : StronglyMeasurable fun a => F.dcur hη hlam hφ hW (hf' a) (z a) := by
  refine (F.dressL hη hlam hφ hW.integrable).continuous.comp_stronglyMeasurable ?_
  exact (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
    (F.stronglyMeasurable_current hη lam hφ.1 hf hf' hz)

lemma tendsto_dcur {f : ℕ → ℂ → ℝ} (hf : ∀ n, Tame (f n)) (hg : Tame g)
    (h : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w))) (z : ℂ) :
    Tendsto (fun n => F.dcur hη hlam hφ hW (hf n) z) atTop (𝓝 (F.dcur hη hlam hφ hW hg z)) := by
  refine ((F.dressL hη hlam hφ hW.integrable).continuous.tendsto _).comp ?_
  exact tendsto_subtype_rng.mpr (F.tendsto_current hη lam φ hf hg h z)

lemma dcur_sub (hf : Tame f) (hg : Tame g) (hfg : Tame fun u => f u - g u) (z : ℂ) :
    F.dcur hη hlam hφ hW hfg z = F.dcur hη hlam hφ hW hf z - F.dcur hη hlam hφ hW hg z := by
  unfold dcur
  rw [← map_sub]
  exact congrArg _ (Subtype.ext (F.current_sub hη lam φ hf hg z))

/-! ## 2. The commutators of a corner pair -/

/-- The commutator `[dcur f z, dcur g w]` at `p = (z, w)`. -/
noncomputable def dcomm (hf : Tame f) (hg : Tame g) (p : ℂ × ℂ) : F.lllAlgebra η :=
  F.dcur hη hlam hφ hW hf p.1 * F.dcur hη hlam hφ hW hg p.2 -
    F.dcur hη hlam hφ hW hg p.2 * F.dcur hη hlam hφ hW hf p.1

/-- The commutators of a corner pair decay in `|z| + |w|`, uniformly. -/
theorem norm_dcomm_le {D : ℕ} (hD : 1 ≤ D) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)
      {f g : ℂ → ℝ} (hf : Tame f) (hg : Tame g), Corner a M f g → ∀ p : ℂ × ℂ,
        ‖F.dcomm hη hlam hφ hW hf hg p‖ ≤ C * ((1 + ‖p.1‖ + ‖p.2‖) ^ D)⁻¹ := by
  obtain ⟨c, hc, h1⟩ := F.dcur_locBd hη hW hD
  refine ⟨32 * 4 ^ D * (c * c) * (a + M + 1) ^ D, by positivity,
    fun {lam} hlam {φ} hφ {f g} hf hg h p => ?_⟩
  obtain ⟨d, e, hd, he, h2, h3, h4⟩ := h.exists_radii ha hM p.1 p.2
  have h5 := F.norm_comm_le_of_neutral hη D (h1 hlam hφ hf p.1 d hd h2) (h1 hlam hφ hg p.2 e he h3)
    (F.dcur_neutral hη hlam hφ hW hf p.1) (F.dcur_neutral hη hlam hφ hW hg p.2)
  refine h5.trans ?_
  have hz := norm_nonneg p.1
  have hw := norm_nonneg p.2
  have hzw := norm_nonneg (p.1 - p.2)
  have h6 := inv_pow_le_of_le_mul (by positivity) (by positivity) h4 D
  rw [mul_pow, mul_pow, mul_inv, mul_inv] at h6
  calc 32 * 4 ^ D * (c * ((1 + d) ^ D)⁻¹ * (c * ((1 + e) ^ D)⁻¹)) * ((1 + ‖p.1 - p.2‖) ^ D)⁻¹
      = 32 * 4 ^ D * (c * c) *
        (((1 + d) ^ D)⁻¹ * ((1 + e) ^ D)⁻¹ * ((1 + ‖p.1 - p.2‖) ^ D)⁻¹) := by ring
    _ ≤ 32 * 4 ^ D * (c * c) * ((a + M + 1) ^ D * ((1 + ‖p.1‖ + ‖p.2‖) ^ D)⁻¹) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

omit [CStarAlgebra 𝔅] in
/-- The majorant is integrable over `ℂ × ℂ`. -/
lemma integrable_majorant (C : ℝ) :
    Integrable fun p : ℂ × ℂ => C * (((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹) := by
  have h1 := integrable_decay_zero 1
  simp only [one_mul] at h1
  exact (h1.mul_prod h1).const_mul C

omit [CStarAlgebra 𝔅] in
lemma majorant_le (p : ℂ × ℂ) : ((1 + ‖p.1‖ + ‖p.2‖) ^ 8)⁻¹ ≤
    ((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹ := by
  have hz := norm_nonneg p.1
  have hw := norm_nonneg p.2
  rw [← mul_inv, ← mul_pow]
  refine inv_anti₀ (by positivity) ?_
  have h1 : (1 + ‖p.1‖) * (1 + ‖p.2‖) ≤ (1 + ‖p.1‖ + ‖p.2‖) ^ 2 := by nlinarith [mul_nonneg hz hw]
  calc ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ^ 4 ≤ ((1 + ‖p.1‖ + ‖p.2‖) ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
    _ = _ := by rw [← pow_mul]

lemma stronglyMeasurable_dcomm (hf : Tame f) (hg : Tame g) :
    StronglyMeasurable (F.dcomm hη hlam hφ hW hf hg) := by
  have h1 : StronglyMeasurable fun p : ℂ × ℂ => F.dcur hη hlam hφ hW hf p.1 :=
    F.stronglyMeasurable_dcur hη hlam hφ hW (f := fun _ => f)
      (hf.measurable.comp measurable_snd) (fun _ => hf) measurable_fst
  have h2 : StronglyMeasurable fun p : ℂ × ℂ => F.dcur hη hlam hφ hW hg p.2 :=
    F.stronglyMeasurable_dcur hη hlam hφ hW (f := fun _ => g)
      (hg.measurable.comp measurable_snd) (fun _ => hg) measurable_snd
  exact (h1.mul h2).sub (h2.mul h1)

/-- The commutators of a corner pair are absolutely integrable, uniformly. -/
theorem exists_majorant {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)
      {f g : ℂ → ℝ} (hf : Tame f) (hg : Tame g), Corner a M f g →
        (∀ p : ℂ × ℂ, ‖F.dcomm hη hlam hφ hW hf hg p‖ ≤
          C * (((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹)) ∧
        Integrable (F.dcomm hη hlam hφ hW hf hg) := by
  obtain ⟨C, hC, h1⟩ := F.norm_dcomm_le hη hW (D := 8) (by norm_num) ha hM
  refine ⟨C, hC, fun {lam} hlam {φ} hφ {f g} hf hg h => ?_⟩
  have h2 : ∀ p : ℂ × ℂ, ‖F.dcomm hη hlam hφ hW hf hg p‖ ≤
      C * (((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 4)⁻¹) := fun p =>
    (h1 hlam hφ hf hg h p).trans (mul_le_mul_of_nonneg_left (majorant_le p) hC.le)
  exact ⟨h2, (integrable_majorant C).mono'
    (F.stronglyMeasurable_dcomm hη hlam hφ hW hf hg).aestronglyMeasurable (.of_forall h2)⟩

/-- The double integral is continuous in the symbols along a common corner. -/
theorem tendsto_integral_dcomm {f g : ℕ → ℂ → ℝ} {f₀ g₀ : ℂ → ℝ} (hf : ∀ n, Tame (f n))
    (hg : ∀ n, Tame (g n)) (hf₀ : Tame f₀) (hg₀ : Tame g₀) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : ∀ n, Corner a M (f n) (g n))
    (hf' : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (f₀ w)))
    (hg' : ∀ w, Tendsto (fun n => g n w) atTop (𝓝 (g₀ w))) :
    Tendsto (fun n => ∫ p, F.dcomm hη hlam hφ hW (hf n) (hg n) p) atTop
      (𝓝 (∫ p, F.dcomm hη hlam hφ hW hf₀ hg₀ p)) := by
  obtain ⟨C, hC, h1⟩ := F.exists_majorant hη hW ha hM
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (F.stronglyMeasurable_dcomm hη hlam hφ hW (hf n) (hg n)).aestronglyMeasurable)
    (integrable_majorant C) (fun n => .of_forall (h1 hlam hφ (hf n) (hg n) (h n)).1)
    (.of_forall fun p => ?_)
  have k1 := F.tendsto_dcur hη hlam hφ hW hf hf₀ hf' p.1
  have k2 := F.tendsto_dcur hη hlam hφ hW hg hg₀ hg' p.2
  exact (k1.mul k2).sub (k2.mul k1)

/-! ## 3. Symbols of bounded support -/

include hη in
/-- For a symbol of bounded support the current is the commutator with the charge,
`j_z^f = i [h_z, dΓ(Π f Π)]`. -/
lemma current_eq_comm (hf : IsUnitSymbol f) {R : ℝ} (hR : ∀ z, R < ‖z‖ → f z = 0) (z : ℂ) :
    Complex.I • (F.density η lam φ z * F.secondQuant η (toeplitz f) -
      F.secondQuant η (toeplitz f) * F.density η lam φ z) = F.current η lam φ f z := by
  set Q := F.secondQuant η (toeplitz f) with hQ
  have hc := isCohOp_toeplitz hf hR
  have ho := isLLLOp_toeplitz hf
  -- the commutator with a field of `H_LLL`
  have h1 : ∀ {u : ℂ → ℂ}, IsLLL u → F.field η u * Q = Q * F.field η u +
      (F.field η (toeplitz (fun v => f v - f z) u) + (f z : ℂ) • F.field η u) := fun {u} hu => by
    have k1 := F.field_comm_secondQuant hη hc hu
    have k2 := F.field_sub_sum hη (isLLL_bergProj (hf.memLp_shift hu.2 z)) (χ := fun _ => u)
      (fun _ => hu) {0} fun _ => -(f z : ℂ)
    simp only [Finset.sum_singleton, neg_mul, sub_neg_eq_add, map_neg, Complex.conj_ofReal,
      neg_smul] at k2
    have k3 : F.field η (toeplitz f u) = F.field η (toeplitz (fun v => f v - f z) u) +
        (f z : ℂ) • F.field η u := by
      rw [toeplitz_split hf hu z]
      exact k2
    rw [← k3, ← k1]
    abel
  have h2 : ∀ {u : ℂ → ℂ}, IsLLL u → star (F.field η u) * Q = Q * star (F.field η u) -
      (star (F.field η (toeplitz (fun v => f v - f z) u)) + (f z : ℂ) • star (F.field η u)) :=
    fun {u} hu => by
      have k1 := F.secondQuant_comm_star hη hc ho hu
      have k3 : star (F.field η (toeplitz f u)) =
          star (F.field η (toeplitz (fun v => f v - f z) u)) + (f z : ℂ) • star (F.field η u) := by
        have k4 := h1 hu
        have k5 := F.field_comm_secondQuant hη hc hu
        have k6 : F.field η (toeplitz f u) = F.field η (toeplitz (fun v => f v - f z) u) +
            (f z : ℂ) • F.field η u := by
          rw [← k5, ← hQ, k4]
          abel
        rw [k6, star_add, star_smul, Complex.star_def, Complex.conj_ofReal]
      rw [← k3, ← k1]
      abel
  have hz := isLLL_coherentState z
  have h10 := isLLL_magTrans (isLLL_fockBargmann 1) z
  have h00 := isLLL_magTrans (isLLL_fockBargmann 0) z
  -- the commutator with a pair and with its adjoint
  have h3 : F.pairField η z * Q = Q * F.pairField η z +
      (F.pairFieldComm η (fun v => f v - f z) z + (2 * f z : ℂ) • F.pairField η z) := by
    unfold pairField pairFieldComm
    rw [mul_assoc, h1 h00, mul_add, ← mul_assoc, h1 h10, add_mul, add_mul, mul_add, mul_smul_comm,
      smul_mul_assoc, two_mul, add_smul, mul_assoc Q]
    abel
  have h4 : star (F.pairField η z) * Q = Q * star (F.pairField η z) -
      (star (F.pairFieldComm η (fun v => f v - f z) z) +
        (2 * f z : ℂ) • star (F.pairField η z)) := by
    unfold pairField pairFieldComm
    rw [star_add, star_mul, star_mul, star_mul, mul_assoc, h2 h10, mul_sub, ← mul_assoc, h2 h00,
      sub_mul, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, two_mul, add_smul, mul_assoc Q]
    abel
  have h5 : star (F.pairField η z) * F.pairField η z * Q -
      Q * (star (F.pairField η z) * F.pairField η z) =
        star (F.pairField η z) * F.pairFieldComm η (fun v => f v - f z) z -
          star (F.pairFieldComm η (fun v => f v - f z) z) * F.pairField η z := by
    rw [mul_assoc, h3, mul_add, ← mul_assoc, h4, sub_mul, add_mul, mul_add, mul_smul_comm,
      smul_mul_assoc, mul_assoc Q]
    abel
  have h6 : star (F.field η (coherentState z)) * F.field η (coherentState z) * Q -
      Q * (star (F.field η (coherentState z)) * F.field η (coherentState z)) =
        star (F.field η (coherentState z)) *
            F.field η (toeplitz (fun v => f v - f z) (coherentState z)) -
          star (F.field η (toeplitz (fun v => f v - f z) (coherentState z))) *
            F.field η (coherentState z) := by
    rw [mul_assoc, h1 hz, mul_add, ← mul_assoc, h2 hz, sub_mul, add_mul, mul_add, mul_smul_comm,
      smul_mul_assoc, mul_assoc Q]
    abel
  unfold density current
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    add_sub_add_comm, ← smul_sub, ← smul_sub, h5, h6]

/-- The charge of a symbol of bounded support, as an element of `A_LLL`. -/
noncomputable def charge (hf : IsUnitSymbol f) {R : ℝ} (hR : ∀ z, R < ‖z‖ → f z = 0) : F.lllAlgebra η :=
  ⟨F.secondQuant η (toeplitz f), F.secondQuant_mem hη (isCohOp_toeplitz hf hR)⟩

lemma integrable_dcur (hf : IsUnitSymbol f) {R : ℝ} (hR : ∀ z, R < ‖z‖ → f z = 0) :
    Integrable (F.dcur hη hlam hφ hW hf.tame) := by
  obtain ⟨c, hc, h1⟩ := F.dcur_locBd hη hW (D := 4) (by norm_num)
  refine (integrable_decay_zero (c * (1 + |R|) ^ 4)).mono'
    (F.stronglyMeasurable_dcur hη hlam hφ hW (f := fun _ => f) (hf.measurable.comp measurable_snd)
      (fun _ => hf.tame) measurable_id).aestronglyMeasurable (.of_forall fun z => ?_)
  obtain ⟨k1, k2, k3⟩ := vanish_near hR z
  refine (h1 hlam hφ hf.tame z _ k1 fun v hv => ?_).norm_le.trans ?_
  · rw [k2 v hv]
    by_cases h0 : 0 < max (‖z‖ - R) 0
    · exact (k2 z (by rwa [sub_self, norm_zero])).symm
    · exact absurd (lt_of_le_of_lt (norm_nonneg _) hv) h0
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_pow_support_le R z k1 k3 4) hc.le

include hlam hφ in
lemma integrable_current (hf : IsUnitSymbol f) {R : ℝ} (hR : ∀ z, R < ‖z‖ → f z = 0) :
    Integrable fun z => (⟨F.current η lam φ f z, (F.current_mem hη lam φ hf.tame z).1⟩ :
      F.lllAlgebra η) := by
  obtain ⟨c, hc, h1⟩ := F.current_locBd hη 4
  refine (integrable_decay_zero (c * (1 + |R|) ^ 4)).mono'
    ((Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
      (F.stronglyMeasurable_current hη lam hφ.1 (f := fun _ => f) (hf.measurable.comp measurable_snd)
        (fun _ => hf.tame) measurable_id)).aestronglyMeasurable (.of_forall fun z => ?_)
  obtain ⟨k1, k2, k3⟩ := vanish_near hR z
  refine (h1 lam φ hlam hφ f hf.tame z _ k1 fun v hv => ?_).norm_le.trans ?_
  · rw [k2 v hv]
    by_cases h0 : 0 < max (‖z‖ - R) 0
    · exact (k2 z (by rwa [sub_self, norm_zero])).symm
    · exact absurd (lt_of_le_of_lt (norm_nonneg _) hv) h0
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_pow_support_le R z k1 k3 4) hc.le

/-- The derivative of the dynamics at a charge, dressed, is the integral of the dressed currents. -/
lemma exists_derivative_charge (hf : IsUnitSymbol f) {R : ℝ} (hR : ∀ z, R < ‖z‖ → f z = 0) :
    ∃ B' : F.lllAlgebra η, HasDerivAt (fun t => F.dynamics hη hlam hφ 0 t (F.charge hη hf hR)) B' 0 ∧
      F.dressL hη hlam hφ hW.integrable B' = ∫ z, F.dcur hη hlam hφ hW hf.tame z := by
  have hrap : F.IsRapid η (F.charge hη hf hR : 𝔅) := (F.isRapid_iff hη hlam hφ).mpr
    ⟨(F.charge hη hf hR).2, fun D => by
      obtain ⟨C, hC⟩ := F.locBd_secondQuant hη (isCohOp_toeplitz hf hR) D
      exact ⟨C, hC.pos, hC.norm_le, hC.far_le⟩⟩
  have h1 := (F.isDynamics hη hlam hφ 0).hasDerivAt _ hrap
  obtain ⟨d, hd, hd'⟩ := hasDerivAt_subalgebra (isClosed_lllAlgebra F η) h1
  refine ⟨d, hd', ?_⟩
  have hi := F.integrable_current hη hlam hφ hf hR
  have h2 : d = ∫ z, (⟨F.current η lam φ f z, (F.current_mem hη lam φ hf.tame z).1⟩ :
      F.lllAlgebra η) := by
    refine Subtype.ext ?_
    rw [hd, coe_integral_lll]
    unfold grandDerivation derivation
    rw [Complex.ofReal_zero, zero_mul, zero_smul, sub_zero, ← integral_smul]
    exact integral_congr_ae (.of_forall fun z => F.current_eq_comm hη hf hR z)
  rw [h2]
  exact ((F.dressL hη hlam hφ hW.integrable).integral_comp_comm hi).symm

/-- Integrals of neutral observables are neutral. -/
lemma integral_neutral {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : X → F.lllAlgebra η}
    (hk : Integrable k μ) (h : ∀ x, F.IsNeutral (k x : 𝔅)) :
    F.IsNeutral ((∫ x, k x ∂μ : F.lllAlgebra η) : 𝔅) := fun θ => by
  have h1 : Integrable (fun x => (k x : 𝔅)) μ :=
    (Subalgebra.toSubmodule (F.lllAlgebra η).toSubalgebra).subtypeL.integrable_comp hk
  rw [coe_integral_lll, ← F.gaugeCLM_apply, ← (F.gaugeCLM θ).integral_comp_comm h1]
  exact integral_congr_ae (.of_forall fun x => h x θ)

/-- The double integral of a commutator is the commutator of the integrals. -/
lemma integral_prod_comm {k l : ℂ → F.lllAlgebra η} (hk : Integrable k) (hl : Integrable l) :
    ∫ p : ℂ × ℂ, (k p.1 * l p.2 - l p.2 * k p.1) = (∫ z, k z) * (∫ w, l w) - (∫ w, l w) * ∫ z, k z := by
  have h1 : Integrable fun p : ℂ × ℂ => k p.1 * l p.2 :=
    (hk.norm.mul_prod hl.norm).mono' (hk.aestronglyMeasurable.comp_fst.mul
      hl.aestronglyMeasurable.comp_snd) (.of_forall fun p => norm_mul_le _ _)
  have h2 : Integrable fun p : ℂ × ℂ => l p.2 * k p.1 :=
    (hk.norm.mul_prod hl.norm).mono' (hl.aestronglyMeasurable.comp_snd.mul
      hk.aestronglyMeasurable.comp_fst) (.of_forall fun p =>
        (norm_mul_le _ _).trans_eq (mul_comm _ _))
  rw [integral_sub h1 h2]
  congr 1
  · refine (integral_prod _ h1).trans ?_
    have h3 : ∀ z, ∫ w, k z * l w = k z * ∫ w, l w := fun z =>
      (ContinuousLinearMap.mul ℂ (F.lllAlgebra η) (k z)).integral_comp_comm hl
    simp only [h3]
    exact ((ContinuousLinearMap.mul ℂ (F.lllAlgebra η)).flip (∫ w, l w)).integral_comp_comm hk
  · refine (integral_prod _ h2).trans ?_
    have h3 : ∀ z, ∫ w, l w * k z = (∫ w, l w) * k z := fun z =>
      ((ContinuousLinearMap.mul ℂ (F.lllAlgebra η)).flip (k z)).integral_comp_comm hl
    simp only [h3]
    exact (ContinuousLinearMap.mul ℂ (F.lllAlgebra η) (∫ w, l w)).integral_comp_comm hk

section State

variable {NStar : ℕ} {ω : F.lllAlgebra η →L[ℂ] ℂ} (hω : F.IsGroundLimit η NStar lam φ ω)
  {Fil : ℝ → ℝ} (hF : IsFilter (1 / 50) Fil W)

include hω in
/-- **(4.10)** for symbols of bounded support. -/
theorem corner_identity_compact (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) {R : ℝ}
    (hR : ∀ z, R < ‖z‖ → f z = 0) (hR' : ∀ z, R < ‖z‖ → g z = 0)
    (hc : IsCohOp (commOp f g) (commOp g f)) :
    ω (∫ p, F.dcomm hη hlam hφ hF.moments hf.tame hg.tame p) =
      ω ⟨F.secondQuant η (commOp f g), F.secondQuant_mem hη hc⟩ := by
  have hm : HasMoments W := hF.moments
  have hi := F.integrable_dcur hη hlam hφ hm hf hR
  have hj := F.integrable_dcur hη hlam hφ hm hg hR'
  obtain ⟨B, hB, hB'⟩ := F.exists_derivative_charge hη hlam hφ hm hf hR
  obtain ⟨B₂, hB₂, hB₂'⟩ := F.exists_derivative_charge hη hlam hφ hm hg hR'
  have n1 : F.IsNeutral (F.charge hη hf hR : 𝔅) :=
    F.secondQuant_neutral hη (isCohOp_toeplitz hf hR)
  have n2 : F.IsNeutral (F.charge hη hg hR' : 𝔅) :=
    F.secondQuant_neutral hη (isCohOp_toeplitz hg hR')
  have n3 := F.integral_neutral hj fun z => F.dcur_neutral hη hlam hφ hm hg.tame z
  have h1 := F.filter_identity hη hlam hφ hω hF n3 n1 hB
  have h2 := F.filter_identity hη hlam hφ hω hF n1 n2 hB₂
  have e1 : F.dressL hη hlam hφ (HasMoments.integrable hF.moments) B =
      ∫ z, F.dcur hη hlam hφ hm hf.tame z := hB'
  have e2 : F.dressL hη hlam hφ (HasMoments.integrable hF.moments) B₂ =
      ∫ z, F.dcur hη hlam hφ hm hg.tame z := hB₂'
  rw [e1] at h1
  rw [e2] at h2
  have h3 := F.integral_prod_comm hi hj
  have h4 : ∫ p, F.dcomm hη hlam hφ hm hf.tame hg.tame p =
      (∫ z, F.dcur hη hlam hφ hm hf.tame z) * (∫ w, F.dcur hη hlam hφ hm hg.tame w) -
        (∫ w, F.dcur hη hlam hφ hm hg.tame w) * ∫ z, F.dcur hη hlam hφ hm hf.tame z := h3
  refine (congrArg ω h4).trans ?_
  have h5 : (⟨F.secondQuant η (commOp f g), F.secondQuant_mem hη hc⟩ : F.lllAlgebra η) =
      F.charge hη hf hR * F.charge hη hg hR' - F.charge hη hg hR' * F.charge hη hf hR :=
    Subtype.ext (F.secondQuant_comm hη (isCohOp_toeplitz hf hR) (isLLLOp_toeplitz hf)
      (isCohOp_toeplitz hg hR') (isLLLOp_toeplitz hg) (isCohOp_toeplitz_comp hf hg hR')).symm
  rw [h5, map_sub, map_sub, h1.1, h1.2, h2.1, h2.2]
  ring

include hω in
/-- **(4.10)** for limits of symbols of bounded support with a common corner. -/
theorem corner_identity {f g : ℕ → ℂ → ℝ} {f₀ g₀ : ℂ → ℝ} (hf : ∀ n, IsUnitSymbol (f n))
    (hg : ∀ n, IsUnitSymbol (g n)) (hf₀ : IsUnitSymbol f₀) (hg₀ : IsUnitSymbol g₀) {R : ℕ → ℝ}
    (hR : ∀ n z, R n < ‖z‖ → f n z = 0) (hR' : ∀ n z, R n < ‖z‖ → g n z = 0) {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (h : ∀ n, Corner a M (f n) (g n)) (h₀ : Corner a M f₀ g₀)
    (hf' : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (f₀ w)))
    (hg' : ∀ w, Tendsto (fun n => g n w) atTop (𝓝 (g₀ w))) :
    ω (∫ p, F.dcomm hη hlam hφ hF.moments hf₀.tame hg₀.tame p) =
      ω ⟨F.secondQuant η (commOp f₀ g₀),
        F.secondQuant_mem hη (isCohOp_commOp hf₀ hg₀ ha hM h₀)⟩ := by
  have h1 := F.tendsto_integral_dcomm hη hlam hφ hF.moments (fun n => (hf n).tame)
    (fun n => (hg n).tame) hf₀.tame hg₀.tame ha hM h hf' hg'
  have h2 := F.tendsto_secondQuant_commOp hη hf hg hf₀ hg₀ ha hM h h₀ hf' hg'
  have h3 : Tendsto (fun n => (⟨F.secondQuant η (commOp (f n) (g n)), F.secondQuant_mem hη
      (isCohOp_commOp (hf n) (hg n) ha hM (h n))⟩ : F.lllAlgebra η)) atTop
      (𝓝 ⟨F.secondQuant η (commOp f₀ g₀), F.secondQuant_mem hη
        (isCohOp_commOp hf₀ hg₀ ha hM h₀)⟩) := tendsto_subtype_rng.mpr h2
  refine tendsto_nhds_unique ((ω.continuous.tendsto _).comp h1)
    (((ω.continuous.tendsto _).comp h3).congr fun n => ?_)
  exact (F.corner_identity_compact hη hlam hφ hω hF (hf n) (hg n) (hR n) (hR' n)
    (isCohOp_commOp (hf n) (hg n) ha hM (h n))).symm

end State

end LaughlinFQHE.Plane.SlotFermions
