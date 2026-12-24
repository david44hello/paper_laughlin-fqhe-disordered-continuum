/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Converge
public import LaughlinFQHE.Abstract.FilteredTerms

/-!
# Sums, multiples and time integrals of localized observables

The distance to the algebra of a disk is the norm in a quotient space, so it is a seminorm, and the
distance of an integral is at most the integral of the distances.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open MeasureTheory Filter

namespace LatticeSystem

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι] {Λ : LatticeSystem ι I 𝔅}
  {p : ℂ} {D : ℕ} {C K : ℝ} {A B : 𝔅}

variable (Λ) in
/-- The algebra of a disk as a subspace. -/
noncomputable def diskSpace (p : ℂ) (r : ℝ) : Submodule ℂ 𝔅 :=
  Subalgebra.toSubmodule (Λ.loc (Λ.sites p r)).toSubalgebra

instance isClosed_diskSpace (p : ℂ) (r : ℝ) : IsClosed (Λ.diskSpace p r : Set 𝔅) := Λ.loc_closed _

/-- The distance to the algebra of a disk is the norm of the class in the quotient. -/
lemma far_eq_norm (p : ℂ) (r : ℝ) (A : 𝔅) : Λ.far p r A = ‖(Λ.diskSpace p r).mkQL A‖ :=
  (QuotientAddGroup.norm_mk (S := (Λ.diskSpace p r).toAddSubgroup) A).symm

lemma LocBd.add (h : Λ.LocBd p D C A) (h' : Λ.LocBd p D K B) : Λ.LocBd p D (C + K) (A + B) := by
  refine ⟨add_pos h.pos h'.pos, (norm_add_le A B).trans (add_le_add h.norm_le h'.norm_le),
    fun r hr => ?_⟩
  have h1 := h.far_le r hr
  have h2 := h'.far_le r hr
  rw [far_eq_norm] at h1 h2 ⊢
  rw [map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma LocBd.smul (h : Λ.LocBd p D C A) (c : ℂ) : Λ.LocBd p D ((‖c‖ + 1) * C) (c • A) := by
  have h0 := h.pos
  refine ⟨by positivity, ?_, fun r hr => ?_⟩
  · rw [norm_smul]
    have := mul_le_mul_of_nonneg_left h.norm_le (norm_nonneg c)
    linarith
  · have h1 := h.far_le r hr
    rw [far_eq_norm] at h1 ⊢
    rw [map_smul, norm_smul, mul_assoc]
    have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
    have h3 : 0 ≤ C * ((1 + r) ^ D)⁻¹ := by positivity
    linarith

/-- The kernel times a continuous function of polynomial growth is integrable. -/
lemma _root_.LaughlinFQHE.Abstract.HasMoments.integrable_poly {W : ℝ → ℝ} (h : HasMoments W)
    {f : ℝ → 𝔅} (hf : Continuous f) {c : ℝ} {k : ℕ} (hc : ∀ t, ‖f t‖ ≤ c * (1 + |t|) ^ k) :
    Integrable fun t => W t • f t := by
  refine ((h.integrable_abs_mul k).const_mul c).mono'
    (h.integrable.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hc t) (abs_nonneg _)).trans (le_of_eq (by ring))

/-- A time integral of localized observables is localized. -/
theorem LocBd.integral {W : ℝ → ℝ} (hW : HasMoments W) {f : ℝ → 𝔅} (hf : Continuous f) {c : ℝ}
    (hc : 0 < c) {k : ℕ} (h : ∀ t, Λ.LocBd p D (c * (1 + |t|) ^ k) (f t)) :
    Λ.LocBd p D (c * (wMoment W k + 1)) (∫ t, W t • f t) := by
  have h0 := wMoment_nonneg W k
  refine ⟨by positivity, ?_, fun r hr => ?_⟩
  · refine (hW.norm_integral_smul_le fun t => (h t).norm_le).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  · have hi := hW.integrable_poly hf fun t => (h t).norm_le
    have h1 := (Λ.diskSpace p r).mkQL.integral_comp_comm hi
    rw [far_eq_norm, ← h1]
    have h2 : ‖∫ t, (Λ.diskSpace p r).mkQL (W t • f t)‖ ≤
        ∫ t, (c * ((1 + r) ^ D)⁻¹) * (|W t| * (1 + |t|) ^ k) := by
      refine norm_integral_le_of_norm_le ((hW.integrable_abs_mul k).const_mul _)
        (Eventually.of_forall fun t => ?_)
      have h3 := (h t).far_le r hr
      rw [far_eq_norm] at h3
      rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans (le_of_eq (by ring))
    refine h2.trans ?_
    rw [integral_const_mul]
    change c * ((1 + r) ^ D)⁻¹ * wMoment W k ≤ _
    have h4 : 0 ≤ c * ((1 + r) ^ D)⁻¹ := by positivity
    calc c * ((1 + r) ^ D)⁻¹ * wMoment W k ≤ c * ((1 + r) ^ D)⁻¹ * (wMoment W k + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) h4
      _ = _ := by ring

end LatticeSystem

end LaughlinFQHE.Abstract
