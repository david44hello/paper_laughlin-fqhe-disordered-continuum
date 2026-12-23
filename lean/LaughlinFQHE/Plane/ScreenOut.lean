/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.ScreenStep

/-! # Screening in the form of Theorem 1.3 -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology ENNReal
open MeasureTheory Filter Abstract

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- The screening constant `2^12 (|C| (|c| + 1)) + 1` built from `C` and `c`. -/
private noncomputable def screenedConst (C c : ℝ) : ℝ :=
  (2 : ℝ) ^ 12 * (|C| * (|c| + 1)) + 1

/-- The screening constant is strictly positive. -/
private lemma screenedConst_pos (C c : ℝ) : 0 < screenedConst C c := by
  unfold screenedConst
  positivity

/-- The product `C * c` is bounded by `|C| * (|c| + 1)`. -/
private lemma mul_le_abs_mul_add_one (C c : ℝ) : C * c ≤ |C| * (|c| + 1) := by
  have h1 : C * c ≤ |C| * |c| := by
    rw [← abs_mul]
    exact le_abs_self (C * c)
  have h2 : 0 ≤ |C| := abs_nonneg C
  nlinarith

/-- The product `C * c` is bounded by the screening constant. -/
private lemma mul_le_screenedConst (C c : ℝ) : C * c ≤ screenedConst C c := by
  unfold screenedConst
  have h1 := mul_le_abs_mul_add_one C c
  have h2 : 0 ≤ |C| * (|c| + 1) := by positivity
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
  nlinarith

/-- Scaling `C * c` by `2^12` is bounded by the screening constant. -/
private lemma two_pow_twelve_mul_le_screenedConst (C c : ℝ) :
    (2 : ℝ) ^ 12 * (C * c) ≤ screenedConst C c := by
  unfold screenedConst
  have h1 := mul_le_abs_mul_add_one C c
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ 12 := by positivity
  nlinarith

/-- Vacuum compression is compression along the identity endomorphism of `A_LLL`. -/
private lemma isCompression_of_isVacCompression {A : 𝔅} {O : F.lllAlgebra η}
    (hO : F.IsVacCompression η A O) : F.IsCompression η (StarAlgHom.id ℂ _) A O := by
  intro X Y
  simpa using hO X Y

/-- Every element of `A_LLL` is its own compression along the identity endomorphism. -/
private lemma isCompression_self (O : F.lllAlgebra η) :
    F.IsCompression η (StarAlgHom.id ℂ _) (O : 𝔅) O := by
  intro X Y
  simp

/-- Transported states inherit the near-screening bound on compressed localized slot observables. -/
private lemma transported_sub_norm_le {C c : ℝ}
    {ω ω₀ : F.lllAlgebra η →L[ℂ] ℂ} {αs : 𝔅 → 𝔅} {α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η}
    (hnear : F.IsNearScreened hη C ω ω₀)
    (hαs : ∀ A ∈ F.allSlots, αs A ∈ F.allSlots ∧ (F.IsNeutral A → F.IsNeutral (αs A)) ∧
      ∀ (x : ℂ) (K : ℝ), (F.roof hη).LocBd x 8 K A → (F.roof hη).LocBd x 8 (c * K) (αs A))
    (hα : ∀ A ∈ F.allSlots, ∀ O : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O →
      F.IsCompression η (StarAlgHom.id ℂ _) (αs A) (α O))
    {x : ℂ} {K : ℝ} {A : 𝔅} {O : F.lllAlgebra η}
    (hx : x ≠ 0) (hA : A ∈ F.allSlots) (hneut : F.IsNeutral A)
    (hloc : (F.roof hη).LocBd x 8 K A) (hcomp : F.IsCompression η (StarAlgHom.id ℂ _) A O) :
    ‖F.transported η ω α O - F.transported η ω₀ α O‖ ≤ C * (c * K) / ‖x‖ ^ 2 := by
  obtain ⟨hmem, hneut', hloc'⟩ := hαs A hA
  exact hnear x (c * K) (αs A) (α O) hx hmem (hneut' hneut) (hloc' x K hloc) (hα A hA O hcomp)

/-- Every observable of a finite-radius slot algebra lies in the algebra of all slots. -/
private lemma slotAlgebra_mem_allSlots {x : ℂ} {r : ℝ} {A : 𝔅}
    (hA : A ∈ F.slotAlgebra x r) : A ∈ F.allSlots :=
  F.slotAlgebra_le_allSlots x r hA

/-- The roof mode algebra of a disk is the closure of the corresponding slot algebra. -/
private lemma roof_modeAlgebra_sites_eq (x : ℂ) (r : ℝ) :
    (modeAlgebra F.a ((F.roof hη).sites x r) : Set 𝔅) =
      closure (F.slotAlgebra x r : Set 𝔅) := by
  rw [modeAlgebra, StarSubalgebra.topologicalClosure_coe, slotAlgebra]
  congr 3
  ext B
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, LatticeSystem.mem_sites.mp hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, LatticeSystem.mem_sites.mpr hy, rfl⟩

/-- A unit-norm observable of `slotAlgebra x r` has order-8 roof localization `(1 + r)^8`. -/
private lemma slotAlgebra_locBd {x : ℂ} {r : ℝ} {A : 𝔅}
    (hr : 2 ≤ r) (hA : A ∈ F.slotAlgebra x r) (hnorm : ‖A‖ ≤ 1) :
    (F.roof hη).LocBd x 8 ((1 + r) ^ 8) A := by
  have hr0 : 0 ≤ r := by linarith
  refine ⟨by positivity, hnorm.trans (one_le_pow₀ (by linarith)), fun ϱ hϱ => ?_⟩
  rcases le_total r ϱ with hrϱ | hϱr
  · have hmem_r : A ∈ modeAlgebra F.a ((F.roof hη).sites x r) := by
      change A ∈ (modeAlgebra F.a ((F.roof hη).sites x r) : Set 𝔅)
      rw [F.roof_modeAlgebra_sites_eq hη x r]
      exact subset_closure hA
    have hsub : (F.roof hη).sites x r ⊆ (F.roof hη).sites x ϱ := fun y hy =>
      LatticeSystem.mem_sites.mpr ((LatticeSystem.mem_sites.mp hy).trans hrϱ)
    have hfar0 : (F.roof hη).far x ϱ A = 0 := by
      change Metric.infDist A (modeAlgebra F.a ((F.roof hη).sites x ϱ) : Set 𝔅) = 0
      exact Metric.infDist_zero_of_mem (modeAlgebra_mono hsub hmem_r)
    rw [hfar0]
    positivity
  · have hfar_le : (F.roof hη).far x ϱ A ≤ ‖A‖ := by
      change Metric.infDist A (modeAlgebra F.a ((F.roof hη).sites x ϱ) : Set 𝔅) ≤ ‖A‖
      calc Metric.infDist A (modeAlgebra F.a ((F.roof hη).sites x ϱ) : Set 𝔅)
          ≤ dist A 0 := Metric.infDist_le_dist_of_mem (zero_mem _)
        _ = ‖A‖ := dist_zero_right A
    refine (hfar_le.trans hnorm).trans ?_
    try rw [div_eq_mul_inv]
    calc (1 : ℝ) = (1 + ϱ) ^ 8 * ((1 + ϱ) ^ 8)⁻¹ :=
          (mul_inv_cancel₀ (by positivity : (0 : ℝ) < (1 + ϱ) ^ 8).ne').symm
      _ ≤ (1 + r) ^ 8 * ((1 + ϱ) ^ 8)⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 8) (by positivity)

include hη in
/-- Every element of `A_LLL` lies in the algebra of all slots. -/
private lemma lllAlgebra_mem_allSlots (O : F.lllAlgebra η) : (O : 𝔅) ∈ F.allSlots :=
  F.lllAlgebra_le_allSlots hη O.2

/-- An element of `A_LLL` with vanishing `locNorm x 12` is zero. -/
private lemma eq_zero_of_locNorm_eq_zero {x : ℂ} {O : F.lllAlgebra η}
    (h0 : F.locNorm x 12 O = 0) : O = 0 := by
  have hle : ENNReal.ofReal ‖(O : 𝔅)‖ ≤ 0 := by
    calc ENNReal.ofReal ‖(O : 𝔅)‖ = ‖(O : 𝔅)‖ₑ := ofReal_norm_eq_enorm (O : 𝔅)
      _ ≤ F.locNorm x 12 (O : 𝔅) := by
        unfold locNorm
        exact le_self_add
      _ = 0 := h0
  by_contra hne
  have hval : (O : 𝔅) ≠ 0 := fun hv => hne (Subtype.ext hv)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ‖(O : 𝔅)‖ :=
    ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hval)
  exact not_lt_of_ge hle hpos

/-- A finite positive `locNorm x 12` gives an order-8 roof localization bound with constant `2^12 M`. -/
private lemma locBd_eight_of_locNorm_pos {x : ℂ} {O : F.lllAlgebra η}
    (htop : F.locNorm x 12 O ≠ ⊤) (hpos : 0 < (F.locNorm x 12 O).toReal) :
    (F.roof hη).LocBd x 8 ((2 : ℝ) ^ 12 * (F.locNorm x 12 O).toReal) (O : 𝔅) := by
  have hφ0 : Sphere.IsDisorder (fun _ : ℂ => (0 : ℝ)) :=
    ⟨measurable_const, fun _ => by simp⟩
  have hloc_le : F.locNorm x ((12 : ℕ) : ℝ) (O : 𝔅) ≤
      ENNReal.ofReal (F.locNorm x 12 O).toReal :=
    le_of_eq (by rw [Nat.cast_ofNat, ENNReal.ofReal_toReal htop])
  have h12_plane := F.locBd_of_locNorm hη (lam := 0) (by simp) hφ0 (D := 12) hpos hloc_le
  have h12_roof : (F.roof hη).LocBd x 12 ((2 : ℝ) ^ 12 * (F.locNorm x 12 O).toReal) (O : 𝔅) :=
    ⟨h12_plane.pos, h12_plane.norm_le, h12_plane.far_le⟩
  refine ⟨h12_roof.pos, h12_roof.norm_le, fun ϱ hϱ => (h12_roof.far_le ϱ hϱ).trans ?_⟩
  have hpow : (1 + ϱ) ^ 8 ≤ (1 + ϱ) ^ 12 := by
    have h1 : (1 : ℝ) ≤ (1 + ϱ) ^ 4 := one_le_pow₀ (by linarith)
    calc (1 + ϱ) ^ 8 = (1 + ϱ) ^ 8 * 1 := (mul_one _).symm
      _ ≤ (1 + ϱ) ^ 8 * (1 + ϱ) ^ 4 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + ϱ) ^ 12 := by ring
  simp only [← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- First clause of `IsScreened` for compressed slot observables of radius `r ≥ 2`. -/
private lemma isScreened_slot_clause {C c : ℝ}
    {ω ω₀ : F.lllAlgebra η →L[ℂ] ℂ} {αs : 𝔅 → 𝔅} {α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η}
    (hnear : F.IsNearScreened hη C ω ω₀)
    (hαs : ∀ A ∈ F.allSlots, αs A ∈ F.allSlots ∧ (F.IsNeutral A → F.IsNeutral (αs A)) ∧
      ∀ (x : ℂ) (K : ℝ), (F.roof hη).LocBd x 8 K A → (F.roof hη).LocBd x 8 (c * K) (αs A))
    (hα : ∀ A ∈ F.allSlots, ∀ O : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O →
      F.IsCompression η (StarAlgHom.id ℂ _) (αs A) (α O))
    (x : ℂ) (r : ℝ) (A : 𝔅) (O : F.lllAlgebra η)
    (hr : 2 ≤ r) (hx : 4 * r ≤ ‖x‖) (hA : A ∈ F.slotAlgebra x r)
    (hneut : F.IsNeutral A) (hnorm : ‖A‖ ≤ 1) (hvac : F.IsVacCompression η A O) :
    ‖F.transported η ω α O - F.transported η ω₀ α O‖ ≤
      screenedConst C c * (1 + r) ^ 8 / ‖x‖ ^ 2 := by
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    linarith
  have h1 := F.transported_sub_norm_le hη hnear hαs hα hx_ne
    (F.slotAlgebra_mem_allSlots hA) hneut
    (F.slotAlgebra_locBd hη hr hA hnorm)
    (F.isCompression_of_isVacCompression hvac)
  have hpow : 0 ≤ (1 + r) ^ 8 := pow_nonneg (by linarith) 8
  have hnum : C * (c * (1 + r) ^ 8) ≤ screenedConst C c * (1 + r) ^ 8 := by
    calc C * (c * (1 + r) ^ 8) = (C * c) * (1 + r) ^ 8 := by ring
      _ ≤ screenedConst C c * (1 + r) ^ 8 :=
        mul_le_mul_of_nonneg_right (mul_le_screenedConst C c) hpow
  exact h1.trans (div_le_div_of_nonneg_right hnum (sq_nonneg ‖x‖))

/-- Positive finite `locNorm x 12` case of the second screening clause. -/
private lemma isScreened_rapid_pos {C c : ℝ}
    {ω ω₀ : F.lllAlgebra η →L[ℂ] ℂ} {αs : 𝔅 → 𝔅} {α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η}
    (hnear : F.IsNearScreened hη C ω ω₀)
    (hαs : ∀ A ∈ F.allSlots, αs A ∈ F.allSlots ∧ (F.IsNeutral A → F.IsNeutral (αs A)) ∧
      ∀ (x : ℂ) (K : ℝ), (F.roof hη).LocBd x 8 K A → (F.roof hη).LocBd x 8 (c * K) (αs A))
    (hα : ∀ A ∈ F.allSlots, ∀ O : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O →
      F.IsCompression η (StarAlgHom.id ℂ _) (αs A) (α O))
    {x : ℂ} {O : F.lllAlgebra η} (hx : x ≠ 0) (hneut : F.IsNeutral (O : 𝔅))
    (htop : F.locNorm x 12 O ≠ ⊤) (hMpos : 0 < (F.locNorm x 12 O).toReal) :
    ‖F.transported η ω α O - F.transported η ω₀ α O‖ₑ ≤
      ENNReal.ofReal (screenedConst C c / ‖x‖ ^ 2) * F.locNorm x 12 O := by
  set M : ℝ := (F.locNorm x 12 O).toReal
  have hloc := F.locBd_eight_of_locNorm_pos hη htop hMpos
  have h1 := F.transported_sub_norm_le hη hnear hαs hα hx
    (F.lllAlgebra_mem_allSlots hη O) hneut hloc (F.isCompression_self O)
  have hnum : C * (c * ((2 : ℝ) ^ 12 * M)) ≤ screenedConst C c * M := by
    calc C * (c * ((2 : ℝ) ^ 12 * M)) = ((2 : ℝ) ^ 12 * (C * c)) * M := by ring
      _ ≤ screenedConst C c * M :=
        mul_le_mul_of_nonneg_right (two_pow_twelve_mul_le_screenedConst C c) hMpos.le
  have hreal : ‖F.transported η ω α O - F.transported η ω₀ α O‖ ≤
      screenedConst C c / ‖x‖ ^ 2 * M := by
    calc ‖F.transported η ω α O - F.transported η ω₀ α O‖
        ≤ C * (c * ((2 : ℝ) ^ 12 * M)) / ‖x‖ ^ 2 := h1
      _ ≤ screenedConst C c * M / ‖x‖ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg ‖x‖)
      _ = screenedConst C c / ‖x‖ ^ 2 * M := by ring
  have hcoeff : 0 ≤ screenedConst C c / ‖x‖ ^ 2 :=
    div_nonneg (screenedConst_pos C c).le (sq_nonneg ‖x‖)
  calc ‖F.transported η ω α O - F.transported η ω₀ α O‖ₑ
      = ENNReal.ofReal ‖F.transported η ω α O - F.transported η ω₀ α O‖ :=
        (ofReal_norm_eq_enorm _).symm
    _ ≤ ENNReal.ofReal (screenedConst C c / ‖x‖ ^ 2 * M) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (screenedConst C c / ‖x‖ ^ 2) * ENNReal.ofReal M :=
        ENNReal.ofReal_mul hcoeff
    _ = ENNReal.ofReal (screenedConst C c / ‖x‖ ^ 2) * F.locNorm x 12 O := by
        rw [ENNReal.ofReal_toReal htop]

/-- Second clause of `IsScreened` for rapidly local neutral observables in `A_LLL`. -/
private lemma isScreened_rapid_clause {C c : ℝ}
    {ω ω₀ : F.lllAlgebra η →L[ℂ] ℂ} {αs : 𝔅 → 𝔅} {α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η}
    (hnear : F.IsNearScreened hη C ω ω₀)
    (hαs : ∀ A ∈ F.allSlots, αs A ∈ F.allSlots ∧ (F.IsNeutral A → F.IsNeutral (αs A)) ∧
      ∀ (x : ℂ) (K : ℝ), (F.roof hη).LocBd x 8 K A → (F.roof hη).LocBd x 8 (c * K) (αs A))
    (hα : ∀ A ∈ F.allSlots, ∀ O : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O →
      F.IsCompression η (StarAlgHom.id ℂ _) (αs A) (α O))
    (x : ℂ) (O : F.lllAlgebra η) (hx : x ≠ 0) (_hrap : F.IsRapid η O) (hneut : F.IsNeutral (O : 𝔅)) :
    ‖F.transported η ω α O - F.transported η ω₀ α O‖ₑ ≤
      ENNReal.ofReal (screenedConst C c / ‖x‖ ^ 2) * F.locNorm x 12 O := by
  by_cases htop : F.locNorm x 12 O = ⊤
  · have hpos : ENNReal.ofReal (screenedConst C c / ‖x‖ ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr
        (div_pos (screenedConst_pos C c) (sq_pos_of_pos (norm_pos_iff.mpr hx)))).ne'
    rw [htop, ENNReal.mul_top hpos]
    exact le_top
  · by_cases hM : (F.locNorm x 12 O).toReal = 0
    · have hloc0 : F.locNorm x 12 O = 0 := by
        rw [← ENNReal.ofReal_toReal htop, hM, ENNReal.ofReal_zero]
      have hO0 : O = 0 := F.eq_zero_of_locNorm_eq_zero hloc0
      subst hO0
      simp
    · exact F.isScreened_rapid_pos hη hnear hαs hα hx hneut htop
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM))

/-- **Screening of the transported states.** `α` is an automorphism of `A_LLL` that comes from a map `αs` of slot
observables which keeps neutral observables and localization of order eight up to the factor `c`. If `ω` is
screened with respect to `ω₀`, then `ω ∘ α` is screened with respect to `ω₀ ∘ α` in the sense of Theorem 1.3,
with a constant that depends on `C` and `c` only. -/
theorem isScreened_of_near (C c : ℝ) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (ω ω₀ : F.lllAlgebra η →L[ℂ] ℂ) (αs : 𝔅 → 𝔅) (α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η),
      F.IsNearScreened hη C ω ω₀ →
      (∀ A ∈ F.allSlots, αs A ∈ F.allSlots ∧ (F.IsNeutral A → F.IsNeutral (αs A)) ∧
        ∀ (x : ℂ) (K : ℝ), (F.roof hη).LocBd x 8 K A → (F.roof hη).LocBd x 8 (c * K) (αs A)) →
      (∀ A ∈ F.allSlots, ∀ O : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O →
        F.IsCompression η (StarAlgHom.id ℂ _) (αs A) (α O)) →
      F.IsScreened η C' (F.transported η ω α) (F.transported η ω₀ α) := by
  refine ⟨screenedConst C c, screenedConst_pos C c, fun ω ω₀ αs α hnear hαs hα => ?_⟩
  exact ⟨F.isScreened_slot_clause hη hnear hαs hα, F.isScreened_rapid_clause hη hnear hαs hα⟩

end SlotFermions

end LaughlinFQHE.Plane
