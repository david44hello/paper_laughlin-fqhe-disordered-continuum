/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Abstract.NumberSystem
public import LaughlinFQHE.Plane.CoeffDecay
public import LaughlinFQHE.Plane.Field
public import LaughlinFQHE.Plane.SlotCount

/-!
# The energy density of the plane as a pair interaction on the slots

The density `h_z(λ, φ)` of the paper is a `PairModel` on the slots `Λ_∞`, with constants that depend
neither on `λ ∈ [-1, 1]` nor on `φ`. The localization of observables in the sense of the seminorms
(2.14) is the one of the lattice system.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory Filter Abstract

/-! ## 1. Continuity of the coefficients -/

lemma continuous_coherentCoeff (j : ℕ) : Continuous fun z => coherentCoeff z j := by
  have h1 : Continuous fun z : ℂ => (Complex.normSq z : ℝ) := Complex.continuous_normSq
  have h2 : Continuous fun z : ℂ => conj z := Complex.continuous_conj
  unfold coherentCoeff
  fun_prop

lemma continuous_excitedCoeff (j : ℕ) : Continuous fun z => magTransMatrixElem 1 j z := by
  have h1 := continuous_coherentCoeff
  simp only [magTransMatrixElem_one]
  exact (continuous_const.mul (h1 _)).sub ((continuous_id.div_const _).mul (h1 _))

variable {η : ℝ → ℝ}

/-- Frame coefficients of a family of vectors with continuous coordinates are continuous. -/
lemma continuous_frameCoeff (hη : IsCutoff η) {ψ : ℂ → ℂ → ℂ} {c : ℂ → ℕ → ℂ}
    (hψ : ∀ z, IsLLL (ψ z)) (hc : ∀ z j, braket (fockBargmann j) (ψ z) = c z j)
    (hcont : ∀ j, Continuous fun z => c z j) (x : Slot) :
    Continuous fun z => braket (ψ z) (atomFn η x) := by
  have h1 : ∀ z, braket (ψ z) (atomFn η x) = conj ((((Real.sqrt (x.len : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ j ∈ Finset.range ((x.num + 2) ^ 2), (window η x.num j : ℂ) *
        Complex.exp (Complex.I * (j * x.angle : ℝ)) * c z j) := fun z => by
    rw [← conj_braket, braket_atomFn hη x (hψ z)]
    congr 2
    simp only [hc]
    refine tsum_eq_sum fun j hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [window_eq_zero_of_le hη hj, Complex.ofReal_zero, zero_mul, zero_mul]
  simp only [h1]
  exact Complex.continuous_conj.comp (continuous_const.mul (continuous_finset_sum _ fun j _ =>
    continuous_const.mul (hcont j)))

/-! ## 2. The model -/

/-- A slot. -/
instance : Nonempty Slot := ⟨⟨0, ⟨0, by norm_num⟩⟩⟩

/-- The slot density as a bound for the size of finite sets. -/
lemma slot_card_le (y : ℂ) (r : ℝ) (hr : 0 ≤ r) (s : Finset Slot)
    (hs : ∀ x ∈ s, ‖x.center - y‖ ≤ r) :
    (s.card : ℝ) ≤ slot_count.choose * (1 + r) ^ 2 := by
  obtain ⟨hfin, hcard⟩ := slot_count.choose_spec.2 y r hr
  refine le_trans ?_ hcard
  rw [← Set.ncard_coe_finset]
  exact_mod_cast Set.ncard_le_ncard (fun x hx => hs x hx) hfin

/-- The decay constants of the coefficients of `W_z ϕ_1` and `W_z ϕ_0`. -/
noncomputable def decayConst (hη : IsCutoff η) (D : ℕ) : ℝ :=
  (excitedState_decay hη D).choose + (coherentState_decay hη D).choose

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) (hη : IsCutoff η) {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ}
  (hφ : Sphere.IsDisorder φ)

/-- The density `h_z(λ, φ)` as a pair interaction on the slots. -/
noncomputable def planeModel : PairModel Slot 𝔅 where
  pos := Slot.center
  density := slot_count.choose
  card_le := slot_card_le
  a := F.a
  car := F.isCAR
  f z x := braket (magTrans z (fockBargmann 1)) (atomFn η x)
  g z x := braket (magTrans z (fockBargmann 0)) (atomFn η x)
  measurable_f x := (continuous_frameCoeff hη (fun z => isLLL_magTrans (isLLL_fockBargmann 1) z)
    (fun z j => coeff_magTrans z 1 j) continuous_excitedCoeff x).measurable
  measurable_g x := by
    simp only [← coherentState_eq_magTrans]
    exact (continuous_frameCoeff hη isLLL_coherentState (fun z j => coeff_coherentState z j)
      continuous_coherentCoeff x).measurable
  bd := decayConst hη
  bd_nonneg D := add_nonneg (excitedState_decay hη D).choose_spec.1
    (coherentState_decay hη D).choose_spec.1
  f_le D z x := by
    have h1 := (coherentState_decay hη D).choose_spec.1
    refine ((excitedState_decay hη D).choose_spec.2 z x).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h1) (by positivity)
  g_le D z x := by
    have h1 := (excitedState_decay hη D).choose_spec.1
    rw [← coherentState_eq_magTrans]
    refine ((coherentState_decay hη D).choose_spec.2 z x).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h1) (by positivity)
  w₂ _ := 1 / Real.pi
  w₁ z := lam / (2 * Real.pi) * φ z
  measurable_w₂ := measurable_const
  measurable_w₁ := hφ.1.const_mul _
  wt := 1
  w₂_le _ := by
    rw [abs_of_nonneg (by positivity), div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  w₁_le z := by
    have h1 := Real.pi_gt_three
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h2 : |lam| / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact mul_le_one₀ h2 (abs_nonneg _) (hφ.2 z)

lemma planeModel_energy (z : ℂ) :
    (F.planeModel hη hlam hφ).energy z = F.density η lam φ z := by
  rw [density, coherentState_eq_magTrans]
  rfl

/-- The lattice system of the plane. -/
noncomputable def planeLattice : LatticeSystem Slot (PairModel.Index Slot) 𝔅 :=
  (F.planeModel hη hlam hφ).family.lattice

instance : Nonempty (PairModel.Index Slot) := inferInstance

/-! ## 3. The seminorms (2.14) -/

variable (η) in
/-- The distance to the slot algebra of a disk, in both languages. -/
lemma iInf_slotAlgebra (x : ℂ) (r : ℝ) (A : 𝔅) :
    ⨅ B : F.slotAlgebra x r, ‖A - B.1‖ₑ =
      ENNReal.ofReal ((F.planeLattice hη hlam hφ).far x r A) := by
  have h1 : (modeAlgebra F.a ((F.planeLattice hη hlam hφ).sites x r) : Set 𝔅) =
      closure (F.slotAlgebra x r : Set 𝔅) := by
    rw [modeAlgebra, StarSubalgebra.topologicalClosure_coe, slotAlgebra]
    congr 3
    ext B
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, LatticeSystem.mem_sites.mp hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, LatticeSystem.mem_sites.mpr hy, rfl⟩
  change _ = ENNReal.ofReal (Metric.infDist A
    (modeAlgebra F.a ((F.planeLattice hη hlam hφ).sites x r) : Set 𝔅))
  rw [h1, Metric.infDist_closure, Metric.infDist,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨0, zero_mem _⟩), Metric.infEDist, iInf_subtype']
  exact iInf_congr fun B => (edist_eq_enorm_sub A B.1).symm

/-- A bound for the seminorm (2.14) of integer order gives localization with constant `2^D M`. -/
lemma locBd_of_locNorm {x : ℂ} {D : ℕ} {M : ℝ} (hM : 0 < M) {A : 𝔅}
    (h : F.locNorm x D A ≤ ENNReal.ofReal M) :
    (F.planeLattice hη hlam hφ).LocBd x D (2 ^ D * M) A := by
  have h1 : ‖A‖ ≤ M := by
    have h2 : ‖A‖ₑ ≤ ENNReal.ofReal M := le_self_add.trans h
    rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hM.le] at h2
  have h2 : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  refine ⟨by positivity, h1.trans (le_mul_of_one_le_left hM.le h2), fun r hr => ?_⟩
  rcases le_total 1 r with h3 | h3
  · have h4 : ENNReal.ofReal ((1 + r) ^ (D : ℝ)) *
        ENNReal.ofReal ((F.planeLattice hη hlam hφ).far x r A) ≤ ENNReal.ofReal M := by
      rw [← F.iInf_slotAlgebra η hη hlam hφ]
      exact (le_iSup (fun r : {r : ℝ // 1 ≤ r} => ENNReal.ofReal ((1 + r.1) ^ (D : ℝ)) *
        ⨅ B : F.slotAlgebra x r.1, ‖A - B.1‖ₑ) ⟨r, h3⟩).trans (le_add_self.trans h)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hM.le,
      Real.rpow_natCast] at h4
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (F.planeLattice hη hlam hφ).far x r A * (1 + r) ^ D
        = (1 + r) ^ D * (F.planeLattice hη hlam hφ).far x r A := mul_comm _ _
      _ ≤ M := h4
      _ ≤ 2 ^ D * M := le_mul_of_one_le_left hM.le h2
  · refine ((F.planeLattice hη hlam hφ).far_le_of_mem (zero_mem _)).trans ?_
    rw [sub_zero, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖A‖ * (1 + r) ^ D ≤ M * 2 ^ D :=
          mul_le_mul h1 (pow_le_pow_left₀ (by positivity) (by linarith) D) (by positivity) hM.le
      _ = 2 ^ D * M := mul_comm _ _

/-- Localization to order `D` bounds all seminorms (2.14) of order at most `D`. -/
lemma locNorm_le_of_locBd {x : ℂ} {D : ℕ} {C : ℝ} {A : 𝔅}
    (h : (F.planeLattice hη hlam hφ).LocBd x D C A) {l : ℝ} (hl : l ≤ D) :
    F.locNorm x l A ≤ ENNReal.ofReal (2 * C) := by
  have hC := h.pos
  have h1 : ENNReal.ofReal (2 * C) = ENNReal.ofReal C + ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_add hC.le hC.le]
    congr 1
    ring
  rw [h1]
  refine add_le_add ?_ (iSup_le fun r => ?_)
  · rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal h.norm_le
  · have hr : (0 : ℝ) ≤ r.1 := zero_le_one.trans r.2
    rw [F.iInf_slotAlgebra η hη hlam hφ, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (1 + r.1) ^ l ≤ (1 + r.1) ^ D := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hl
    have h3 : 0 ≤ (F.planeLattice hη hlam hφ).far x r.1 A := Metric.infDist_nonneg
    calc (1 + r.1) ^ l * (F.planeLattice hη hlam hφ).far x r.1 A
        ≤ (1 + r.1) ^ D * (C * ((1 + r.1) ^ D)⁻¹) :=
          mul_le_mul h2 (h.far_le r.1 hr) h3 (by positivity)
      _ = C := by field_simp

/-- Rapidly local observables are the elements of `A_LLL` that are localized to every order. -/
lemma isRapid_iff {A : 𝔅} : F.IsRapid η A ↔ A ∈ F.lllAlgebra η ∧
    ∀ D : ℕ, ∃ C, (F.planeLattice hη hlam hφ).LocBd 0 D C A := by
  refine and_congr_right fun _ => ⟨fun h D => ?_, fun h l _ => ?_⟩
  · have h1 : F.locNorm 0 ((D + 1 : ℕ) : ℝ) A < ⊤ := h _ (by positivity)
    set M := (F.locNorm 0 ((D + 1 : ℕ) : ℝ) A).toReal + 1 with hM
    have hM0 : 0 < M := by positivity
    have h2 : F.locNorm 0 ((D + 1 : ℕ) : ℝ) A ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal h1.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h3 := F.locBd_of_locNorm hη hlam hφ hM0 h2
    refine ⟨_, h3.pos, h3.norm_le, fun r hr => (h3.far_le r hr).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ h3.pos.le
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (Nat.le_succ D))
  · obtain ⟨D, hD⟩ := exists_nat_ge l
    obtain ⟨C, hC⟩ := h D
    exact (F.locNorm_le_of_locBd hη hlam hφ hC hD).trans_lt ENNReal.ofReal_lt_top

end SlotFermions

end LaughlinFQHE.Plane
