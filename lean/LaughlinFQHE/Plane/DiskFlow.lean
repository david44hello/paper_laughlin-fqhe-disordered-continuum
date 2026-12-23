/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.DiskCurrent
public import LaughlinFQHE.Plane.HallClauses
public import LaughlinFQHE.Plane.PathDensity
public import LaughlinFQHE.Plane.PathTime
public import LaughlinFQHE.Plane.SlotFlow

/-!
# The two flows and the particle number of a disk

The flow of the pinning path moves the particle number `N_{B_R}` by `O(1/R)` in norm. The spectral flow of the
disorder moves it by an observable on which a functional that decays like `1/|x|²` on neutral observables around `x`
has the size `O(1/R)`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract Sphere

variable {𝔅 : Type} [CStarAlgebra 𝔅]

/-- A functional of an integral is at most the integral of a bound of its values, also if the integral is zero
because the function is not integrable. -/
lemma norm_map_integral_le {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace X] {μ : Measure X} (L : E →L[ℂ] ℂ) {f : X → E} {g : X → ℝ} (hg : Integrable g μ)
    (h : ∀ x, ‖L (f x)‖ ≤ g x) : ‖L (∫ x, f x ∂μ)‖ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [← L.integral_comp_comm hf]
    exact norm_integral_le_of_norm_le hg (Eventually.of_forall h)
  · rw [integral_undef hf, map_zero, norm_zero]
    exact integral_nonneg fun x => (norm_nonneg _).trans (h x)

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- The restriction of a functional to `A_LLL`. -/
def restrictLLL (η : ℝ → ℝ) (ξ : 𝔅 →L[ℂ] ℂ) : F.lllAlgebra η →L[ℂ] ℂ where
  toFun A := ξ A
  map_add' A B := map_add ξ (A : 𝔅) B
  map_smul' c A := map_smul ξ c (A : 𝔅)
  cont := ξ.continuous.comp continuous_subtype_val

/-- The density `c*(k_z) c(k_z)` is a neutral element of `A_LLL`. -/
lemma coherent_mem (hη : IsCutoff η) (z : ℂ) :
    star (F.field η (coherentState z)) * F.field η (coherentState z) ∈ F.lllAlgebra η ∧
      F.IsNeutral (star (F.field η (coherentState z)) * F.field η (coherentState z)) :=
  ⟨mul_mem (star_mem (F.field_mem (isLLL_coherentState z))) (F.field_mem (isLLL_coherentState z)),
    fun θ => F.gauge_star_mul_self θ (phase_mul θ) (F.gauge_field hη (isLLL_coherentState z) θ)⟩

/-- The density `c*(k_z) c(k_z)` is localized around `z` to every order. -/
lemma exists_coherent_local (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
    (F.roof hη).LocBd z D C (star (F.field η (coherentState z)) * F.field η (coherentState z)) := by
  obtain ⟨c, hc, h⟩ := F.locBd_smear hη D
  obtain ⟨B, hB, hle⟩ := coherentState_decay hη (D + 4)
  refine ⟨3 * (c * (B + 1) * (c * (B + 1))), by positivity, fun z => ?_⟩
  have h1 := (h z (B + 1) (fun x => braket (coherentState z) (atomFn η x)) (by positivity) fun x =>
    (hle z x).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).2
  exact h1.star.mul h1

/-- The particle number of a disk is localized to every order. -/
lemma exists_locBd_disk (D : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C, (F.roof hη).LocBd 0 D C (F.diskNumber η R) := by
  obtain ⟨C, hC, h⟩ := F.exists_coherent_local hη D
  obtain ⟨hi, heq⟩ := F.diskNumber_eq_integral hη hR
  have h1 : ∀ z : ℂ, (F.roof hη).LocBd 0 D (C * (1 + ‖z‖) ^ D)
      (star (F.field η (coherentState z)) * F.field η (coherentState z)) := fun z => by
    have h2 := (h z).recenter 0
    rwa [sub_zero] at h2
  have hc : IntegrableOn (fun z : ℂ => C * (1 + ‖z‖) ^ D) {z : ℂ | ‖z‖ ≤ R} := by
    have h3 : {z : ℂ | ‖z‖ ≤ R} = Metric.closedBall 0 R := by
      ext z
      simp
    rw [h3]
    exact (by fun_prop : Continuous fun z : ℂ => C * (1 + ‖z‖) ^ D).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have h4 := LatticeSystem.LocBd.integral_family hi hc (fun z => (h1 z).norm_le)
    (fun z r hr => (h1 z).far_le r hr) (M := (∫ z in {z : ℂ | ‖z‖ ≤ R}, C * (1 + ‖z‖) ^ D) + 1)
    (by
      have : 0 ≤ ∫ z in {z : ℂ | ‖z‖ ≤ R}, C * (1 + ‖z‖) ^ D := integral_nonneg fun z => by positivity
      linarith) (by linarith)
  have h5 := h4.smul (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
  rw [Complex.coe_smul, ← heq] at h5
  exact ⟨_, h5⟩

section General

variable {I : Type} [Nonempty I] {Λ : LatticeSystem Slot I 𝔅}

/-- **Functionals of the filtered derivation of the particle number of a disk.** The derivation of `V` is given by
the densities `X_z`, localized around `z` with the constant `K(z)`. The functional `ζ` has at most the size
`c₁ (1+|t|)^m d(z) K'` on the evolution of neutral observables around `z`, and `K(z) d(z) ≤ (1+|z|)⁻²`. -/
theorem exists_functional_disk_le
    (hloc : ∀ (p : ℂ) (D : ℕ) (C : ℝ) (A : 𝔅), Λ.LocBd p D C A ↔ (F.roof hη).LocBd p D C A)
    {W : ℝ → ℝ} (hW : HasMoments W) (m : ℕ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S V : TimeSystem Λ) (r : ℝ) (τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η),
      (∀ t (A : F.lllAlgebra η), (τ t A : 𝔅) = (S.slice r).flow t A) →
      (∀ t θ (A A' : F.lllAlgebra η), (A' : 𝔅) = F.gauge θ A → (τ t A' : 𝔅) = F.gauge θ (τ t A)) →
      ∀ (X : ℂ → F.lllAlgebra η) (K d : ℂ → ℝ), (∀ z, F.IsNeutral (X z : 𝔅)) →
      (∀ z, (F.roof hη).LocBd z 40 (K z) (X z : 𝔅)) → (∀ z, 0 ≤ d z) →
      (∀ z, K z * d z ≤ ((1 + ‖z‖) ^ 2)⁻¹) →
      (∀ (p : ℂ) (C : ℝ) (B : 𝔅), (F.roof hη).LocBd p 4 C B →
        (V.slice r).der B = Complex.I • ∫ z, ((X z : 𝔅) * B - B * X z)) →
      ∀ ζ : F.lllAlgebra η →L[ℂ] ℂ, (∀ (t : ℝ) (z : ℂ) (K' : ℝ) (Y : F.lllAlgebra η),
        F.IsNeutral (Y : 𝔅) → (F.roof hη).LocBd z 8 K' (Y : 𝔅) →
          ‖ζ (τ t Y)‖ ≤ c₁ * (1 + |t|) ^ m * d z * K') →
      ∀ R : ℝ, 0 < R → ∀ N : F.lllAlgebra η, (N : 𝔅) = F.diskNumber η R →
        ∃ E : F.lllAlgebra η, (E : 𝔅) = filteredDer S V W r (N : 𝔅) ∧ ‖ζ E‖ ≤ C / (1 + R) := by
  obtain ⟨c, hc, hcomm⟩ := F.exists_comm_disk_local hη
  obtain ⟨C₅, hC₅, hcirc⟩ := exists_integral_circle_le
  set G : ℝ := Λ.growthConst 16 + Λ.growthConst 40 + 1 with hG
  have h16 := Λ.growthConst_nonneg 16
  have h40 := Λ.growthConst_nonneg 40
  have hG1 : 1 ≤ G := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hw0 := wMoment_nonneg W (m + 43)
  refine ⟨c₁ * c * G * C₅ * wMoment W (m + 43), by positivity, ?_⟩
  intro S V r τ hτ hgauge X K d hXn hXl hd hKd hder ζ hζ R hR N hN
  have hNn : F.IsNeutral (N : 𝔅) := by
    rw [hN]
    exact (F.hasSum_diskNumber hη hR).2.2
  -- the time evolution keeps the localization
  have hgrow : ∀ (t : ℝ) (D : ℕ), 1 ≤ D → ∀ (p : ℂ) (C : ℝ) (A : F.lllAlgebra η),
      (F.roof hη).LocBd p D C (A : 𝔅) → (F.roof hη).LocBd p D (Λ.tgrowth D t * C) (τ t A : 𝔅) :=
    fun t D hD p C A hA => by
      rw [hτ, ← hloc]
      exact (S.locBd_slice (s := r)).mp (LatticeSystem.LocBd.flow_tgrowth hD
        ((S.locBd_slice (s := r)).mpr ((hloc _ _ _ _).mpr hA)) le_rfl)
  have hgrow' : ∀ (t : ℝ) (D : ℕ) (p : ℂ) (C : ℝ) (A : F.lllAlgebra η), D = 16 ∨ D = 40 →
      (F.roof hη).LocBd p D C (A : 𝔅) →
        (F.roof hη).LocBd p D (G * (1 + |t|) ^ 43 * C) (τ t A : 𝔅) := fun t D p C A hD hA => by
    have h1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have h3 := hA.pos
    rcases hD with rfl | rfl
    · refine (hgrow t 16 (by norm_num) p C A hA).mono le_rfl (mul_le_mul_of_nonneg_right ?_ h3.le)
      refine (Λ.tgrowth_le 16 t).trans (mul_le_mul (by linarith) ?_ (by positivity) hG0)
      exact pow_le_pow_right₀ h1 (by norm_num)
    · refine (hgrow t 40 (by norm_num) p C A hA).mono le_rfl (mul_le_mul_of_nonneg_right ?_ h3.le)
      exact (Λ.tgrowth_le 40 t).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hneutral : ∀ (t : ℝ) (A : F.lllAlgebra η), F.IsNeutral (A : 𝔅) → F.IsNeutral (τ t A : 𝔅) :=
    fun t A hA θ => ((hgauge t θ A A (hA θ).symm)).symm
  obtain ⟨K₀, hK₀⟩ := F.exists_locBd_disk hη 4 hR
  rw [← hN] at hK₀
  set Y : ℝ → ℂ → F.lllAlgebra η := fun t z => X z * τ (-t) N - τ (-t) N * X z with hY
  set D : ℝ → F.lllAlgebra η := fun t => Complex.I • ∫ z, Y t z with hD
  have hDder : ∀ t, (D t : 𝔅) = (V.slice r).der ((S.slice r).flow (-t) N) := fun t => by
    rw [← hτ, hder 0 _ _ (hgrow (-t) 4 (by norm_num) 0 _ N hK₀)]
    exact congrArg (fun B : 𝔅 => Complex.I • B) (F.coe_integral_lll (Y t))
  have hYb : ∀ t z, ‖(F.transported η ζ (τ t)) (Y t z)‖ ≤ c₁ * c * G * (1 + |t|) ^ (m + 43) *
      (((1 + ‖z‖) ^ 2)⁻¹ * ((1 + |‖z‖ - R|) ^ 4)⁻¹) := fun t z => by
    have h1 : (1 : ℝ) ≤ 1 + |(-t)| := by linarith [abs_nonneg (-t)]
    have h2 : 1 ≤ G * (1 + |(-t)|) ^ 43 := one_le_mul_of_one_le_of_one_le hG1 (one_le_pow₀ h1)
    have h3 := hcomm (τ (-t)) (G * (1 + |(-t)|) ^ 43) h2 (hgauge (-t))
      (fun D p C A hD hA => hgrow' (-t) D p C A hD hA) R z (K z) (X z) N hR hN (hXn z) (hXl z)
    have hn : F.IsNeutral (Y t z : 𝔅) := fun θ => by
      change F.gauge θ ((X z : 𝔅) * τ (-t) N - τ (-t) N * X z) = _
      rw [map_sub, map_mul, map_mul, hXn z θ, hneutral (-t) N hNn θ]
      rfl
    refine (hζ t z _ (Y t z) hn h3).trans ?_
    rw [abs_neg]
    have h5 := mul_le_mul_of_nonneg_left (hKd z)
      (show 0 ≤ c₁ * c * G * (1 + |t|) ^ (m + 43) * ((1 + |‖z‖ - R|) ^ 4)⁻¹ by positivity)
    calc c₁ * (1 + |t|) ^ m * d z * (c * (G * (1 + |t|) ^ 43) * K z * ((1 + |‖z‖ - R|) ^ 4)⁻¹)
        = c₁ * c * G * (1 + |t|) ^ (m + 43) * ((1 + |‖z‖ - R|) ^ 4)⁻¹ * (K z * d z) := by
          rw [pow_add]
          ring
      _ ≤ _ := h5
      _ = _ := by ring
  have hDb : ∀ t, ‖ζ (τ t (D t))‖ ≤ c₁ * c * G * (1 + |t|) ^ (m + 43) * (C₅ / (1 + R)) := fun t => by
    have h1 : ζ (τ t (D t)) = Complex.I • (F.transported η ζ (τ t)) (∫ z, Y t z) := by
      rw [← map_smul]
      rfl
    rw [h1, norm_smul, Complex.norm_I, one_mul]
    refine (norm_map_integral_le _ ((hcirc R hR.le).1.const_mul _) (hYb t)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hcirc R hR.le).2 (by positivity)
  refine ⟨∫ t, W t • τ t (D t), ?_, ?_⟩
  · refine (F.coe_integral_lll fun t => W t • τ t (D t)).trans (integral_congr_ae
      (Eventually.of_forall fun t => ?_))
    change W t • (τ t (D t) : 𝔅) = _
    rw [hτ, hDder]
  · refine (norm_map_integral_le ζ (g := fun t => c₁ * c * G * (C₅ / (1 + R)) *
      (|W t| * (1 + |t|) ^ (m + 43))) ((hW.integrable_abs_mul _).const_mul _) fun t => ?_).trans ?_
    · rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hDb t) (abs_nonneg _)).trans (le_of_eq (by ring))
    · rw [integral_const_mul]
      change c₁ * c * G * (C₅ / (1 + R)) * wMoment W (m + 43) ≤ _
      exact le_of_eq (by ring)

end General

/-- `1/(1 + |z|²/2) ≤ 4/(1 + |z|)²`. -/
lemma inv_chartRho_le (z : ℂ) : (chartRho z)⁻¹ ≤ 4 * ((1 + ‖z‖) ^ 2)⁻¹ := by
  have h1 := norm_nonneg z
  have h2 : (1 + ‖z‖) ^ 2 ≤ 4 * chartRho z := by
    unfold chartRho
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have h3 : 0 < chartRho z := zero_lt_one.trans_le (one_le_chartRho z)
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h3 (by positivity)]
  linarith

/-- **The flow of the pinning path moves the particle number of a disk by `O(1/R)`.** -/
theorem exists_path_disk_le {j : ℝ → ℝ} (hj : HasMoments j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : ℕ → ℝ → 𝔅) (α : ℝ → 𝔅 → 𝔅),
      IsLimitFlow (F.planePath hη).energyFam.sys (F.planePath hη).potFam.sys j w α →
      ∀ s, |s| ≤ 1 → ∀ R, 0 < R → ‖α s (F.diskNumber η R) - F.diskNumber η R‖ ≤ C / (1 + R) := by
  obtain ⟨C₄, hC₄, hdl⟩ := F.exists_path_dens_local hη 40
  obtain ⟨C, hC, h⟩ := F.exists_functional_disk_le hη (Λ := F.pathRoof hη)
    (fun p D C A => F.locBd_pathRoof hη) hj 0 (c₁ := 4 * C₄) (by positivity)
  refine ⟨C, hC, fun w α hα s hs R hR => ?_⟩
  obtain ⟨K₀, hK₀⟩ := F.exists_locBd_disk hη 4 hR
  refine hα.near s hs 0 K₀ _ _ ((F.locBd_pathRoof hη).mpr hK₀) fun r hr => ?_
  choose τ hτ hτg using fun t => F.exists_path_dynamics hη hr t
  have hmem := (F.hasSum_diskNumber hη hR).2.1
  have key : ∀ ξ : 𝔅 →L[ℂ] ℂ, ‖ξ‖ ≤ 1 →
      ‖ξ (filteredDer (F.planePath hη).energyFam.sys (F.planePath hη).potFam.sys j r
        (F.diskNumber η R))‖ ≤ C / (1 + R) := fun ξ hξ => by
    obtain ⟨E, hE, hle⟩ := h (F.planePath hη).energyFam.sys (F.planePath hη).potFam.sys r τ hτ
      (fun t θ A A' hAA => hτg t θ A A' hAA)
      (fun z => ⟨_, (F.path_dens_mem hη r z).1⟩) (fun z => C₄ * (chartRho z)⁻¹) (fun _ => (4 * C₄)⁻¹)
      (fun z => (F.path_dens_mem hη r z).2) (fun z => hdl r z) (fun _ => by positivity)
      (fun z => by
        have h1 := inv_chartRho_le z
        have h2 : C₄ * (chartRho z)⁻¹ * (4 * C₄)⁻¹ = 1 / 4 * (chartRho z)⁻¹ := by
          field_simp
        rw [h2]
        linarith)
      (fun p C B hB => (F.planePath hη).potFam.der_sys ((F.locBd_pathRoof hη).mpr hB) r)
      (F.restrictLLL η ξ) (fun t z K' Y _ hY => by
        have h1 : ‖(τ t Y : 𝔅)‖ = ‖(Y : 𝔅)‖ := (StarAlgEquiv.isometry (τ t)).norm_map_of_map_zero (map_zero _) Y
        have h2 : (4 * C₄) * (1 + |t|) ^ 0 * (4 * C₄)⁻¹ * K' = K' := by
          field_simp
        rw [h2]
        change ‖ξ (τ t Y : 𝔅)‖ ≤ K'
        refine (ξ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hξ).trans ?_)
        rw [h1]
        exact hY.norm_le) R hR ⟨_, hmem⟩ rfl
    exact (congrArg (fun B : 𝔅 => ‖ξ B‖) hE).symm.trans_le hle
  obtain ⟨ξ, h1, h2⟩ := exists_dual_vector'' ℂ (filteredDer (F.planePath hη).energyFam.sys
    (F.planePath hη).potFam.sys j r (F.diskNumber η R))
  have h3 := key ξ h1
  rwa [h2, RCLike.norm_ofReal, abs_norm] at h3

/-- The derivation of the disorder potential as an integral over the densities. -/
lemma der_disorder {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {p : ℂ} {C : ℝ} {B : 𝔅}
    (hB : (F.roof hη).LocBd p 4 C B) (r : ℝ) : ((F.planeCoeffs hη hφ).pot.slice r).der B =
      Complex.I • ∫ z, ((((1 / (2 * Real.pi) * φ z : ℝ) : ℂ) •
        (star (F.field η (coherentState z)) * F.field η (coherentState z))) * B -
        B * (((1 / (2 * Real.pi) * φ z : ℝ) : ℂ) •
          (star (F.field η (coherentState z)) * F.field η (coherentState z)))) := by
  set c := F.planeCoeffs hη hφ with hc
  have : Nonempty Slot := ⟨⟨0, 0⟩⟩
  have hb : ∀ s, (c.model s).family.lattice.LocBd p 4 C B := fun s => (c.locBd_model s).mpr hB
  have hi : ∀ s, Integrable fun z => (c.model s).energy z * B - B * (c.model s).energy z := fun s => by
    simpa only [PairModel.family_dens] using DensityFamily.integrable_comm_dens (hb s)
  rw [c.der_pot hB r, c.der_sys hB 1, c.der_sys hB 0, ← smul_sub, ← integral_sub (hi 1) (hi 0)]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun z => ?_))
  have h1 : (c.model 1).energy z - (c.model 0).energy z = ((1 / (2 * Real.pi) * φ z : ℝ) : ℂ) •
      (star (F.field η (coherentState z)) * F.field η (coherentState z)) := by
    have e1 : (c.model 1).w₁ z = 1 / (2 * Real.pi) * φ z := by
      change clamp 1 * (1 / (2 * Real.pi) * φ z) = _
      have : clamp 1 = 1 := by simp [clamp]
      rw [this, one_mul]
    have e0 : (c.model 0).w₁ z = 0 := by
      change clamp 0 * (1 / (2 * Real.pi) * φ z) = _
      have : clamp 0 = 0 := by simp [clamp]
      rw [this, zero_mul]
    have e2 : ∀ s, (c.model s).smear ((c.model s).g z) = F.field η (coherentState z) := fun s => by
      rw [coherentState_eq_magTrans]
      rfl
    have e3 : (c.model 1).pair z = (c.model 0).pair z := rfl
    have e4 : (c.model 1).w₂ z = (c.model 0).w₂ z := rfl
    unfold PairModel.energy
    rw [e1, e0, e2, e2, e3, e4, Complex.ofReal_zero, zero_smul, add_zero, add_sub_cancel_left]
  refine Eq.trans ?_ (congrArg (fun Z : 𝔅 => Z * B - B * Z) h1)
  change (c.model 1).energy z * B - B * (c.model 1).energy z -
    ((c.model 0).energy z * B - B * (c.model 0).energy z) =
      ((c.model 1).energy z - (c.model 0).energy z) * B - B * ((c.model 1).energy z - (c.model 0).energy z)
  noncomm_ring

/-- **The spectral flow of the disorder and the particle number of a disk.** A functional that has at most the size
`C' K/|x|²` on neutral observables around `x` sees the change of `N_{B_R}` under the flow as `O(1/R)`, uniformly in
the coupling and the potential. -/
theorem exists_disorder_disk_le {W : ℝ → ℝ} (hW : HasMoments W) {C' : ℝ} (hC' : 0 ≤ C') : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) (w : ℕ → ℝ → 𝔅) (αs : ℝ → 𝔅 → 𝔅),
      IsLimitFlow (F.planeCoeffs hη hφ).sys (F.planeCoeffs hη hφ).pot W w αs →
      (∀ s, ∀ᶠ q in atTop, F.IsNeutral (w q s)) →
      (∀ s, |s| ≤ 1 → ∃ β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η, ∀ A : F.lllAlgebra η,
        (β A : 𝔅) = αs s A) →
      ∀ ζ : F.lllAlgebra η →L[ℂ] ℂ, (∀ A, ‖ζ A‖ ≤ 2 * ‖A‖) →
      (∀ (x : ℂ) (K : ℝ) (O : F.lllAlgebra η), x ≠ 0 → F.IsNeutral (O : 𝔅) →
        (F.roof hη).LocBd x 8 K (O : 𝔅) → ‖ζ O‖ ≤ C' * K / ‖x‖ ^ 2) →
      ∀ lam, |lam| ≤ 1 → ∀ β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η,
        (∀ A : F.lllAlgebra η, (β A : 𝔅) = αs lam A) →
        ∀ R, 0 < R → ∀ N : F.lllAlgebra η, (N : 𝔅) = F.diskNumber η R →
          ‖ζ (β N) - ζ N‖ ≤ C / (1 + R) := by
  obtain ⟨C₄, hC₄, hdl⟩ := F.exists_coherent_local hη 40
  set P := TimeSystem.pieceGrowth (F.roof hη) W 8 with hP
  set G := (F.roof hη).growthConst 8 with hG
  have hG0 : 0 ≤ G := (F.roof hη).growthConst_nonneg 8
  obtain ⟨C, hC, h⟩ := F.exists_functional_disk_le hη (Λ := F.roof hη) (fun p D C A => Iff.rfl) hW 11
    (c₁ := 2 * C₄ * (4 * C' * |P| * G + 8 * |P| * G)) (by positivity)
  refine ⟨C, hC, fun {φ} hφ w αs hα hwn hβs ζ hζ hζl lam hlam β hβ R hR N hN => ?_⟩
  obtain ⟨K₀, hK₀⟩ := F.exists_locBd_disk hη 4 hR
  rw [← hN] at hK₀
  obtain ⟨ξ, hξ, -⟩ := exists_extension_norm_eq (𝕜 := ℂ)
    (Subalgebra.toSubmodule (F.lllAlgebra η).toSubalgebra) ζ
  have hξ' : ∀ A : F.lllAlgebra η, ξ (A : 𝔅) = ζ A := hξ
  have hlll : F.lllAlgebra η ≤ (F.roof hη).quasi := by
    rw [roof_quasi]
    exact F.lllAlgebra_le_allSlots hη
  have h1 := hα.functional lam hlam 0 K₀ (C / (1 + R)) N ξ hK₀ fun r hr => ?_
  · rwa [map_sub, hξ', ← hβ, hξ'] at h1
  obtain ⟨βr, hβr⟩ := hβs r hr
  set τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η := fun t =>
    (F.planeLattice hη hr hφ).flowEquiv (F.lllAlgebra η) (F.lll_le_quasi hη hr hφ)
      (F.flow_mem_lll hη hr hφ) t with hτdef
  have hτ : ∀ t (A : F.lllAlgebra η), (τ t A : 𝔅) = ((F.planeCoeffs hη hφ).sys.slice r).flow t A :=
    fun t A => congrFun (F.flow_slice hη hr hφ t) (A : 𝔅)
  have hτg : ∀ t θ (A A' : F.lllAlgebra η), (A' : 𝔅) = F.gauge θ A →
      (τ t A' : 𝔅) = F.gauge θ (τ t A) := fun t θ A A' hA => by
    change (F.planeLattice hη hr hφ).flow t (A' : 𝔅) = F.gauge θ ((F.planeLattice hη hr hφ).flow t (A : 𝔅))
    rw [hA, F.gauge_flow hη hr hφ θ t A.2]
  have hcoef : ∀ z, ‖((1 / (2 * Real.pi) * φ z : ℝ) : ℂ)‖ ≤ 1 := fun z => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine mul_le_one₀ (abs_ratio_le (by positivity) ?_) (abs_nonneg _) (hφ.2 z)
    rw [abs_one]
    linarith [Real.pi_gt_three]
  -- the functional on the evolution of a neutral observable around `z`
  have hbd : ∀ (t : ℝ) (z : ℂ) (K' : ℝ) (Y : F.lllAlgebra η), F.IsNeutral (Y : 𝔅) →
      (F.roof hη).LocBd z 8 K' (Y : 𝔅) → ‖(F.transported η ζ βr) (τ t Y)‖ ≤
        2 * C₄ * (4 * C' * |P| * G + 8 * |P| * G) * (1 + |t|) ^ 11 *
          ((2 * C₄)⁻¹ * ((1 + ‖z‖) ^ 2)⁻¹) * K' := by
    intro t z K' Y hYn hYl
    have hK' := hYl.pos
    have t1 : (F.roof hη).LocBd z 8 ((F.roof hη).tgrowth 8 t * K') (τ t Y : 𝔅) := by
      rw [hτ]
      exact ((F.planeCoeffs hη hφ).sys.locBd_slice (s := r)).mp (LatticeSystem.LocBd.flow_tgrowth (by norm_num)
        (((F.planeCoeffs hη hφ).sys.locBd_slice (s := r)).mpr hYl) le_rfl)
    have t2 := hα.locBd r hr 8 z _ (τ t Y : 𝔅) (hlll (τ t Y).2) t1
    rw [← hβr] at t2
    have t3 : F.IsNeutral (βr (τ t Y) : 𝔅) := by
      rw [hβr]
      exact F.neutral_limitFlow hα hr (hwn r) (hlll (τ t Y).2) fun θ => (hτg t θ Y Y (hYn θ).symm).symm
    have hM : P * ((F.roof hη).tgrowth 8 t * K') ≤ |P| * G * (1 + |t|) ^ 11 * K' := by
      have h1 := (F.roof hη).tgrowth_le 8 t
      have h2 := (F.roof hη).tgrowth_nonneg 8 t
      calc P * ((F.roof hη).tgrowth 8 t * K') ≤ |P| * ((G * (1 + |t|) ^ 11) * K') :=
            mul_le_mul (le_abs_self P) (mul_le_mul_of_nonneg_right h1 hK'.le) (by positivity) (abs_nonneg _)
        _ = _ := by ring
    set M := |P| * G * (1 + |t|) ^ 11 * K' with hMdef
    have hM0 : 0 ≤ M := by positivity
    have goal : ‖ζ (βr (τ t Y))‖ ≤ (4 * C' + 8) * M * ((1 + ‖z‖) ^ 2)⁻¹ := by
      have hz := norm_nonneg z
      by_cases hz1 : 1 ≤ ‖z‖
      · have hz0 : z ≠ 0 := fun h0 => by
          rw [h0, norm_zero] at hz1
          linarith
        refine (hζl z _ _ hz0 t3 t2).trans ?_
        have i1 : 1 / ‖z‖ ^ 2 ≤ 4 * ((1 + ‖z‖) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc C' * (P * ((F.roof hη).tgrowth 8 t * K')) / ‖z‖ ^ 2
            = C' * (P * ((F.roof hη).tgrowth 8 t * K')) * (1 / ‖z‖ ^ 2) := by ring
          _ ≤ C' * M * (4 * ((1 + ‖z‖) ^ 2)⁻¹) := mul_le_mul (mul_le_mul_of_nonneg_left hM hC') i1
              (by positivity) (by positivity)
          _ ≤ _ := by
            have : 0 ≤ 8 * M * ((1 + ‖z‖) ^ 2)⁻¹ := by positivity
            linarith
      · rw [not_le] at hz1
        refine (hζ _).trans ?_
        have i1 : ‖βr (τ t Y)‖ ≤ M := t2.norm_le.trans hM
        have i2 : 1 ≤ 4 * ((1 + ‖z‖) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          nlinarith
        have i3 : 0 ≤ C' * M * ((1 + ‖z‖) ^ 2)⁻¹ := by positivity
        have i4 := mul_le_mul_of_nonneg_left i2 hM0
        linarith
    change ‖ζ (βr (τ t Y))‖ ≤ _
    refine goal.trans (le_of_eq ?_)
    rw [hMdef]
    field_simp
  obtain ⟨E, hE, hle⟩ := h (F.planeCoeffs hη hφ).sys (F.planeCoeffs hη hφ).pot r τ hτ hτg
    (fun z => ((1 / (2 * Real.pi) * φ z : ℝ) : ℂ) • ⟨_, (F.coherent_mem hη z).1⟩) (fun _ => 2 * C₄)
    (fun z => (2 * C₄)⁻¹ * ((1 + ‖z‖) ^ 2)⁻¹)
    (fun z θ => by
      change F.gauge θ (((1 / (2 * Real.pi) * φ z : ℝ) : ℂ) • (_ : 𝔅)) = ((1 / (2 * Real.pi) * φ z : ℝ) : ℂ) • _
      rw [map_smul, (F.coherent_mem hη z).2 θ])
    (fun z => ((hdl z).smul _).mono le_rfl
      (mul_le_mul_of_nonneg_right (by linarith [hcoef z]) hC₄.le))
    (fun z => by positivity)
    (fun z => le_of_eq (by field_simp))
    (fun p C B hB => F.der_disorder hη hφ hB r) (F.transported η ζ βr) hbd R hR N hN
  have h5 : ξ (αs r (E : 𝔅)) = ζ (βr E) := by rw [← hβr, hξ']
  exact (congrArg (fun B : 𝔅 => ‖ξ (αs r B)‖) hE).symm.trans_le ((congrArg norm h5).trans_le hle)

end SlotFermions

end LaughlinFQHE.Plane
