/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.GappedResolvent
public import LaughlinFQHE.Plane.BulkGap
public import LaughlinFQHE.Plane.Dressing

/-!
# Linear response of the gapped ground state

In every GNS representation of the ground state on the neutral algebra the operators `Ĥ + ε π(Q)` have a
unique ground vector for small `ε`, and the derivative of `⟨Ω_ε, π(J + ε J') Ω_ε⟩` at `ε = 0` is
`ω(J') - ω([Y, J])` with `Y = -i I(Q)`: the reduced resolvent is the filtered dressing
(`exists_response`).
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped InnerProductSpace Topology
open MeasureTheory Filter Abstract

/-- Inner products of cyclic vectors. -/
lemma GNSData.inner_rep {𝔄 : Type} [CStarAlgebra 𝔄] {ω : 𝔄 →L[ℂ] ℂ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R : GNSData ω H) (A B : 𝔄) :
    ⟪R.rep A R.vec, R.rep B R.vec⟫_ℂ = ω (star A * B) := by
  rw [← R.apply, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
    mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {NStar : ℕ}
  {ω : F.lllAlgebra η →L[ℂ] ℂ} (hω : F.IsGroundLimit η NStar lam φ ω) {Fil W : ℝ → ℝ}
  (hF : IsFilter (1 / 50) Fil W)

/-- An element of the neutral algebra, seen in `A_LLL`. -/
def toLLL (A : F.neutralAlgebra η) : F.lllAlgebra η := ⟨A.1, A.2.1⟩

/-- The dressing on the neutral algebra. -/
noncomputable def dressN (hW : Integrable W) (A : F.neutralAlgebra η) : F.neutralAlgebra η :=
  ⟨F.dressL hη hlam hφ hW (F.toLLL A), Subtype.property _, F.dressL_neutral hη hlam hφ hW A.2.2⟩

lemma continuous_neutralFlow (A : F.neutralAlgebra η) :
    Continuous fun t => F.neutralFlow hη hlam hφ t A :=
  (LatticeSystem.continuous_flow _ (F.lll_le_quasi hη hlam hφ A.2.1)).subtype_mk _

lemma isClosed_neutral : IsClosed (F.neutralAlgebra η : Set 𝔅) := by
  have h1 : (F.neutralAlgebra η : Set 𝔅) =
      (F.lllAlgebra η : Set 𝔅) ∩ ⋂ θ : ℝ, {A | F.gauge θ A = A} := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [h1]
  exact (isClosed_lllAlgebra F η).inter (isClosed_iInter fun θ =>
    isClosed_eq (F.gaugeCLM θ).continuous continuous_id)

/-- The dressing on the neutral algebra as an integral there. -/
lemma dressN_eq (hW : Integrable W) (A : F.neutralAlgebra η) :
    Integrable (fun t => W t • F.neutralFlow hη hlam hφ t A) ∧
    ∫ t, W t • F.neutralFlow hη hlam hφ t A = F.dressN hη hlam hφ hW A := by
  have hc := F.continuous_neutralFlow hη hlam hφ A
  have hi : Integrable fun t => W t • F.neutralFlow hη hlam hφ t A := by
    refine (hW.norm.mul_const ‖A‖).mono' (hW.aestronglyMeasurable.smul hc.aestronglyMeasurable)
      (.of_forall fun t => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (StarAlgEquiv.norm_map (F.neutralFlow hη hlam hφ t) A).le
      (norm_nonneg _)
  refine ⟨hi, Subtype.ext ?_⟩
  have hSc : IsClosed (((Subalgebra.toSubmodule (F.neutralAlgebra η).toSubalgebra).restrictScalars ℝ :
    Submodule ℝ 𝔅) : Set 𝔅) := F.isClosed_neutral
  have : CompleteSpace ((Subalgebra.toSubmodule (F.neutralAlgebra η).toSubalgebra).restrictScalars ℝ :
    Submodule ℝ 𝔅) := hSc.completeSpace_coe
  have h1 := (((Subalgebra.toSubmodule (F.neutralAlgebra η).toSubalgebra).restrictScalars ℝ :
    Submodule ℝ 𝔅).subtypeₗᵢ.integral_comp_comm (μ := volume)
      fun t => W t • F.neutralFlow hη hlam hφ t A)
  exact h1.symm.trans (F.coe_dressL hη hlam hφ hW (F.toLLL A)).symm

include hω in
/-- (4.9) on the neutral algebra. -/
lemma filter_identity_neutral {A B B' : F.neutralAlgebra η}
    (hd : HasDerivAt (fun t => F.neutralFlow hη hlam hφ t B) B' 0) :
    F.restrictNeutral η ω (A * F.dressN hη hlam hφ (HasMoments.integrable hF.moments) B') =
      F.restrictNeutral η ω (A * B) - F.restrictNeutral η ω A * F.restrictNeutral η ω B := by
  have h1 : HasDerivAt (fun t => F.dynamics hη hlam hφ 0 t (F.toLLL B)) (F.toLLL B') 0 := by
    have h2 : HasDerivAt (fun t => (F.neutralFlow hη hlam hφ t B : 𝔅)) (B' : 𝔅) 0 :=
      ((Subalgebra.toSubmodule (F.neutralAlgebra η).toSubalgebra).subtypeL.restrictScalars
        ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    have h3 : (fun t => (F.dynamics hη hlam hφ 0 t (F.toLLL B) : 𝔅)) =
        fun t => (F.neutralFlow hη hlam hφ t B : 𝔅) := funext fun t => by
      rw [F.dynamics_apply]
      exact congrArg ((F.planeLattice hη hlam hφ).flow t) (B.2.2 _)
    obtain ⟨d, hd1, hd2⟩ := hasDerivAt_subalgebra (isClosed_lllAlgebra F η)
      (f := fun t => F.dynamics hη hlam hφ 0 t (F.toLLL B)) (h3 ▸ h2)
    have h4 : d = F.toLLL B' := Subtype.ext hd1
    rwa [h4] at hd2
  exact (F.filter_identity hη hlam hφ hω hF (A := F.toLLL A) A.2.2 B.2.2 h1).1

include hη hlam hφ in
/-- Neutral polynomials in the orbital fields are in the domain of the generator. -/
lemma exists_derivative_neutral {B : F.neutralAlgebra η} (hB : (B : 𝔅) ∈ F.orbitalAlgebra η) :
    ∃ B' : F.neutralAlgebra η, HasDerivAt (fun t => F.neutralFlow hη hlam hφ t B) B' 0 := by
  obtain ⟨X, hX⟩ := F.adjoin_le_locals hη hlam hφ hB
  obtain ⟨C, hC⟩ := (F.planeLattice hη hlam hφ).exists_locBd_of_mem_loc hX 0 4
  obtain ⟨d, _, hd⟩ := hasDerivAt_subalgebra F.isClosed_neutral
    (f := fun t => F.neutralFlow hη hlam hφ t B) (hC.hasDerivAt_flow 0)
  exact ⟨d, hd⟩

include hω hF in
/-- **Linear response** of the ground state on the neutral algebra. -/
theorem exists_response (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : GNSData (F.restrictNeutral η ω) H) : ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
      (∀ t A, U t (R.rep A R.vec) = R.rep (F.neutralFlow hη hlam hφ t A) R.vec) ∧
      (∀ ξ, Continuous fun t => U t ξ) ∧
      ∀ Q Js Jc : F.neutralAlgebra η, IsSelfAdjoint Q →
        (∀ᶠ ε : ℝ in 𝓝 0, (∃ ξ, IsGroundVector U ((ε : ℂ) • R.rep Q) ξ) ∧
          ∀ ξ ξ', IsGroundVector U ((ε : ℂ) • R.rep Q) ξ →
            IsGroundVector U ((ε : ℂ) • R.rep Q) ξ' → ∃ c : ℂ, ‖c‖ = 1 ∧ ξ' = c • ξ) ∧
        ∀ ξ : ℝ → H, (∀ᶠ ε : ℝ in 𝓝 0, IsGroundVector U ((ε : ℂ) • R.rep Q) (ξ ε)) →
          HasDerivAt (fun ε : ℝ => ⟪ξ ε, R.rep (Js + (ε : ℂ) • Jc) (ξ ε)⟫_ℂ)
            (F.restrictNeutral η ω Jc - F.restrictNeutral η ω
              ((-Complex.I • F.dressN hη hlam hφ (HasMoments.integrable hF.moments) Q) * Js -
                Js * (-Complex.I • F.dressN hη hlam hφ (HasMoments.integrable hF.moments) Q))) 0 := by
  have hW : Integrable W := HasMoments.integrable hF.moments
  set τ := F.neutralFlow hη hlam hφ with hτ
  have hq : ∀ A : F.neutralAlgebra η, (A : 𝔅) ∈ (F.planeLattice hη hlam hφ).quasi := fun A =>
    F.lll_le_quasi hη hlam hφ A.2.1
  obtain ⟨hst, hgns⟩ := F.isGappedGround_neutral hη hφ hω hlam (Δ := 1 / 50) fun N hN =>
    (hω.exists_ground N hN).imp fun _ h => ⟨h, h⟩
  obtain ⟨U, hU, hcont, hform⟩ := hgns H R
  -- the group laws
  have hzero : ∀ ξ, U 0 ξ = ξ := fun ξ => congrFun (Continuous.ext_on R.cyclic (U 0).continuous
    continuous_id (by
      rintro _ ⟨A, rfl⟩
      refine (hU 0 A).trans (congrArg (fun X => R.rep X R.vec) (Subtype.ext ?_))
      exact LatticeSystem.flow_zero _ (hq A))) ξ
  have hadd : ∀ s t ξ, U (s + t) ξ = U s (U t ξ) := fun s t ξ => congrFun (Continuous.ext_on R.cyclic
    (U (s + t)).continuous ((U s).continuous.comp (U t).continuous) (by
      rintro _ ⟨A, rfl⟩
      change U (s + t) (R.rep A R.vec) = U s (U t (R.rep A R.vec))
      rw [hU, hU, hU]
      exact congrArg (fun X => R.rep X R.vec)
        (Subtype.ext (LatticeSystem.flow_time_add _ (hq A) s t)))) ξ
  have hfix : ∀ t, U t R.vec = R.vec := fun t => by
    have h2 := hU t 1
    simpa only [map_one, one_apply_eq_self] using h2
  have hnorm : ‖R.vec‖ = 1 := by
    have h1 := R.apply 1
    rw [map_one, one_apply_eq_self, hst.one] at h1
    have h2 : ‖R.vec‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1]
      exact RCLike.one_re
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  -- the map to cyclic vectors
  set Φ : F.neutralAlgebra η →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun A => R.rep A R.vec
      map_add' := fun A B => by rw [map_add, add_apply]
      map_smul' := fun c A => by rw [map_smul, smul_apply, RingHom.id_apply] }
    ‖R.vec‖ (fun A => by
      rw [mul_comm]
      refine ((R.rep A).le_opNorm R.vec).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact NonUnitalStarAlgHom.norm_apply_le R.rep A) with hΦ
  have hΦa : ∀ A, Φ A = R.rep A R.vec := fun _ => rfl
  have hdress : ∀ A, ∫ t, W t • U t (Φ A) = Φ (F.dressN hη hlam hφ hW A) := fun A => by
    obtain ⟨h1, h2⟩ := F.dressN_eq hη hlam hφ hW A
    rw [← h2, ← Φ.integral_comp_comm h1]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change W t • U t (Φ A) = Φ (W t • τ t A)
    rw [← Complex.coe_smul (W t) (τ t A), map_smul, Complex.coe_smul, hΦa, hU]
    rfl
  -- the core
  set P : Set H := Φ '' {X | (X : 𝔅) ∈ F.orbitalAlgebra η} with hP
  have hPd : Dense P := by
    have h1 : DenseRange Φ := R.cyclic
    exact h1.dense_image Φ.continuous (F.dense_neutral hη)
  have hcore : ∀ ξ ∈ P, ∃ ζ, HasDerivAt (fun t => U t ξ) ζ 0 ∧
      ∫ t, W t • U t ζ = ξ - ⟪R.vec, ξ⟫_ℂ • R.vec := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨B', hB'⟩ := F.exists_derivative_neutral hη hlam hφ hB
    refine ⟨Φ B', ?_, ?_⟩
    · refine ((Φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hB').congr_of_eventuallyEq
        (.of_forall fun t => hU t B)
    · rw [hdress]
      have h1 : ∀ A, ⟪Φ A, Φ (F.dressN hη hlam hφ hW B')⟫_ℂ =
          ⟪Φ A, Φ B - ⟪R.vec, Φ B⟫_ℂ • R.vec⟫_ℂ := fun A => by
        have e1 := F.filter_identity_neutral hη hlam hφ hω hF (A := star A) hB'
        have e2 : ⟪Φ A, R.vec⟫_ℂ = F.restrictNeutral η ω (star A) := by
          have e3 := R.inner_rep A 1
          rwa [map_one, one_apply_eq_self, mul_one] at e3
        rw [inner_sub_right, inner_smul_right, e2, hΦa, hΦa, hΦa, R.inner_rep, R.inner_rep, R.apply,
          e1]
        ring
      have h2 : ∀ v, ⟪v, Φ (F.dressN hη hlam hφ hW B')⟫_ℂ =
          ⟪v, Φ B - ⟪R.vec, Φ B⟫_ℂ • R.vec⟫_ℂ := fun v =>
        congrFun (Continuous.ext_on R.cyclic (continuous_id.inner continuous_const)
          (continuous_id.inner continuous_const) (by rintro _ ⟨A, rfl⟩; exact h1 A)) v
      exact ext_inner_left ℂ h2
  have hiso := isolatedGround_of_core hcont hW hzero hadd hfix hnorm (Δ := 1 / 50) (by norm_num) hform
    hF.kernel_odd hPd hcore
  refine ⟨U, hU, hcont, fun Q Js Jc hQ => ?_⟩
  have hV : IsSelfAdjoint (R.rep Q) := hQ.map R.rep
  refine ⟨?_, fun ξ hξ => ?_⟩
  · obtain ⟨χ, _, _, h1⟩ := hiso.exists_ground hV
    filter_upwards [h1, hiso.ground_unique hV] with ε h2 h3
    exact ⟨⟨_, h2⟩, h3⟩
  · have h1 := hiso.hasDerivAt_response hV (R.rep Js) (R.rep Jc) hξ
    have h2 : (fun ε : ℝ => ⟪ξ ε, R.rep (Js + (ε : ℂ) • Jc) (ξ ε)⟫_ℂ) =
        fun ε : ℝ => ⟪ξ ε, (R.rep Js + (ε : ℂ) • R.rep Jc) (ξ ε)⟫_ℂ := by
      funext ε
      rw [map_add, map_smul]
    rw [h2]
    refine h1.congr_deriv ?_
    -- the first-order vector is the dressed charge
    set X := F.dressN hη hlam hφ hW Q with hX
    have hXs : star X = X := by
      refine Subtype.ext ?_
      have h3 := F.dressL_star hη hlam hφ hW (F.toLLL Q)
      have h4 : star (F.toLLL Q) = F.toLLL Q := congrArg F.toLLL hQ.star_eq
      rw [h4] at h3
      exact (congrArg Subtype.val h3).symm
    have h5 : kernelResolvent hcont hW (R.rep Q R.vec) = Complex.I • R.rep X R.vec := by
      rw [kernelResolvent_apply]
      exact congrArg _ (hdress Q)
    rw [h5, R.apply, inner_smul_left, map_smul, inner_smul_right, R.inner_rep, hXs]
    have h6 : ⟪R.vec, R.rep Js (R.rep X R.vec)⟫_ℂ = F.restrictNeutral η ω (Js * X) := by
      rw [← R.apply, map_mul]
      rfl
    rw [h6, map_sub, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, Complex.conj_I]
    simp only [smul_eq_mul]
    ring

end SlotFermions

end LaughlinFQHE.Plane
