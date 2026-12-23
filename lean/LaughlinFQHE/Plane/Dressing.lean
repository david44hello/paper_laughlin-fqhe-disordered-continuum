/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.FieldLocal
public import LaughlinFQHE.Plane.KernelTransfer
public import LaughlinFQHE.Sphere.FilterIdentity
public import LaughlinFQHE.Defs.Model

/-!
# The filtered dressing `I(A) = ∫ W(t) τ_t(A) dt` as a bounded linear map

It keeps localized, neutral and self-adjoint observables, it is antisymmetric in the ground states,
`ω([I(A), J]) = -ω([A, I(J)])`, and `ω(A I(δ B)) = ω(A B) - ω(A) ω(B)` for neutral `A`, `B`: (4.9).
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped Topology Matrix
open Filter Abstract MeasureTheory

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {W : ℝ → ℝ}

lemma norm_dynamics (mu t : ℝ) (A : F.lllAlgebra η) : ‖F.dynamics hη hlam hφ mu t A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (F.dynamics hη hlam hφ mu t) A

lemma continuous_dynamics (A : F.lllAlgebra η) :
    Continuous fun t => F.dynamics hη hlam hφ 0 t A := (F.isDynamics hη hlam hφ 0).continuous A

lemma integrable_dress (hW : Integrable W) (A : F.lllAlgebra η) :
    Integrable fun t => W t • F.dynamics hη hlam hφ 0 t A := by
  refine (hW.norm.mul_const ‖A‖).mono'
    (hW.aestronglyMeasurable.smul (F.continuous_dynamics hη hlam hφ A).aestronglyMeasurable)
    (.of_forall fun t => ?_)
  rw [norm_smul, F.norm_dynamics hη hlam hφ]

/-- The dressing `I(A) = ∫ W(t) τ_t(A) dt` as a bounded linear map on `A_LLL`. -/
noncomputable def dressL (hW : Integrable W) : F.lllAlgebra η →L[ℂ] F.lllAlgebra η :=
  LinearMap.mkContinuous
    { toFun := fun A => ∫ t, W t • F.dynamics hη hlam hφ 0 t A
      map_add' := fun A B => by
        rw [← integral_add (F.integrable_dress hη hlam hφ hW A) (F.integrable_dress hη hlam hφ hW B)]
        simp only [map_add, smul_add]
      map_smul' := fun c A => by
        rw [RingHom.id_apply, ← integral_smul]
        simp only [map_smul]
        exact integral_congr_ae (.of_forall fun t => smul_comm _ _ _) }
    (∫ t, ‖W t‖) fun A => by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun t => by
        simp only [norm_smul, F.norm_dynamics hη hlam hφ])

lemma dressL_apply (hW : Integrable W) (A : F.lllAlgebra η) :
    F.dressL hη hlam hφ hW A = ∫ t, W t • F.dynamics hη hlam hφ 0 t A := rfl

/-- A closed subalgebra is complete as a real subspace, so the integral can be taken in `𝔅`. -/
lemma coe_integral_lll {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → F.lllAlgebra η) :
    ((∫ t, f t ∂μ : F.lllAlgebra η) : 𝔅) = ∫ t, (f t : 𝔅) ∂μ := by
  have hSc : IsClosed (((Subalgebra.toSubmodule (F.lllAlgebra η).toSubalgebra).restrictScalars ℝ :
    Submodule ℝ 𝔅) : Set 𝔅) := isClosed_lllAlgebra F η
  haveI : CompleteSpace ((Subalgebra.toSubmodule (F.lllAlgebra η).toSubalgebra).restrictScalars ℝ :
    Submodule ℝ 𝔅) := hSc.completeSpace_coe
  exact (((Subalgebra.toSubmodule (F.lllAlgebra η).toSubalgebra).restrictScalars ℝ : Submodule ℝ
    𝔅).subtypeₗᵢ.integral_comp_comm (μ := μ) f).symm

lemma coe_dressL (hW : Integrable W) (A : F.lllAlgebra η) :
    (F.dressL hη hlam hφ hW A : 𝔅) = ∫ t, W t • (F.planeLattice hη hlam hφ).flow t A := by
  rw [dressL_apply, coe_integral_lll]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change W t • (F.dynamics hη hlam hφ 0 t A : 𝔅) = _
  have hq := F.lll_le_quasi hη hlam hφ A.2
  rw [F.dynamics_apply, zero_mul, neg_zero, F.gauge_eq hη hlam hφ 0 hq]
  exact congrArg (fun X => W t • (F.planeLattice hη hlam hφ).flow t X)
    ((F.slotNumber hη hlam hφ).flow_zero hq)

/-- `dress` of the statement of Theorem 1.2 is `dressL`. -/
lemma dress_eq (hW : Integrable W) (A : F.lllAlgebra η) :
    F.dress η W (F.dynamics hη hlam hφ 0) (A : 𝔅) = F.dressL hη hlam hφ hW A := by
  rw [dress, dite_eq_left A.2, dressL_apply, coe_integral_lll]
  rfl

lemma integrable_flow (hW : Integrable W) (A : F.lllAlgebra η) :
    Integrable fun t => W t • (F.planeLattice hη hlam hφ).flow t (A : 𝔅) := by
  have hq := F.lll_le_quasi hη hlam hφ A.2
  refine (hW.norm.mul_const ‖A‖).mono' (hW.aestronglyMeasurable.smul
    (LatticeSystem.continuous_flow _ hq).aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [norm_smul, LatticeSystem.norm_flow _ hq]
  rfl

lemma dressL_star (hW : Integrable W) (A : F.lllAlgebra η) :
    F.dressL hη hlam hφ hW (star A) = star (F.dressL hη hlam hφ hW A) := by
  refine Subtype.ext ?_
  change (F.dressL hη hlam hφ hW (star A) : 𝔅) = star (F.dressL hη hlam hφ hW A : 𝔅)
  rw [coe_dressL, coe_dressL]
  have h1 := (starL' ℝ : 𝔅 ≃L[ℝ] 𝔅).toContinuousLinearMap.integral_comp_comm
    (F.integrable_flow hη hlam hφ hW A)
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) h1
  change W t • (F.planeLattice hη hlam hφ).flow t (star (A : 𝔅)) = star (W t • _)
  rw [LatticeSystem.flow_star _ (F.lll_le_quasi hη hlam hφ A.2), star_smul, star_trivial (W t)]

lemma dressL_neutral (hW : Integrable W) {A : F.lllAlgebra η} (hA : F.IsNeutral (A : 𝔅)) :
    F.IsNeutral (F.dressL hη hlam hφ hW A : 𝔅) := fun θ => by
  have h1 := (F.gaugeCLM θ).integral_comp_comm (F.integrable_flow hη hlam hφ hW A)
  rw [coe_dressL, ← F.gaugeCLM_apply, ← h1]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change F.gaugeCLM θ (W t • _) = _
  rw [← Complex.coe_smul, map_smul, F.gaugeCLM_apply, F.gauge_flow hη hlam hφ θ t A.2, hA θ,
    Complex.coe_smul]

/-- The constant in the locality of the dressing. It depends on the kernel and on `D` only. -/
noncomputable def dressConst (W : ℝ → ℝ) (D : ℕ) : ℝ :=
  ((F.roof hη).growthConst D + 1) * (wMoment W (D + 3) + 1)

lemma dressConst_pos (W : ℝ → ℝ) (D : ℕ) : 0 < F.dressConst hη W D := by
  have h1 := (F.roof hη).growthConst_nonneg D
  have h2 := wMoment_nonneg W (D + 3)
  unfold dressConst
  positivity

/-- The dressing keeps localized observables, with a constant that depends on `W` and `D` only. -/
theorem dressL_locBd (hW : HasMoments W) {D : ℕ} (hD : 1 ≤ D) {z : ℂ} {C : ℝ} {A : F.lllAlgebra η}
    (hA : (F.roof hη).LocBd z D C (A : 𝔅)) :
    (F.roof hη).LocBd z D (F.dressConst hη W D * C) (F.dressL hη hlam hφ hW.integrable A : 𝔅) := by
  have hC := hA.pos
  have hg := (F.roof hη).growthConst_nonneg D
  rw [coe_dressL]
  have h1 := LatticeSystem.LocBd.integral (Λ := F.roof hη) (p := z) (D := D) hW
    (f := fun t => (F.planeLattice hη hlam hφ).flow t (A : 𝔅))
    (LatticeSystem.continuous_flow _ (F.lll_le_quasi hη hlam hφ A.2))
    (c := ((F.roof hη).growthConst D + 1) * C) (by positivity) (k := D + 3) fun t => by
      rw [F.flow_slice hη hlam hφ t]
      have h2 := ((F.planeCoeffs hη hφ).sys.locBd_slice (s := lam)).mp
        (LatticeSystem.LocBd.flow_tgrowth hD
          (((F.planeCoeffs hη hφ).sys.locBd_slice (s := lam)).mpr hA) (le_refl |t|))
      refine h2.mono le_rfl ?_
      calc (F.roof hη).tgrowth D t * C
          ≤ ((F.roof hη).growthConst D * (1 + |t|) ^ (D + 3)) * C :=
            mul_le_mul_of_nonneg_right ((F.roof hη).tgrowth_le D t) hC.le
        _ ≤ ((F.roof hη).growthConst D + 1) * C * (1 + |t|) ^ (D + 3) := by
            have h3 : (0 : ℝ) ≤ C * (1 + |t|) ^ (D + 3) := by positivity
            nlinarith
  exact h1.mono le_rfl (le_of_eq (by unfold dressConst; ring))

/-! ## The dressing in a ground state -/

/-- A gapped ground state is invariant under its dynamics. -/
lemma _root_.LaughlinFQHE.Plane.IsGappedGround.invariant {𝔄 : Type} [CStarAlgebra 𝔄]
    {ω : 𝔄 →L[ℂ] ℂ} {τ : ℝ → 𝔄 ≃⋆ₐ[ℂ] 𝔄} {Δ : ℝ} (h : IsGappedGround ω τ Δ) (t : ℝ) (A : 𝔄) :
    ω (τ t A) = ω A := by
  obtain ⟨H, _, _, _, ⟨G⟩⟩ := exists_gnsData ω h.1
  obtain ⟨U, hU, -, -⟩ := h.2 H G
  have h1 : U t G.vec = G.vec := by
    have h2 := hU t 1
    rwa [map_one, map_one, ContinuousLinearMap.one_apply, map_one] at h2
  rw [← G.apply, ← hU, ← h1, LinearIsometryEquiv.inner_map_map, h1, G.apply]

section State

variable {lamStar : ℝ} {NStar : ℕ} {ω : F.lllAlgebra η →L[ℂ] ℂ}
  (hω : F.IsGroundLimit η NStar lam φ ω) {Fil : ℝ → ℝ} (hF : IsFilter (1 / 50) Fil W)

include hω hη in
/-- The limit states are invariant under the dynamics, on neutral observables. -/
lemma groundLimit_invariant (t : ℝ) {A : F.lllAlgebra η} (hA : F.IsNeutral (A : 𝔅)) :
    ω (F.dynamics hη hlam hφ 0 t A) = ω A := by
  have h1 := F.isGappedGround_neutral hη hφ hω hlam (Δ := 1 / 50) fun N hN =>
    (hω.exists_ground N hN).imp fun _ h => ⟨h, h⟩
  have h2 := h1.invariant t ⟨A, A.2, hA⟩
  refine Eq.trans (congrArg ω (Subtype.ext ?_)) h2
  rw [F.dynamics_apply, hA]
  rfl

omit [CStarAlgebra 𝔅] in
lemma _root_.LaughlinFQHE.Plane.IsFilter.mul_transform (hF : IsFilter (1 / 50) Fil W) (E : ℝ)
    (hE : 1 / 50 ≤ |E|) :
    (E : ℂ) * ∫ t : ℝ, (W t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) = -Complex.I := by
  have h0 : (E : ℂ) ≠ 0 := by
    intro h
    rw [Complex.ofReal_eq_zero.mp h, abs_zero] at hE
    norm_num at hE
  rw [hF.transform, hF.tail E hE]
  push_cast
  field_simp

include hω in
/-- **(4.9).** For neutral `A`, `B` and the derivative `B' = δ(B)`,
`ω(A I(B')) = ω(A B) - ω(A) ω(B)` and `ω(I(B') A) = ω(B A) - ω(A) ω(B)`. -/
theorem filter_identity {A B B' : F.lllAlgebra η} (hA : F.IsNeutral (A : 𝔅))
    (hB : F.IsNeutral (B : 𝔅)) (hd : HasDerivAt (fun t => F.dynamics hη hlam hφ 0 t B) B' 0) :
    ω (A * F.dressL hη hlam hφ (HasMoments.integrable hF.moments) B') = ω (A * B) - ω A * ω B ∧
      ω (F.dressL hη hlam hφ (HasMoments.integrable hF.moments) B' * A) = ω (B * A) - ω A * ω B := by
  have hWi : Integrable W := HasMoments.integrable hF.moments
  have hex : ∀ N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N (1 / 50) Ω :=
    fun N => by
      by_cases h : NStar ≤ N
      · exact (hω.exists_ground N h).imp fun _ hΩ _ => hΩ
      · exact ⟨0, fun h' => absurd h' h⟩
  choose Ω hΩ using hex
  choose ρ hρ _ using fun q => F.exists_embedding hη q
  have hq : ∀ A : F.neutralAlgebra η, (A : 𝔅) ∈ (F.planeLattice hη hlam hφ).quasi := fun A =>
    F.lll_le_quasi hη hlam hφ A.2.1
  have hK : ∀ N, Sphere.grandCanonical (Sphere.laughlinFlux N) lam φ 0 =
      Sphere.perturbed (Sphere.laughlinFlux N) lam φ := fun N => by simp [Sphere.grandCanonical]
  have hg : ∀ (A : F.neutralAlgebra η) t, F.gauge (-(0 * t)) (A : 𝔅) = A := fun A t => A.2.2 _
  -- the derivative is neutral
  have hflow : ∀ t, ((F.neutralFlow hη hlam hφ t ⟨B, B.2, hB⟩ : F.neutralAlgebra η) : 𝔅) =
      F.dynamics hη hlam hφ 0 t B := fun t => by
    rw [F.dynamics_apply, hB]
    rfl
  have hd1 : HasDerivAt (fun t =>
      ((F.neutralFlow hη hlam hφ t ⟨B, B.2, hB⟩ : F.neutralAlgebra η) : 𝔅)) (B' : 𝔅) 0 := by
    simp only [hflow]
    exact ((F.lllAlgebra η).toSubalgebra.toSubmodule.restrictScalars ℝ).subtypeL.hasFDerivAt.comp_hasDerivAt
      0 hd
  obtain ⟨d, hd2, hd3⟩ := hasDerivAt_subalgebra (isClosed_neutralAlgebra F η) hd1
  have h := kernel_identity_of_finite (S := F.neutralAlgebra η) (ω := F.restrictNeutral η ω)
    (P := {X | (X : 𝔅) ∈ F.orbitalAlgebra η}) (τ := F.neutralFlow hη hlam hφ)
    (K := fun N => ρ _ (Sphere.perturbed (Sphere.laughlinFlux N) lam φ))
    (R := fun N => (shiftAlgebra (Sphere.laughlinFlux N)).map (ρ (Sphere.laughlinFlux N)))
    (n₀ := NStar) (w := fun N => F.sphereCLM η (Ω N)) (c := -Complex.I) (j := W)
    (fun A => Subtype.ext (LatticeSystem.flow_zero _ (hq A)))
    (fun s t A => Subtype.ext (LatticeSystem.flow_time_add _ (hq A) s t))
    (fun A => (LatticeSystem.continuous_flow _ (hq A)).subtype_mk _)
    (fun N => isSelfAdjoint_embed _ (Sphere.perturbed_isHermitian _ _))
    (fun N => isClosed_map _ _) (fun N => ⟨_, Sphere.shifts_perturbed _ _, rfl⟩)
    (fun N hN A => F.norm_sphereCLM_le hη (hΩ N hN).1 A)
    (fun A => hω.limit Ω hΩ ⟨A.1, A.2.1⟩)
    (F.dense_neutral hη) (fun X hX => ?_) (fun X hX t => ?_) (fun X hX => ?_) hWi
    (fun N hN Y hY Z hZ => ?_) hd3 ⟨A, A.2, hA⟩
  · have h1 : ((kernelDress (F.neutralFlow hη hlam hφ) W d : F.neutralAlgebra η) : 𝔅) =
        -Complex.I • (F.dressL hη hlam hφ hWi B' : 𝔅) := by
      rw [coe_kernelDress, coe_dressL, ← integral_smul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      change W t • (-Complex.I • (F.planeLattice hη hlam hφ).flow t (d : 𝔅)) = _
      rw [hd2, smul_comm]
    have h2 : ∀ X : F.lllAlgebra η, -Complex.I * ω X = ω (-Complex.I • X) := fun X => by
      rw [map_smul, smul_eq_mul]
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    refine ⟨mul_left_cancel₀ hI ?_, mul_left_cancel₀ hI ?_⟩
    · rw [h2]
      refine Eq.trans (congrArg ω (Subtype.ext ?_)) h.1
      change -Complex.I • ((A : 𝔅) * _) = (A : 𝔅) * _
      rw [h1, mul_smul_comm]
    · rw [h2]
      refine Eq.trans (congrArg ω (Subtype.ext ?_)) h.2
      change -Complex.I • (_ * (A : 𝔅)) = _ * (A : 𝔅)
      rw [h1, smul_mul_assoc]
  · obtain ⟨q₀, hq₀⟩ := F.exists_embed hρ hX
    filter_upwards [tendsto_laughlinFlux.eventually_ge_atTop q₀] with N hN
    obtain ⟨M, hM⟩ := hq₀ _ hN
    refine ⟨neutralMatrix M, shifts_neutralMatrix M, ?_⟩
    have h1 : F.IsNeutral (ρ _ M) := by rw [hM]; exact X.2.2
    exact (F.embed_neutral hη (hρ _) h1).trans hM
  · have h1 := F.tendsto_evolve_plane hη hlam hφ hρ 0 t hX
    simp only [hK, hg] at h1
    exact h1
  · have h1 := F.tendsto_generator_plane hη hlam hφ hρ 0 hX
    simp only [hK, hg] at h1
    exact h1
  · obtain ⟨M, hM, rfl⟩ := hY
    obtain ⟨M', hM', rfl⟩ := hZ
    have hher := Sphere.perturbed_isHermitian (q := Sphere.laughlinFlux N) lam φ
    have h3 := Sphere.filterPart_expectation hher (Sphere.shifts_perturbed _ _) (by norm_num)
      (hΩ N hN) hWi hF.mul_transform M' hM
    have h4 : ∀ X, F.sphereCLM η (Ω N) (ρ _ X) = star (Ω N) ⬝ᵥ (X *ᵥ (Ω N)) := fun X =>
      F.sphereState_carHom hη (ρ _) (hρ _) (Ω N) X
    have h5 := embedding_signPart (ρ (Sphere.laughlinFlux N)) hher hWi M
    have k1 := h4 (M' * Sphere.signPart (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) W M)
    have k2 := h4 (Sphere.signPart (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) W M * M')
    rw [map_mul, h5] at k1 k2
    refine ⟨k1.trans (h3.1.trans ?_), k2.trans (h3.2.trans ?_)⟩
    · rw [← h4, ← h4, ← h4, map_mul]
      rfl
    · rw [← h4, ← h4, ← h4, map_mul]
      rfl

include hω in
/-- The dressing is antisymmetric in commutators: `ω([I(A), J]) = -ω([A, I(J)])`, because `W` is odd
and `ω` is invariant. -/
theorem dress_antisymm {A J : F.lllAlgebra η} (hA : F.IsNeutral (A : 𝔅))
    (hJ : F.IsNeutral (J : 𝔅)) :
    ω (F.dressL hη hlam hφ (HasMoments.integrable hF.moments) A * J -
        J * F.dressL hη hlam hφ (HasMoments.integrable hF.moments) A) =
      -ω (A * F.dressL hη hlam hφ (HasMoments.integrable hF.moments) J -
        F.dressL hη hlam hφ (HasMoments.integrable hF.moments) J * A) := by
  have hWi : Integrable W := HasMoments.integrable hF.moments
  have hdyn := F.isDynamics hη hlam hφ 0
  -- a bounded functional of the dressing is the integral
  have h1 : ∀ (ℓ : F.lllAlgebra η →L[ℂ] ℂ) (X : F.lllAlgebra η), ℓ (F.dressL hη hlam hφ hWi X) =
      ∫ t, (W t : ℂ) * ℓ (F.dynamics hη hlam hφ 0 t X) := fun ℓ X => by
    rw [dressL_apply, ← ℓ.integral_comp_comm (F.integrable_dress hη hlam hφ hWi X)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change ℓ (W t • _) = _
    rw [← Complex.coe_smul, map_smul, smul_eq_mul]
  let ℓ₁ : F.lllAlgebra η →L[ℂ] ℂ := ω.comp
    ((ContinuousLinearMap.mul ℂ (F.lllAlgebra η)).flip J - ContinuousLinearMap.mul ℂ _ J)
  let ℓ₂ : F.lllAlgebra η →L[ℂ] ℂ := ω.comp
    (ContinuousLinearMap.mul ℂ (F.lllAlgebra η) A - (ContinuousLinearMap.mul ℂ _).flip A)
  have h2 := h1 ℓ₁ A
  have h3 := h1 ℓ₂ J
  change ω (F.dressL hη hlam hφ hWi A * J - J * F.dressL hη hlam hφ hWi A) = _ at h2
  change ω (A * F.dressL hη hlam hφ hWi J - F.dressL hη hlam hφ hWi J * A) = _ at h3
  rw [h2, h3, ← integral_neg_eq_self, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change (W (-t) : ℂ) * ω (F.dynamics hη hlam hφ 0 (-t) A * J - J * F.dynamics hη hlam hφ 0 (-t) A) =
    -((W t : ℂ) * ω (A * F.dynamics hη hlam hφ 0 t J - F.dynamics hη hlam hφ 0 t J * A))
  have h4 : F.dynamics hη hlam hφ 0 t
      (F.dynamics hη hlam hφ 0 (-t) A * J - J * F.dynamics hη hlam hφ 0 (-t) A) =
        A * F.dynamics hη hlam hφ 0 t J - F.dynamics hη hlam hφ 0 t J * A := by
    rw [map_sub, map_mul, map_mul, ← hdyn.add, add_neg_cancel, hdyn.zero]
  have h5 : F.IsNeutral ((F.dynamics hη hlam hφ 0 (-t) A * J -
      J * F.dynamics hη hlam hφ 0 (-t) A : F.lllAlgebra η) : 𝔅) := fun θ => by
    have h6 : F.gauge θ (F.dynamics hη hlam hφ 0 (-t) A : 𝔅) = F.dynamics hη hlam hφ 0 (-t) A := by
      rw [F.dynamics_apply, hA, F.gauge_flow hη hlam hφ θ _ A.2, hA]
    change F.gauge θ ((F.dynamics hη hlam hφ 0 (-t) A : 𝔅) * J -
      J * F.dynamics hη hlam hφ 0 (-t) A) = _
    rw [map_sub, map_mul, map_mul, h6, hJ θ]
    rfl
  rw [← F.groundLimit_invariant hη hlam hφ hω t h5, h4, hF.kernel_odd]
  push_cast
  ring

end State

end LaughlinFQHE.Plane.SlotFermions
