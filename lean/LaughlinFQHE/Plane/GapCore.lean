/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Core
public import LaughlinFQHE.Defs.Model

/-! # A gapped ground state from the gap inequality on an invariant core -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped InnerProductSpace
open Filter Topology

/-- The state has zero derivative at every point of an orbit starting in the invariant domain. -/
private lemma gapCore_state_hasDerivAt
    {𝔄 : Type} [CStarAlgebra 𝔄] {ω : 𝔄 →L[ℂ] ℂ}
    {τ : ℝ → 𝔄 ≃⋆ₐ[ℂ] 𝔄}
    (hadd : ∀ s t A, τ (s + t) A = τ s (τ t A))
    (D : Submodule ℂ 𝔄) (hinv : ∀ t, ∀ A ∈ D, τ t A ∈ D)
    {δ : 𝔄 → 𝔄}
    (hder : ∀ A ∈ D, HasDerivAt (fun t => τ t A) (δ A) 0)
    (h0 : ∀ A ∈ D, ω (δ A) = 0)
    (observable : 𝔄) (hObservable : observable ∈ D) (time : ℝ) :
    HasDerivAt (fun shift : ℝ => ω (τ shift observable)) 0 time := by
  have hMember := hinv time observable hObservable
  have hLocal :
      HasDerivAt (fun shift : ℝ => ω (τ shift (τ time observable)))
        (ω (δ (τ time observable))) 0 :=
    (ω.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hder (τ time observable) hMember)
  have hLocalZero :
      HasDerivAt (fun shift : ℝ => ω (τ shift (τ time observable)))
        (0 : ℂ) (time - time) := by
    simpa only [sub_self, h0 (τ time observable) hMember] using hLocal
  have hShift : HasDerivAt (fun shift : ℝ => shift - time) (1 : ℝ) time :=
    (hasDerivAt_id time).sub_const time
  have hTranslated :
      HasDerivAt
        (fun shift : ℝ => ω (τ (shift - time) (τ time observable)))
        (0 : ℂ) time := by
    simpa only [Function.comp_def, smul_zero] using
      (HasDerivAt.scomp (𝕜 := ℝ) (h := fun shift : ℝ => shift - time)
        time hLocalZero hShift)
  simpa only [← hadd, sub_add_cancel] using hTranslated

/-- Constancy on domain orbits extends to the whole algebra by density and continuity. -/
private lemma gapCore_state_invariant
    {𝔄 : Type} [CStarAlgebra 𝔄] {ω : 𝔄 →L[ℂ] ℂ}
    {τ : ℝ → 𝔄 ≃⋆ₐ[ℂ] 𝔄} (hzero : ∀ A, τ 0 A = A)
    (hadd : ∀ s t A, τ (s + t) A = τ s (τ t A))
    (D : Submodule ℂ 𝔄) (hD : Dense (D : Set 𝔄))
    (hinv : ∀ t, ∀ A ∈ D, τ t A ∈ D) {δ : 𝔄 → 𝔄}
    (hder : ∀ A ∈ D, HasDerivAt (fun t => τ t A) (δ A) 0)
    (h0 : ∀ A ∈ D, ω (δ A) = 0) (time : ℝ) (observable : 𝔄) :
    ω (τ time observable) = ω observable := by
  have hDomain : ∀ domainValue ∈ D, ω (τ time domainValue) = ω domainValue := by
    intro domainValue hMember
    have hDerivative : ∀ shift : ℝ,
        HasDerivAt (fun parameter : ℝ => ω (τ parameter domainValue)) 0 shift :=
      fun shift => gapCore_state_hasDerivAt hadd D hinv hder h0
        domainValue hMember shift
    have hConstant : ∀ first second : ℝ,
        ω (τ first domainValue) = ω (τ second domainValue) := by
      first
      | exact is_const_of_deriv_eq_zero
          (fun shift => (hDerivative shift).differentiableAt)
          (fun shift => (hDerivative shift).deriv)
      | exact is_const_of_hasDerivAt_eq_zero hDerivative
    simpa only [hzero] using hConstant time 0
  have hClosed : IsClosed {value : 𝔄 | ω (τ time value) = ω value} :=
    isClosed_eq
      (ω.continuous.comp (StarAlgEquiv.isometry (τ time)).continuous)
      ω.continuous
  have hSubset : (D : Set 𝔄) ⊆ {value : 𝔄 | ω (τ time value) = ω value} :=
    hDomain
  exact closure_minimal hSubset hClosed (hD observable)

section Implementation

variable {𝔄 : Type} [CStarAlgebra 𝔄]
variable {ω : 𝔄 →L[ℂ] ℂ} {τ : ℝ → 𝔄 ≃⋆ₐ[ℂ] 𝔄}
variable {Hilbert : Type} [NormedAddCommGroup Hilbert]
variable [InnerProductSpace ℂ Hilbert] [CompleteSpace Hilbert]

/-- The cyclic-vector map is complex-linear. -/
private def gapCore_cyclicMap (representation : GNSData ω Hilbert) :
    𝔄 →ₗ[ℂ] Hilbert where
  toFun := fun observable => representation.rep observable representation.vec
  map_add' := fun left right => by
    rw [map_add, add_apply]
  map_smul' := fun scalar observable => by
    rw [map_smul, smul_apply, RingHom.id_apply]

/-- Inner products of cyclic vectors are evaluations of the state. -/
private lemma gapCore_gns_inner
    (representation : GNSData ω Hilbert) (left right : 𝔄) :
    ⟪representation.rep left representation.vec,
      representation.rep right representation.vec⟫_ℂ = ω (star left * right) := by
  rw [← representation.apply, map_mul, map_star,
    ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

/-- The squared norm of a cyclic vector is the corresponding positive state value. -/
private lemma gapCore_gns_norm_sq
    (representation : GNSData ω Hilbert) (observable : 𝔄) :
    ‖representation.rep observable representation.vec‖ ^ 2 =
      (ω (star observable * observable)).re := by
  rw [← representation.apply, map_mul, map_star,
    ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Boundedness of the state gives a linear norm bound for the cyclic-vector map. -/
private lemma gapCore_cyclicMap_bound
    (representation : GNSData ω Hilbert) (observable : 𝔄) :
    ‖gapCore_cyclicMap representation observable‖ ≤
      (‖ω‖ + 1) * ‖observable‖ := by
  have hSquare :
      ‖gapCore_cyclicMap representation observable‖ ^ 2 ≤
        ‖ω‖ * ‖observable‖ ^ 2 := by
    calc
      _ = (ω (star observable * observable)).re :=
        gapCore_gns_norm_sq representation observable
      _ ≤ ‖ω (star observable * observable)‖ := Complex.re_le_norm _
      _ ≤ ‖ω‖ * ‖star observable * observable‖ := ω.le_opNorm _
      _ ≤ ‖ω‖ * ‖observable‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg ω)
        calc
          _ ≤ ‖star observable‖ * ‖observable‖ := norm_mul_le _ _
          _ = ‖observable‖ ^ 2 := by rw [norm_star, pow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  calc
    _ ≤ ‖ω‖ * ‖observable‖ ^ 2 := hSquare
    _ ≤ (‖ω‖ + 1) ^ 2 * ‖observable‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [norm_nonneg ω]
    _ = ((‖ω‖ + 1) * ‖observable‖) ^ 2 := by ring

/-- The cyclic-vector map is continuous without any additional representation hypotheses. -/
private lemma gapCore_cyclicMap_continuous
    (representation : GNSData ω Hilbert) :
    Continuous (gapCore_cyclicMap representation) := by
  exact ((gapCore_cyclicMap representation).mkContinuous (‖ω‖ + 1)
    (gapCore_cyclicMap_bound representation)).continuous

/-- Strong continuity of the algebra dynamics gives continuity of every cyclic orbit. -/
private lemma gapCore_cyclicOrbit_continuous
    (representation : GNSData ω Hilbert)
    (hcont : ∀ observable, Continuous fun time => τ time observable)
    (observable : 𝔄) :
    Continuous (fun time => representation.rep (τ time observable) representation.vec) := by
  exact (gapCore_cyclicMap_continuous representation).comp (hcont observable)

/-- A stationary state makes the proposed action norm-preserving on cyclic vectors. -/
private lemma gapCore_orbit_norm
    (representation : GNSData ω Hilbert)
    (hStationary : ∀ time observable, ω (τ time observable) = ω observable)
    (time : ℝ) (observable : 𝔄) :
    ‖representation.rep (τ time observable) representation.vec‖ =
      ‖representation.rep observable representation.vec‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [gapCore_gns_norm_sq, gapCore_gns_norm_sq, ← map_star, ← map_mul,
    hStationary]

/-- Extend the proposed fixed-time action from the cyclic range to the Hilbert space. -/
private noncomputable def gapCore_orbitExtension
    (representation : GNSData ω Hilbert)
    (action : ℝ → 𝔄 ≃⋆ₐ[ℂ] 𝔄) (time : ℝ) :
    Hilbert →L[ℂ] Hilbert :=
  ((gapCore_cyclicMap representation).comp
    (action time).toAlgEquiv.toLinearEquiv.toLinearMap).extendOfNorm
      (gapCore_cyclicMap representation)

/-- The extension agrees with the dynamics on every cyclic vector. -/
private lemma gapCore_orbitExtension_apply
    (representation : GNSData ω Hilbert)
    (hStationary : ∀ time observable, ω (τ time observable) = ω observable)
    (time : ℝ) (observable : 𝔄) :
    gapCore_orbitExtension representation τ time
        (representation.rep observable representation.vec) =
      representation.rep (τ time observable) representation.vec := by
  unfold gapCore_orbitExtension
  exact LinearMap.extendOfNorm_eq
    (f := (gapCore_cyclicMap representation).comp
      (τ time).toAlgEquiv.toLinearEquiv.toLinearMap)
    (e := gapCore_cyclicMap representation)
    (show DenseRange (gapCore_cyclicMap representation) from representation.cyclic)
    ⟨1, fun value => by
      change ‖representation.rep (τ time value) representation.vec‖ ≤
        1 * ‖representation.rep value representation.vec‖
      rw [gapCore_orbit_norm representation hStationary, one_mul]⟩ observable

/-- Norm preservation extends from the dense cyclic range to the entire Hilbert space. -/
private lemma gapCore_orbitExtension_norm
    (representation : GNSData ω Hilbert)
    (hStationary : ∀ time observable, ω (τ time observable) = ω observable)
    (time : ℝ) (vector : Hilbert) :
    ‖gapCore_orbitExtension representation τ time vector‖ = ‖vector‖ := by
  have hCyclic : DenseRange
      (fun observable => representation.rep observable representation.vec) :=
    representation.cyclic
  exact congrFun
    (hCyclic.equalizer
      (continuous_norm.comp
        (gapCore_orbitExtension representation τ time).continuous)
      continuous_norm
      (funext fun observable => by
        change ‖gapCore_orbitExtension representation τ time
            (representation.rep observable representation.vec)‖ =
          ‖representation.rep observable representation.vec‖
        rw [gapCore_orbitExtension_apply representation hStationary,
          gapCore_orbit_norm representation hStationary])) vector

/-- The extended action at zero is the identity, by equality on cyclic vectors. -/
private lemma gapCore_orbitExtension_zero
    (representation : GNSData ω Hilbert)
    (hzero : ∀ observable, τ 0 observable = observable)
    (hStationary : ∀ time observable, ω (τ time observable) = ω observable)
    (vector : Hilbert) :
    gapCore_orbitExtension representation τ 0 vector = vector := by
  have hCyclic : DenseRange
      (fun observable => representation.rep observable representation.vec) :=
    representation.cyclic
  exact congrFun
    (hCyclic.equalizer
      (gapCore_orbitExtension representation τ 0).continuous continuous_id
      (funext fun observable => by
        change gapCore_orbitExtension representation τ 0
            (representation.rep observable representation.vec) =
          representation.rep observable representation.vec
        rw [gapCore_orbitExtension_apply representation hStationary, hzero])) vector

/-- The extended operators satisfy the group law, by equality on cyclic vectors. -/
private lemma gapCore_orbitExtension_add
    (representation : GNSData ω Hilbert)
    (hadd : ∀ first second observable,
      τ (first + second) observable = τ first (τ second observable))
    (hStationary : ∀ time observable, ω (τ time observable) = ω observable)
    (first second : ℝ) (vector : Hilbert) :
    gapCore_orbitExtension representation τ (first + second) vector =
      gapCore_orbitExtension representation τ first
        (gapCore_orbitExtension representation τ second vector) := by
  have hCyclic : DenseRange
      (fun observable => representation.rep observable representation.vec) :=
    representation.cyclic
  exact congrFun
    (hCyclic.equalizer
      (gapCore_orbitExtension representation τ (first + second)).continuous
      ((gapCore_orbitExtension representation τ first).continuous.comp
        (gapCore_orbitExtension representation τ second).continuous)
      (funext fun observable => by
        change gapCore_orbitExtension representation τ (first + second)
            (representation.rep observable representation.vec) =
          gapCore_orbitExtension representation τ first
            (gapCore_orbitExtension representation τ second
              (representation.rep observable representation.vec))
        rw [gapCore_orbitExtension_apply representation hStationary,
          gapCore_orbitExtension_apply representation hStationary,
          gapCore_orbitExtension_apply representation hStationary, hadd])) vector

/-- The extended fixed-time action is a linear isometry equivalence with inverse at negative time. -/
private noncomputable def gapCore_implementation
    (representation : GNSData ω Hilbert)
    (hzero : ∀ observable, τ 0 observable = observable)
    (hadd : ∀ first second observable,
      τ (first + second) observable = τ first (τ second observable))
    (hStationary : ∀ time observable, ω (τ time observable) = ω observable)
    (time : ℝ) : Hilbert ≃ₗᵢ[ℂ] Hilbert where
  toLinearEquiv :=
    { toLinearMap := (gapCore_orbitExtension representation τ time).toLinearMap
      invFun := gapCore_orbitExtension representation τ (-time)
      left_inv := by
        intro vector
        change gapCore_orbitExtension representation τ (-time)
          (gapCore_orbitExtension representation τ time vector) = vector
        rw [← gapCore_orbitExtension_add representation hadd hStationary,
          neg_add_cancel,
          gapCore_orbitExtension_zero representation hzero hStationary]
      right_inv := by
        intro vector
        change gapCore_orbitExtension representation τ time
          (gapCore_orbitExtension representation τ (-time) vector) = vector
        rw [← gapCore_orbitExtension_add representation hadd hStationary,
          add_neg_cancel,
          gapCore_orbitExtension_zero representation hzero hStationary] }
  norm_map' := gapCore_orbitExtension_norm representation hStationary time

/-- The algebraic gap inequality is exactly the desired bound on domain cyclic vectors. -/
private lemma gapCore_cyclic_gap
    (D : Submodule ℂ 𝔄) {δ : 𝔄 → 𝔄} {Δ : ℝ}
    (hgap : ∀ observable ∈ D,
      Δ * ((ω (star observable * observable)).re - ‖ω observable‖ ^ 2) ≤
        (-Complex.I * ω (star observable * δ observable)).re)
    (representation : GNSData ω Hilbert)
    (observable : 𝔄) (hObservable : observable ∈ D) :
    Δ * (‖representation.rep observable representation.vec‖ ^ 2 -
        ‖⟪representation.vec,
          representation.rep observable representation.vec⟫_ℂ‖ ^ 2) ≤
      (⟪representation.rep observable representation.vec,
        -Complex.I • representation.rep (δ observable) representation.vec⟫_ℂ).re := by
  simpa only [gapCore_gns_norm_sq, representation.apply, inner_smul_right,
    gapCore_gns_inner, smul_eq_mul] using hgap observable hObservable

/-- Uniform isometry bounds extend continuity of cyclic orbits to every vector. -/
private lemma gapCore_implementation_continuous
    (representation : GNSData ω Hilbert)
    (hcont : ∀ observable, Continuous fun time => τ time observable)
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hImplementation : ∀ time observable,
      implementation time (representation.rep observable representation.vec) =
        representation.rep (τ time observable) representation.vec) :
    ∀ vector, Continuous fun time => implementation time vector := by
  have hJoint : Continuous (fun pair : Hilbert × ℝ =>
      implementation pair.2 pair.1) := by
    apply continuous_prod_of_dense_continuous_lipschitzWith
      (fun pair : Hilbert × ℝ => implementation pair.2 pair.1) 1
      representation.cyclic
    · rintro vector ⟨observable, rfl⟩
      simpa only [hImplementation] using
        gapCore_cyclicOrbit_continuous representation hcont observable
    · intro time
      exact (implementation time).isometry.lipschitz
  intro vector
  exact hJoint.comp (continuous_const.prodMk continuous_id)

/-- Any continuous implementing action is the identity at time zero. -/
private lemma gapCore_implementation_zero
    (representation : GNSData ω Hilbert)
    (hzero : ∀ observable, τ 0 observable = observable)
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hImplementation : ∀ time observable,
      implementation time (representation.rep observable representation.vec) =
        representation.rep (τ time observable) representation.vec)
    (vector : Hilbert) :
    implementation 0 vector = vector := by
  have hCyclic : DenseRange
      (fun observable => representation.rep observable representation.vec) :=
    representation.cyclic
  exact congrFun
    (hCyclic.equalizer (implementation 0).continuous continuous_id
      (funext fun observable => by
        change implementation 0 (representation.rep observable representation.vec) =
          representation.rep observable representation.vec
        rw [hImplementation, hzero])) vector

/-- The algebra group law extends to an implementing action on the whole Hilbert space. -/
private lemma gapCore_implementation_add
    (representation : GNSData ω Hilbert)
    (hadd : ∀ first second observable,
      τ (first + second) observable = τ first (τ second observable))
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hImplementation : ∀ time observable,
      implementation time (representation.rep observable representation.vec) =
        representation.rep (τ time observable) representation.vec)
    (first second : ℝ) (vector : Hilbert) :
    implementation (first + second) vector =
      implementation first (implementation second vector) := by
  have hCyclic : DenseRange
      (fun observable => representation.rep observable representation.vec) :=
    representation.cyclic
  exact congrFun
    (hCyclic.equalizer (implementation (first + second)).continuous
      ((implementation first).continuous.comp (implementation second).continuous)
      (funext fun observable => by
        change implementation (first + second)
            (representation.rep observable representation.vec) =
          implementation first
            (implementation second (representation.rep observable representation.vec))
        rw [hImplementation, hImplementation, hImplementation, hadd])) vector

/-- The bounded cyclic-vector map transports algebra-orbit derivatives to Hilbert space. -/
private lemma gapCore_cyclic_hasDerivAt
    (representation : GNSData ω Hilbert)
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hImplementation : ∀ time observable,
      implementation time (representation.rep observable representation.vec) =
        representation.rep (τ time observable) representation.vec)
    {δ : 𝔄 → 𝔄} (observable : 𝔄)
    (hder : HasDerivAt (fun time => τ time observable) (δ observable) 0) :
    HasDerivAt
      (fun time => implementation time (representation.rep observable representation.vec))
      (representation.rep (δ observable) representation.vec) 0 := by
  let cyclicMap : 𝔄 →L[ℂ] Hilbert :=
    (gapCore_cyclicMap representation).mkContinuous (‖ω‖ + 1)
      (gapCore_cyclicMap_bound representation)
  have hCompose :=
    (cyclicMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hder
  change HasDerivAt
    (fun time => representation.rep (τ time observable) representation.vec)
    (representation.rep (δ observable) representation.vec) 0 at hCompose
  simpa only [hImplementation] using hCompose

/-- The orbit derivative defines a total function, used only on differentiable vectors. -/
private noncomputable def gapCore_generator
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert) (vector : Hilbert) : Hilbert :=
  deriv (fun time : ℝ => implementation time vector) 0

/-- The image of the dense algebra domain under the cyclic-vector map is dense. -/
private lemma gapCore_domain_dense
    (representation : GNSData ω Hilbert)
    (D : Submodule ℂ 𝔄) (hD : Dense (D : Set 𝔄)) :
    Dense ((D.map (gapCore_cyclicMap representation) : Submodule ℂ Hilbert) :
      Set Hilbert) := by
  have hCyclic : DenseRange (gapCore_cyclicMap representation) :=
    representation.cyclic
  change Dense ((gapCore_cyclicMap representation) '' (D : Set 𝔄))
  exact hCyclic.dense_image (gapCore_cyclicMap_continuous representation) hD

/-- Invariance of the algebra domain gives invariance of its cyclic image. -/
private lemma gapCore_domain_invariant
    (representation : GNSData ω Hilbert)
    (D : Submodule ℂ 𝔄)
    (hinv : ∀ time, ∀ observable ∈ D, τ time observable ∈ D)
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hImplementation : ∀ time observable,
      implementation time (representation.rep observable representation.vec) =
        representation.rep (τ time observable) representation.vec) :
    ∀ time, ∀ vector ∈ D.map (gapCore_cyclicMap representation),
      implementation time vector ∈ D.map (gapCore_cyclicMap representation) := by
  intro time vector hVector
  rcases hVector with ⟨observable, hObservable, rfl⟩
  change implementation time (representation.rep observable representation.vec) ∈ _
  rw [hImplementation]
  exact ⟨τ time observable, hinv time observable hObservable, rfl⟩

/-- Cyclic domain vectors have the required derivative and generator inequality. -/
private lemma gapCore_domain_data
    (D : Submodule ℂ 𝔄) {δ : 𝔄 → 𝔄}
    (hder : ∀ observable ∈ D,
      HasDerivAt (fun time => τ time observable) (δ observable) 0)
    {Δ : ℝ}
    (hgap : ∀ observable ∈ D,
      Δ * ((ω (star observable * observable)).re - ‖ω observable‖ ^ 2) ≤
        (-Complex.I * ω (star observable * δ observable)).re)
    (representation : GNSData ω Hilbert)
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hImplementation : ∀ time observable,
      implementation time (representation.rep observable representation.vec) =
        representation.rep (τ time observable) representation.vec) :
    ∀ vector ∈ D.map (gapCore_cyclicMap representation),
      HasDerivAt (fun time => implementation time vector)
        (gapCore_generator implementation vector) 0 ∧
      Δ * (‖vector‖ ^ 2 - ‖⟪representation.vec, vector⟫_ℂ‖ ^ 2) ≤
        (⟪vector, -Complex.I • gapCore_generator implementation vector⟫_ℂ).re := by
  intro vector hVector
  rcases hVector with ⟨observable, hObservable, rfl⟩
  have hDerivative :=
    gapCore_cyclic_hasDerivAt representation implementation hImplementation observable
      (hder observable hObservable)
  have hGenerator :
      gapCore_generator implementation (gapCore_cyclicMap representation observable) =
        representation.rep (δ observable) representation.vec :=
    hDerivative.deriv
  constructor
  · rw [hGenerator]
    exact hDerivative
  · rw [hGenerator]
    exact gapCore_cyclic_gap D hgap representation observable hObservable

/-- Differentiating the constant squared norm makes the generator quadratic form real. -/
private lemma gapCore_generator_real
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hzero : ∀ vector, implementation 0 vector = vector)
    {vector tangent : Hilbert}
    (hDerivative :
      HasDerivAt (fun time => implementation time vector) (Complex.I • tangent) 0) :
    (⟪vector, tangent⟫_ℂ).im = 0 := by
  have hInner := hDerivative.inner ℂ hDerivative
  have hCurve :
      (fun time : ℝ =>
        ⟪implementation time vector, implementation time vector⟫_ℂ) =
      (fun _ : ℝ => (‖vector‖ : ℂ) ^ 2) := by
    funext time
    rw [inner_self_eq_norm_sq_to_K, (implementation time).norm_map]
    norm_cast
  rw [hCurve] at hInner
  have hSum :=
    hInner.unique (hasDerivAt_const (0 : ℝ) ((‖vector‖ : ℂ) ^ 2))
  simp only [hzero] at hSum
  have hReal := congrArg Complex.re hSum
  have hSymmetry :=
    congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) vector tangent)
  simp only [Complex.conj_im] at hSymmetry
  simp [inner_smul_right, inner_smul_left, Complex.mul_re] at hReal
  linarith

/-- Graph approximation by the invariant core transfers its quadratic-form lower bound. -/
private lemma gapCore_bound_of_core
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hzero : ∀ vector, implementation 0 vector = vector)
    (hadd : ∀ first second vector,
      implementation (first + second) vector =
        implementation first (implementation second vector))
    (hcont : ∀ vector, Continuous fun time => implementation time vector)
    (domain : Submodule ℂ Hilbert) (hDense : Dense (domain : Set Hilbert))
    (hinv : ∀ time, ∀ vector ∈ domain, implementation time vector ∈ domain)
    (generator : Hilbert → Hilbert)
    (hder : ∀ vector ∈ domain,
      HasDerivAt (fun time => implementation time vector) (generator vector) 0)
    (vacuum : Hilbert) {Δ : ℝ}
    (hgap : ∀ vector ∈ domain,
      Δ * (‖vector‖ ^ 2 - ‖⟪vacuum, vector⟫_ℂ‖ ^ 2) ≤
        (⟪vector, -Complex.I • generator vector⟫_ℂ).re)
    {vector tangent : Hilbert}
    (hDerivative :
      HasDerivAt (fun time => implementation time vector) (Complex.I • tangent) 0) :
    Δ * (‖vector‖ ^ 2 - ‖⟪vacuum, vector⟫_ℂ‖ ^ 2) ≤
      (⟪vector, tangent⟫_ℂ).re := by
  obtain ⟨approximation, hMember, hValue, hGenerator⟩ :=
    LaughlinFQHE.Abstract.invariant_core
      (fun time => (implementation time).toLinearEquiv.toLinearMap)
      (fun time value => (implementation time).norm_map value)
      hzero hadd hcont domain hDense hinv generator hder hDerivative
  have hTangent :
      Tendsto (fun index => -Complex.I • generator (approximation index))
        atTop (𝓝 tangent) := by
    simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using
      hGenerator.const_smul (-Complex.I)
  have hLeft :
      Tendsto
        (fun index => Δ * (‖approximation index‖ ^ 2 -
          ‖⟪vacuum, approximation index⟫_ℂ‖ ^ 2))
        atTop (𝓝 (Δ * (‖vector‖ ^ 2 - ‖⟪vacuum, vector⟫_ℂ‖ ^ 2))) :=
    tendsto_const_nhds.mul
      ((hValue.norm.pow 2).sub
        (((tendsto_const_nhds.inner hValue).norm).pow 2))
  have hRight :
      Tendsto
        (fun index =>
          (⟪approximation index, -Complex.I • generator (approximation index)⟫_ℂ).re)
        atTop (𝓝 (⟪vector, tangent⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hValue.inner hTangent)
  exact le_of_tendsto_of_tendsto hLeft hRight
    (Eventually.of_forall fun index => hgap (approximation index) (hMember index))

/-- The remaining analytic step establishes strong continuity and transfers the generator bound. -/
private lemma gapCore_implementation_transfer
    (hzero : ∀ observable, τ 0 observable = observable)
    (hadd : ∀ first second observable,
      τ (first + second) observable = τ first (τ second observable))
    (hcont : ∀ observable, Continuous fun time => τ time observable)
    (D : Submodule ℂ 𝔄) (hD : Dense (D : Set 𝔄))
    (hinv : ∀ time, ∀ observable ∈ D, τ time observable ∈ D)
    {δ : 𝔄 → 𝔄}
    (hder : ∀ observable ∈ D,
      HasDerivAt (fun time => τ time observable) (δ observable) 0)
    {Δ : ℝ}
    (hgap : ∀ observable ∈ D,
      Δ * ((ω (star observable * observable)).re - ‖ω observable‖ ^ 2) ≤
        (-Complex.I * ω (star observable * δ observable)).re)
    (representation : GNSData ω Hilbert)
    (implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hImplementation : ∀ time observable,
      implementation time (representation.rep observable representation.vec) =
        representation.rep (τ time observable) representation.vec) :
    (∀ vector, Continuous fun time => implementation time vector) ∧
      ∀ vector tangent : Hilbert,
        HasDerivAt (fun time => implementation time vector) (Complex.I • tangent) 0 →
          (⟪vector, tangent⟫_ℂ).im = 0 ∧
            Δ * (‖vector‖ ^ 2 - ‖⟪representation.vec, vector⟫_ℂ‖ ^ 2) ≤
              (⟪vector, tangent⟫_ℂ).re := by
  have hStrong :=
    gapCore_implementation_continuous representation hcont implementation hImplementation
  have hZero :=
    gapCore_implementation_zero representation hzero implementation hImplementation
  have hAdd :=
    gapCore_implementation_add representation hadd implementation hImplementation
  have hDomain :=
    gapCore_domain_data D hder hgap representation implementation hImplementation
  refine ⟨hStrong, ?_⟩
  intro vector tangent hDerivative
  refine ⟨gapCore_generator_real implementation hZero hDerivative, ?_⟩
  exact gapCore_bound_of_core implementation hZero hAdd hStrong
    (D.map (gapCore_cyclicMap representation))
    (gapCore_domain_dense representation D hD)
    (gapCore_domain_invariant representation D hinv implementation hImplementation)
    (gapCore_generator implementation)
    (fun value hMember => (hDomain value hMember).1)
    representation.vec (fun value hMember => (hDomain value hMember).2) hDerivative

end Implementation

/-- The remaining GNS step constructs the implementing isometries and transfers the core bound. -/
private lemma gapCore_gns_of_invariant_state
    {𝔄 : Type} [CStarAlgebra 𝔄] {ω : 𝔄 →L[ℂ] ℂ}
    {τ : ℝ → 𝔄 ≃⋆ₐ[ℂ] 𝔄} (hzero : ∀ A, τ 0 A = A)
    (hadd : ∀ s t A, τ (s + t) A = τ s (τ t A))
    (hcont : ∀ A, Continuous fun t => τ t A)
    (D : Submodule ℂ 𝔄) (hD : Dense (D : Set 𝔄))
    (hinv : ∀ t, ∀ A ∈ D, τ t A ∈ D) {δ : 𝔄 → 𝔄}
    (hder : ∀ A ∈ D, HasDerivAt (fun t => τ t A) (δ A) 0)
    (hStationary : ∀ time observable, ω (τ time observable) = ω observable)
    {Δ : ℝ}
    (hgap : ∀ A ∈ D,
      Δ * ((ω (star A * A)).re - ‖ω A‖ ^ 2) ≤
        (-Complex.I * ω (star A * δ A)).re)
    {Hilbert : Type} [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℂ Hilbert] [CompleteSpace Hilbert]
    (representation : GNSData ω Hilbert) :
    ∃ implementation : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert,
      (∀ time observable,
        implementation time (representation.rep observable representation.vec) =
          representation.rep (τ time observable) representation.vec) ∧
      (∀ vector, Continuous fun time => implementation time vector) ∧
      ∀ vector tangent : Hilbert,
        HasDerivAt (fun time => implementation time vector) (Complex.I • tangent) 0 →
          (⟪vector, tangent⟫_ℂ).im = 0 ∧
            Δ * (‖vector‖ ^ 2 - ‖⟪representation.vec, vector⟫_ℂ‖ ^ 2) ≤
              (⟪vector, tangent⟫_ℂ).re := by
  let implementation :=
    gapCore_implementation representation hzero hadd hStationary
  have hImplementation : ∀ time observable,
      implementation time (representation.rep observable representation.vec) =
        representation.rep (τ time observable) representation.vec := by
    intro time observable
    exact gapCore_orbitExtension_apply representation hStationary time observable
  obtain ⟨hStrongContinuous, hGenerator⟩ :=
    gapCore_implementation_transfer hzero hadd hcont D hD hinv hder hgap
      representation implementation hImplementation
  exact ⟨implementation, hImplementation, hStrongContinuous, hGenerator⟩

/-- Let `τ` be a strongly continuous one-parameter group of *-automorphisms, `D` a dense invariant
subspace on which `τ` is differentiable with derivative `δ`, and `ω` a state with `ω(δ(A)) = 0` and
`Δ (ω(A* A) - |ω(A)|²) ≤ -i ω(A* δ(A))` on `D`. Then `ω` is a gapped ground state of `τ`. -/
theorem isGappedGround_of_core {𝔄 : Type} [CStarAlgebra 𝔄] {ω : 𝔄 →L[ℂ] ℂ} (hω : IsState ω)
    {τ : ℝ → 𝔄 ≃⋆ₐ[ℂ] 𝔄} (hzero : ∀ A, τ 0 A = A) (hadd : ∀ s t A, τ (s + t) A = τ s (τ t A))
    (hcont : ∀ A, Continuous fun t => τ t A) (D : Submodule ℂ 𝔄) (hD : Dense (D : Set 𝔄))
    (hinv : ∀ t, ∀ A ∈ D, τ t A ∈ D) {δ : 𝔄 → 𝔄}
    (hder : ∀ A ∈ D, HasDerivAt (fun t => τ t A) (δ A) 0) (h0 : ∀ A ∈ D, ω (δ A) = 0) {Δ : ℝ}
    (hgap : ∀ A ∈ D, Δ * ((ω (star A * A)).re - ‖ω A‖ ^ 2) ≤ (-Complex.I * ω (star A * δ A)).re) :
    IsGappedGround ω τ Δ := by
  refine ⟨hω, ?_⟩
  intro Hilbert instNormed instInner instComplete representation
  have hStationary : ∀ time observable, ω (τ time observable) = ω observable :=
    gapCore_state_invariant hzero hadd D hD hinv hder h0
  exact gapCore_gns_of_invariant_state hzero hadd hcont D hD hinv hder
    hStationary hgap representation

end LaughlinFQHE.Plane
