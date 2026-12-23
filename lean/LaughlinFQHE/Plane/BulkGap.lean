/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CleanLimitStep
public import LaughlinFQHE.Plane.FlowPlane
public import LaughlinFQHE.Plane.GapCore
public import LaughlinFQHE.Plane.GapTransfer
public import LaughlinFQHE.Plane.Invariance
public import LaughlinFQHE.Plane.NumberPhase
public import LaughlinFQHE.Plane.Purity
public import LaughlinFQHE.Sphere.GroundForm

/-! # Purity and spectral gap of the limits of the ground states -/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped Topology Matrix
open Filter Abstract

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-! ## 1. The dynamics of the spheres converge to the grand-canonical dynamics -/

section Dynamics

variable {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)

/-- The two lattice systems of the plane have the same terms, hence the same flow. -/
lemma flow_slice (t : ℝ) : (F.planeLattice hη hlam hφ).flow t =
    ((F.planeCoeffs hη hφ).sys.slice lam).flow t := by
  have hw : ∀ z, ((F.planeCoeffs hη hφ).model lam).w₁ z = (F.planeModel hη hlam hφ).w₁ z := fun z => by
    change clamp lam * (1 / (2 * Real.pi) * φ z) = lam / (2 * Real.pi) * φ z
    rw [clamp_of_abs_le hlam]
    ring
  have hc : ((F.planeCoeffs hη hφ).model lam).coeff = (F.planeModel hη hlam hφ).coeff := by
    ext z X
    rcases X with X | X
    · rfl
    · rw [PairModel.coeff, PairModel.coeff, hw]
      rfl
  have hterm : ∀ X, ((F.planeCoeffs hη hφ).model lam).family.lattice.term X =
      (F.planeLattice hη hlam hφ).term X := fun X => by
    change ((F.planeCoeffs hη hφ).model lam).family.sym
      (∫ z, ((F.planeCoeffs hη hφ).model lam).coeff z X) X = _
    rw [hc]
    rfl
  have hgen : ((F.planeCoeffs hη hφ).model lam).family.lattice.gen =
      (F.planeLattice hη hlam hφ).gen := funext fun J => Finset.sum_congr rfl fun X _ => hterm X
  ext A
  rw [PairModel.Coeffs.flow_model, LatticeSystem.flow, LatticeSystem.flow, hgen]

variable {ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))

omit [CStarAlgebra 𝔅] in
private lemma embed_grandCanonical [CStarAlgebra 𝔅] (ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) (q : ℕ)
    (lam mu : ℝ) (φ : ℂ → ℝ) : ρ q (Sphere.grandCanonical q lam φ mu) =
      ρ q (Sphere.perturbed q lam φ) + (-mu) • ρ q (Sphere.number q) := by
  rw [Sphere.grandCanonical, map_sub, map_smul, Complex.coe_smul, neg_smul, sub_eq_add_neg]

private lemma commute_number (q : ℕ) (lam : ℝ) (φ : ℂ → ℝ) :
    Commute (Sphere.perturbed q lam φ) (Sphere.number q) := by
  ext S T
  rw [Sphere.number, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : Sphere.perturbed q lam φ S T = 0
  · rw [h, mul_zero, zero_mul]
  · have h1 := Sphere.shifts_perturbed lam φ S T h
    rw [add_zero] at h1
    rw [h1, mul_comm]

include hη hρ in
/-- The evolutions of the spheres converge on polynomials. -/
lemma tendsto_evolve_plane (mu t : ℝ) {X : 𝔅} (hX : X ∈ F.orbitalAlgebra η) :
    Tendsto (fun N => evolve (ρ (Sphere.laughlinFlux N)
      (Sphere.grandCanonical (Sphere.laughlinFlux N) lam φ mu)) t X) atTop
      (𝓝 ((F.planeLattice hη hlam hφ).flow t (F.gauge (-(mu * t)) X))) := by
  have hXl : X ∈ F.lllAlgebra η := (F.lllAlgebra_eq hη).ge (subset_closure hX)
  have h1 := (F.approximant hη hφ hρ).tendsto_evolve
    (F.lll_le_quasi hη hlam hφ (F.gauge_mem_lll hη (-(mu * t)) X hXl)) hlam t
  rw [F.flow_slice hη hlam hφ]
  refine (h1.comp tendsto_laughlinFlux).congr' ?_
  obtain ⟨q₀, hq₀⟩ := F.exists_embed hρ hX
  filter_upwards [tendsto_laughlinFlux.eventually_ge_atTop q₀] with N hN
  obtain ⟨M, hM⟩ := hq₀ _ hN
  rw [embed_grandCanonical, evolve_add_of_commute ((commute_number _ lam φ).map (ρ _)), ← hM,
    neg_mul, ← F.gauge_embed hη (hρ _)]
  rfl

include hη hρ in
/-- The generators of the spheres converge on polynomials, to the generator of the plane. -/
lemma tendsto_generator_plane (mu : ℝ) {X : 𝔅} (hX : X ∈ F.orbitalAlgebra η) : ∃ e : 𝔅,
    HasDerivAt (fun t => (F.planeLattice hη hlam hφ).flow t (F.gauge (-(mu * t)) X)) e 0 ∧
    Tendsto (fun N => Complex.I • (ρ (Sphere.laughlinFlux N)
      (Sphere.grandCanonical (Sphere.laughlinFlux N) lam φ mu) * X - X * ρ (Sphere.laughlinFlux N)
        (Sphere.grandCanonical (Sphere.laughlinFlux N) lam φ mu))) atTop (𝓝 e) := by
  have hXl : X ∈ F.lllAlgebra η := (F.lllAlgebra_eq hη).ge (subset_closure hX)
  have hloc : ∀ D, ∃ C, (F.roof hη).LocBd 0 D C X := fun D => by
    obtain ⟨Y, hY⟩ := F.adjoin_le_locals hη hlam hφ hX
    exact (F.roof hη).exists_locBd_of_mem_loc (X := Y) hY 0 D
  have hA := F.approximant hη hφ hρ
  obtain ⟨q₀, hq₀⟩ := F.exists_embed hρ hX
  -- the number part
  have hnum : ∀ q, q₀ ≤ q → HasDerivAt (fun θ => F.gauge θ X)
      (Complex.I • (ρ q (Sphere.number q) * X - X * ρ q (Sphere.number q))) 0 := fun q hq => by
    obtain ⟨M, hM⟩ := hq₀ q hq
    have h1 := hasDerivAt_evolve (ρ q (Sphere.number q)) 0 (ρ q M)
    have h2 : (fun θ => F.gauge θ (ρ q M)) = fun θ => evolve (ρ q (Sphere.number q)) θ (ρ q M) :=
      funext fun θ => F.gauge_embed hη (hρ q) θ M
    rw [← h2, evolve_zero, hM] at h1
    exact h1
  set c := Complex.I • (ρ q₀ (Sphere.number q₀) * X - X * ρ q₀ (Sphere.number q₀)) with hc
  have hc' : ∀ q, q₀ ≤ q → Complex.I • (ρ q (Sphere.number q) * X - X * ρ q (Sphere.number q)) = c :=
    fun q hq => (hnum q hq).unique (hnum q₀ le_rfl)
  -- the interaction part
  set T := (F.planeCoeffs hη hφ).sys.slice lam with hT
  obtain ⟨C₄, h4⟩ := hloc 4
  obtain ⟨C₈, h8⟩ := hloc 8
  have hder : Tendsto (fun q => Complex.I • (ρ q (Sphere.perturbed q lam φ) * X -
      X * ρ q (Sphere.perturbed q lam φ))) atTop (𝓝 (T.der X)) := by
    have h1 := hA.conv_S.tendsto_der (Bq := fun _ => X) (Eventually.of_forall fun _ => h8) h8
      tendsto_const_nhds lam
    obtain ⟨D, cH, -, hcH, h2⟩ := hA.close_H 1
    obtain ⟨CD, hD⟩ := hloc D
    have h3 : Tendsto (fun q : ℕ => cH * CD * ((q : ℝ) ^ 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (cH * CD)
    have h5 : Tendsto (fun q => Complex.I • (ρ q (Sphere.perturbed q lam φ) * X -
        X * ρ q (Sphere.perturbed q lam φ)) -
        (((F.northCoeffs hη hφ q).sys).slice lam).der X) atTop (𝓝 0) :=
      squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun q hq => h2 q hq lam hlam CD X hD⟩) h3
    have h6 := h5.add h1
    rw [zero_add] at h6
    exact h6.congr fun q => sub_add_cancel _ _
  refine ⟨T.der X + (-mu) • c, ?_, ?_⟩
  · have hg : HasDerivAt (fun t : ℝ => F.gauge (-(mu * t)) X) ((-mu) • c) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => -(mu * t)) (-mu) 0 := by
        have h2 := (hasDerivAt_id (0 : ℝ)).const_mul (-mu)
        simpa only [id_eq, mul_one, neg_mul] using h2
      have h2 : HasDerivAt (fun θ => F.gauge θ X) c (-(mu * 0)) := by
        rw [mul_zero, neg_zero]
        exact hnum q₀ le_rfl
      exact h2.scomp 0 h1
    have h0 : F.gauge (-(mu * 0)) X = X := by
      obtain ⟨M, hM⟩ := hq₀ q₀ le_rfl
      rw [← hM, F.gauge_embed hη (hρ q₀), mul_zero, neg_zero, evolve_zero]
    refine LatticeSystem.hasDerivAt_flow_comp (F.planeLattice hη hlam hφ)
      (fun t => F.lll_le_quasi hη hlam hφ (F.gauge_mem_lll hη _ X hXl)) hg ?_
    rw [h0]
    simp only [F.flow_slice hη hlam hφ]
    have h4' : T.LocBd 0 4 C₄ X := (F.planeCoeffs hη hφ).sys.locBd_slice.mpr h4
    have h5 := h4'.hasDerivAt_flow 0
    rwa [T.flow_zero h4'.der_mem_quasi] at h5
  · refine ((hder.comp tendsto_laughlinFlux).add_const _).congr' ?_
    filter_upwards [tendsto_laughlinFlux.eventually_ge_atTop q₀] with N hN
    rw [← hc' _ hN, embed_grandCanonical, Function.comp_apply]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
    rw [smul_comm (-mu) Complex.I, smul_comm (-mu) Complex.I]
    abel

/-- The dynamics on the neutral algebra. -/
noncomputable def neutralFlow (t : ℝ) : F.neutralAlgebra η ≃⋆ₐ[ℂ] F.neutralAlgebra η :=
  (F.planeLattice hη hlam hφ).flowEquiv (F.neutralAlgebra η)
    (fun _ hA => F.lll_le_quasi hη hlam hφ hA.1) (fun t A hA => ⟨F.flow_mem_lll hη hlam hφ t A hA.1,
      fun θ => by rw [F.gauge_flow hη hlam hφ θ t hA.1, hA.2 θ]⟩) t

end Dynamics

/-! ## 2. The gap inequalities of the spheres -/

section Gap

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
  (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)
  {lam : ℝ} (hlam : |lam| ≤ lamStar) {ω : F.lllAlgebra η →L[ℂ] ℂ}
  (hω : F.IsGroundLimit η NStar lam φ ω)

include hη in
/-- The inequality for matrices, in the language of `𝔅`. -/
private lemma form_embed {q : ℕ} {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ)
    {A M : Sphere.FockOp q} {Ω : Sphere.FockVec q} {Δ : ℝ}
    (h : star Ω ⬝ᵥ ((A * M - M * A) *ᵥ Ω) = 0 ∧
      Δ * ((star Ω ⬝ᵥ ((Mᴴ * M) *ᵥ Ω)).re - ‖star Ω ⬝ᵥ (M *ᵥ Ω)‖ ^ 2) ≤
        (star Ω ⬝ᵥ ((Mᴴ * (A * M - M * A)) *ᵥ Ω)).re) :
    F.sphereCLM η Ω (ρ A * ρ M - ρ M * ρ A) = 0 ∧
      Δ * ((F.sphereCLM η Ω (star (ρ M) * ρ M)).re - ‖F.sphereCLM η Ω (ρ M)‖ ^ 2) ≤
        (F.sphereCLM η Ω (star (ρ M) * (ρ A * ρ M - ρ M * ρ A))).re := by
  have h1 : ∀ B, F.sphereCLM η Ω (ρ B) = star Ω ⬝ᵥ (B *ᵥ Ω) := fun B =>
    F.sphereState_carHom hη ρ hρ Ω B
  rw [← map_mul, ← map_mul, ← map_sub, ← map_star, ← map_mul, ← map_mul, h1, h1, h1, h1]
  exact h

lemma grandCanonical_isHermitian (q : ℕ) (lam mu : ℝ) (φ : ℂ → ℝ) :
    (Sphere.grandCanonical q lam φ mu).IsHermitian := by
  have h : (Sphere.number q).IsHermitian := by
    rw [Sphere.number]
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext S
    simp
  have h1 : ((mu : ℂ) • Sphere.number q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]
  exact (Sphere.perturbed_isHermitian lam φ).sub h1

lemma isSelfAdjoint_embed {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) {A : Sphere.FockOp q}
    (h : A.IsHermitian) : IsSelfAdjoint (ρ A) := by
  rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, h.eq]

include hη hS hlam hω in
/-- The gap on the whole algebra at every chemical potential of the plateau. -/
theorem isGappedGround_grand (hlam1 : |lam| ≤ 1) {mu : ℝ}
    (hmu : |mu - mu0| < 3 / 4 * Sphere.coercivity mu0 Cnum) :
    IsGappedGround ω (F.dynamics hη hlam1 hφ mu)
      (min (1 / 50) (3 / 4 * Sphere.coercivity mu0 Cnum - |mu - mu0|)) := by
  have hdyn := F.isDynamics hη hlam1 hφ mu
  have hex : ∀ N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N (1 / 50) Ω := fun N => by
    by_cases h : NStar ≤ N
    · exact (hω.exists_ground N h).imp fun _ hΩ _ => hΩ
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Ω hΩ using hex
  choose ρ hρ _ using fun q => F.exists_embedding hη q
  refine isGappedGround_of_finite (S := F.lllAlgebra η) (P := {X | (X : 𝔅) ∈ F.orbitalAlgebra η})
    (K := fun N => ρ _ (Sphere.grandCanonical (Sphere.laughlinFlux N) lam φ mu))
    (R := fun N => (⊤ : StarSubalgebra ℂ _).map (ρ (Sphere.laughlinFlux N))) (n₀ := NStar)
    (w := fun N => F.sphereCLM η (Ω N)) hω.state hdyn.zero hdyn.add hdyn.continuous
    (fun N => isSelfAdjoint_embed _ (grandCanonical_isHermitian _ _ _ _))
    (fun N => isClosed_map _ _) (fun N => ⟨_, trivial, rfl⟩)
    (fun N hN A => F.norm_sphereCLM_le hη (hΩ N hN).1 A) (fun A => hω.limit Ω hΩ A)
    (F.dense_orbitalAlgebra hη) (fun X hX => ?_) (fun X hX t => ?_) (fun X hX => ?_)
    fun N hN Y hY => ?_
  · obtain ⟨q₀, hq₀⟩ := F.exists_embed hρ hX
    filter_upwards [tendsto_laughlinFlux.eventually_ge_atTop q₀] with N hN
    obtain ⟨M, hM⟩ := hq₀ _ hN
    exact ⟨M, trivial, hM⟩
  · rw [F.dynamics_apply]
    exact F.tendsto_evolve_plane hη hlam1 hφ hρ mu t hX
  · simp only [F.dynamics_apply]
    exact F.tendsto_generator_plane hη hlam1 hφ hρ mu hX
  · obtain ⟨M, -, rfl⟩ := hY
    have h1 := Sphere.fockGround hS hN hφ hlam hmu (hΩ N hN)
    exact F.form_embed hη (hρ _) (Sphere.fockGround_form (grandCanonical_isHermitian _ _ _ _) h1 M)

include hω in
omit hη in
/-- The restriction to the neutral algebra is a state. -/
lemma isState_restrictNeutral : IsState (F.restrictNeutral η ω) :=
  ⟨hω.state.one, fun A => hω.state.nonneg ⟨A.1, A.2.1⟩⟩

include hη hω in
/-- The gap on the neutral algebra. -/
theorem isGappedGround_neutral (hlam1 : |lam| ≤ 1) {Δ : ℝ}
    (hΔ : ∀ N, NStar ≤ N → ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N),
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N (1 / 50) Ω ∧
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N Δ Ω) :
    IsGappedGround (F.restrictNeutral η ω) (F.neutralFlow hη hlam1 hφ) Δ := by
  have hex : ∀ N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N (1 / 50) Ω ∧
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N Δ Ω := fun N => by
    by_cases h : NStar ≤ N
    · exact (hΔ N h).imp fun _ hΩ _ => hΩ
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Ω hΩ using hex
  choose ρ hρ _ using fun q => F.exists_embedding hη q
  have hq : ∀ A : F.neutralAlgebra η, (A : 𝔅) ∈ (F.planeLattice hη hlam1 hφ).quasi := fun A =>
    F.lll_le_quasi hη hlam1 hφ A.2.1
  have hK : ∀ N, Sphere.grandCanonical (Sphere.laughlinFlux N) lam φ 0 =
      Sphere.perturbed (Sphere.laughlinFlux N) lam φ := fun N => by simp [Sphere.grandCanonical]
  have hg : ∀ (A : F.neutralAlgebra η) t, F.gauge (-(0 * t)) (A : 𝔅) = A := fun A t => A.2.2 _
  refine isGappedGround_of_finite (S := F.neutralAlgebra η) (P := {X | (X : 𝔅) ∈ F.orbitalAlgebra η})
    (K := fun N => ρ _ (Sphere.perturbed (Sphere.laughlinFlux N) lam φ))
    (R := fun N => (shiftAlgebra (Sphere.laughlinFlux N)).map (ρ (Sphere.laughlinFlux N)))
    (n₀ := NStar) (w := fun N => F.sphereCLM η (Ω N)) (F.isState_restrictNeutral hω)
    (fun A => Subtype.ext (LatticeSystem.flow_zero _ (hq A)))
    (fun s t A => Subtype.ext (LatticeSystem.flow_time_add _ (hq A) s t))
    (fun A => (LatticeSystem.continuous_flow _ (hq A)).subtype_mk _)
    (fun N => isSelfAdjoint_embed _ (Sphere.perturbed_isHermitian _ _))
    (fun N => isClosed_map _ _) (fun N => ⟨_, Sphere.shifts_perturbed _ _, rfl⟩)
    (fun N hN A => F.norm_sphereCLM_le hη (hΩ N hN).1.1 A)
    (fun A => hω.limit Ω (fun N hN => (hΩ N hN).1) ⟨A.1, A.2.1⟩)
    (F.dense_neutral hη) (fun X hX => ?_) (fun X hX t => ?_) (fun X hX => ?_) fun N hN Y hY => ?_
  · obtain ⟨q₀, hq₀⟩ := F.exists_embed hρ hX
    filter_upwards [tendsto_laughlinFlux.eventually_ge_atTop q₀] with N hN
    obtain ⟨M, hM⟩ := hq₀ _ hN
    refine ⟨neutralMatrix M, shifts_neutralMatrix M, ?_⟩
    have h1 : F.IsNeutral (ρ _ M) := by rw [hM]; exact X.2.2
    exact (F.embed_neutral hη (hρ _) h1).trans hM
  · have h1 := F.tendsto_evolve_plane hη hlam1 hφ hρ 0 t hX
    simp only [hK, hg] at h1
    exact h1
  · have h1 := F.tendsto_generator_plane hη hlam1 hφ hρ 0 hX
    simp only [hK, hg] at h1
    exact h1
  · obtain ⟨M, hM, rfl⟩ := hY
    exact F.form_embed hη (hρ _) (Sphere.sectorGround_form (Sphere.perturbed_isHermitian _ _)
      (Sphere.shifts_perturbed _ _) (hΩ N hN).2 hM)

end Gap

/-- **Theorem 1.1 (2)** for a limit of the ground states of the disordered spheres. -/
theorem hasBulkGap {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)
    {lam : ℝ} (hlam : |lam| ≤ lamStar) {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hω : F.IsGroundLimit η NStar lam φ ω) :
    F.HasBulkGap η ω lam φ mu0 (Sphere.coercivity mu0 Cnum) := by
  have hlam1 : |lam| ≤ 1 := hlam.trans hS.lamStar_le_one
  have ha := Sphere.coercivity_pos hS.mu0_pos hS.Cnum_nonneg
  have h1 := F.isGappedGround_grand hη hS hφ hlam hω hlam1 (mu := mu0)
    (by rw [sub_self, abs_zero]; positivity)
  rw [sub_self, abs_zero, sub_zero] at h1
  have h2 := F.isGappedGround_neutral hη hφ hω hlam1 (Δ := 1 / 50) fun N hN =>
    (hω.exists_ground N hN).imp fun _ h => ⟨h, h⟩
  have hdyn := F.isDynamics hη hlam1 hφ mu0
  have hq : ∀ A : F.neutralAlgebra η, (A : 𝔅) ∈ (F.planeLattice hη hlam1 hφ).quasi := fun A =>
    F.lll_le_quasi hη hlam1 hφ A.2.1
  refine ⟨isPure_of_isGappedGround hdyn.zero hdyn.add (lt_min (by norm_num) (by positivity)) h1,
    isPure_of_isGappedGround (fun A => Subtype.ext (LatticeSystem.flow_zero _ (hq A)))
      (fun s t A => Subtype.ext (LatticeSystem.flow_time_add _ (hq A) s t)) (by norm_num) h2,
    F.dynamics hη hlam1 hφ 0, F.dynamics hη hlam1 hφ mu0, F.neutralFlow hη hlam1 hφ,
    F.isDynamics hη hlam1 hφ 0, hdyn, fun t A B hAB => ?_, h2, fun h0 => ?_, h1⟩
  · rw [F.dynamics_apply, ← hAB, A.2.2]
    rfl
  · refine F.isGappedGround_neutral hη hφ hω hlam1 fun N hN => ?_
    obtain ⟨Ω, hΩ⟩ := exists_cleanGround hS hN
    have h3 : Sphere.perturbed (Sphere.laughlinFlux N) lam φ =
        Sphere.hamiltonian (Sphere.laughlinFlux N) := by
      rw [h0]
      simp [Sphere.perturbed]
    rw [h3]
    exact ⟨Ω, ⟨hΩ.1, hΩ.2.1, hΩ.2.2.1, hΩ.2.2.2.1, fun e he hne =>
      (by linarith [hΩ.2.2.2.2 e he hne])⟩, hΩ⟩

end LaughlinFQHE.Plane.SlotFermions
