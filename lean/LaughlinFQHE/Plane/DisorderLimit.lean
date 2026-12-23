/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.GroundLimit
public import LaughlinFQHE.Plane.HallShift
public import LaughlinFQHE.Plane.SignTransfer

/-!
# Dependence on the disorder potential

If the disorder potentials `φ_n` converge pointwise to `φ`, then the limit states, the dressings and the
integrals of the commutators of dressed currents converge (`tendsto_groundLimit`, `tendsto_dressL`,
`tendsto_cornerComm`). If `φ` vanishes outside of the disk of radius `R`, then the limit states of `φ` and of
`0` agree on observables far from this disk, with a rate (`groundLimit_far`).
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology Matrix
open MeasureTheory Filter Abstract

/-- If `f n N → g n` for `N → ∞` and `f (m N) N → L` for every sequence `m N → ∞`, then `g n → L`. -/
lemma tendsto_of_diagonal {X : Type*} [PseudoMetricSpace X] {f : ℕ → ℕ → X} {g : ℕ → X} {L : X}
    (h1 : ∀ n, Tendsto (f n) atTop (𝓝 (g n)))
    (h2 : ∀ m : ℕ → ℕ, Tendsto m atTop atTop → Tendsto (fun N => f (m N) N) atTop (𝓝 L)) :
    Tendsto g atTop (𝓝 L) := by
  classical
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  choose e he hdist using hbad
  have h3 : ∀ k, ∃ T, ∀ N, T ≤ N → dist (f (e k) N) (g (e k)) < ε / 2 := fun k =>
    Metric.tendsto_atTop.mp (h1 (e k)) (ε / 2) (by positivity)
  choose T hT using h3
  -- the largest `k ≤ N` whose threshold is reached
  set r : ℕ → ℕ := fun N => Nat.findGreatest (fun k => T k ≤ N) N with hr
  have hr1 : Tendsto r atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (max k (T k))).mono fun N hN =>
      Nat.le_findGreatest ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)
  have hr2 : ∀ᶠ N in atTop, T (r N) ≤ N := (eventually_ge_atTop (T 0)).mono fun N hN =>
    Nat.findGreatest_spec (P := fun k => T k ≤ N) (Nat.zero_le N) hN
  have h4 := h2 (fun N => e (r N)) (tendsto_atTop_mono (fun N => he (r N)) hr1)
  obtain ⟨N, hN1, hN2⟩ := (((Metric.tendsto_nhds.mp h4) (ε / 2) (by positivity)).and hr2).exists
  have h5 := hT (r N) N hN2
  have h6 := hdist (r N)
  have h7 := dist_triangle_left (g (e (r N))) L (f (e (r N)) N)
  change dist (f (e (r N)) N) L < ε / 2 at hN1
  linarith

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-! ## 1. The limit states -/

/-- The limit of the ground states is unique. -/
lemma groundLimit_unique {NStar : ℕ} {lam : ℝ} {φ : ℂ → ℝ} {ω ω' : F.lllAlgebra η →L[ℂ] ℂ}
    (h : F.IsGroundLimit η NStar lam φ ω) (h' : F.IsGroundLimit η NStar lam φ ω') : ω = ω' := by
  have h2 : ∀ N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N (1 / 50) Ω :=
    fun N => by
      by_cases hN : NStar ≤ N
      · obtain ⟨Ω, hΩ⟩ := h.exists_ground N hN
        exact ⟨Ω, fun _ => hΩ⟩
      · exact ⟨0, fun h => absurd h hN⟩
  choose Ω hΩ using h2
  exact ContinuousLinearMap.ext fun A => tendsto_nhds_unique (h.limit Ω hΩ A) (h'.limit Ω hΩ A)

include hη in
/-- The limit states are contractions. -/
lemma norm_groundLimit_le {NStar : ℕ} {lam : ℝ} {φ : ℂ → ℝ} {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (h : F.IsGroundLimit η NStar lam φ ω) (A : F.lllAlgebra η) : ‖ω A‖ ≤ ‖A‖ := by
  have h2 : ∀ N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N (1 / 50) Ω :=
    fun N => by
      by_cases hN : NStar ≤ N
      · obtain ⟨Ω, hΩ⟩ := h.exists_ground N hN
        exact ⟨Ω, fun _ => hΩ⟩
      · exact ⟨0, fun h => absurd h hN⟩
  choose Ω hΩ using h2
  refine le_of_tendsto (h.limit Ω hΩ A).norm ((eventually_ge_atTop NStar).mono fun N hN => ?_)
  exact F.norm_sphereCLM_le hη (hΩ N hN).1 A

section States

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
  (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {ω₀ : F.lllAlgebra η →L[ℂ] ℂ}
  (hst : IsState ω₀)
  (hlim : ∀ Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N),
    (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
      (1 / 25) (Ω N)) →
    ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω₀ A)))
  {lam : ℝ} (hlam : |lam| ≤ lamStar) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {φs : ℕ → ℂ → ℝ}
  (hφs : ∀ n, Sphere.IsDisorder (φs n)) (hconv : ∀ z, Tendsto (fun n => φs n z) atTop (𝓝 (φ z)))
  {ω : F.lllAlgebra η →L[ℂ] ℂ} (hω : F.IsGroundLimit η NStar lam φ ω)

include hη hS hst hlim hlam hφ hφs hconv hω in
/-- Ground states of spheres whose potentials converge pointwise to `φ`. -/
theorem tendsto_groundState_family {Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N)}
    (hΩ : ∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam (φs N))
      N (1 / 50) (Ω N)) (A : F.lllAlgebra η) :
    Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω A)) := by
  classical
  obtain ⟨Fil, W, hW⟩ := exists_isFilter (Δ := 1 / 50) (by norm_num)
  obtain ⟨α, hα, _, hfam, _⟩ := F.exists_flow_family hη hW hφ (hlam.trans hS.lamStar_le_one)
  rw [F.groundLimit_unique hω (F.isGroundLimit_of_flow hη hS hst hlim hW hφ hlam hα)]
  choose ρ hρ _ using fun q => F.exists_embedding hη q
  set ψ : ℕ → ℂ → ℝ := fun q => φs (q / 3 + 1) with hψ
  have hψN : ∀ N, NStar ≤ N → ψ (Sphere.laughlinFlux N) = φs N := fun N hN => by
    have h1 := hS.two_le_NStar
    rw [hψ]
    simp only [Sphere.laughlinFlux]
    congr 1
    omega
  have hidx : Tendsto (fun q : ℕ => q / 3 + 1) atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (3 * b)).mono fun q hq => by omega
  choose U hU _ using fun q => exists_sphereFlow q (φ := ψ q) hW
  have hclean : ∀ N, ∃ Θ : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Θ := fun N => by
    by_cases hN : NStar ≤ N
    · obtain ⟨Θ, hΘ⟩ := exists_cleanGround hS hN
      exact ⟨Θ, fun _ => hΘ⟩
    · exact ⟨0, fun h => absurd h hN⟩
  choose Θ hΘ using hclean
  refine F.tendsto_sphereStates_of_conjugation hη (NStar := NStar) (ω₀ := ω₀) (α := α)
    (cleanVectors := Θ) (conjugated := fun N B => star (ρ (Sphere.laughlinFlux N)
      (U (Sphere.laughlinFlux N) lam)) * (B : 𝔅) * ρ (Sphere.laughlinFlux N)
        (U (Sphere.laughlinFlux N) lam)) (fun N hN => (hΘ N hN).1) (hlim Θ hΘ) (fun B => ?_)
    (fun N hN B => ?_) A
  · exact tendsto_iff_norm_sub_tendsto_zero.mp ((hfam ψ (fun q => hφs _)
      (fun z => (hconv z).comp hidx) ρ hρ U hU B).comp tendsto_laughlinFlux)
  · refine F.sphereState_flow_eq hη hS hN hW (hφs N) hlam (hρ _) ?_ (hΘ N hN) (hΩ N hN) B
    have h1 := hU (Sphere.laughlinFlux N)
    rwa [hψN N hN] at h1

include hη hS hst hlim hlam hφ hφs hconv hω in
/-- **The limit states depend continuously on the disorder potential.** -/
theorem tendsto_groundLimit {ωs : ℕ → F.lllAlgebra η →L[ℂ] ℂ}
    (hωs : ∀ n, F.IsGroundLimit η NStar lam (φs n) (ωs n)) (A : F.lllAlgebra η) :
    Tendsto (fun n => ωs n A) atTop (𝓝 (ω A)) := by
  have h2 : ∀ n N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam (φs n)) N (1 / 50) Ω :=
    fun n N => by
      by_cases hN : NStar ≤ N
      · obtain ⟨Ω, hΩ⟩ := (hωs n).exists_ground N hN
        exact ⟨Ω, fun _ => hΩ⟩
      · exact ⟨0, fun h => absurd h hN⟩
  choose Ω hΩ using h2
  refine tendsto_of_diagonal (f := fun n N => F.sphereState η (Ω n N) A)
    (fun n => (hωs n).limit (Ω n) (hΩ n) A) fun m hm => ?_
  exact F.tendsto_groundState_family hη hS hst hlim hlam hφ (φs := fun N => φs (m N))
    (fun N => hφs _) (fun z => (hconv z).comp hm) hω (Ω := fun N => Ω (m N) N)
    (fun N hN => hΩ (m N) N hN) A

/-! ## 2. Observables far from the potential -/

/-- The derivation of a potential with support in a disk, on observables far from this disk. -/
lemma norm_pot_der_le {R : ℝ} (hR : ∀ z, R < ‖z‖ → φ z = 0) {p : ℂ} (hp : R ≤ ‖p‖) {K : ℝ} {B : 𝔅}
    (hB : (F.roof hη).LocBd p 4 K B) : ‖((F.planeCoeffs hη hφ).pot.slice 0).der B‖ ≤
      (128 * ((F.planeCoeffs hη hφ).model 0).family.cst 4 *
        (volume : Measure ℂ).real (Metric.closedBall 0 R)) * (1 + ‖p‖ - R)⁻¹ * K := by
  set c := F.planeCoeffs hη hφ with hc
  have : Nonempty Slot := ⟨⟨0, 0⟩⟩
  have hK := hB.pos
  have hcst := (c.model 0).family.cst_nonneg 4
  have hb : ∀ s, (c.model s).family.lattice.LocBd p 4 K B := fun s => (c.locBd_model s).mpr hB
  have hi : ∀ s, Integrable fun z => (c.model s).energy z * B - B * (c.model s).energy z := fun s => by
    simpa only [PairModel.family_dens] using DensityFamily.integrable_comm_dens (hb s)
  have h0 : (c.pot.slice 0).der B = Complex.I • ∫ z, (((c.model 1).energy z * B -
      B * (c.model 1).energy z) - ((c.model 0).energy z * B - B * (c.model 0).energy z)) := by
    rw [c.der_pot hB 0, c.der_sys hB 1, c.der_sys hB 0, ← smul_sub, integral_sub (hi 1) (hi 0)]
  have hzero : ∀ z, z ∉ Metric.closedBall (0 : ℂ) R → (((c.model 1).energy z * B -
      B * (c.model 1).energy z) - ((c.model 0).energy z * B - B * (c.model 0).energy z)) = 0 :=
    fun z hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz
      have h1 : (c.model 1).w₁ z = (c.model 0).w₁ z := by
        change clamp 1 * (1 / (2 * Real.pi) * φ z) = clamp 0 * (1 / (2 * Real.pi) * φ z)
        rw [hR z hz, mul_zero, mul_zero, mul_zero]
      have h2 : (c.model 1).energy z = (c.model 0).energy z := by
        unfold PairModel.energy
        rw [h1]
        rfl
      rw [h2, sub_self]
  have hbd : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖((c.model 1).energy z * B -
      B * (c.model 1).energy z) - ((c.model 0).energy z * B - B * (c.model 0).energy z)‖ ≤
        128 * (c.model 0).family.cst 4 * K * (1 + ‖p‖ - R)⁻¹ := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    have h1 := DensityFamily.norm_comm_dens_le (hb 1) z
    have h2 := DensityFamily.norm_comm_dens_le (hb 0) z
    have h3 : (c.model 1).family.cst 4 = (c.model 0).family.cst 4 := rfl
    rw [h3] at h1
    simp only [PairModel.family_dens] at h1 h2
    have h4 : ‖p‖ - R ≤ ‖z - p‖ := by
      have := norm_sub_norm_le p z
      rw [norm_sub_rev] at this
      linarith
    have h5 : ((1 + ‖z - p‖) ^ 4)⁻¹ ≤ (1 + ‖p‖ - R)⁻¹ := by
      refine inv_anti₀ (by linarith) ?_
      calc 1 + ‖p‖ - R ≤ 1 + ‖z - p‖ := by linarith
        _ ≤ (1 + ‖z - p‖) ^ 4 := le_self_pow₀ (by linarith [norm_nonneg (z - p)]) (by norm_num)
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    calc 4 * 2 ^ 4 * (c.model 0).family.cst 4 * K * ((1 + ‖z - p‖) ^ 4)⁻¹ +
          4 * 2 ^ 4 * (c.model 0).family.cst 4 * K * ((1 + ‖z - p‖) ^ 4)⁻¹
        = 128 * (c.model 0).family.cst 4 * K * ((1 + ‖z - p‖) ^ 4)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  rw [h0, norm_smul, Complex.norm_I, one_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hbd).trans
    (le_of_eq (by ring))

include hη hS hst hlim hlam hφ hω in
/-- **The disordered and the clean limit state agree far from the potential.** -/
theorem groundLimit_far {R : ℝ} (hR : ∀ z, R < ‖z‖ → φ z = 0) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ p : ℂ, R ≤ ‖p‖ → ∀ (C : ℝ) (A : F.lllAlgebra η), (F.roof hη).LocBd p 4 C (A : 𝔅) →
      ‖ω A - ω₀ A‖ ≤ K * C * (1 + ‖p‖ - R)⁻¹ := by
  obtain ⟨Fil, W, hW⟩ := exists_isFilter (Δ := 1 / 50) (by norm_num)
  obtain ⟨α, hα, _, _, hfar⟩ := F.exists_flow_family hη hW hφ (hlam.trans hS.lamStar_le_one)
  have h1 := F.groundLimit_unique hω (F.isGroundLimit_of_flow hη hS hst hlim hW hφ hlam hα)
  set c := 128 * ((F.planeCoeffs hη hφ).model 0).family.cst 4 *
    (volume : Measure ℂ).real (Metric.closedBall 0 R) with hc
  have hc0 : 0 ≤ c := by
    have := ((F.planeCoeffs hη hφ).model 0).family.cst_nonneg 4
    positivity
  have hg := (F.roof hη).growthConst_nonneg 4
  have hw := wMoment_nonneg W 7
  refine ⟨‖ω₀‖ * (c * (F.roof hη).growthConst 4 * wMoment W 7), by positivity,
    fun p hp C A hA => ?_⟩
  have hp' : 0 ≤ (1 + ‖p‖ - R)⁻¹ := inv_nonneg.mpr (by linarith)
  have h2 := hfar p (c * (1 + ‖p‖ - R)⁻¹) (by positivity)
    (fun K B hB => F.norm_pot_der_le hη hφ hR hp hB) C A hA
  have h3 : ω A - ω₀ A = ω₀ (α A - A) := by
    rw [h1, map_sub]
    rfl
  rw [h3]
  refine (ω₀.le_opNorm _).trans ?_
  have h4 : ‖α A - A‖ ≤ c * (1 + ‖p‖ - R)⁻¹ * ((F.roof hη).growthConst 4 * C) * wMoment W 7 := h2
  calc ‖ω₀‖ * ‖α A - A‖
      ≤ ‖ω₀‖ * (c * (1 + ‖p‖ - R)⁻¹ * ((F.roof hη).growthConst 4 * C) * wMoment W 7) :=
        mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = _ := by ring

end States

/-! ## 3. Dressings -/

variable {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {φs : ℕ → ℂ → ℝ}
  (hφs : ∀ n, Sphere.IsDisorder (φs n)) (hconv : ∀ z, Tendsto (fun n => φs n z) atTop (𝓝 (φ z)))
  {W : ℝ → ℝ} (hW : HasMoments W)

include hconv in
/-- The dynamics depends continuously on the potential. -/
lemma tendsto_dynamics (t : ℝ) (A : F.lllAlgebra η) :
    Tendsto (fun n => F.dynamics hη hlam (hφs n) 0 t A) atTop (𝓝 (F.dynamics hη hlam hφ 0 t A)) := by
  have := F.nontrivial_alg
  have h1 : PairModel.Coeffs.Tends (fun n => F.planeCoeffs hη (hφs n)) (F.planeCoeffs hη hφ) :=
    ⟨fun _ _ => tendsto_const_nhds, fun _ _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
      fun z => (hconv z).const_mul _⟩
  have hq : (A : 𝔅) ∈ (F.roof hη).quasi := F.lll_le_quasi hη hlam hφ A.2
  have h2 := h1.converges.1.tendsto_flow hq lam t
  refine tendsto_subtype_rng.mpr ?_
  have h3 : ∀ {ψ : ℂ → ℝ} (hψ : Sphere.IsDisorder ψ), (F.dynamics hη hlam hψ 0 t A : 𝔅) =
      ((F.planeCoeffs hη hψ).sys.slice lam).flow t A := fun hψ => by
    have hq' := F.lll_le_quasi hη hlam hψ A.2
    rw [F.dynamics_apply, zero_mul, neg_zero, F.gauge_eq hη hlam hψ 0 hq', ← F.flow_slice hη hlam hψ]
    exact congrArg _ (LatticeSystem.flow_zero _ hq')
  simp only [h3]
  exact h2

include hconv in
/-- The dressing depends continuously on the potential. -/
theorem tendsto_dressL {B : ℕ → F.lllAlgebra η} {B₀ : F.lllAlgebra η} (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun n => F.dressL hη hlam (hφs n) hW.integrable (B n)) atTop
      (𝓝 (F.dressL hη hlam hφ hW.integrable B₀)) := by
  simp only [dressL_apply]
  refine tendsto_integral_kernel hW.integrable (c := ‖B₀‖ + 1)
    (fun n => F.continuous_dynamics hη hlam (hφs n) (B n)) ?_ fun t => ?_
  · filter_upwards [hB.norm.eventually_le_const (lt_add_one ‖B₀‖)] with n hn t
    rw [F.norm_dynamics hη hlam (hφs n)]
    exact hn
  · have h1 := F.tendsto_dynamics hη hlam hφ hφs hconv t B₀
    have h2 : Tendsto (fun n => F.dynamics hη hlam (hφs n) 0 t (B n - B₀)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp only [F.norm_dynamics hη hlam]
      exact tendsto_iff_norm_sub_tendsto_zero.mp hB
    have h3 := h2.add h1
    rw [zero_add] at h3
    refine h3.congr fun n => ?_
    rw [← map_add, sub_add_cancel]

include hconv in
/-- The dressed currents depend continuously on the potential. -/
theorem tendsto_dcur_disorder {f : ℂ → ℝ} (hf : Tame f) (z : ℂ) :
    Tendsto (fun n => F.dcur hη hlam (hφs n) hW hf z) atTop (𝓝 (F.dcur hη hlam hφ hW hf z)) := by
  refine F.tendsto_dressL hη hlam hφ hφs hconv hW (tendsto_subtype_rng.mpr ?_)
  have h1 : Tendsto (fun n => ((lam / (2 * Real.pi) * φs n z : ℝ) : ℂ)) atTop
      (𝓝 ((lam / (2 * Real.pi) * φ z : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((hconv z).const_mul _)
  exact (tendsto_const_nhds.add (h1.smul_const _)).const_smul Complex.I

include hconv in
/-- The double integral of the commutators depends continuously on the potential. -/
theorem tendsto_cornerComm (b : ℝ) :
    Tendsto (fun n => F.cornerComm hη hlam (hφs n) hW b) atTop
      (𝓝 (F.cornerComm hη hlam hφ hW b)) := by
  obtain ⟨C, _, h1⟩ := F.exists_majorant hη hW (a := 4) (M := 2 * |b|) (by norm_num) (by positivity)
  refine tendsto_integral_of_dominated_convergence _ (fun n => (F.stronglyMeasurable_dcomm hη hlam
    (hφs n) hW (unit_cutRe 0).tame (unit_cutIm b).tame).aestronglyMeasurable) (integrable_majorant C)
    (fun n => .of_forall (h1 hlam (hφs n) (unit_cutRe 0).tame (unit_cutIm b).tame (corner_cutIm b)).1)
    (.of_forall fun p => ?_)
  have k1 := F.tendsto_dcur_disorder hη hlam hφ hφs hconv hW (unit_cutRe 0).tame p.1
  have k2 := F.tendsto_dcur_disorder hη hlam hφ hφs hconv hW (unit_cutIm b).tame p.2
  exact (k1.mul k2).sub (k2.mul k1)

end SlotFermions

end LaughlinFQHE.Plane
