/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.DerLocal
public import LaughlinFQHE.Abstract.LocalIntegral
public import LaughlinFQHE.Abstract.SignKernel
public import LaughlinFQHE.Plane.BulkGap
public import LaughlinFQHE.Plane.SignTransfer
public import LaughlinFQHE.Sphere.SignIdentity

/-!
# The dressed observable of the clean plane

`Q = B - i ∫ j(t) τ_t(δ(B)) dt` turns correlations of the clean limit state into commutators, and it
is localized where `B` is.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped Topology Matrix
open Filter Abstract MeasureTheory

/-- `ρ` carries `signPart` to the time integral in `𝔅`. -/
lemma embedding_signPart {𝔅 : Type} [CStarAlgebra 𝔅] {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    {A : Sphere.FockOp q} (hA : A.IsHermitian) {j : ℝ → ℝ} (hj : Integrable j)
    (N : Sphere.FockOp q) : ρ (Sphere.signPart A j N) =
      ∫ t, j t • evolve (ρ A) t (ρ A * ρ N - ρ N * ρ A) := by
  have h := (map_integral ρ (μ := volume)
    (G := fun t => (j t : ℂ) • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * (A * N - N * A) *
      NormedSpace.exp (-((t : ℂ) * Complex.I) • A)))
    (fun S T => Sphere.integrable_signPart hA hj _ S T) fun S T => rfl).2
  refine h.trans (integral_congr_ae (.of_forall fun t => ?_))
  have h1 : ∀ r : ℝ, ((r : ℂ) * Complex.I) • ρ A = r • (Complex.I • ρ A) := fun r => by
    rw [mul_smul, Complex.coe_smul]
  change ρ ((j t : ℂ) • _) = _
  rw [map_smul, Complex.coe_smul, map_mul, map_mul, map_matrix_exp, map_matrix_exp, map_smul,
    map_smul, map_sub, map_mul, map_mul, h1, ← neg_mul, ← Complex.ofReal_neg, h1]
  rfl

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-! ## 1. Locality -/

section Local

variable {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)

/-- The derivative of the grand-canonical dynamics on a localized observable, with its localization. -/
private lemma exists_derivative (mu : ℝ) (E : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (y : ℂ) (C : ℝ) (B : F.lllAlgebra η),
      (F.planeLattice hη hlam hφ).LocBd y (2 * E + 8) C (B : 𝔅) → ∃ B' : F.lllAlgebra η,
        HasDerivAt (fun t => F.dynamics hη hlam hφ mu t B) B' 0 ∧
        (F.planeLattice hη hlam hφ).LocBd y E (c * C) (B' : 𝔅) := by
  obtain ⟨c₁, hc₁, h1⟩ := (F.planeLattice hη hlam hφ).exists_locBd_der E
  obtain ⟨c₂, hc₂, h2⟩ := (F.slotNumber hη hlam hφ).exists_locBd_der E
  refine ⟨c₁ + (‖((-mu : ℝ) : ℂ)‖ + 1) * c₂, by positivity, fun y C B hB => ?_⟩
  have hBN := F.locBd_number hη hlam hφ hB
  have hq : ∀ A ∈ F.lllAlgebra η, A ∈ (F.planeLattice hη hlam hφ).quasi := fun A hA =>
    F.lll_le_quasi hη hlam hφ hA
  have hg : ∀ t : ℝ, F.gauge (-(mu * t)) (B : 𝔅) = (F.slotNumber hη hlam hφ).flow (-(mu * t)) B :=
    fun t => F.gauge_eq hη hlam hφ _ (hq _ B.2)
  have hgd : HasDerivAt (fun t : ℝ => F.gauge (-(mu * t)) (B : 𝔅))
      (((-mu : ℝ) : ℂ) • (F.slotNumber hη hlam hφ).der B) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => -(mu * t)) (-mu) 0 := by
      have h4 := (hasDerivAt_id (0 : ℝ)).const_mul (-mu)
      simpa only [id_eq, mul_one, neg_mul] using h4
    have hBN4 := hBN.mono (D' := 4) (by omega) le_rfl
    have h5 : HasDerivAt (fun θ => (F.slotNumber hη hlam hφ).flow θ (B : 𝔅))
        ((F.slotNumber hη hlam hφ).der B) (-(mu * 0)) := by
      have h6 := hBN4.hasDerivAt_flow 0
      rw [(F.slotNumber hη hlam hφ).flow_zero hBN4.der_mem_quasi] at h6
      rwa [mul_zero, neg_zero]
    simp only [hg]
    rw [Complex.coe_smul]
    exact h5.scomp 0 h3
  have h0 : F.gauge (-(mu * 0)) (B : 𝔅) = B := by
    rw [hg, mul_zero, neg_zero]
    exact (F.slotNumber hη hlam hφ).flow_zero (hBN.mem_quasi (by omega))
  have hB4 := hB.mono (D' := 4) (by omega) le_rfl
  have hder := LatticeSystem.hasDerivAt_flow_comp (F.planeLattice hη hlam hφ)
    (fun t => hq _ (F.gauge_mem_lll hη (-(mu * t)) B B.2)) hgd (by
      rw [h0]
      have h6 := hB4.hasDerivAt_flow 0
      rwa [(F.planeLattice hη hlam hφ).flow_zero hB4.der_mem_quasi] at h6)
  simp only [← F.dynamics_apply hη hlam hφ mu] at hder
  obtain ⟨B', hB', hd⟩ := hasDerivAt_subalgebra (F.isClosed_lllAlgebra η) hder
  refine ⟨B', hd, ?_⟩
  rw [hB']
  have h7 := (h1 y C B hB).add ((F.locBd_of_number hη hlam hφ (h2 y C B hBN)).smul ((-mu : ℝ) : ℂ))
  refine h7.mono le_rfl (le_of_eq (by ring))

/-- The grand-canonical dynamics keeps localization, with a constant of polynomial growth. -/
private lemma exists_dynamics_local (mu : ℝ) {E : ℕ} (hE : 1 ≤ E) : ∃ c : ℝ, 0 < c ∧
    ∀ (y : ℂ) (C : ℝ) (B : F.lllAlgebra η), (F.planeLattice hη hlam hφ).LocBd y E C (B : 𝔅) →
      ∀ t, (F.planeLattice hη hlam hφ).LocBd y E (c * C * (1 + |t|) ^ (2 * (E + 3)))
        (F.dynamics hη hlam hφ mu t B : 𝔅) := by
  set g₁ := (F.planeLattice hη hlam hφ).growthConst E with hg₁
  set g₂ := (F.slotNumber hη hlam hφ).growthConst E with hg₂
  have h1 : 0 ≤ g₁ := (F.planeLattice hη hlam hφ).growthConst_nonneg E
  have h2 : 0 ≤ g₂ := (F.slotNumber hη hlam hφ).growthConst_nonneg E
  refine ⟨g₁ * (g₂ * (1 + |mu|) ^ (E + 3)) + 1, by positivity, fun y C B hB t => ?_⟩
  have hC := hB.pos
  have h3 := (F.locBd_number hη hlam hφ hB).flow_tgrowth hE (t := mu * t) (u := -(mu * t))
    (abs_neg _).le
  have h4 := (F.locBd_of_number hη hlam hφ h3).flow_tgrowth hE (t := t) (u := t) le_rfl
  rw [F.dynamics_apply, F.gauge_eq hη hlam hφ _ (F.lll_le_quasi hη hlam hφ B.2)]
  refine h4.mono le_rfl ?_
  have h5 := (F.planeLattice hη hlam hφ).tgrowth_le E t
  have h6 := (F.slotNumber hη hlam hφ).tgrowth_le E (mu * t)
  have h7 : (1 + |mu * t|) ^ (E + 3) ≤ (1 + |mu|) ^ (E + 3) * (1 + |t|) ^ (E + 3) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [abs_mul]
    nlinarith [abs_nonneg mu, abs_nonneg t]
  have h8 := (F.slotNumber hη hlam hφ).tgrowth_nonneg E (mu * t)
  have h9 : (F.slotNumber hη hlam hφ).tgrowth E (mu * t) ≤
      g₂ * ((1 + |mu|) ^ (E + 3) * (1 + |t|) ^ (E + 3)) :=
    h6.trans (mul_le_mul_of_nonneg_left h7 h2)
  calc (F.planeLattice hη hlam hφ).tgrowth E t * ((F.slotNumber hη hlam hφ).tgrowth E (mu * t) * C)
      ≤ (g₁ * (1 + |t|) ^ (E + 3)) * (g₂ * ((1 + |mu|) ^ (E + 3) * (1 + |t|) ^ (E + 3)) * C) :=
        mul_le_mul h5 (mul_le_mul_of_nonneg_right h9 hC.le) (by positivity) (by positivity)
    _ = g₁ * (g₂ * (1 + |mu|) ^ (E + 3)) * (C * (1 + |t|) ^ (2 * (E + 3))) := by ring
    _ ≤ (g₁ * (g₂ * (1 + |mu|) ^ (E + 3)) + 1) * (C * (1 + |t|) ^ (2 * (E + 3))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- **The dressed observable is localized where `B` is.** -/
theorem exists_signDress_local (mu : ℝ) {E : ℕ} (hE : 1 ≤ E) {j : ℝ → ℝ} (hj : HasMoments j) :
    ∃ c : ℝ, 0 < c ∧ ∀ (y : ℂ) (C : ℝ) (B : F.lllAlgebra η),
      (F.planeLattice hη hlam hφ).LocBd y (2 * E + 8) C (B : 𝔅) → ∃ B' : F.lllAlgebra η,
        HasDerivAt (fun t => F.dynamics hη hlam hφ mu t B) B' 0 ∧
        (F.planeLattice hη hlam hφ).LocBd y E (c * C)
          (signDress (F.dynamics hη hlam hφ mu) j B B' : 𝔅) := by
  obtain ⟨c₁, hc₁, h1⟩ := F.exists_derivative hη hlam hφ mu E
  obtain ⟨c₂, hc₂, h2⟩ := F.exists_dynamics_local hη hlam hφ mu hE
  have hm := wMoment_nonneg j (2 * (E + 3))
  refine ⟨1 + 2 * (c₂ * c₁) * (wMoment j (2 * (E + 3)) + 1), by positivity, fun y C B hB => ?_⟩
  obtain ⟨B', hd, hB'⟩ := h1 y C B hB
  have hC := hB.pos
  refine ⟨B', hd, ?_⟩
  rw [coe_signDress]
  have hcont := (F.isDynamics hη hlam hφ mu).continuous B'
  have h3 := LatticeSystem.LocBd.integral (Λ := F.planeLattice hη hlam hφ) (p := y) (D := E) hj
    (f := fun t => -Complex.I • (F.dynamics hη hlam hφ mu t B' : 𝔅))
    ((continuous_subtype_val.comp hcont).const_smul (-Complex.I)) (c := 2 * (c₂ * (c₁ * C)))
    (by positivity) (k := 2 * (E + 3)) fun t => by
      refine ((h2 y _ B' hB' t).smul (-Complex.I)).mono le_rfl (le_of_eq ?_)
      rw [norm_neg, Complex.norm_I]
      ring
  exact ((hB.mono (D' := E) (by omega) le_rfl).add h3).mono le_rfl (le_of_eq (by ring))

end Local

/-! ## 2. The identity in the clean limit state -/

lemma isDisorder_zero : Sphere.IsDisorder fun _ => (0 : ℝ) := ⟨measurable_const, fun _ => by simp⟩

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
  (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {ω₀ : F.lllAlgebra η →L[ℂ] ℂ}
  (hlim : ∀ Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N),
    (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
      (1 / 25) (Ω N)) →
    ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω₀ A)))
include hS hlim

/-- **Correlations of the clean limit state as commutators.** -/
theorem clean_sign_identity (h0 : |(0 : ℝ)| ≤ 1) {j : ℝ → ℝ} (hj : HasMoments j)
    (heven : ∀ t, j (-t) = j t)
    (htrans : ∀ E : ℝ, min (1 / 50) (3 / 4 * Sphere.coercivity mu0 Cnum) ≤ |E| →
      ∫ t : ℝ, (j t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) = ((1 / |E| : ℝ) : ℂ))
    {B B' : F.lllAlgebra η}
    (hB : HasDerivAt (fun t => F.dynamics hη h0 isDisorder_zero mu0 t B) B' 0)
    (A : F.lllAlgebra η) :
    ω₀ (A * signDress (F.dynamics hη h0 isDisorder_zero mu0) j B B') =
        2 * ω₀ (A * B) - ω₀ A * ω₀ B ∧
      ω₀ (signDress (F.dynamics hη h0 isDisorder_zero mu0) j B B' * A) = ω₀ A * ω₀ B := by
  have hdyn := F.isDynamics hη h0 isDisorder_zero mu0
  have hφ := isDisorder_zero
  have ha := Sphere.coercivity_pos hS.mu0_pos hS.Cnum_nonneg
  obtain ⟨Ω, ρ, -, hΩ, hρ, -, hw, -⟩ := F.exists_setup hη hS hlim

  refine sign_identity_of_finite (S := F.lllAlgebra η) (P := {X | (X : 𝔅) ∈ F.orbitalAlgebra η})
    (K := fun N => ρ _ (Sphere.grandCanonical (Sphere.laughlinFlux N) 0 (fun _ => 0) mu0))
    (R := fun N => (⊤ : StarSubalgebra ℂ _).map (ρ (Sphere.laughlinFlux N))) (n₀ := NStar)
    (w := fun N => F.sphereCLM η (Ω N)) hdyn.zero hdyn.add hdyn.continuous
    (fun N => isSelfAdjoint_embed _ (grandCanonical_isHermitian _ _ _ _))
    (fun N => isClosed_map _ _) (fun N => ⟨_, trivial, rfl⟩) hw (fun A => hlim Ω hΩ A)
    (F.dense_orbitalAlgebra hη) (fun X hX => ?_) (fun X hX t => ?_) (fun X hX => ?_)
    hj.integrable (fun N hN Y hY Z hZ => ?_) hB A
  · obtain ⟨q₀, hq₀⟩ := F.exists_embed hρ hX
    filter_upwards [tendsto_laughlinFlux.eventually_ge_atTop q₀] with N hN
    obtain ⟨M, hM⟩ := hq₀ _ hN
    exact ⟨M, trivial, hM⟩
  · rw [F.dynamics_apply]
    exact F.tendsto_evolve_plane hη h0 hφ hρ mu0 t hX
  · simp only [F.dynamics_apply]
    exact F.tendsto_generator_plane hη h0 hφ hρ mu0 hX
  · obtain ⟨N', -, rfl⟩ := hY
    obtain ⟨M, -, rfl⟩ := hZ
    have h1 : Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) 0 fun _ => 0) N
        (1 / 50) (Ω N) := by
      have h2 := hΩ N hN
      have h3 : Sphere.perturbed (Sphere.laughlinFlux N) 0 (fun _ => 0) =
          Sphere.hamiltonian (Sphere.laughlinFlux N) := by simp [Sphere.perturbed]
      rw [h3]
      exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, fun e he hne => by
        linarith [h2.2.2.2.2 e he hne]⟩
    have h2 := Sphere.fockGround hS hN hφ (lam := 0) (by rw [abs_zero]; exact hS.lamStar_pos.le)
      (mu := mu0) (by rw [sub_self, abs_zero]; positivity) h1
    rw [sub_self, abs_zero, sub_zero] at h2
    have hher := grandCanonical_isHermitian (Sphere.laughlinFlux N) 0 mu0 fun _ => (0 : ℝ)
    have h3 := Sphere.signPart_expectation hher (lt_min (by norm_num) (by positivity)) h2
      hj.integrable heven htrans M N'
    have h4 : ∀ X, F.sphereCLM η (Ω N) (ρ _ X) = star (Ω N) ⬝ᵥ (X *ᵥ (Ω N)) := fun X =>
      F.sphereState_carHom hη (ρ _) (hρ _) (Ω N) X
    have h5 := embedding_signPart (ρ (Sphere.laughlinFlux N)) hher hj.integrable N'
    have k1 := h4 (M * (N' + Sphere.signPart
      (Sphere.grandCanonical (Sphere.laughlinFlux N) 0 (fun _ => 0) mu0) j N'))
    have k2 := h4 ((N' + Sphere.signPart
      (Sphere.grandCanonical (Sphere.laughlinFlux N) 0 (fun _ => 0) mu0) j N') * M)
    have k3 := h4 (M * N')
    rw [map_mul, map_add, h5] at k1 k2
    rw [map_mul] at k3
    exact ⟨k1.trans (h3.1.trans (by rw [← k3, ← h4, ← h4]; rfl)),
      k2.trans (h3.2.trans (by rw [← h4, ← h4]; rfl))⟩

end SlotFermions

end LaughlinFQHE.Plane
