/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.BulkGap
public import LaughlinFQHE.Plane.CleanLimitStep
public import LaughlinFQHE.Plane.ScreenStep
public import LaughlinFQHE.Plane.ShiftFlow

/-!
# The states with `k` quasiholes: what the induction carries

The limit state with `k` quasiholes is pure, is screened with respect to the clean limit state, and the particle number of
a disk of radius `R` differs from that of the clean state by `-k/3` up to `O(1/R)`. For `k = 0` it is the clean limit state.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate ComplexOrder Matrix Topology
open MeasureTheory Filter Abstract Sphere

variable {𝔅 : Type} [CStarAlgebra 𝔅]

/-- States have norm at most one. -/
lemma isState_norm_le {𝔄 : Type} [CStarAlgebra 𝔄] {ω : 𝔄 →L[ℂ] ℂ} (h : IsState ω) (A : 𝔄) : ‖ω A‖ ≤ ‖A‖ :=
  SlotFermions.norm_map_le_of_nonneg h.one h.nonneg A

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- The limit state with `k` quasiholes, with the properties that the induction over `k` carries. -/
structure IsHoleState (NStar k : ℕ) (ω₀ ω : F.lllAlgebra η →L[ℂ] ℂ) : Prop where
  pure : IsPure ω
  limit : ∀ Ψ : (N : ℕ) → FockVec (holeFlux N k), (∀ N, NStar ≤ N → IsQuasihole N k (Ψ N)) →
    ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ψ N) A) atTop (𝓝 (ω A))
  screened : ∃ C : ℝ, 0 ≤ C ∧ F.IsNearScreened hη C ω ω₀
  charge : ∃ C : ℝ, 0 ≤ C ∧ ∀ R, 1 ≤ R → ∀ n : F.lllAlgebra η, (n : 𝔅) = F.diskNumber η R →
    ‖ω n - ω₀ n + (k : ℂ) / 3‖ ≤ C / R

/-- The compression of an element of `A_LLL` along the identity is the element. -/
lemma isCompression_id (A : F.lllAlgebra η) : F.IsCompression η (StarAlgHom.id ℂ _) (A : 𝔅) A :=
  fun _ _ => rfl

/-- Limits of the states of normalized vectors are states. -/
lemma isState_of_sphere {q : ℕ → ℕ} {NStar : ℕ} {Ψ : (N : ℕ) → FockVec (q N)}
    (hΨ : ∀ N, NStar ≤ N → star (Ψ N) ⬝ᵥ Ψ N = 1) {ω : F.lllAlgebra η →L[ℂ] ℂ} (hη : IsCutoff η)
    (h : ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ψ N) A) atTop (𝓝 (ω A))) :
    IsState ω := by
  have hst := fun N hN => F.sphereState_isState hη (Ψ N) (hΨ N hN)
  refine ⟨tendsto_nhds_unique (h 1) (tendsto_const_nhds.congr' ((eventually_ge_atTop NStar).mono
    fun N hN => (hst N hN).1.symm)), fun A => ⟨?_, ?_⟩⟩
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (h (star A * A)))
      ((eventually_ge_atTop NStar).mono fun N hN => ((hst N hN).2 A).1)
  · exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (h (star A * A)))
      (tendsto_const_nhds.congr' ((eventually_ge_atTop NStar).mono fun N hN => ((hst N hN).2 A).2.symm))

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)

/-! ## 1. No quasihole -/

include hS in
/-- Without quasiholes the pinned vector is the ground vector of the clean sphere. -/
lemma quasihole_zero_ground {N : ℕ} (hN : NStar ≤ N) {Ψ : FockVec (holeFlux N 0)} (h : IsQuasihole N 0 Ψ)
    {Ω : FockVec (laughlinFlux N)} (hΩ : IsSectorGround (hamiltonian (laughlinFlux N)) N (1 / 25) Ω)
    (A : 𝔅) : F.sphereState η Ψ A = F.sphereState η Ω A := by
  have h0 : hamiltonian (laughlinFlux N) *ᵥ Ψ = 0 := (quasihole_zeroMode hS hN 0 h).1
  have hH := (hamiltonian_posSemidef (q := laughlinFlux N))
  have hsh : Shifts 0 (hamiltonian (laughlinFlux N)) := shifts_hamiltonian
  have e1 : sectorEnergy (hamiltonian (laughlinFlux N)) N * sqNorm Ψ ≤ qf (hamiltonian (laughlinFlux N)) Ψ :=
    hΩ.form_ge hH.isHermitian hsh (by norm_num) h.2.1
  have e2 : sqNorm Ψ = 1 := by
    have h1 : star Ψ ⬝ᵥ Ψ = 1 := h.1
    rw [sqNorm, h1, Complex.one_re]
  have e3 : qf (hamiltonian (laughlinFlux N)) Ψ = 0 := by
    have h1 : star Ψ ⬝ᵥ (hamiltonian (laughlinFlux N) *ᵥ Ψ) = 0 :=
      (congrArg (fun v => star Ψ ⬝ᵥ v) h0).trans (dotProduct_zero _)
    exact (congrArg Complex.re h1).trans Complex.zero_re
  have e4 : 0 ≤ sectorEnergy (hamiltonian (laughlinFlux N)) N := by
    have h1 := (Complex.le_def.mp (hH.dotProduct_mulVec_nonneg Ω)).1
    rw [hΩ.2.2.1, dotProduct_smul, hΩ.1, smul_eq_mul, mul_one] at h1
    simpa using h1
  have e5 : sectorEnergy (hamiltonian (laughlinFlux N)) N = 0 := by
    rw [e2, e3, mul_one] at e1
    exact le_antisymm e1 e4
  obtain ⟨c, hc⟩ := hΩ.2.2.2.1 Ψ h.2.1 (by
    rw [h0, e5, Complex.ofReal_zero]
    exact (zero_smul ℂ Ψ).symm)
  exact F.sphereCLM_phase hΩ.1 h.1 hc A

include hS in
/-- The clean limit state is the limit state without quasiholes. -/
theorem isHoleState_zero {ω₀ : F.lllAlgebra η →L[ℂ] ℂ} (h₀ : F.IsCleanLimit η NStar ω₀) :
    F.IsHoleState hη NStar 0 ω₀ ω₀ := by
  obtain ⟨Fil, W, hW⟩ := exists_isFilter (Δ := 1 / 50) (by norm_num)
  have hl : |(0 : ℝ)| ≤ lamStar := by
    rw [abs_zero]
    exact hS.lamStar_pos.le
  refine ⟨?_, fun Ψ hΨ A => ?_, ⟨0, le_rfl, fun x K A O hx _ _ hA _ => ?_⟩, ⟨0, le_rfl, fun R hR n _ => ?_⟩⟩
  · have hground : F.IsGroundLimit η NStar 0 (fun _ => 0) ω₀ := by
      have hp : ∀ N, perturbed (laughlinFlux N) 0 (fun _ => 0) = hamiltonian (laughlinFlux N) := fun N => by
        rw [perturbed, Complex.ofReal_zero, zero_smul, add_zero]
      have hw : ∀ {N : ℕ} {Ω : FockVec (laughlinFlux N)}, NStar ≤ N →
          IsSectorGround (perturbed (laughlinFlux N) 0 (fun _ => 0)) N (1 / 50) Ω →
          ∃ Ω' : FockVec (laughlinFlux N), IsSectorGround (hamiltonian (laughlinFlux N)) N (1 / 25) Ω' ∧
            ∀ A : 𝔅, F.sphereState η Ω A = F.sphereState η Ω' A := fun {N Ω} hN h => by
        rw [hp] at h
        obtain ⟨Ω', h'⟩ := exists_cleanGround hS hN
        obtain ⟨c, hc⟩ := h'.2.2.2.1 Ω h.2.1 h.2.2.1
        exact ⟨Ω', h', fun A => F.sphereCLM_phase h'.1 h.1 hc A⟩
      refine ⟨h₀.state, fun N hN => ?_, fun Ω hΩ A => ?_⟩
      · obtain ⟨Ω, hΩ⟩ := h₀.exists_ground N hN
        refine ⟨Ω, ?_⟩
        rw [hp]
        exact ⟨hΩ.1, hΩ.2.1, hΩ.2.2.1, hΩ.2.2.2.1, fun e he hne => by
          linarith [hΩ.2.2.2.2 e he hne]⟩
      · choose! Ω' h1 h2 using fun N (hN : NStar ≤ N) => hw hN (hΩ N hN)
        exact (h₀.limit Ω' h1 A).congr' ((eventually_ge_atTop NStar).mono fun N hN => (h2 N hN A).symm)
    exact (F.hasBulkGap hη hS isDisorder_zero hl hground).1
  · choose! Ω hΩ using h₀.exists_ground
    exact (h₀.limit Ω hΩ A).congr' ((eventually_ge_atTop NStar).mono fun N hN =>
      (F.quasihole_zero_ground hS hN (hΨ N hN) (hΩ N hN) A).symm)
  · rw [sub_self, norm_zero, zero_mul, zero_div]
  · simp

/-! ## 2. One more quasihole -/

/-- The state `ω ∘ β ∘ E`. -/
noncomputable def nextState (E : F.lllAlgebra η →L[ℂ] F.lllAlgebra η)
    (β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) (ω : F.lllAlgebra η →L[ℂ] ℂ) : F.lllAlgebra η →L[ℂ] ℂ :=
  (F.transported η ω β).comp E

/-- The value of the next state. -/
lemma nextState_apply (E : F.lllAlgebra η →L[ℂ] F.lllAlgebra η) (β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η)
    (ω : F.lllAlgebra η →L[ℂ] ℂ) (A : F.lllAlgebra η) :
    F.nextState E β ω A = ω (β (E A)) := rfl

variable {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {E : F.lllAlgebra η →L[ℂ] F.lllAlgebra η} {α : 𝔅 → 𝔅}
  {β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η}

end SlotFermions

end LaughlinFQHE.Plane
