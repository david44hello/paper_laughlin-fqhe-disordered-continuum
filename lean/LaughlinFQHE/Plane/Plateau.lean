/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Main12
public import LaughlinFQHE.Plane.Theorem14

/-!
# The plateau in `(λ, μ)`

The limit of the ground states of the spheres is unique. So the states of Theorems 1.2 and 1.4 (3) are the same, and the Hall
conductance is `1/3` for `|λ| ≤ λ_*` and every chemical potential of the open interval `(μ₀ - 3a/4, μ₀ + 3a/4)`. This is the
sentence after Theorem 1.2 in the paper.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}

/-- The ground states of the disordered spheres have only one limit. -/
theorem isGroundLimit_unique {NStar : ℕ} {lam : ℝ} {φ : ℂ → ℝ} {ω ω' : F.lllAlgebra η →L[ℂ] ℂ}
    (h : F.IsGroundLimit η NStar lam φ ω) (h' : F.IsGroundLimit η NStar lam φ ω') : ω = ω' := by
  have h2 : ∀ N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ) N (1 / 50) Ω := fun N => by
    by_cases hN : NStar ≤ N
    · obtain ⟨Ω, hΩ⟩ := h.exists_ground N hN
      exact ⟨Ω, fun _ => hΩ⟩
    · exact ⟨0, fun h3 => absurd h3 hN⟩
  choose Ω hΩ using h2
  exact ContinuousLinearMap.ext fun A => tendsto_nhds_unique (h.limit Ω hΩ A) (h'.limit Ω hΩ A)

/-- **The plateau.** Let `ω` be the limit of the ground states of the spheres for `|λ| ≤ λ_*` and a disorder potential `φ`. For
every `μ` with `|μ - μ₀| < 3a/4` it is a pure gapped ground state of the grand-canonical dynamics, and for every filter with
`Δ = 1/50` the expectation of the Hall observable in this one state is `1/3`. From `StabilityInput` and `NorthernInput`. -/
theorem hall_plateau (hη : IsCutoff η) {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ}
    (hN : F.NorthernInput η NZero cExp bExp C Crem) (e : Parameters lamStar) {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hω : F.IsGroundLimit η NStar e.1.1 e.1.2 ω) :
    (∀ mu : ℝ, |mu - mu0| < 3 / 4 * Sphere.coercivity mu0 Cnum →
      0 < min (1 / 50) (3 / 4 * Sphere.coercivity mu0 Cnum - |mu - mu0|) ∧ IsPure ω ∧
        ∃ τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η, F.IsDynamics η e.1.1 e.1.2 mu τ ∧
          IsGappedGround ω τ (min (1 / 50) (3 / 4 * Sphere.coercivity mu0 Cnum - |mu - mu0|))) ∧
      ∀ τ, F.IsDynamics η e.1.1 e.1.2 0 τ → ∀ Fil W, IsFilter (1 / 50) Fil W →
        ∃ S : F.lllAlgebra η, F.HasHallObservable η e.1.1 e.1.2 W τ S ∧ ω S = 1 / 3 := by
  obtain ⟨ω₂, h₂, -, hall⟩ := F.theorem12 hη hS hN
  obtain ⟨ω₄, h₄, plateau⟩ := F.theorem14_plateau hη hS hN
  obtain rfl := F.isGroundLimit_unique hω (h₂ e)
  refine ⟨fun mu hmu => ?_, fun τ hτ Fil W hW => ?_⟩
  · rw [F.isGroundLimit_unique hω (h₄ e)]
    exact plateau e mu hmu
  · obtain ⟨S, hS1, -, hS3⟩ := (hall e).2 τ hτ Fil W hW
    exact ⟨S, hS1, hS3⟩

end LaughlinFQHE.Plane.SlotFermions
