/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.HoleCharge
public import LaughlinFQHE.Plane.HolePurity

/-!
# The limit states with `k` quasiholes

Induction over `k`: the limit state exists, is pure, is screened with respect to the clean limit state, and has the charge
`-k/3`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate ComplexOrder Matrix Topology
open MeasureTheory Filter Abstract Sphere

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)

variable {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {E : F.lllAlgebra η →L[ℂ] F.lllAlgebra η} {α : 𝔅 → 𝔅}
  {β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η}

include hS in
/-- **One more quasihole.** -/
theorem isHoleState_succ (h : F.IsShiftFlow hη σ E α β) {ω₀ ω : F.lllAlgebra η →L[ℂ] ℂ}
    (h₀ : F.IsCleanLimit η NStar ω₀) {k : ℕ} (hω : F.IsHoleState hη NStar k ω₀ ω) :
    F.IsHoleState hη NStar (k + 1) ω₀ (F.nextState E β ω) := by
  choose! Ψ hΨ using fun N (hN : NStar ≤ N) => exists_quasihole hS hN k
  choose! Ψ' hΨ' using fun N (hN : NStar ≤ N) => exists_quasihole hS hN (k + 1)
  have hlim : ∀ Ψ' : (N : ℕ) → FockVec (holeFlux N (k + 1)), (∀ N, NStar ≤ N → IsQuasihole N (k + 1) (Ψ' N)) →
      ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ψ' N) A) atTop (𝓝 (F.nextState E β ω A)) :=
    fun Ψ' hΨ' A => by
      rw [nextState_apply]
      exact h.limit hS k Ψ Ψ' hΨ hΨ' ω (hω.limit Ψ hΨ) A _ (h.comp A)
  have hst : IsState (F.nextState E β ω) :=
    F.isState_of_sphere (fun N hN => (hΨ' N hN).1) hη (hlim Ψ' hΨ')
  obtain ⟨C, hC, hs⟩ := hω.screened
  obtain ⟨Cn, hCn, hnear⟩ := h.near
  refine ⟨F.isPure_nextState hη h hω.pure hst, hlim, ?_, ?_⟩
  · obtain ⟨C', hC'⟩ := F.isNearScreened_step hη h₀.state hω.pure.1 hst h₀.translation h.shift hCn hnear
      h.compress (fun A hA O₀ O₁ hO₀ hO₁ => by
        have h1 : E O₀ = O₁ := by
          refine IsCompression.unique F hη (h.comp O₀) fun X Y => ?_
          exact (hO₁ X Y).trans (hO₀ (σ X) (σ Y)).symm
        rw [nextState_apply, h1]) hs
    refine ⟨max C' 0, le_max_right _ _, fun x K A O hx hA hn hl hO => (hC' x K A O hx hA hn hl hO).trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hl.pos.le) (by positivity)
  · obtain ⟨C₁, hC₁, h1⟩ := hω.charge
    obtain ⟨C₂, hC₂, h2⟩ := F.exists_charge_step hη h h₀.densityMatrix hω.pure.1 hC hs
    refine ⟨C₁ + C₂, by positivity, fun R hR n hn => ?_⟩
    have e1 : F.nextState E β ω n - ω₀ n + ((k + 1 : ℕ) : ℂ) / 3 =
        (ω n - ω₀ n + (k : ℂ) / 3) + (F.nextState E β ω n - ω n + 1 / 3) := by
      push_cast
      ring
    rw [e1, add_div]
    exact (norm_add_le _ _).trans (add_le_add (h1 R hR n hn) (h2 R hR n hn))

include hS in
/-- **The limit states with quasiholes exist** for every number `k`. -/
theorem exists_isHoleState {qPin : ℕ} {gammaPin : ℝ} (hP : PinningInput qPin gammaPin)
    {ω₀ : F.lllAlgebra η →L[ℂ] ℂ} (h₀ : F.IsCleanLimit η NStar ω₀) (k : ℕ) :
    ∃ ω, F.IsHoleState hη NStar k ω₀ ω := by
  obtain ⟨σ, E, α, β, h⟩ := F.exists_shiftFlow hη hP
  induction k with
  | zero => exact ⟨ω₀, F.isHoleState_zero hη hS h₀⟩
  | succ k ih =>
    obtain ⟨ω, hω⟩ := ih
    exact ⟨_, F.isHoleState_succ hη hS h h₀ hω⟩

end SlotFermions

end LaughlinFQHE.Plane
