/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.HolePure
public import LaughlinFQHE.Plane.HoleState

/-!
# The state with one more quasihole is pure

The first orbital is empty in the state `ω ∘ β ∘ E`, so also in both parts of a mixture. Such states are determined by
their values on the image of the shift, where the state is `ω ∘ β`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate ComplexOrder Matrix Topology
open MeasureTheory Filter Abstract Sphere

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

variable {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {E : F.lllAlgebra η →L[ℂ] F.lllAlgebra η} {α : 𝔅 → 𝔅}
  {β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η}

/-- The state with one more quasihole is pure. -/
theorem isPure_nextState (h : F.IsShiftFlow hη σ E α β) {ω : F.lllAlgebra η →L[ℂ] ℂ} (hω : IsPure ω)
    (hst : IsState (F.nextState E β ω)) : IsPure (F.nextState E β ω) := by
  refine ⟨hst, fun ω₁ ω₂ s h1 h2 hs hs1 heq => ?_⟩
  have hval : ∀ A : F.lllAlgebra η, F.nextState E β ω A = ω (β (E A)) :=
    F.nextState_apply E β ω
  have hmix : ∀ A : F.lllAlgebra η, ω (β (E A)) = s * ω₁ A + ((1 - s : ℝ) : ℂ) * ω₂ A :=
    fun A => by
      rw [← hval, heq]
      rfl
  have hEσ : ∀ A : F.lllAlgebra η, E (σ A) = A := fun A =>
    IsCompression.unique F hη (h.comp (σ A)) (F.isCompression_map hη h.shift A)
  -- the first orbital is empty in both parts
  have hempty : ∀ n : F.lllAlgebra η, (n : 𝔅) = star (F.field η (fockBargmann 0)) * F.field η (fockBargmann 0) →
      ω₁ n = 0 := fun n hn => by
    have hn' : ∃ a : F.lllAlgebra η, n = star a * a :=
      ⟨⟨_, F.field_mem (isLLL_fockBargmann 0)⟩, Subtype.ext hn⟩
    have h3 : E n = 0 := by
      refine IsCompression.unique F hη (h.comp n) ?_
      have h4 := F.isCompression_first hη h.shift
      rw [← hn] at h4
      exact h4
    have h4 := hmix n
    rw [h3, map_zero, map_zero] at h4
    obtain ⟨a, rfl⟩ := hn'
    have p1 := h1.nonneg a
    have p2 := h2.nonneg a
    have h5 := congrArg Complex.re h4
    rw [Complex.zero_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h5
    have h6 : (ω₁ (star a * a)).re = 0 := by
      have q1 := mul_nonneg hs.le p1.1
      have q2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) p2.1
      have q3 : s * (ω₁ (star a * a)).re = 0 := by linarith
      exact (mul_eq_zero.mp q3).resolve_left hs.ne'
    exact Complex.ext h6 p1.2
  -- the parts of `ω ∘ β` on the image of the shift
  have hpart : ∀ ν : F.lllAlgebra η →L[ℂ] ℂ, IsState ν →
      ∃ ν' : F.lllAlgebra η →L[ℂ] ℂ, IsState ν' ∧ ∀ A, ν' (β A) = ν (σ A) := fun ν hν => by
    have hσc : Continuous fun A : F.lllAlgebra η => ν (σ (β.symm A)) :=
      ν.continuous.comp ((AddMonoidHomClass.continuous_of_bound σ 1 fun X => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le σ X).comp (StarAlgEquiv.isometry β.symm).continuous)
    refine ⟨⟨⟨⟨fun A => ν (σ (β.symm A)), fun A B => by simp only [map_add]⟩, fun c A => by
      simp only [map_smul, RingHom.id_apply]⟩, hσc⟩, ⟨?_, fun A => ?_⟩, fun A => ?_⟩
    · change ν (σ (β.symm 1)) = 1
      rw [map_one, map_one, hν.one]
    · change 0 ≤ (ν (σ (β.symm (star A * A)))).re ∧ (ν (σ (β.symm (star A * A)))).im = 0
      rw [map_mul, map_mul, map_star, map_star]
      exact hν.nonneg _
    · change ν (σ (β.symm (β A))) = _
      rw [StarAlgEquiv.symm_apply_apply]
  obtain ⟨ν₁, hν₁, e1⟩ := hpart ω₁ h1
  obtain ⟨ν₂, hν₂, e2⟩ := hpart ω₂ h2
  have h7 : ν₁ = ω := hω.2 ν₁ ν₂ s hν₁ hν₂ hs hs1 (ContinuousLinearMap.ext fun B => by
    obtain ⟨A, rfl⟩ : ∃ A, β A = B := ⟨β.symm B, β.apply_symm_apply B⟩
    have h8 := hmix (σ A)
    rw [hEσ] at h8
    rw [h8, ← e1, ← e2]
    rfl)
  refine ContinuousLinearMap.ext fun A => ?_
  rw [hval, F.state_eq_of_empty hη h.shift h1 hempty (h.comp A), ← e1, h7]

end SlotFermions

end LaughlinFQHE.Plane
