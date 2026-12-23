/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Resolvent
public import LaughlinFQHE.GaussianFilter
public import LaughlinFQHE.Plane.FockModel
public import LaughlinFQHE.Plane.PurityAux

/-! # A gapped ground state is pure (Proposition 3.4 (3)) -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped InnerProductSpace ComplexConjugate

section

variable {𝔄 : Type} [CStarAlgebra 𝔄]

/-- A state is hermitian: `ω(A*) = conj ω(A)`. -/
private lemma IsState.apply_star {ω : 𝔄 →L[ℂ] ℂ} (h : IsState ω) (A : 𝔄) :
    ω (star A) = conj (ω A) := by
  have h1 := (h.nonneg (1 + A)).2
  have h2 := (h.nonneg (1 + Complex.I • A)).2
  have h3 := (h.nonneg A).2
  have e1 : star (1 + A) * (1 + A) = 1 + A + star A + star A * A := by
    rw [star_add, star_one]
    noncomm_ring
  have e2 : star (1 + Complex.I • A) * (1 + Complex.I • A) =
      1 + Complex.I • A - Complex.I • star A + star A * A := by
    rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul, one_mul, mul_add,
      mul_one, smul_mul_smul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
    abel
  rw [e1, map_add, map_add, map_add, h.one] at h1
  rw [e2, map_add, map_sub, map_add, map_smul, map_smul, h.one] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.one_im, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, h3] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

/-- The Cauchy-Schwarz inequality `|ω(A)|² ≤ ω(A* A)` of a state. -/
private lemma IsState.norm_sq_le {ω : 𝔄 →L[ℂ] ℂ} (h : IsState ω) (A : 𝔄) :
    ‖ω A‖ ^ 2 ≤ (ω (star A * A)).re := by
  have h1 := (h.nonneg (A - ω A • 1)).1
  have e1 : star (A - ω A • (1 : 𝔄)) * (A - ω A • 1) =
      star A * A - ω A • star A - conj (ω A) • A + (conj (ω A) * ω A) • 1 := by
    rw [star_sub, star_smul, star_one, Complex.star_def, sub_mul, mul_sub, mul_sub,
      mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_mul_smul_comm, mul_one]
    abel
  have e2 : ω A * conj (ω A) = ((‖ω A‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [e1, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, h.one, h.apply_star,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, sub_add_cancel, e2, Complex.sub_re,
    Complex.ofReal_re] at h1
  linarith

/-- `‖π(A) Ω‖² = ω(A* A)` in a GNS representation. -/
private lemma GNSData.norm_sq {ω : 𝔄 →L[ℂ] ℂ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (D : GNSData ω H) (A : 𝔄) :
    ‖D.rep A D.vec‖ ^ 2 = (ω (star A * A)).re := by
  rw [← D.apply, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
    mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_cast

/-- A state `ω₁` with `s ω₁ ≤ ω`, `s > 0`, is given by a vector `η` of the GNS space of `ω`:
`ω₁(A) = ⟨η, π(A) Ω⟩`. -/
private lemma exists_vector_of_le {ω ω₁ : 𝔄 →L[ℂ] ℂ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (D : GNSData ω H) (h₁ : IsState ω₁) {s : ℝ}
    (hs : 0 < s) (hle : ∀ A, s * (ω₁ (star A * A)).re ≤ (ω (star A * A)).re) :
    ∃ η : H, ∀ A, ω₁ A = ⟪η, D.rep A D.vec⟫_ℂ := by
  let e : 𝔄 →ₗ[ℂ] H :=
    { toFun := fun A => D.rep A D.vec
      map_add' := fun A B => by rw [map_add, add_apply]
      map_smul' := fun c A => by rw [map_smul, smul_apply, RingHom.id_apply] }
  have hbd : ∀ A : 𝔄, ‖(ω₁ : 𝔄 →ₗ[ℂ] ℂ) A‖ ≤ Real.sqrt s⁻¹ * ‖e A‖ := fun A => by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc ‖ω₁ A‖ ^ 2 ≤ (ω₁ (star A * A)).re := h₁.norm_sq_le A
      _ = s⁻¹ * (s * (ω₁ (star A * A)).re) := by field_simp
      _ ≤ s⁻¹ * (ω (star A * A)).re := mul_le_mul_of_nonneg_left (hle A) (by positivity)
      _ = s⁻¹ * ‖e A‖ ^ 2 := by rw [← D.norm_sq A]; rfl
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (LinearMap.extendOfNorm (ω₁ : 𝔄 →ₗ[ℂ] ℂ) e),
    fun A => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (LinearMap.extendOfNorm_eq (e := e) D.cyclic ⟨_, hbd⟩ A).symm

/-- For a unit vector `Ω`: `‖ξ - ⟨Ω, ξ⟩ Ω‖² = ‖ξ‖² - |⟨Ω, ξ⟩|²`. -/
private lemma norm_sub_proj_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Ω : H}
    (hΩ : ‖Ω‖ = 1) (ξ : H) : ‖ξ - ⟪Ω, ξ⟫_ℂ • Ω‖ ^ 2 = ‖ξ‖ ^ 2 - ‖⟪Ω, ξ⟫_ℂ‖ ^ 2 := by
  have h : (RCLike.re (⟪ξ, ⟪Ω, ξ⟫_ℂ • Ω⟫_ℂ) : ℝ) = ‖⟪Ω, ξ⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm ξ Ω, RCLike.mul_conj]
    norm_cast
  rw [@norm_sub_sq ℂ, h, norm_smul, hΩ, mul_one]
  ring

end

/-- A gapped ground state of a one-parameter group of automorphisms is pure. -/
theorem isPure_of_isGappedGround {𝔄 : Type} [CStarAlgebra 𝔄] {ω : 𝔄 →L[ℂ] ℂ}
    {τ : ℝ → 𝔄 ≃⋆ₐ[ℂ] 𝔄} (hzero : ∀ A, τ 0 A = A) (hadd : ∀ s t A, τ (s + t) A = τ s (τ t A))
    {Δ : ℝ} (hΔ : 0 < Δ) (h : IsGappedGround ω τ Δ) : IsPure ω := by
  refine ⟨h.1, fun ω₁ ω₂ s h₁ h₂ hs hs1 hω => ?_⟩
  obtain ⟨H, _, _, _, ⟨D⟩⟩ := exists_gnsData ω h.1
  obtain ⟨U, hU, hcont, hgap⟩ := h.2 H D
  have hunit : ‖D.vec‖ = 1 := by
    have h3 := D.norm_sq 1
    rw [star_one, one_mul, h.1.one, map_one, one_apply_eq_self, Complex.one_re] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  -- the group law, from the cyclic vectors
  have hcyc : DenseRange fun A => D.rep A D.vec := D.cyclic
  have hU0 : ∀ ξ, U 0 ξ = ξ := fun ξ =>
    congrFun (hcyc.equalizer (U 0).continuous continuous_id (funext fun A => by
      simp only [Function.comp, id, hU, hzero])) ξ
  have hUadd : ∀ a b ξ, U (a + b) ξ = U a (U b ξ) := fun a b ξ =>
    congrFun (hcyc.equalizer (U (a + b)).continuous
      ((U a).continuous.comp (U b).continuous) (funext fun A => by
        simp only [Function.comp, hU, hadd])) ξ
  have hpos : ∀ ξ ζ : H, HasDerivAt (fun t => U t ξ) (Complex.I • ζ) 0 → 0 ≤ (⟪ξ, ζ⟫_ℂ).re :=
    fun ξ ζ hd => le_trans (mul_nonneg hΔ.le (by
      rw [← norm_sub_proj_sq hunit]; positivity)) (hgap ξ ζ hd).2
  obtain ⟨R, hRs, hRp, hR1, hRinj, hRcomm, hRder, -⟩ :=
    Abstract.exists_resolvent U hU0 hUadd hcont hpos
  -- the vector of `ω₁`
  obtain ⟨η, hη⟩ := exists_vector_of_le D h₁ hs fun A => by
    have h3 := (h₂.nonneg A).1
    rw [hω]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
    nlinarith
  -- `ω₁` is invariant, first on self-adjoint elements
  have hsa : ∀ A : 𝔄, IsSelfAdjoint A → ∀ t, ⟪η, U t (D.rep A D.vec)⟫_ℂ = ⟪η, D.rep A D.vec⟫_ℂ :=
    fun A hA t => inner_unitary_eq_of_real hU0 hUadd hRs hRp hR1 hRinj hRcomm hRder (fun t => by
      rw [hU, ← hη]
      have h3 := h₁.apply_star (τ t A)
      rw [← map_star, hA.star_eq] at h3
      exact Complex.conj_eq_iff_im.1 h3.symm) t
  have hall : ∀ (A : 𝔄) (t : ℝ), ⟪η, U t (D.rep A D.vec)⟫_ℂ = ⟪η, D.rep A D.vec⟫_ℂ := fun A t => by
    have h3 := hsa _ (realPart A).2 t
    have h4 := hsa _ (imaginaryPart A).2 t
    rw [← realPart_add_I_smul_imaginaryPart A]
    simp only [map_add, map_smul, add_apply, smul_apply,
      inner_add_right, inner_smul_right, h3, h4]
  -- so `η` is a fixed vector of `U`, and by the gap a multiple of `Ω`
  have hfix : ∀ t, U t η = η := fun t => by
    have h3 : ∀ ξ, ⟪η, U t ξ⟫_ℂ = ⟪η, ξ⟫_ℂ := fun ξ =>
      congrFun (hcyc.equalizer (continuous_const.inner (U t).continuous)
        (continuous_const.inner continuous_id) (funext fun A => hall A t)) ξ
    refine ext_inner_right ℂ fun ξ => ?_
    have h4 : U t (U (-t) ξ) = ξ := by rw [← hUadd, add_neg_cancel, hU0]
    rw [← h4, LinearIsometryEquiv.inner_map_map, h3, ← h3]
  have hηgap := (hgap η 0 (by
    simp only [hfix, smul_zero]
    exact hasDerivAt_const _ _)).2
  rw [inner_zero_right, Complex.zero_re, ← norm_sub_proj_sq hunit] at hηgap
  have hηΩ : η = ⟪D.vec, η⟫_ℂ • D.vec := by
    have h3 : ‖η - ⟪D.vec, η⟫_ℂ • D.vec‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hηgap hΔ
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h3 (by positivity))))
  have hprop : ∀ A, ω₁ A = conj ⟪D.vec, η⟫_ℂ * ω A := fun A => by
    rw [hη, ← D.apply]
    conv_lhs => rw [hηΩ]
    rw [inner_smul_left]
  have hc : conj ⟪D.vec, η⟫_ℂ = 1 := by
    have h3 := hprop 1
    rw [h₁.one, h.1.one, mul_one] at h3
    exact h3.symm
  ext A
  rw [hprop, hc, one_mul]

end LaughlinFQHE.Plane
