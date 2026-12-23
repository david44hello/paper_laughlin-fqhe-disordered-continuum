/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-!
# There is only one dynamics for a derivation
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped Topology
open Filter

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅)

/-- A *-automorphism of a C*-algebra preserves norms. -/
private lemma starAlgEquiv_norm_map {𝔄 : Type} [CStarAlgebra 𝔄]
    (e : 𝔄 ≃⋆ₐ[ℂ] 𝔄) (x : 𝔄) : ‖e x‖ = ‖x‖ := by
  simpa [dist_zero_right] using (StarAlgEquiv.isometry e).dist_eq x 0

/-- Coercion of real-cast complex scalar multiplication from `A_LLL` to `𝔅`. -/
private lemma coe_ofReal_smul {η : ℝ → ℝ} (c : ℝ) (x : F.lllAlgebra η) :
    (((c : ℂ) • x : F.lllAlgebra η) : 𝔅) = c • (x : 𝔅) := by
  simp

/-- Coercion of `((r⁻¹ : ℝ) : ℂ) • (x - y)` from `A_LLL` to `𝔅`. -/
private lemma coe_inv_smul_sub {η : ℝ → ℝ} (r : ℝ) (x y : F.lllAlgebra η) :
    ((((r⁻¹ : ℝ) : ℂ) • (x - y) : F.lllAlgebra η) : 𝔅) = r⁻¹ • ((x : 𝔅) - (y : 𝔅)) := by
  rw [coe_ofReal_smul]
  simp

/-- The difference quotient of a dynamics at `0` tends to the grand derivation. -/
private lemma tendsto_diffQuot_zero {η : ℝ → ℝ} {lam : ℝ} {φ : ℂ → ℝ} {mu : ℝ}
    {τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} (h : F.IsDynamics η lam φ mu τ)
    (X : F.lllAlgebra η) (hX : F.IsRapid η X) :
    Tendsto (fun r : ℝ => r⁻¹ • ((τ r X : 𝔅) - (X : 𝔅))) (𝓝[≠] 0)
      (𝓝 (F.grandDerivation η lam φ mu X)) := by
  simpa [zero_add, h.zero X] using
    hasDerivAt_iff_tendsto_slope_zero.mp (h.hasDerivAt X hX)

/-- The time-reversed difference quotient of a dynamics at `0` tends to minus the grand derivation. -/
private lemma tendsto_diffQuot_neg_zero {η : ℝ → ℝ} {lam : ℝ} {φ : ℂ → ℝ} {mu : ℝ}
    {τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} (h : F.IsDynamics η lam φ mu τ)
    (X : F.lllAlgebra η) (hX : F.IsRapid η X) :
    Tendsto (fun r : ℝ => r⁻¹ • ((τ (-r) X : 𝔅) - (X : 𝔅))) (𝓝[≠] 0)
      (𝓝 (-F.grandDerivation η lam φ mu X)) := by
  have hneg : Tendsto (fun r : ℝ => -r) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun r hr => by simpa using hr⟩
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa [Function.comp_apply, inv_neg, neg_smul, neg_neg] using
    ((tendsto_diffQuot_zero F h X hX).comp hneg).neg

/-- The grand derivation of a rapid observable lies in the closed LLL subalgebra. -/
private lemma grandDerivation_mem_lllAlgebra {η : ℝ → ℝ} {lam : ℝ} {φ : ℂ → ℝ} {mu : ℝ}
    {τ : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} (h : F.IsDynamics η lam φ mu τ)
    (X : F.lllAlgebra η) (hX : F.IsRapid η X) :
    F.grandDerivation η lam φ mu X ∈ F.lllAlgebra η := by
  refine (isClosed_lllAlgebra F η).mem_of_tendsto (tendsto_diffQuot_zero F h X hX)
    (Eventually.of_forall fun r => ?_)
  have hmem := (((r⁻¹ : ℝ) : ℂ) • (τ r X - X) : F.lllAlgebra η).2
  rw [coe_inv_smul_sub] at hmem
  exact hmem

/-- Norm bound on the difference quotient of `u ↦ τ_u (τ'_{t - u} A)` at `s`. -/
private lemma norm_diffQuot_comp_le {η : ℝ → ℝ} {lam : ℝ} {φ : ℂ → ℝ} {mu : ℝ}
    {τ τ' : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} (h : F.IsDynamics η lam φ mu τ)
    (h' : F.IsDynamics η lam φ mu τ') (t s r : ℝ) (A D : F.lllAlgebra η) :
    ‖r⁻¹ • ((τ (s + r) (τ' (t - (s + r)) A) : 𝔅) - (τ s (τ' (t - s) A) : 𝔅))‖ ≤
      ‖r⁻¹ • ((τ' (-r) (τ' (t - s) A) : 𝔅) - (τ' (t - s) A : 𝔅)) - (-(D : 𝔅))‖ +
        ‖τ r (-D) - (-D)‖ +
        ‖r⁻¹ • ((τ r (τ' (t - s) A) : 𝔅) - (τ' (t - s) A : 𝔅)) - (D : 𝔅)‖ := by
  set X : F.lllAlgebra η := τ' (t - s) A
  set Y : F.lllAlgebra η := ((r⁻¹ : ℝ) : ℂ) • (τ' (-r) X - X)
  set Z : F.lllAlgebra η := ((r⁻¹ : ℝ) : ℂ) • (τ r X - X)
  have hgroup : τ (s + r) (τ' (t - (s + r)) A) = τ s (τ r (τ' (-r) X)) := by
    have hsub : t - (s + r) = -r + (t - s) := by ring
    rw [hsub, h'.add, h.add]
  have halg : ((r⁻¹ : ℝ) : ℂ) • (τ s (τ r (τ' (-r) X)) - τ s X) = τ s (τ r Y + Z) := by
    simp [Y, Z, smul_sub]
  have hdiff :
      r⁻¹ • ((τ (s + r) (τ' (t - (s + r)) A) : 𝔅) - (τ s X : 𝔅)) =
        ((τ s (τ r Y + Z) : F.lllAlgebra η) : 𝔅) := by
    rw [hgroup, ← halg, coe_inv_smul_sub]
  have hnorm_coe (x : F.lllAlgebra η) : ‖x‖ = ‖(x : 𝔅)‖ := rfl
  have hsplit : τ r Y + Z = (τ r (Y - (-D)) + (τ r (-D) - (-D))) + (Z - D) := by
    rw [map_sub]; abel
  have hYcoe : (Y : 𝔅) = r⁻¹ • ((τ' (-r) X : 𝔅) - (X : 𝔅)) := coe_inv_smul_sub F r _ _
  have hZcoe : (Z : 𝔅) = r⁻¹ • ((τ r X : 𝔅) - (X : 𝔅)) := coe_inv_smul_sub F r _ _
  have hY : ‖Y - (-D)‖ = ‖r⁻¹ • ((τ' (-r) X : 𝔅) - (X : 𝔅)) - (-(D : 𝔅))‖ := by
    rw [hnorm_coe]; simp [hYcoe]
  have hZ : ‖Z - D‖ = ‖r⁻¹ • ((τ r X : 𝔅) - (X : 𝔅)) - (D : 𝔅)‖ := by
    rw [hnorm_coe]; simp [hZcoe]
  rw [hdiff, ← hnorm_coe (τ s (τ r Y + Z)), starAlgEquiv_norm_map (τ s), hsplit]
  calc
    ‖(τ r (Y - (-D)) + (τ r (-D) - (-D))) + (Z - D)‖
        ≤ ‖τ r (Y - (-D)) + (τ r (-D) - (-D))‖ + ‖Z - D‖ := norm_add_le _ _
    _ ≤ ‖τ r (Y - (-D))‖ + ‖τ r (-D) - (-D)‖ + ‖Z - D‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = ‖Y - (-D)‖ + ‖τ r (-D) - (-D)‖ + ‖Z - D‖ := by rw [starAlgEquiv_norm_map (τ r)]
    _ = ‖r⁻¹ • ((τ' (-r) X : 𝔅) - (X : 𝔅)) - (-(D : 𝔅))‖ + ‖τ r (-D) - (-D)‖ +
          ‖r⁻¹ • ((τ r X : 𝔅) - (X : 𝔅)) - (D : 𝔅)‖ := by rw [hY, hZ]

/-- The path `u ↦ τ_u (τ'_{t - u} A)` in `𝔅` has derivative `0` at `s` when `A` is rapid. -/
private lemma hasDerivAt_comp_dynamics {η : ℝ → ℝ} {lam : ℝ} {φ : ℂ → ℝ} {mu : ℝ}
    {τ τ' : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} (h : F.IsDynamics η lam φ mu τ)
    (h' : F.IsDynamics η lam φ mu τ') (t s : ℝ) (A : F.lllAlgebra η) (hA : F.IsRapid η A) :
    HasDerivAt (fun u => (τ u (τ' (t - u) A) : 𝔅)) 0 s := by
  set X : F.lllAlgebra η := τ' (t - s) A
  have hX : F.IsRapid η X := h'.rapid (t - s) A hA
  let D : F.lllAlgebra η := ⟨F.grandDerivation η lam φ mu X,
    grandDerivation_mem_lllAlgebra F h X hX⟩
  have hY : Tendsto (fun r : ℝ => ‖r⁻¹ • ((τ' (-r) X : 𝔅) - (X : 𝔅)) - (-(D : 𝔅))‖)
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_diffQuot_neg_zero F h' X hX)
  have hcont : Tendsto (fun r : ℝ => τ r (-D)) (𝓝[≠] 0) (𝓝 (-D)) := by
    simpa [h.zero (-D)] using ((h.continuous (-D)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hτD : Tendsto (fun r : ℝ => ‖τ r (-D) - (-D)‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hcont
  have hZ : Tendsto (fun r : ℝ => ‖r⁻¹ • ((τ r X : 𝔅) - (X : 𝔅)) - (D : 𝔅)‖)
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_diffQuot_zero F h X hX)
  have hsum : Tendsto (fun r : ℝ =>
      ‖r⁻¹ • ((τ' (-r) X : 𝔅) - (X : 𝔅)) - (-(D : 𝔅))‖ + ‖τ r (-D) - (-D)‖ +
        ‖r⁻¹ • ((τ r X : 𝔅) - (X : 𝔅)) - (D : 𝔅)‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hY.add hτD).add hZ
  have hnorm : Tendsto (fun r : ℝ =>
      ‖r⁻¹ • ((τ (s + r) (τ' (t - (s + r)) A) : 𝔅) - (τ s X : 𝔅))‖) (𝓝[≠] 0) (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun r => norm_diffQuot_comp_le F h h' t s r A D) hsum
  exact hasDerivAt_iff_tendsto_slope_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)

/-- Two dynamics with the same derivation agree on every rapidly local observable. -/
private lemma isDynamics_unique_on_rapid {η : ℝ → ℝ} {lam : ℝ} {φ : ℂ → ℝ} {mu : ℝ}
    {τ τ' : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} (h : F.IsDynamics η lam φ mu τ)
    (h' : F.IsDynamics η lam φ mu τ') (t : ℝ) (A : F.lllAlgebra η) (hA : F.IsRapid η A) :
    τ t A = τ' t A := by
  let g : ℝ → 𝔅 := fun u => (τ u (τ' (t - u) A) : 𝔅)
  have hg : ∀ s, HasDerivAt g 0 s := fun s => hasDerivAt_comp_dynamics F h h' t s A hA
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  apply Subtype.ext
  simpa [g, sub_self, sub_zero, h'.zero A, h.zero (τ' t A)] using hconst

/-- Two dynamics that are generated by the same derivation are equal. -/
theorem isDynamics_unique {η : ℝ → ℝ} {lam : ℝ} {φ : ℂ → ℝ} {mu : ℝ}
    {τ τ' : ℝ → F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} (h : F.IsDynamics η lam φ mu τ)
    (h' : F.IsDynamics η lam φ mu τ') : τ = τ' := by
  funext t
  refine DFunLike.ext (τ t) (τ' t) fun A => ?_
  have hclosed : IsClosed {B : F.lllAlgebra η | τ t B = τ' t B} :=
    isClosed_eq (StarAlgEquiv.isometry (τ t)).continuous
      (StarAlgEquiv.isometry (τ' t)).continuous
  have hsub : {B : F.lllAlgebra η | F.IsRapid η B} ⊆ {B : F.lllAlgebra η | τ t B = τ' t B} :=
    fun B hB => isDynamics_unique_on_rapid F h h' t B hB
  exact closure_minimal hsub hclosed (h.dense A)

end LaughlinFQHE.Plane.SlotFermions
