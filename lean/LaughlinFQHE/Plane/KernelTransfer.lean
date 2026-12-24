/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.SignTransfer

/-!
# Kernel identities of finite systems in the limit of infinite volume

The proof of `sign_identity_of_finite` for a general kernel `j` and a general bilinear identity. With
`j = W`, the filter kernel, it gives (4.9): `ω(A K) = ω(A B) - ω(A) ω(B)` and
`ω(K A) = ω(B A) - ω(B) ω(A)` for `K = ∫ W(t) τ_t(δ(B)) dt`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped Topology
open Filter Abstract MeasureTheory

variable {𝔅 : Type} [CStarAlgebra 𝔅] {S : StarSubalgebra ℂ 𝔅} [hS : IsClosed (S : Set 𝔅)]
  {ω : S →L[ℂ] ℂ} {τ : ℝ → S ≃⋆ₐ[ℂ] S} {K : ℕ → 𝔅} {R : ℕ → StarSubalgebra ℂ 𝔅}

/-- `-i ∫ j(t) τ_t(B') dt`. -/
noncomputable def kernelDress (τ : ℝ → S ≃⋆ₐ[ℂ] S) (j : ℝ → ℝ) (B' : S) : S :=
  ∫ t, j t • (-Complex.I • τ t B')

lemma coe_kernelDress {j : ℝ → ℝ} (B' : S) : (kernelDress τ j B' : 𝔅) =
    ∫ t, j t • (-Complex.I • (τ t B' : 𝔅)) := by
  have hSc : IsClosed (((Subalgebra.toSubmodule S.toSubalgebra).restrictScalars ℝ : Submodule ℝ 𝔅) :
    Set 𝔅) := hS
  haveI : CompleteSpace ((Subalgebra.toSubmodule S.toSubalgebra).restrictScalars ℝ : Submodule ℝ 𝔅) :=
    hSc.completeSpace_coe
  have h1 := ((Subalgebra.toSubmodule S.toSubalgebra).restrictScalars ℝ : Submodule ℝ
    𝔅).subtypeₗᵢ.integral_comp_comm (μ := volume) fun t => j t • (-Complex.I • τ t B')
  exact h1.symm

private lemma norm_flow_eq (t : ℝ) (A : S) : ‖τ t A‖ = ‖A‖ := StarAlgEquiv.norm_map (τ t) A

/-- The dressed observable depends continuously on `B'`. -/
private lemma tendsto_kernelDress (hcont : ∀ A, Continuous fun t => τ t A) {j : ℝ → ℝ}
    (hj : Integrable j) {B' : ℕ → S} {B₀' : S} (h' : Tendsto B' atTop (𝓝 B₀')) :
    Tendsto (fun n => kernelDress τ j (B' n)) atTop (𝓝 (kernelDress τ j B₀')) := by
  refine tendsto_integral_kernel hj (c := ‖B₀'‖ + 1)
    (fun n => (continuous_const_smul (-Complex.I)).comp (hcont (B' n))) ?_ fun t => ?_
  · filter_upwards [h'.norm.eventually_le_const (lt_add_one ‖B₀'‖)] with n hn t
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_flow_eq]
    exact hn
  · exact (((StarAlgEquiv.isometry (τ t)).continuous.tendsto _).comp h').const_smul _

/-- **The filter identity (4.9), in the limit.** -/
theorem kernel_identity_of_finite (hzero : ∀ A, τ 0 A = A)
    (hadd : ∀ s t A, τ (s + t) A = τ s (τ t A)) (hcont : ∀ A, Continuous fun t => τ t A)
    (hK : ∀ N, IsSelfAdjoint (K N)) (hR : ∀ N, IsClosed (R N : Set 𝔅)) (hKR : ∀ N, K N ∈ R N)
    {w : ℕ → 𝔅 →L[ℂ] ℂ} {n₀ : ℕ} (hw : ∀ N, n₀ ≤ N → ∀ A, ‖w N A‖ ≤ ‖A‖)
    (hwω : ∀ A : S, Tendsto (fun N => w N A) atTop (𝓝 (ω A))) {P : Set S} (hP : Dense P)
    (hPR : ∀ X ∈ P, ∀ᶠ N in atTop, (X : 𝔅) ∈ R N)
    (hev : ∀ X ∈ P, ∀ t, Tendsto (fun N => evolve (K N) t (X : 𝔅)) atTop (𝓝 (τ t X : 𝔅)))
    (hgen : ∀ X ∈ P, ∃ e : 𝔅, HasDerivAt (fun t => (τ t X : 𝔅)) e 0 ∧
      Tendsto (fun N => Complex.I • (K N * X - X * K N)) atTop (𝓝 e)) {j : ℝ → ℝ} (hj : Integrable j)
    {c : ℂ} (hker : ∀ N, n₀ ≤ N → ∀ Y ∈ R N, ∀ Z ∈ R N,
      w N (Z * ∫ t, j t • evolve (K N) t (K N * Y - Y * K N)) =
          c * (w N (Z * Y) - w N Z * w N Y) ∧
        w N ((∫ t, j t • evolve (K N) t (K N * Y - Y * K N)) * Z) =
          c * (w N (Y * Z) - w N Z * w N Y))
    {B B' : S} (hB : HasDerivAt (fun t => τ t B) B' 0) (A : S) :
    ω (A * kernelDress τ j B') = c * (ω (A * B) - ω A * ω B) ∧
      ω (kernelDress τ j B' * A) = c * (ω (B * A) - ω A * ω B) := by
  obtain ⟨D, hDd, hinv, hpair, hev'⟩ := exists_core hzero hadd hK hR hKR hP hPR hev hgen
  -- on the core, for `A` in the dense set
  have h1 : ∀ B ∈ D, ∀ B', IsLimitPair τ K R B B' → ∀ A ∈ P,
      ω (A * kernelDress τ j B') = c * (ω (A * B) - ω A * ω B) ∧
        ω (kernelDress τ j B' * A) = c * (ω (B * A) - ω A * ω B) := fun B _ B' hBB A hA => by
    obtain ⟨-, Y, hYR, hY, hY'⟩ := hBB
    have h2 : Tendsto (fun N => K N * Y N - Y N * K N) atTop (𝓝 (-Complex.I • (B' : 𝔅))) := by
      refine (hY'.const_smul (-Complex.I)).congr fun N => ?_
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have h3 : Tendsto (fun N => ∫ t, j t • evolve (K N) t (K N * Y N - Y N * K N)) atTop
        (𝓝 (kernelDress τ j B' : 𝔅)) := by
      rw [coe_kernelDress]
      refine tendsto_integral_kernel hj (c := ‖-Complex.I • (B' : 𝔅)‖ + 1)
        (fun N => Approximant.continuous_evolve _ _) ?_ fun t => ?_
      · filter_upwards [h2.norm.eventually_le_const (lt_add_one _)] with N hN t
        rw [norm_evolve (hK N)]
        exact hN
      · have h4 := hev' (-Complex.I • B') t
        rw [map_smul] at h4
        have h5 : Tendsto (fun N => evolve (K N) t
            ((K N * Y N - Y N * K N) - -Complex.I • (B' : 𝔅))) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          simp only [norm_evolve (hK _)]
          exact tendsto_iff_norm_sub_tendsto_zero.mp h2
        have h6 := h5.add h4
        rw [zero_add] at h6
        refine h6.congr fun N => ?_
        rw [← evolve_add_right]
        exact congrArg _ (sub_add_cancel _ _)
    have hY1 := tendsto_functional hw hY (hwω B)
    have hQ : Tendsto (fun N => (A : 𝔅) * (∫ t, j t • evolve (K N) t (K N * Y N - Y N * K N)))
        atTop (𝓝 ((A * kernelDress τ j B' : S) : 𝔅)) := h3.const_mul (A : 𝔅)
    have hQ' : Tendsto (fun N => (∫ t, j t • evolve (K N) t (K N * Y N - Y N * K N)) * (A : 𝔅))
        atTop (𝓝 ((kernelDress τ j B' * A : S) : 𝔅)) := h3.mul_const (A : 𝔅)
    have hAY : Tendsto (fun N => (A : 𝔅) * Y N) atTop (𝓝 ((A * B : S) : 𝔅)) := hY.const_mul (A : 𝔅)
    have hYA : Tendsto (fun N => Y N * (A : 𝔅)) atTop (𝓝 ((B * A : S) : 𝔅)) := hY.mul_const (A : 𝔅)
    constructor
    · refine tendsto_nhds_unique (tendsto_functional hw hQ (hwω _))
        ((((tendsto_functional hw hAY (hwω _)).sub ((hwω A).mul hY1)).const_mul c).congr' ?_)
      filter_upwards [hYR, hPR A hA, eventually_ge_atTop n₀] with N hN hN' hN0
      exact (hker N hN0 _ hN _ hN').1.symm
    · refine tendsto_nhds_unique (tendsto_functional hw hQ' (hwω _)) ((((tendsto_functional hw hYA (hwω _)).sub ((hwω A).mul hY1)).const_mul c).congr' ?_)
      filter_upwards [hYR, hPR A hA, eventually_ge_atTop n₀] with N hN hN' hN0
      exact (hker N hN0 _ hN _ hN').2.symm
  -- on the core, for all `A`
  have h2 : ∀ B ∈ D, ∀ B', IsLimitPair τ K R B B' → ∀ A : S,
      ω (A * kernelDress τ j B') = c * (ω (A * B) - ω A * ω B) ∧
        ω (kernelDress τ j B' * A) = c * (ω (B * A) - ω A * ω B) := fun B hB B' hBB A => by
    have h3 : (fun A : S => ω (A * kernelDress τ j B')) =
        fun A => c * (ω (A * B) - ω A * ω B) :=
      Continuous.ext_on hP (by fun_prop) (by fun_prop) fun A hA => (h1 B hB B' hBB A hA).1
    have h4 : (fun A : S => ω (kernelDress τ j B' * A)) = fun A => c * (ω (B * A) - ω A * ω B) :=
      Continuous.ext_on hP (by fun_prop) (by fun_prop) fun A hA => (h1 B hB B' hBB A hA).2
    exact ⟨congrFun h3 A, congrFun h4 A⟩
  -- the core determines the generator
  have hδ : ∀ A ∈ D, IsLimitPair τ K R A (deriv (fun t => τ t A) 0) := fun A hA => by
    obtain ⟨B, hB⟩ := hpair A hA
    rwa [hB.1.deriv]
  obtain ⟨d, hdD, hd, hd'⟩ := invariant_core (fun t => (τ t).toAlgEquiv.toLinearMap)
    (fun t A => norm_flow_eq t A) hzero hadd hcont D hDd hinv (fun A => deriv (fun t => τ t A) 0)
    (fun A hA => (hδ A hA).1) hB
  have h3 := tendsto_kernelDress hcont hj hd'
  have hc := ω.continuous
  constructor
  · refine tendsto_nhds_unique ((hc.tendsto _).comp (h3.const_mul A))
      (((((hc.tendsto _).comp (hd.const_mul A)).sub
        (((hc.tendsto _).comp hd).const_mul (ω A))).const_mul c).congr fun n => ?_)
    exact ((h2 _ (hdD n) _ (hδ _ (hdD n)) A).1).symm
  · refine tendsto_nhds_unique ((hc.tendsto _).comp (h3.mul_const A))
      (((((hc.tendsto _).comp (hd.mul_const A)).sub
        (((hc.tendsto _).comp hd).const_mul (ω A))).const_mul c).congr fun n => ?_)
    exact ((h2 _ (hdD n) _ (hδ _ (hdD n)) A).2).symm

end LaughlinFQHE.Plane
