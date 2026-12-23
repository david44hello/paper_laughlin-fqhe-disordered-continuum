/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Approximant
public import LaughlinFQHE.Plane.GapTransfer

/-!
# Correlations as commutators, in the limit of infinite volume

For the finite systems of `GapTransfer` with gapped ground states, the operator
`Q = B + ∫ j(t) τ_t([K, B]) dt` satisfies `⟨A Q⟩ = 2⟨A B⟩ - ⟨A⟩⟨B⟩` and `⟨Q A⟩ = ⟨A⟩⟨B⟩`. This passes
to the limit for every `B` in the domain of the generator.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped Topology
open Filter Abstract MeasureTheory

/-- Convergence of integrals against an integrable kernel for bounded curves. -/
lemma tendsto_integral_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℝ → ℝ}
    (hj : Integrable j) {f : ℕ → ℝ → E} {g : ℝ → E} (hc : ∀ n, Continuous (f n)) {c : ℝ}
    (hb : ∀ᶠ n in atTop, ∀ t, ‖f n t‖ ≤ c) (h : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => ∫ t, j t • f n t) atTop (𝓝 (∫ t, j t • g t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖j t‖ * c)
    (Eventually.of_forall fun n => hj.aestronglyMeasurable.smul (hc n).aestronglyMeasurable) ?_
    (hj.norm.mul_const c) (Eventually.of_forall fun t => (h t).const_smul (j t))
  filter_upwards [hb] with n hn
  refine Eventually.of_forall fun t => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hn t) (norm_nonneg _)

variable {𝔅 : Type} [CStarAlgebra 𝔅] {S : StarSubalgebra ℂ 𝔅} [hS : IsClosed (S : Set 𝔅)]
  {ω : S →L[ℂ] ℂ} {τ : ℝ → S ≃⋆ₐ[ℂ] S} {K : ℕ → 𝔅} {R : ℕ → StarSubalgebra ℂ 𝔅}

/-- `B + (-i) ∫ j(t) τ_t(B') dt`, for the derivative `B'` of `τ` at `B`. -/
noncomputable def signDress (τ : ℝ → S ≃⋆ₐ[ℂ] S) (j : ℝ → ℝ) (B B' : S) : S :=
  B + ∫ t, j t • (-Complex.I • τ t B')

lemma coe_signDress {j : ℝ → ℝ} (B B' : S) : (signDress τ j B B' : 𝔅) =
    B + ∫ t, j t • (-Complex.I • (τ t B' : 𝔅)) := by
  have hSc : IsClosed (((Subalgebra.toSubmodule S.toSubalgebra).restrictScalars ℝ : Submodule ℝ 𝔅) :
    Set 𝔅) := hS
  haveI : CompleteSpace ((Subalgebra.toSubmodule S.toSubalgebra).restrictScalars ℝ : Submodule ℝ 𝔅) :=
    hSc.completeSpace_coe
  have h1 := ((Subalgebra.toSubmodule S.toSubalgebra).restrictScalars ℝ : Submodule ℝ
    𝔅).subtypeₗᵢ.integral_comp_comm (μ := volume) fun t => j t • (-Complex.I • τ t B')
  exact congrArg (fun X => (B : 𝔅) + X) h1.symm

private lemma norm_flow_eq (t : ℝ) (A : S) : ‖τ t A‖ = ‖A‖ := StarAlgEquiv.norm_map (τ t) A

/-- The dressed observable depends continuously on the pair `(B, B')`. -/
private lemma tendsto_signDress (hcont : ∀ A, Continuous fun t => τ t A) {j : ℝ → ℝ}
    (hj : Integrable j) {B B' : ℕ → S} {B₀ B₀' : S} (h : Tendsto B atTop (𝓝 B₀))
    (h' : Tendsto B' atTop (𝓝 B₀')) :
    Tendsto (fun n => signDress τ j (B n) (B' n)) atTop (𝓝 (signDress τ j B₀ B₀')) := by
  refine h.add (tendsto_integral_kernel hj (c := ‖B₀'‖ + 1)
    (fun n => (continuous_const_smul (-Complex.I)).comp (hcont (B' n))) ?_ fun t => ?_)
  · filter_upwards [h'.norm.eventually_le_const (lt_add_one ‖B₀'‖)] with n hn t
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_flow_eq]
    exact hn
  · exact (((StarAlgEquiv.isometry (τ t)).continuous.tendsto _).comp h').const_smul _

/-- **Correlations as commutators, in the limit.** -/
theorem sign_identity_of_finite (hzero : ∀ A, τ 0 A = A)
    (hadd : ∀ s t A, τ (s + t) A = τ s (τ t A)) (hcont : ∀ A, Continuous fun t => τ t A)
    (hK : ∀ N, IsSelfAdjoint (K N)) (hR : ∀ N, IsClosed (R N : Set 𝔅)) (hKR : ∀ N, K N ∈ R N)
    {w : ℕ → 𝔅 →L[ℂ] ℂ} {n₀ : ℕ} (hw : ∀ N, n₀ ≤ N → ∀ A, ‖w N A‖ ≤ ‖A‖)
    (hwω : ∀ A : S, Tendsto (fun N => w N A) atTop (𝓝 (ω A))) {P : Set S} (hP : Dense P)
    (hPR : ∀ X ∈ P, ∀ᶠ N in atTop, (X : 𝔅) ∈ R N)
    (hev : ∀ X ∈ P, ∀ t, Tendsto (fun N => evolve (K N) t (X : 𝔅)) atTop (𝓝 (τ t X : 𝔅)))
    (hgen : ∀ X ∈ P, ∃ e : 𝔅, HasDerivAt (fun t => (τ t X : 𝔅)) e 0 ∧
      Tendsto (fun N => Complex.I • (K N * X - X * K N)) atTop (𝓝 e)) {j : ℝ → ℝ} (hj : Integrable j)
    (hsign : ∀ N, n₀ ≤ N → ∀ Y ∈ R N, ∀ Z ∈ R N,
      w N (Z * (Y + ∫ t, j t • evolve (K N) t (K N * Y - Y * K N))) =
          2 * w N (Z * Y) - w N Z * w N Y ∧
        w N ((Y + ∫ t, j t • evolve (K N) t (K N * Y - Y * K N)) * Z) = w N Z * w N Y)
    {B B' : S} (hB : HasDerivAt (fun t => τ t B) B' 0) (A : S) :
    ω (A * signDress τ j B B') = 2 * ω (A * B) - ω A * ω B ∧
      ω (signDress τ j B B' * A) = ω A * ω B := by
  obtain ⟨D, hDd, hinv, hpair, hev'⟩ := exists_core hzero hadd hK hR hKR hP hPR hev hgen
  -- on the core, for `A` in the dense set
  have h1 : ∀ B ∈ D, ∀ B', IsLimitPair τ K R B B' → ∀ A ∈ P,
      ω (A * signDress τ j B B') = 2 * ω (A * B) - ω A * ω B ∧
        ω (signDress τ j B B' * A) = ω A * ω B := fun B _ B' hBB A hA => by
    obtain ⟨-, Y, hYR, hY, hY'⟩ := hBB
    have h2 : Tendsto (fun N => K N * Y N - Y N * K N) atTop (𝓝 (-Complex.I • (B' : 𝔅))) := by
      refine (hY'.const_smul (-Complex.I)).congr fun N => ?_
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have h3 : Tendsto (fun N => Y N + ∫ t, j t • evolve (K N) t (K N * Y N - Y N * K N)) atTop
        (𝓝 (signDress τ j B B' : 𝔅)) := by
      rw [coe_signDress]
      refine hY.add (tendsto_integral_kernel hj (c := ‖-Complex.I • (B' : 𝔅)‖ + 1)
        (fun N => Approximant.continuous_evolve _ _) ?_ fun t => ?_)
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
    have hQ : Tendsto (fun N => (A : 𝔅) * (Y N + ∫ t, j t • evolve (K N) t (K N * Y N - Y N * K N)))
        atTop (𝓝 ((A * signDress τ j B B' : S) : 𝔅)) := h3.const_mul (A : 𝔅)
    have hQ' : Tendsto (fun N => (Y N + ∫ t, j t • evolve (K N) t (K N * Y N - Y N * K N)) * (A : 𝔅))
        atTop (𝓝 ((signDress τ j B B' * A : S) : 𝔅)) := h3.mul_const (A : 𝔅)
    have hAY : Tendsto (fun N => (A : 𝔅) * Y N) atTop (𝓝 ((A * B : S) : 𝔅)) := hY.const_mul (A : 𝔅)
    constructor
    · refine tendsto_nhds_unique (tendsto_functional hw hQ (hwω _))
        ((((tendsto_functional hw hAY (hwω _)).const_mul 2).sub ((hwω A).mul hY1)).congr' ?_)
      filter_upwards [hYR, hPR A hA, eventually_ge_atTop n₀] with N hN hN' hN0
      exact (hsign N hN0 _ hN _ hN').1.symm
    · refine tendsto_nhds_unique (tendsto_functional hw hQ' (hwω _)) (((hwω A).mul hY1).congr' ?_)
      filter_upwards [hYR, hPR A hA, eventually_ge_atTop n₀] with N hN hN' hN0
      exact (hsign N hN0 _ hN _ hN').2.symm
  -- on the core, for all `A`
  have h2 : ∀ B ∈ D, ∀ B', IsLimitPair τ K R B B' → ∀ A : S,
      ω (A * signDress τ j B B') = 2 * ω (A * B) - ω A * ω B ∧
        ω (signDress τ j B B' * A) = ω A * ω B := fun B hB B' hBB A => by
    have h3 : (fun A : S => ω (A * signDress τ j B B')) =
        fun A => 2 * ω (A * B) - ω A * ω B :=
      Continuous.ext_on hP (by fun_prop) (by fun_prop) fun A hA => (h1 B hB B' hBB A hA).1
    have h4 : (fun A : S => ω (signDress τ j B B' * A)) = fun A => ω A * ω B :=
      Continuous.ext_on hP (by fun_prop) (by fun_prop) fun A hA => (h1 B hB B' hBB A hA).2
    exact ⟨congrFun h3 A, congrFun h4 A⟩
  -- the core determines the generator
  have hδ : ∀ A ∈ D, IsLimitPair τ K R A (deriv (fun t => τ t A) 0) := fun A hA => by
    obtain ⟨B, hB⟩ := hpair A hA
    rwa [hB.1.deriv]
  obtain ⟨d, hdD, hd, hd'⟩ := invariant_core (fun t => (τ t).toAlgEquiv.toLinearMap)
    (fun t A => norm_flow_eq t A) hzero hadd hcont D hDd hinv (fun A => deriv (fun t => τ t A) 0)
    (fun A hA => (hδ A hA).1) hB
  have h3 := tendsto_signDress hcont hj hd hd'
  have hc := ω.continuous
  constructor
  · refine tendsto_nhds_unique ((hc.tendsto _).comp (h3.const_mul A))
      ((((((hc.tendsto _).comp (hd.const_mul A)).const_mul 2).sub
        (((hc.tendsto _).comp hd).const_mul (ω A)))).congr fun n => ?_)
    exact ((h2 _ (hdD n) _ (hδ _ (hdD n)) A).1).symm
  · refine tendsto_nhds_unique ((hc.tendsto _).comp (h3.mul_const A))
      ((((hc.tendsto _).comp hd).const_mul (ω A)).congr fun n => ?_)
    exact ((h2 _ (hdD n) _ (hδ _ (hdD n)) A).2).symm

end LaughlinFQHE.Plane
