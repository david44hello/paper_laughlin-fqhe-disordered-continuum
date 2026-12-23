/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FlowLimit
public import LaughlinFQHE.Plane.CleanLimitState
public import LaughlinFQHE.Plane.SpectralFlow
public import LaughlinFQHE.Plane.SphereApproximant
public import LaughlinFQHE.Defs.Model

/-!
# The spectral flow of the disordered plane

For every filter, every coupling `|λ| ≤ 1` and every disorder potential there is an automorphism `α` of
`A_LLL`, the strong limit of the spectral flows of the spheres. It commutes with the gauge action and
keeps localized observables around every point, with constants that do not depend on `λ`, the
potential and the point.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

/-- A norm-continuous generator has only one propagator. -/
lemma IsPropagator.unique {𝔅 : Type*} [CStarAlgebra 𝔅] {K W V : ℝ → 𝔅} (hK : ∀ s, IsSelfAdjoint (K s))
    (hW : IsPropagator K W) (hV : IsPropagator K V) (s : ℝ) : W s = V s := by
  have h1 : ∀ r, HasDerivAt (fun r => W r * star (V r)) 0 r := fun r => by
    refine ((hW.deriv r).mul (hV.hasDerivAt_star hK r)).congr_deriv ?_
    simp only [smul_mul_assoc, mul_smul_comm, mul_neg, mul_assoc]
    abel
  have h2 := is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv) s 0
  simp only [hW.zero, hV.zero, star_one, mul_one] at h2
  calc W s = W s * star (V s) * V s := by rw [mul_assoc, hV.star_mul_self, mul_one]
    _ = V s := by rw [h2, one_mul]

end LaughlinFQHE.Abstract

namespace LaughlinFQHE.Plane.SlotFermions

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract

variable {η : ℝ → ℝ} {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) (hη : IsCutoff η)

/-! ## 1. Gauge invariance on the spheres -/

section Gauge

variable {q : ℕ} {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (θ : ℝ)

lemma gauge_star_mul_self {X : 𝔅} {c : ℂ} (hc : conj c * c = 1) (h : F.gauge θ X = c • X) :
    F.gauge θ (star X * X) = star X * X := by
  rw [map_mul, map_star, h, star_smul, smul_mul_smul_comm, Complex.star_def, hc, one_smul]

lemma phase_mul (θ : ℝ) :
    conj (Complex.exp (-(θ : ℂ) * Complex.I)) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

include hη in
lemma gauge_sphereField (hρ : F.IsEmbedding η ρ) (u : ℕ → ℂ) : F.gauge θ (F.sphereField η q u) =
    Complex.exp (-(θ : ℂ) * Complex.I) • F.sphereField η q u := by
  rw [← F.embedding_fieldOp hη hρ, Sphere.fieldOp, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, hρ j, F.gauge_field hη (isLLL_fockBargmann _), smul_comm]

include hη in
lemma gauge_sphereEnergy (hρ : F.IsEmbedding η ρ) (s : ℝ) (φ : ℂ → ℝ) (z : ℂ) :
    F.gauge θ (F.sphereEnergy η q s φ z) = F.sphereEnergy η q s φ z := by
  have h1 := F.gauge_sphereField hη θ hρ
  have h2 : F.gauge θ (F.sphereField η q (Sphere.excitedVec q z) *
      F.sphereField η q (Sphere.coherentVec q z)) =
      (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) •
        (F.sphereField η q (Sphere.excitedVec q z) * F.sphereField η q (Sphere.coherentVec q z)) := by
    rw [map_mul, h1, h1, smul_mul_smul_comm]
  have h3 := phase_mul θ
  rw [sphereEnergy, map_add, map_smul, map_smul, F.gauge_star_mul_self θ h3 (h1 _),
    F.gauge_star_mul_self θ ?_ h2]
  rw [map_mul]
  linear_combination (conj (Complex.exp (-(θ : ℂ) * Complex.I)) *
    Complex.exp (-(θ : ℂ) * Complex.I) + 1) * h3

include hη in
lemma gauge_perturbed (hq : 1 ≤ q) (hρ : F.IsEmbedding η ρ) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)
    (s : ℝ) : F.gauge θ (ρ (Sphere.perturbed q s φ)) = ρ (Sphere.perturbed q s φ) := by
  obtain ⟨hint, heq⟩ := F.embedding_perturbed hη hq hρ hφ s
  have h1 := (F.gaugeCLM θ).integral_comp_comm hint
  simp only [gaugeCLM_apply, F.gauge_sphereEnergy hη θ hρ] at h1
  rw [heq]
  exact h1.symm

/-- The filtered generator of gauge-invariant operators is gauge invariant. -/
lemma gauge_filt {H : ℕ → ℝ → 𝔅} {P : ℕ → ℝ → 𝔅} {W : ℝ → ℝ} (hW : HasMoments W) {s : ℝ}
    (hs : IsSelfAdjoint (H q s)) (hH : F.gauge θ (H q s) = H q s) (hP : F.gauge θ (P q s) = P q s) :
    F.gauge θ (Approximant.filt H P W q s) = Approximant.filt H P W q s := by
  have h0 : Integrable fun t => W t • evolve (H q s) t (P q s) :=
    hW.integrable_smul (Approximant.continuous_evolve _ _) fun t => (norm_evolve hs t _).le
  have h1 := (F.gaugeCLM θ).integral_comp_comm h0
  have h2 : ∀ t, F.gaugeCLM θ (W t • evolve (H q s) t (P q s)) = W t • evolve (H q s) t (P q s) :=
    fun t => by
      rw [← Complex.coe_smul, map_smul, gaugeCLM_apply, F.gauge_evolve hH, hP]
  simp only [h2] at h1
  rw [Approximant.filt]
  exact h1.symm

/-- The propagator of a gauge-invariant generator is gauge invariant. -/
lemma gauge_propagator {K W : ℝ → 𝔅} (hK : ∀ s, IsSelfAdjoint (K s)) (hW : IsPropagator K W)
    (h : ∀ s, F.gauge θ (K s) = K s) (s : ℝ) : F.gauge θ (W s) = W s := by
  refine IsPropagator.unique hK (W := fun s => F.gauge θ (W s)) ⟨?_, fun s => ?_, fun s => ?_⟩ hW s
  · rw [hW.zero, map_one]
  · exact Unitary.map_mem (F.gauge θ) (hW.unit s)
  · have h1 := ((F.gaugeCLM θ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hW.deriv s)
    refine h1.congr_deriv ?_
    change F.gaugeCLM θ (Complex.I • (W s * K s)) = _
    rw [map_smul, gaugeCLM_apply, map_mul, h]

end Gauge

/-! ## 2. The flow on `A_LLL` -/

/-- The constant in the locality of the flow. It depends on the filter and the order only. -/
noncomputable def flowConst (W : ℝ → ℝ) (D : ℕ) : ℝ :=
  TimeSystem.pieceGrowth (F.roof hη) W D

/-- **The spectral flow of the disordered plane,** the limit of the spectral flows of the spheres. -/
theorem exists_flow_family {Δ : ℝ} {Fil W : ℝ → ℝ} (hW : IsFilter Δ Fil W) {φ : ℂ → ℝ}
    (hφ : Sphere.IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ 1) :
    ∃ α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η, F.IsFlowLimit η W lam φ α ∧
      (∀ (D : ℕ) (p : ℂ) (C : ℝ) (A : F.lllAlgebra η), (F.roof hη).LocBd p D C (A : 𝔅) →
        (F.roof hη).LocBd p D (F.flowConst hη W D * C) (α A : 𝔅) ∧
        (F.roof hη).LocBd p D (F.flowConst hη W D * C) (α.symm A : 𝔅)) ∧
      (∀ φs : ℕ → ℂ → ℝ, (∀ q, Sphere.IsDisorder (φs q)) →
        (∀ z, Tendsto (fun q => φs q z) atTop (𝓝 (φ z))) →
        ∀ ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅, (∀ q, F.IsEmbedding η (ρ q)) →
        ∀ U : (q : ℕ) → ℝ → Sphere.FockOp q, (∀ q, IsSphereFlow q (φs q) W (U q)) →
          ∀ A : F.lllAlgebra η, Tendsto (fun q => star (ρ q (U q lam)) * A * ρ q (U q lam)) atTop
            (𝓝 (α A : 𝔅))) ∧
      ∀ (p : ℂ) (δ : ℝ), 0 ≤ δ → (∀ (K : ℝ) (B : 𝔅), (F.roof hη).LocBd p 4 K B →
        ‖((F.planeCoeffs hη hφ).pot.slice 0).der B‖ ≤ δ * K) →
        ∀ (C : ℝ) (A : F.lllAlgebra η), (F.roof hη).LocBd p 4 C (A : 𝔅) →
          ‖(α A : 𝔅) - A‖ ≤ δ * ((F.roof hη).growthConst 4 * C) * wMoment W 7 := by
  have hm : HasMoments W := hW.moments
  set S := (F.planeCoeffs hη hφ).sys with hSdef
  set V := (F.planeCoeffs hη hφ).pot with hVdef
  have hS : S.IsLip := (F.planeCoeffs hη hφ).sys_isLip
  have hV : V.IsLip := (F.planeCoeffs hη hφ).pot_isLip
  set T := TimeSystem.filtered V hm hS hV with hT
  choose Wp hWp0 hWpu hWpd hWpm using fun J =>
    exists_propagator (T.continuous_gen J) (T.gen_selfAdjoint J)
  have hWp : ∀ J, IsPropagator (T.gen J) (Wp J) := fun J => ⟨hWp0 J, hWpu J, hWpd J⟩
  -- the flows of the spheres converge, also for potentials that vary
  have key : ∀ φs : ℕ → ℂ → ℝ, (∀ q, Sphere.IsDisorder (φs q)) →
      (∀ z, Tendsto (fun q => φs q z) atTop (𝓝 (φ z))) →
      ∀ ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅, (∀ q, F.IsEmbedding η (ρ q)) →
      ∀ U : (q : ℕ) → ℝ → Sphere.FockOp q, (∀ q, IsSphereFlow q (φs q) W (U q)) →
        ∀ A ∈ (F.roof hη).quasi, Tendsto (fun q => star (ρ q (U q lam)) * A * ρ q (U q lam)) atTop
          (𝓝 (conjLim atTop (fun J => Wp J lam) A)) := fun φs hφs hφl ρ hρ U hU A hA => by
    have happ := F.approximant_family hη hφ hφs hφl hρ
    set H : ℕ → ℝ → 𝔅 := fun q s => ρ q (Sphere.perturbed q s (φs q)) with hH
    set P : ℕ → ℝ → 𝔅 := fun q _ => ρ q (Sphere.secondQuant q (Sphere.toeplitz q (φs q))) with hP
    have hfilt : ∀ q, Approximant.filt H P W q = fun s => ρ q (quasiGen q (φs q) W s) := fun q =>
      funext fun s => (embedding_quasiGen (ρ q) (φs q) hW s).symm
    have hflow := fun q => embedding_flow (ρ q) hW (hU q)
    have h1 := happ.tendsto_dress (w := fun q s => star (ρ q (U q s))) hm hS hV
      (fun q => by rw [hfilt]; exact (hflow q).1) (fun q s => by rw [hfilt]; exact (hflow q).2.1 s)
      (fun q => by rw [hfilt]; exact (hflow q).2.2) hWp hlam hA
    simpa only [star_star] using h1
  choose ρ hρ hρm using fun q => F.exists_embedding hη q
  choose U hU hU' using fun q => exists_sphereFlow q (φ := φ) hW
  have happ := F.approximant hη hφ hρ
  set H : ℕ → ℝ → 𝔅 := fun q s => ρ q (Sphere.perturbed q s φ) with hH
  set P : ℕ → ℝ → 𝔅 := fun q _ => ρ q (Sphere.secondQuant q (Sphere.toeplitz q φ)) with hP
  have hfilt : ∀ q, Approximant.filt H P W q = fun s => ρ q (quasiGen q φ W s) := fun q =>
    funext fun s => (embedding_quasiGen (ρ q) φ hW s).symm
  have hflow := fun q => embedding_flow (ρ q) hW (hU q)
  have hG : ∀ q, Continuous (Approximant.filt H P W q) := fun q => by
    rw [hfilt]
    exact (hflow q).1
  have hGs : ∀ q s, IsSelfAdjoint (Approximant.filt H P W q s) := fun q s => by
    rw [hfilt]
    exact (hflow q).2.1 s
  set w : ℕ → ℝ → 𝔅 := fun q s => star (ρ q (U q s)) with hwdef
  have hw : ∀ q, IsPropagator (Approximant.filt H P W q) (w q) := fun q => by
    rw [hfilt]
    exact (hflow q).2.2
  have hlimq : ∀ A ∈ (F.roof hη).quasi, Tendsto (fun q => w q lam * A * star (w q lam)) atTop
      (𝓝 (conjLim atTop (fun J => Wp J lam) A)) := fun A hA =>
    happ.tendsto_dress hm hS hV hG hGs hw hWp hlam hA
  obtain ⟨⟨hc1, hc2⟩, hbd⟩ := TimeSystem.filtered_conjConverges hm hS hV hWp hlam
  have hlll : F.lllAlgebra η ≤ (F.roof hη).quasi := F.lll_le_quasi hη hlam hφ
  have hwm : ∀ q, w q lam ∈ F.lllAlgebra η := fun q => star_mem (hρm q _)
  have hclosed : IsClosed (F.lllAlgebra η : Set 𝔅) := isClosed_lllAlgebra F η
  have hinv : ∀ A ∈ F.lllAlgebra η, conjLim atTop (fun J => Wp J lam) A ∈ F.lllAlgebra η :=
    fun A hA => hclosed.mem_of_tendsto (hlimq A (hlll hA)) (Eventually.of_forall fun q =>
      mul_mem (mul_mem (hwm q) hA) (star_mem (hwm q)))
  have hinv' : ∀ A ∈ F.lllAlgebra η,
      conjLim atTop (fun J => star (Wp J lam)) A ∈ F.lllAlgebra η := fun A hA => by
    set B := conjLim atTop (fun J => star (Wp J lam)) A with hB
    have hBq : B ∈ (F.roof hη).quasi := hc2.mem (hlll hA)
    have hBA : conjLim atTop (fun J => Wp J lam) B = A := by
      have h2 : ConjConverges atTop (fun J => star (star (Wp J lam))) (F.roof hη).quasi := by
        simp only [star_star]
        exact hc1
      have h3 := hc2.left_inv h2 (hlll hA)
      simpa only [star_star] using h3
    have h1 := hlimq B hBq
    rw [hBA] at h1
    have h2 : Tendsto (fun q => star (w q lam) * A * w q lam) atTop (𝓝 B) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        ((tendsto_iff_norm_sub_tendsto_zero.mp h1).congr fun q => ?_)
      have h3 : w q lam * B * star (w q lam) - A =
          -(w q lam * (star (w q lam) * A * w q lam - B) * star (w q lam)) := by
        have h4 : w q lam * (star (w q lam) * A * w q lam) * star (w q lam) = A := by
          calc _ = (w q lam * star (w q lam)) * A * (w q lam * star (w q lam)) := by
                simp only [mul_assoc]
            _ = A := by rw [(hw q).mul_star_self, one_mul, mul_one]
        rw [mul_sub, sub_mul, h4, neg_sub]
      rw [h3, norm_neg, (hw q).norm_dress]
    exact hclosed.mem_of_tendsto h2 (Eventually.of_forall fun q =>
      mul_mem (mul_mem (star_mem (hwm q)) hA) (hwm q))
  set α := hc1.equiv hc2 (F.lllAlgebra η) hlll hinv hinv' with hα
  have hα1 : ∀ A : F.lllAlgebra η, (α A : 𝔅) = conjLim atTop (fun J => Wp J lam) A := fun _ => rfl
  have hα2 : ∀ A : F.lllAlgebra η, (α.symm A : 𝔅) = conjLim atTop (fun J => star (Wp J lam)) A :=
    fun _ => rfl
  have hloc : ∀ (D : ℕ) (p : ℂ) (C : ℝ) (A : F.lllAlgebra η), (F.roof hη).LocBd p D C (A : 𝔅) →
      (F.roof hη).LocBd p D (F.flowConst hη W D * C) (α A : 𝔅) ∧
      (F.roof hη).LocBd p D (F.flowConst hη W D * C) (α.symm A : 𝔅) := by
    intro D p C A hA
    have h1 := fun J => hbd J D p C A hA
    have h2 := LatticeSystem.LocBd.of_tendsto (fun J => (h1 J).1) (hc1.tendsto (hlll A.2))
    have h3 : Tendsto (fun J => star (Wp J lam) * A * Wp J lam) atTop
        (𝓝 (conjLim atTop (fun J => star (Wp J lam)) A)) := by
      simpa only [star_star] using hc2.tendsto (hlll A.2)
    exact ⟨h2, LatticeSystem.LocBd.of_tendsto (fun J => (h1 J).2) h3⟩
  have hflux : Tendsto Sphere.laughlinFlux atTop atTop :=
    tendsto_atTop_mono (fun N => by unfold Sphere.laughlinFlux; omega) (tendsto_sub_atTop_nat 1)
  have hfar : ∀ (p : ℂ) (δ : ℝ), 0 ≤ δ → (∀ (K : ℝ) (B : 𝔅), (F.roof hη).LocBd p 4 K B →
      ‖(V.slice 0).der B‖ ≤ δ * K) → ∀ (C : ℝ) (A : F.lllAlgebra η), (F.roof hη).LocBd p 4 C (A : 𝔅) →
        ‖(α A : 𝔅) - A‖ ≤ δ * ((F.roof hη).growthConst 4 * C) * wMoment W 7 :=
    fun p δ hδ hd C A hA => TimeSystem.norm_conjLim_sub_le hm hS hV hWp hlam hδ (fun _ _ => hd) hA
  refine ⟨α, ⟨⟨fun N => U (Sphere.laughlinFlux N), fun N => ρ (Sphere.laughlinFlux N),
    fun N => hU _, fun N => hρ _, fun A => ?_⟩, fun θ A B hAB => ?_, fun A hA => ?_⟩, hloc,
    fun φs hφs hφl ρ hρ U hU A => key φs hφs hφl ρ hρ U hU A (hlll A.2), hfar⟩
  · have h1 := tendsto_iff_norm_sub_tendsto_zero.mp ((hlimq A (hlll A.2)).comp hflux)
    simpa only [hwdef, Function.comp_def, star_star, hα1] using h1
  · rw [hα1, hα1]
    have h1 := hlimq B (hlll B.2)
    have h2 := ((F.gaugeCLM θ).continuous.tendsto _).comp (hlimq A (hlll A.2))
    refine tendsto_nhds_unique h1 (h2.congr' ((eventually_ge_atTop 1).mono fun q hq => ?_))
    have h3 : F.gauge θ (w q lam) = w q lam :=
      F.gauge_propagator θ (hGs q) (hw q) (fun s => F.gauge_filt θ hm
        (happ.H_selfAdjoint q s) (F.gauge_perturbed hη θ hq (hρ q) hφ s) (by
          rw [hP]
          simp only
          rw [perturbed_one_sub_zero, map_sub, map_sub, F.gauge_perturbed hη θ hq (hρ q) hφ,
            F.gauge_perturbed hη θ hq (hρ q) hφ])) lam
    simp only [Function.comp_apply, gaugeCLM_apply]
    rw [map_mul, map_mul, map_star (F.gauge θ) (w q lam), h3, hAB]
  · have h1 := (F.isRapid_iff hη hlam hφ).mp hA
    refine ⟨(F.isRapid_iff hη hlam hφ).mpr ⟨(α A).2, fun D => ?_⟩,
      (F.isRapid_iff hη hlam hφ).mpr ⟨(α.symm A).2, fun D => ?_⟩⟩
    all_goals obtain ⟨C, hC⟩ := h1.2 D
    all_goals have h2 := hloc D 0 C A ⟨hC.pos, hC.norm_le, hC.far_le⟩
    · exact ⟨_, h2.1.pos, h2.1.norm_le, h2.1.far_le⟩
    · exact ⟨_, h2.2.pos, h2.2.norm_le, h2.2.far_le⟩

/-- The spectral flow of the disordered plane. -/
theorem exists_flow {Δ : ℝ} {Fil W : ℝ → ℝ} (hW : IsFilter Δ Fil W) {φ : ℂ → ℝ}
    (hφ : Sphere.IsDisorder φ) {lam : ℝ} (hlam : |lam| ≤ 1) :
    ∃ α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η, F.IsFlowLimit η W lam φ α ∧
      ∀ (D : ℕ) (p : ℂ) (C : ℝ) (A : F.lllAlgebra η), (F.roof hη).LocBd p D C (A : 𝔅) →
        (F.roof hη).LocBd p D (F.flowConst hη W D * C) (α A : 𝔅) ∧
        (F.roof hη).LocBd p D (F.flowConst hη W D * C) (α.symm A : 𝔅) := by
  obtain ⟨α, h1, h2, _⟩ := F.exists_flow_family hη hW hφ hlam
  exact ⟨α, h1, h2⟩

end LaughlinFQHE.Plane.SlotFermions
