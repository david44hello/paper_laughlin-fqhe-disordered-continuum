/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CleanLimitStep
public import LaughlinFQHE.Plane.Dynamics
public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Sphere.CarHom
public import LaughlinFQHE.Sphere.Incompressible

/-!
# The thermodynamic limit of the Laughlin states

From the cited comparison of two consecutive Laughlin states (`NorthernInput`) and the cited gap of
the clean spheres (`StabilityInput`): the Laughlin states converge on `A_LLL`, with rate `O(1/N)` on
rapidly local observables.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped ENNReal Topology Matrix
open Filter

section Aux

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}

-- Functionals of norm at most one that converge on elements close to `A` converge on `A`.
private lemma exists_limit_of_near {w : ℕ → 𝔅 →L[ℂ] ℂ} {n₀ : ℕ}
    (hw : ∀ n, n₀ ≤ n → ∀ X, ‖w n X‖ ≤ ‖X‖) {A : 𝔅}
    (h : ∀ ε : ℝ, 0 < ε → ∃ B, ‖A - B‖ < ε ∧ ∃ z, Tendsto (fun n => w n B) atTop (𝓝 z)) :
    ∃ z, Tendsto (fun n => w n A) atTop (𝓝 z) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨B, hB, z, hz⟩ := h (ε / 4) (by linarith)
  obtain ⟨n₁, hn₁⟩ := Metric.cauchySeq_iff'.mp hz.cauchySeq (ε / 4) (by linarith)
  have h1 : ∀ n, n₀ ≤ n → ‖w n A - w n B‖ < ε / 4 := fun n hn => by
    rw [← map_sub]
    exact (hw n hn _).trans_lt hB
  have h2 : ∀ n, n₁ ≤ n → ‖w n B - w n₁ B‖ < ε / 4 := fun n hn => by
    rw [← dist_eq_norm]
    exact hn₁ n hn
  refine ⟨max n₀ n₁, fun n hn => ?_⟩
  have h3 := h1 n ((le_max_left _ _).trans hn)
  have h4 := h1 _ (le_max_left n₀ n₁)
  have h5 := h2 n ((le_max_right _ _).trans hn)
  have h6 := h2 _ (le_max_right n₀ n₁)
  rw [dist_eq_norm]
  have e : w n A - w (max n₀ n₁) A = (w n A - w n B) + (w n B - w n₁ B) -
      (w (max n₀ n₁) B - w n₁ B) - (w (max n₀ n₁) A - w (max n₀ n₁) B) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans_lt ?_
  have h7 := norm_sub_le ((w n A - w n B) + (w n B - w n₁ B)) (w (max n₀ n₁) B - w n₁ B)
  have h8 := norm_add_le (w n A - w n B) (w n B - w n₁ B)
  linarith

-- The limit of functionals of norm at most one on `A_LLL` is a functional of norm at most one.
private lemma exists_limitCLM {w : ℕ → 𝔅 →L[ℂ] ℂ} {n₀ : ℕ}
    (hw : ∀ n, n₀ ≤ n → ∀ X, ‖w n X‖ ≤ ‖X‖)
    (h : ∀ A : F.lllAlgebra η, ∃ z, Tendsto (fun n => w n A) atTop (𝓝 z)) :
    ∃ ω : F.lllAlgebra η →L[ℂ] ℂ, (∀ A : F.lllAlgebra η,
      Tendsto (fun n => w n A) atTop (𝓝 (ω A))) ∧ ∀ A : F.lllAlgebra η, ‖ω A‖ ≤ ‖(A : 𝔅)‖ := by
  choose f hf using h
  have hb : ∀ A : F.lllAlgebra η, ‖f A‖ ≤ ‖(A : 𝔅)‖ := fun A =>
    le_of_tendsto (hf A).norm (eventually_atTop.mpr ⟨n₀, fun n hn => hw n hn A⟩)
  let L : F.lllAlgebra η →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun A B => tendsto_nhds_unique (hf (A + B))
        (((hf A).add (hf B)).congr fun n => (map_add (w n) (A : 𝔅) B).symm)
      map_smul' := fun c A => tendsto_nhds_unique (hf (c • A))
        (((hf A).const_smul c).congr fun n => (map_smul (w n) c (A : 𝔅)).symm) }
  exact ⟨L.mkContinuous 1 fun A => by rw [one_mul]; exact hb A, hf, hb⟩

-- The limit of states on `𝔅` is a state on `A_LLL`.
private lemma isState_of_tendsto {w : ℕ → 𝔅 →L[ℂ] ℂ} {n₀ : ℕ} (h1 : ∀ n, n₀ ≤ n → w n 1 = 1)
    (hp : ∀ n, n₀ ≤ n → ∀ A, 0 ≤ (w n (star A * A)).re ∧ (w n (star A * A)).im = 0)
    {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (h : ∀ A : F.lllAlgebra η, Tendsto (fun n => w n A) atTop (𝓝 (ω A))) : IsState ω := by
  refine ⟨?_, fun A => ⟨?_, ?_⟩⟩
  · exact tendsto_nhds_unique (h 1) (tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨n₀, fun n hn => (h1 n hn).symm⟩))
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (h (star A * A)))
      (eventually_atTop.mpr ⟨n₀, fun n hn => (hp n hn A).1⟩)
  · exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (h (star A * A)))
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn => (hp n hn A).2.symm⟩))

-- A bound by the real value of the seminorm gives the bound in `[0, ∞]`.
private lemma enorm_le_of_real {A : 𝔅} {D₀ t : ℝ} {z : ℂ} (ht : 0 ≤ t)
    (hA : F.locNorm 0 D₀ A < ⊤) (hz : ‖z‖ ≤ 2 * ‖A‖)
    (h : ∀ M, 0 < M → F.locNorm 0 D₀ A ≤ ENNReal.ofReal M → ‖z‖ ≤ t * M) :
    ‖z‖ₑ ≤ ENNReal.ofReal t * F.locNorm 0 D₀ A := by
  rcases eq_or_ne (F.locNorm 0 D₀ A) 0 with h0 | h0
  · have h1 : ‖A‖ₑ ≤ 0 := by rw [← h0]; exact le_self_add
    have h2 : ‖A‖ = 0 := by rw [enorm_eq_zero.mp (nonpos_iff_eq_zero.mp h1), norm_zero]
    have h3 : z = 0 := norm_le_zero_iff.mp (by linarith)
    rw [h3, enorm_zero]
    exact zero_le
  · have h1 := ENNReal.ofReal_toReal hA.ne
    have h2 := h _ (ENNReal.toReal_pos h0 hA.ne) h1.ge
    rw [← h1, ← ENNReal.ofReal_mul ht, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h2

-- A family of ground states: convergence with rate on observables with a finite seminorm.
private lemma exists_limit_rate (hη : IsCutoff η) {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ}
    (hN : F.NorthernInput η NZero cExp bExp C Crem) {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1)
    {Ωs : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N)}
    (hΩs : ∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
      (1 / 25) (Ωs N)) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (A : 𝔅) (M : ℝ), 0 < M →
        F.locNorm 0 (rateOrder bExp cExp) A ≤ ENNReal.ofReal M →
          ∃ z, Tendsto (fun N => F.sphereCLM η (Ωs N) A) atTop (𝓝 z) ∧
            ∀ N, max NStar NZero ≤ N → ‖F.sphereCLM η (Ωs N) A - z‖ ≤ 2 * (K₀ * M) / N := by
  have hC : 0 ≤ C := by linarith [hN.three_le_C]
  have hK : 0 ≤ rateConst bExp cExp C (2 * ((C + |Crem 2|) / 9)) := by
    rw [rateConst]
    positivity
  refine ⟨_, hK, fun A M hM hA => exists_limit_of_step (by positivity)
    (by have := hS.two_le_NStar; omega) fun N h => ?_⟩
  have h1 := (le_max_left _ _).trans h
  exact F.step_rapid hη hN hS h1 ((le_max_right _ _).trans h) (hΩs N h1)
    (hΩs (N + 1) (h1.trans N.le_succ)) hM hA

-- The bound for all `N`, from the rate for large `N` and the trivial bound for the others.
private lemma rate_all {A : 𝔅} {D₀ K₀ M : ℝ} (hK₀ : 0 ≤ K₀) (hM : 0 < M)
    (hA : F.locNorm 0 D₀ A ≤ ENNReal.ofReal M) {n₀ N : ℕ} (hN0 : (0 : ℝ) < N) {z : ℂ}
    (h1 : ‖z‖ ≤ 2 * ‖A‖) (h2 : n₀ ≤ N → ‖z‖ ≤ 2 * (K₀ * M) / N) :
    ‖z‖ ≤ (2 * K₀ + 2 * n₀) / N * M := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
  rcases le_or_gt n₀ N with h | h
  · have h4 := (le_div_iff₀ hN0).mp (h2 h)
    have h5 : 0 ≤ 2 * (n₀ : ℝ) * M := by positivity
    linarith
  · have h3 : ‖A‖ ≤ M := by
      have h4 : ‖A‖ₑ ≤ ENNReal.ofReal M := le_self_add.trans hA
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM.le] at h4
    have h5 : (N : ℝ) ≤ n₀ := by exact_mod_cast h.le
    have h6 : ‖z‖ * N ≤ 2 * M * n₀ :=
      mul_le_mul (h1.trans (by linarith)) h5 hN0.le (by positivity)
    have h7 : 0 ≤ 2 * K₀ * M := by positivity
    linarith

end Aux

/-- The limit state `ω₀` with its rate and its gauge invariance. -/
theorem exists_cleanLimit {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}
    (hη : IsCutoff η) {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ}
    (hN : F.NorthernInput η NZero cExp bExp C Crem) {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) :
    ∃ ω₀ : F.lllAlgebra η →L[ℂ] ℂ, IsState ω₀ ∧
      (∀ N, NStar ≤ N → ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N),
        Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω) ∧
      (∀ Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N),
        (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
          (1 / 25) (Ω N)) →
        ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω₀ A))) ∧
      (∃ (K : ℝ) (D₀ : ℝ), 0 < K ∧ 0 < D₀ ∧ ∀ N, NStar ≤ N →
        ∀ Ω : Sphere.FockVec (Sphere.laughlinFlux N),
          Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω →
          ∀ A : F.lllAlgebra η, F.IsRapid η A →
            ‖F.sphereState η Ω A - ω₀ A‖ₑ ≤ ENNReal.ofReal (K / N) * F.locNorm 0 D₀ A) ∧
      ∀ θ : ℝ, ∀ A B : F.lllAlgebra η, (B : 𝔅) = F.gauge θ A → ω₀ B = ω₀ A := by
  have hex : ∀ N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω := fun N => by
    by_cases h : NStar ≤ N
    · exact (exists_cleanGround hS h).imp fun _ hΩ _ => hΩ
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Ωs hΩs using hex
  set w : ℕ → 𝔅 →L[ℂ] ℂ := fun N => F.sphereCLM η (Ωs N) with hw
  have hwn : ∀ N, NStar ≤ N → ∀ X, ‖w N X‖ ≤ ‖X‖ := fun N h => F.norm_sphereCLM_le hη (hΩs N h).1
  obtain ⟨K₀, hK₀, hrate⟩ := F.exists_limit_rate hη hN hS hΩs
  set D₀ := rateOrder bExp cExp with hD₀
  have hD₀p : 0 < D₀ := lt_of_lt_of_le (by linarith [hN.cExp_nonneg]) (le_max_left _ _)
  have hlim : ∀ A : F.lllAlgebra η, ∃ z, Tendsto (fun N => w N A) atTop (𝓝 z) := fun A =>
    exists_limit_of_near hwn fun ε hε => by
      obtain ⟨B, hB, hAB⟩ := F.exists_rapid_near hη A.2 hε
      have hfin := hB.2 D₀ hD₀p
      obtain ⟨z, hz, -⟩ := hrate B ((F.locNorm 0 D₀ B).toReal + 1) (by positivity)
        ((ENNReal.ofReal_toReal hfin.ne).ge.trans (ENNReal.ofReal_le_ofReal (by linarith)))
      exact ⟨B, hAB, z, hz⟩
  obtain ⟨ω₀, hω, hωn⟩ := F.exists_limitCLM hwn hlim
  refine ⟨ω₀, F.isState_of_tendsto
    (fun N h => (F.sphereState_isState hη (Ωs N) (hΩs N h).1).1)
    (fun N h => (F.sphereState_isState hη (Ωs N) (hΩs N h).1).2) hω,
    fun N h => ⟨Ωs N, hΩs N h⟩, fun Ω hΩ A => ?_, ?_, fun θ A B hAB => ?_⟩
  · exact (hω A).congr' (eventually_atTop.mpr ⟨NStar, fun N h =>
      F.sphereCLM_ground (hΩ N h) (hΩs N h) (A : 𝔅)⟩)
  · have hn : (0 : ℝ) < (max NStar NZero : ℕ) := by
      exact_mod_cast (by have := hS.two_le_NStar; omega : 0 < max NStar NZero)
    refine ⟨2 * K₀ + 2 * (max NStar NZero : ℕ), D₀, by positivity, hD₀p, fun N h Ω hΩ A hA => ?_⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by have := hS.two_le_NStar; omega : 0 < N)
    have e : F.sphereState η Ω A = w N A := F.sphereCLM_ground (hΩs N h) hΩ (A : 𝔅)
    have h1 : ‖w N A - ω₀ A‖ ≤ 2 * ‖(A : 𝔅)‖ := by
      linarith [norm_sub_le (w N A) (ω₀ A), hwn N h A, hωn A]
    rw [e]
    refine F.enorm_le_of_real (by positivity) (hA.2 D₀ hD₀p) h1 fun M hM hAM =>
      F.rate_all hK₀ hM hAM hN0 h1 fun h2 => ?_
    obtain ⟨z, hz, h3⟩ := hrate A M hM hAM
    rw [← tendsto_nhds_unique hz (hω A)]
    exact h3 N h2
  · refine tendsto_nhds_unique (hω B) ((hω A).congr' (eventually_atTop.mpr ⟨NStar, fun N h => ?_⟩))
    change w N A = w N B
    rw [hAB]
    exact (F.sphereCLM_gauge hη θ (hΩs N h).2.1 (F.lllAlgebra_le_allSlots hη A.2)).symm

end LaughlinFQHE.Plane.SlotFermions
