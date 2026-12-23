/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Dynamics
public import LaughlinFQHE.Abstract.ListFlow
public import LaughlinFQHE.Plane.GapCore

/-!
# A gap inequality in finite volume passes to the limit

Finite systems with Hamiltonians `K_N` in matrix algebras `R_N`, states `w_N` with a gap inequality, and
a dense set of observables on which the evolutions and the generators converge. Then the limit state
is a gapped ground state of the limit dynamics.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped Topology
open Filter Abstract

variable {𝔅 : Type} [CStarAlgebra 𝔅]

/-- A curve in a closed subalgebra has its derivative there. -/
lemma hasDerivAt_subalgebra {S : StarSubalgebra ℂ 𝔅} (hS : IsClosed (S : Set 𝔅)) {f : ℝ → S} {e : 𝔅}
    {t : ℝ} (h : HasDerivAt (fun s => (f s : 𝔅)) e t) : ∃ d : S, (d : 𝔅) = e ∧ HasDerivAt f d t := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp h
  have h2 : ∀ s, slope (fun s => (f s : 𝔅)) t s = ((slope f t s : S) : 𝔅) := fun s => rfl
  have he : e ∈ S := hS.mem_of_tendsto h1 (Eventually.of_forall fun s => by
    rw [h2]
    exact (slope f t s).2)
  refine ⟨⟨e, he⟩, rfl, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  exact tendsto_subtype_rng.mpr h1

/-- Isometric evolutions that converge on a dense set converge. -/
lemma tendsto_evolve_of_dense {S : StarSubalgebra ℂ 𝔅} {K : ℕ → 𝔅} (hK : ∀ N, IsSelfAdjoint (K N))
    {t : ℝ} {g : S → S} (hg : ∀ A B, ‖(g A : 𝔅) - g B‖ ≤ ‖(A : 𝔅) - B‖) {P : Set S} (hP : Dense P)
    (h : ∀ X ∈ P, Tendsto (fun N => evolve (K N) t (X : 𝔅)) atTop (𝓝 (g X : 𝔅))) (A : S) :
    Tendsto (fun N => evolve (K N) t (A : 𝔅)) atTop (𝓝 (g A : 𝔅)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X, hX, hAX⟩ := Metric.dense_iff.mp hP A (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (h X hAX) (ε / 3) (by positivity)
  have h1 : ‖(A : 𝔅) - X‖ < ε / 3 := by
    have h2 := Metric.mem_ball.mp hX
    rw [dist_comm, dist_eq_norm] at h2
    exact h2
  refine ⟨N₀, fun N hN => ?_⟩
  have h2 := hN₀ N hN
  rw [dist_eq_norm] at h2 ⊢
  have h3 : ‖evolve (K N) t (A : 𝔅) - evolve (K N) t (X : 𝔅)‖ < ε / 3 := by
    rw [← evolve_sub, norm_evolve (hK N)]
    exact h1
  have h4 := hg X A
  rw [norm_sub_rev (X : 𝔅)] at h4
  calc ‖evolve (K N) t (A : 𝔅) - g A‖ = ‖(evolve (K N) t (A : 𝔅) - evolve (K N) t (X : 𝔅)) +
        (evolve (K N) t (X : 𝔅) - g X) + ((g X : 𝔅) - g A)‖ := by congr 1; abel
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

variable {S : StarSubalgebra ℂ 𝔅} [hS : IsClosed (S : Set 𝔅)] {ω : S →L[ℂ] ℂ}
  {τ : ℝ → S ≃⋆ₐ[ℂ] S} {K : ℕ → 𝔅} {R : ℕ → StarSubalgebra ℂ 𝔅}

/-- `B` is the derivative of `τ` at `A`, and `(A, B)` is the limit of pairs `(Y, i[K_N, Y])`, `Y ∈ R_N`. -/
def IsLimitPair (τ : ℝ → S ≃⋆ₐ[ℂ] S) (K : ℕ → 𝔅) (R : ℕ → StarSubalgebra ℂ 𝔅) (A B : S) : Prop :=
  HasDerivAt (fun t => τ t A) B 0 ∧ ∃ Y : ℕ → 𝔅, (∀ᶠ N in atTop, Y N ∈ R N) ∧
    Tendsto Y atTop (𝓝 (A : 𝔅)) ∧
    Tendsto (fun N => Complex.I • (K N * Y N - Y N * K N)) atTop (𝓝 (B : 𝔅))

private lemma IsLimitPair.add {A B A' B' : S} (h : IsLimitPair τ K R A B)
    (h' : IsLimitPair τ K R A' B') : IsLimitPair τ K R (A + A') (B + B') := by
  obtain ⟨h1, Y, h2, h3, h4⟩ := h
  obtain ⟨h1', Y', h2', h3', h4'⟩ := h'
  refine ⟨?_, fun N => Y N + Y' N, ?_, h3.add h3', ?_⟩
  · simp only [map_add]
    exact h1.add h1'
  · filter_upwards [h2, h2'] with N hN hN'
    exact add_mem hN hN'
  · refine (h4.add h4').congr fun N => ?_
    rw [← smul_add]
    congr 1
    noncomm_ring

private lemma IsLimitPair.smul {A B : S} (h : IsLimitPair τ K R A B) (c : ℂ) :
    IsLimitPair τ K R (c • A) (c • B) := by
  obtain ⟨h1, Y, h2, h3, h4⟩ := h
  refine ⟨?_, fun N => c • Y N, ?_, h3.const_smul c, ?_⟩
  · simp only [map_smul]
    exact h1.const_smul c
  · filter_upwards [h2] with N hN
    exact SMulMemClass.smul_mem c hN
  · refine (h4.const_smul c).congr fun N => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm]

/-- A dense invariant subspace of limits of pairs `(Y, i[K_N, Y])`, and convergence of the evolutions
on the whole algebra. -/
lemma exists_core (hzero : ∀ A, τ 0 A = A) (hadd : ∀ s t A, τ (s + t) A = τ s (τ t A))
    (hK : ∀ N, IsSelfAdjoint (K N)) (hR : ∀ N, IsClosed (R N : Set 𝔅)) (hKR : ∀ N, K N ∈ R N)
    {P : Set S} (hP : Dense P) (hPR : ∀ X ∈ P, ∀ᶠ N in atTop, (X : 𝔅) ∈ R N)
    (hev : ∀ X ∈ P, ∀ t, Tendsto (fun N => evolve (K N) t (X : 𝔅)) atTop (𝓝 (τ t X : 𝔅)))
    (hgen : ∀ X ∈ P, ∃ e : 𝔅, HasDerivAt (fun t => (τ t X : 𝔅)) e 0 ∧
      Tendsto (fun N => Complex.I • (K N * X - X * K N)) atTop (𝓝 e)) :
    ∃ D : Submodule ℂ S, Dense (D : Set S) ∧ (∀ t, ∀ A ∈ D, τ t A ∈ D) ∧
      (∀ A ∈ D, ∃ B, IsLimitPair τ K R A B) ∧
      ∀ (A : S) t, Tendsto (fun N => evolve (K N) t (A : 𝔅)) atTop (𝓝 (τ t A : 𝔅)) := by
  have hiso : ∀ t (A B : S), ‖(τ t A : 𝔅) - τ t B‖ ≤ ‖(A : 𝔅) - B‖ := fun t A B => by
    have h1 := StarAlgEquiv.norm_map (τ t) (A - B)
    rw [map_sub] at h1
    exact h1.le
  have hev' : ∀ (A : S) t, Tendsto (fun N => evolve (K N) t (A : 𝔅)) atTop (𝓝 (τ t A : 𝔅)) :=
    fun A t => tendsto_evolve_of_dense hK (hiso t) hP (fun X hX => hev X hX t) A
  -- the core
  let D : Submodule ℂ S := Submodule.span ℂ {A | ∃ s, ∃ X ∈ P, A = τ s X}
  have hPD : P ⊆ D := fun X hX => Submodule.subset_span ⟨0, X, hX, (hzero X).symm⟩
  have hinv : ∀ t, ∀ A ∈ D, τ t A ∈ D := fun t A hA => by
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨s, X, hX, rfl⟩ := hA
      exact Submodule.subset_span ⟨t + s, X, hX, (hadd t s X).symm⟩
    | zero => rw [map_zero]; exact D.zero_mem
    | add A B _ _ hA hB => rw [map_add]; exact D.add_mem hA hB
    | smul c A _ hA => rw [map_smul]; exact D.smul_mem c hA
  have hpair : ∀ A ∈ D, ∃ B, IsLimitPair τ K R A B := fun A hA => by
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨s, X, hX, rfl⟩ := hA
      obtain ⟨e, he, hlim⟩ := hgen X hX
      obtain ⟨d, rfl, hd⟩ := hasDerivAt_subalgebra hS he
      refine ⟨τ s d, ?_, fun N => evolve (K N) s (X : 𝔅), ?_, hev' X s, ?_⟩
      · have h1 : ∀ t, τ t (τ s X) = τ s (τ t X) := fun t => by
          rw [← hadd, ← hadd, add_comm]
        simp only [h1]
        let L : S →L[ℂ] S := ⟨(τ s).toAlgEquiv.toLinearMap, (StarAlgEquiv.isometry (τ s)).continuous⟩
        exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
      · filter_upwards [hPR X hX] with N hN
        exact evolve_mem (hR N) (hKR N) hN s
      · have h1 : ∀ N, Complex.I • (K N * evolve (K N) s (X : 𝔅) - evolve (K N) s (X : 𝔅) * K N) =
            evolve (K N) s (Complex.I • (K N * X - X * K N) - d) + evolve (K N) s (d : 𝔅) :=
          fun N => by rw [evolve_comm, ← evolve_smul, ← evolve_add_right, sub_add_cancel]
        have h2 : Tendsto (fun N => evolve (K N) s (Complex.I • (K N * X - X * K N) - d)) atTop
            (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          simp only [norm_evolve (hK _)]
          exact tendsto_iff_norm_sub_tendsto_zero.mp hlim
        simpa only [h1, zero_add] using h2.add (hev' d s)
    | zero =>
      refine ⟨0, by simpa using hasDerivAt_const (0 : ℝ) (0 : S), fun _ => 0,
        Eventually.of_forall fun N => zero_mem _, tendsto_const_nhds, by simp⟩
    | add A B _ _ hA hB =>
      obtain ⟨A', hA'⟩ := hA
      obtain ⟨B', hB'⟩ := hB
      exact ⟨A' + B', hA'.add hB'⟩
    | smul c A _ hA =>
      obtain ⟨A', hA'⟩ := hA
      exact ⟨c • A', hA'.smul c⟩
  exact ⟨D, hP.mono hPD, hinv, hpair, hev'⟩

/-- **A gap inequality in finite volume passes to the limit.** -/
theorem isGappedGround_of_finite (hω : IsState ω) (hzero : ∀ A, τ 0 A = A)
    (hadd : ∀ s t A, τ (s + t) A = τ s (τ t A)) (hcont : ∀ A, Continuous fun t => τ t A)
    (hK : ∀ N, IsSelfAdjoint (K N)) (hR : ∀ N, IsClosed (R N : Set 𝔅)) (hKR : ∀ N, K N ∈ R N)
    {w : ℕ → 𝔅 →L[ℂ] ℂ} {n₀ : ℕ} (hw : ∀ N, n₀ ≤ N → ∀ A, ‖w N A‖ ≤ ‖A‖)
    (hwω : ∀ A : S, Tendsto (fun N => w N A) atTop (𝓝 (ω A))) {P : Set S} (hP : Dense P)
    (hPR : ∀ X ∈ P, ∀ᶠ N in atTop, (X : 𝔅) ∈ R N)
    (hev : ∀ X ∈ P, ∀ t, Tendsto (fun N => evolve (K N) t (X : 𝔅)) atTop (𝓝 (τ t X : 𝔅)))
    (hgen : ∀ X ∈ P, ∃ e : 𝔅, HasDerivAt (fun t => (τ t X : 𝔅)) e 0 ∧
      Tendsto (fun N => Complex.I • (K N * X - X * K N)) atTop (𝓝 e)) {Δ : ℝ}
    (hform : ∀ N, n₀ ≤ N → ∀ Y ∈ R N, w N (K N * Y - Y * K N) = 0 ∧
      Δ * ((w N (star Y * Y)).re - ‖w N Y‖ ^ 2) ≤ (w N (star Y * (K N * Y - Y * K N))).re) :
    IsGappedGround ω τ Δ := by
  obtain ⟨D, hDd, hinv, hpair, -⟩ := exists_core hzero hadd hK hR hKR hP hPR hev hgen
  have hδ : ∀ A ∈ D, IsLimitPair τ K R A (deriv (fun t => τ t A) 0) := fun A hA => by
    obtain ⟨B, hB⟩ := hpair A hA
    rwa [hB.1.deriv]
  refine isGappedGround_of_core hω hzero hadd hcont D hDd hinv
    (δ := fun A => deriv (fun t => τ t A) 0) (fun A hA => (hδ A hA).1) (fun A hA => ?_) fun A hA => ?_
  · obtain ⟨-, Y, h1, h2, h3⟩ := hδ A hA
    refine tendsto_nhds_unique (tendsto_functional hw h3 (hwω _)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1, eventually_ge_atTop n₀] with N hN hN0
    rw [map_smul, (hform N hN0 _ hN).1, smul_zero]
  · obtain ⟨-, Y, h1, h2, h3⟩ := hδ A hA
    set B : S := deriv (fun t => τ t A) 0
    have h4 : Tendsto (fun N => w N (star (Y N) * Y N)) atTop (𝓝 (ω (star A * A))) :=
      tendsto_functional hw (h2.star.mul h2) (hwω (star A * A))
    have h5 : Tendsto (fun N => w N (Y N)) atTop (𝓝 (ω A)) := tendsto_functional hw h2 (hwω A)
    have h6 : Tendsto (fun N => w N (star (Y N) * (Complex.I • (K N * Y N - Y N * K N)))) atTop
        (𝓝 (ω (star A * B))) := tendsto_functional hw (h2.star.mul h3) (hwω (star A * B))
    have h7 := (((Complex.continuous_re.tendsto _).comp h4).sub (h5.norm.pow 2)).const_mul Δ
    have h8 := (Complex.continuous_re.tendsto _).comp (h6.const_mul (-Complex.I))
    refine le_of_tendsto_of_tendsto h7 h8 ?_
    filter_upwards [h1, eventually_ge_atTop n₀] with N hN hN0
    have h9 := (hform N hN0 _ hN).2
    simp only [Function.comp_apply]
    rwa [mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul]

end LaughlinFQHE.Plane
