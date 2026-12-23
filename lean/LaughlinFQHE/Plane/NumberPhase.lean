/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Embedding
public import LaughlinFQHE.Plane.SphereApproximant

/-!
# The gauge action on the operators of the spheres

The gauge automorphism is the evolution of the number operator, the neutral elements are the images
of number-preserving matrices, and they are dense in the neutral algebra.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Matrix Topology
open MeasureTheory Filter Abstract

variable {q : ℕ}

/-! ## 1. Commuting generators -/

section Commuting

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-- The evolution of a sum of two commuting generators. -/
lemma evolve_add_of_commute {M N : 𝔅} (h : Commute M N) (r t : ℝ) (A : 𝔅) :
    evolve (M + r • N) t A = evolve M t (evolve N (r * t) A) := by
  letI : NormedAlgebra ℚ 𝔅 := NormedAlgebra.restrictScalars ℚ ℝ 𝔅
  have h1 : ∀ s u : ℝ, Commute (s • (Complex.I • M)) (u • (Complex.I • N)) := fun s u =>
    (((h.smul_left _).smul_right _).smul_left _).smul_right _
  have h2 : ∀ s : ℝ, expI (M + r • N) s = expI M s * expI N (r * s) := fun s => by
    rw [expI, expI, expI, ← NormedSpace.exp_add_of_commute (h1 _ _)]
    congr 1
    rw [smul_add, smul_add, smul_comm Complex.I r N, smul_smul, mul_comm s r]
  have h3 : expI M (-t) * expI N (r * -t) = expI N (r * -t) * expI M (-t) :=
    ((h1 _ _).exp).eq
  rw [evolve, evolve, evolve, h2, h2, h3, mul_neg]
  noncomm_ring

end Commuting

/-! ## 2. The number operator generates the gauge action -/

/-- `e^{iθ𝒩}`. -/
noncomputable def phaseOp (q : ℕ) (θ : ℝ) : Sphere.FockOp q :=
  Matrix.diagonal fun S => Complex.exp ((θ : ℂ) * (Complex.I * (S.card : ℂ)))

lemma phaseOp_conj_apply (θ : ℝ) (M : Sphere.FockOp q) (S T : Sphere.Occ q) :
    (phaseOp q θ * M * phaseOp q (-θ)) S T =
      Complex.exp ((((S.card : ℤ) - T.card : ℤ) : ℂ) * Complex.I * θ) * M S T := by
  rw [phaseOp, phaseOp, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

open scoped Matrix.Norms.Operator in
lemma expI_number {𝔅 : Type} [CStarAlgebra 𝔅] (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) (θ : ℝ) :
    expI (ρ (Sphere.number q)) θ = ρ (phaseOp q θ) := by
  have h : θ • (Complex.I • ρ (Sphere.number q)) =
      ρ (Matrix.diagonal fun S : Sphere.Occ q => (θ : ℂ) * (Complex.I * (S.card : ℂ))) := by
    rw [← Complex.coe_smul, ← map_smul, ← map_smul, Sphere.number, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_smul]
    rfl
  rw [expI, h, ← map_matrix_exp, Matrix.exp_diagonal, phaseOp]
  congr 2
  ext S
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The matrix `M` with the entries between different particle numbers removed. -/
def neutralMatrix (M : Sphere.FockOp q) : Sphere.FockOp q :=
  fun S T => if S.card = T.card then M S T else 0

lemma shifts_neutralMatrix (M : Sphere.FockOp q) : Sphere.Shifts 0 (neutralMatrix M) :=
  fun S T h => by
    by_contra h1
    exact h (ite_eq_right h1)

/-- The number-preserving matrices. -/
def shiftAlgebra (q : ℕ) : StarSubalgebra ℂ (Sphere.FockOp q) where
  carrier := {M | Sphere.Shifts 0 M}
  mul_mem' h h' := h.mul h'
  add_mem' h h' := h.add h'
  algebraMap_mem' r S T h := by
    by_cases hST : S = T
    · rw [hST, add_zero]
    · exact absurd (by rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_ne _ hST]) h
  star_mem' {M} h S T hne := by
    have h1 : M T S ≠ 0 := fun h0 => hne (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, h0, star_zero])
    have h2 := h T S h1
    omega

/-- The image of a matrix algebra is closed. -/
lemma isClosed_map {𝔅 : Type} [CStarAlgebra 𝔅] (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (𝔐 : StarSubalgebra ℂ (Sphere.FockOp q)) : IsClosed ((𝔐.map ρ : StarSubalgebra ℂ 𝔅) : Set 𝔅) := by
  have h : ((𝔐.map ρ : StarSubalgebra ℂ 𝔅) : Set 𝔅) =
      (Submodule.map ρ.toAlgHom.toLinearMap (Subalgebra.toSubmodule 𝔐.toSubalgebra) : Set 𝔅) := by
    ext A
    rfl
  rw [h]
  exact Submodule.closed_of_finiteDimensional _

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}

/-- The polynomials in the fields of the orbitals. -/
def orbitalAlgebra (η : ℝ → ℝ) : StarSubalgebra ℂ 𝔅 :=
  StarAlgebra.adjoin ℂ {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)}

lemma embed_mem_orbitalAlgebra {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ)
    (M : Sphere.FockOp q) : ρ M ∈ F.orbitalAlgebra η := by
  have h : ∀ j, ρ (Sphere.annihilate q j) ∈ F.orbitalAlgebra η := fun j => by
    rw [hρ j]
    exact StarAlgebra.subset_adjoin ℂ _ ⟨j.val, rfl⟩
  refine fockOp_induction (P := fun M => ρ M ∈ F.orbitalAlgebra η) ?_ (fun M N hM hN => ?_)
    (fun z M hM => ?_) (fun M N hM hN => ?_) h (fun j => ?_) M
  · rw [map_one]; exact one_mem _
  · rw [map_add]; exact add_mem hM hN
  · rw [map_smul]; exact SMulMemClass.smul_mem z hM
  · rw [map_mul]; exact mul_mem hM hN
  · rw [← Matrix.star_eq_conjTranspose, map_star]; exact star_mem (h j)

/-- Every polynomial comes from all large spheres. -/
lemma exists_embed {ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q)) {X : 𝔅}
    (hX : X ∈ F.orbitalAlgebra η) : ∃ q₀, ∀ q, q₀ ≤ q → ∃ M, ρ q M = X := by
  induction hX using StarAlgebra.adjoin_induction with
  | mem X hX =>
    obtain ⟨j, rfl⟩ := hX
    exact ⟨j, fun q hq => ⟨Sphere.annihilate q ⟨j, Nat.lt_succ_of_le hq⟩, hρ q _⟩⟩
  | algebraMap r => exact ⟨0, fun q _ => ⟨algebraMap ℂ _ r, AlgHomClass.commutes (ρ q) r⟩⟩
  | add X Y _ _ hX hY =>
    obtain ⟨q₁, h1⟩ := hX
    obtain ⟨q₂, h2⟩ := hY
    refine ⟨max q₁ q₂, fun q hq => ?_⟩
    obtain ⟨M, hM⟩ := h1 q ((le_max_left _ _).trans hq)
    obtain ⟨N, hN⟩ := h2 q ((le_max_right _ _).trans hq)
    exact ⟨M + N, by rw [map_add, hM, hN]⟩
  | mul X Y _ _ hX hY =>
    obtain ⟨q₁, h1⟩ := hX
    obtain ⟨q₂, h2⟩ := hY
    refine ⟨max q₁ q₂, fun q hq => ?_⟩
    obtain ⟨M, hM⟩ := h1 q ((le_max_left _ _).trans hq)
    obtain ⟨N, hN⟩ := h2 q ((le_max_right _ _).trans hq)
    exact ⟨M * N, by rw [map_mul, hM, hN]⟩
  | star X _ hX =>
    obtain ⟨q₁, h1⟩ := hX
    refine ⟨q₁, fun q hq => ?_⟩
    obtain ⟨M, hM⟩ := h1 q hq
    exact ⟨star M, by rw [map_star, hM]⟩

variable (hη : IsCutoff η)
include hη

/-- `γ_θ` is the evolution of the number operator on the image of the sphere. -/
lemma gauge_embed {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ) (θ : ℝ)
    (M : Sphere.FockOp q) :
    F.gauge θ (ρ M) = evolve (ρ (Sphere.number q)) θ (ρ M) := by
  have hsa : IsSelfAdjoint (ρ (Sphere.number q)) := by
    have h : star (Sphere.number q) = Sphere.number q := by
      rw [Sphere.number, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      ext S
      simp
    rw [IsSelfAdjoint, ← map_star, h]
  have h : ∀ j, F.gauge θ (ρ (Sphere.annihilate q j)) =
      evolve (ρ (Sphere.number q)) θ (ρ (Sphere.annihilate q j)) := fun j => by
    have h1 : phaseOp q θ * Sphere.annihilate q j * phaseOp q (-θ) =
        Complex.exp (-(θ : ℂ) * Complex.I) • Sphere.annihilate q j := by
      ext S T
      rw [phaseOp_conj_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h0 : Sphere.annihilate q j S T = 0
      · rw [h0, mul_zero, mul_zero]
      · have h2 := Sphere.shifts_annihilate j S T h0
        rw [← h2]
        congr 2
        push_cast
        ring
    rw [evolve, expI_number, expI_number, ← map_mul, ← map_mul, h1, map_smul, hρ j,
      F.gauge_field hη (isLLL_fockBargmann _)]
  refine fockOp_induction (P := fun M => F.gauge θ (ρ M) = evolve (ρ (Sphere.number q)) θ (ρ M)) ?_
    (fun M N hM hN => ?_) (fun z M hM => ?_) (fun M N hM hN => ?_) h (fun j => ?_) M
  · rw [map_one, map_one, evolve_one]
  · rw [map_add, map_add, hM, hN, evolve_add_right]
  · rw [map_smul, map_smul, hM, evolve_smul]
  · rw [map_mul, map_mul, hM, hN, evolve_mul]
  · rw [← Matrix.star_eq_conjTranspose, map_star, map_star, h j, evolve_star hsa]

/-- The gauge average of `ρ(M)` is `ρ` of the number-preserving part of `M`. -/
lemma integral_gauge_embed {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ)
    (M : Sphere.FockOp q) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), F.gauge θ (ρ M) =
      ((2 * Real.pi : ℝ) : ℂ) • ρ (neutralMatrix M) := by
  have h1 : ∀ θ : ℝ, F.gauge θ (ρ M) = ∑ S, ∑ T,
      (Complex.exp ((((S.card : ℤ) - T.card : ℤ) : ℂ) * Complex.I * θ) * M S T) •
        ρ (Matrix.single S T 1) := fun θ => by
    rw [F.gauge_embed hη hρ, evolve, expI_number, expI_number, ← map_mul, ← map_mul, map_eq_sum]
    simp only [phaseOp_conj_apply]
  have h2 : ∀ S T : Sphere.Occ q, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp ((((S.card : ℤ) - T.card : ℤ) : ℂ) * Complex.I * θ) * M S T) •
        ρ (Matrix.single S T 1) =
      ((2 * Real.pi : ℝ) : ℂ) • neutralMatrix M S T • ρ (Matrix.single S T 1) := fun S T => by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const, smul_smul]
    congr 1
    by_cases h : S.card = T.card
    · rw [neutralMatrix, ite_eq_left h, h]
      simp
    · have h0 : ((S.card : ℤ) - T.card : ℤ) ≠ 0 := by omega
      have hc : (((S.card : ℤ) - T.card : ℤ) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr h0) Complex.I_ne_zero
      have he : Complex.exp ((((S.card : ℤ) - T.card : ℤ) : ℂ) * Complex.I *
          ((2 * Real.pi : ℝ) : ℂ)) = 1 :=
        Complex.exp_eq_one_iff.mpr ⟨(S.card : ℤ) - T.card, by push_cast; ring⟩
      rw [neutralMatrix, ite_eq_right h, integral_exp_mul_complex hc, he]
      simp
  simp only [h1]
  rw [map_eq_sum, intervalIntegral.integral_finsetSum fun S _ => by
    exact (continuous_finsetSum _ fun T _ => by fun_prop).intervalIntegrable _ _]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [intervalIntegral.integral_finsetSum fun T _ => by
    exact (Continuous.intervalIntegrable (by fun_prop) _ _), Finset.smul_sum]
  exact Finset.sum_congr rfl fun T _ => h2 S T

/-- A neutral element of the image comes from a number-preserving matrix. -/
lemma embed_neutral {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ) {M : Sphere.FockOp q}
    (h : F.IsNeutral (ρ M)) : ρ (neutralMatrix M) = ρ M := by
  have h1 := F.integral_gauge_embed hη hρ M
  have h2 : ∀ θ, F.gauge θ (ρ M) = ρ M := h
  simp only [h2, intervalIntegral.integral_const, sub_zero] at h1
  rw [← Complex.coe_smul] at h1
  exact (smul_right_injective 𝔅 (Complex.ofReal_ne_zero.mpr (by positivity)) h1).symm

lemma isNeutral_embed {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ) (M : Sphere.FockOp q) :
    F.IsNeutral (ρ (neutralMatrix M)) := fun θ => by
  rw [F.gauge_embed hη hρ, evolve, expI_number, expI_number, ← map_mul, ← map_mul]
  congr 1
  ext S T
  rw [phaseOp_conj_apply, neutralMatrix]
  by_cases h : S.card = T.card
  · rw [h]; simp
  · rw [ite_eq_right h, mul_zero]

/-- The number-preserving part is at least as close to a neutral element. -/
lemma norm_neutral_sub_le {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ)
    (M : Sphere.FockOp q) {A : 𝔅} (hA : F.IsNeutral A) :
    ‖ρ (neutralMatrix M) - A‖ ≤ ‖ρ M - A‖ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc : Continuous fun θ => F.gauge θ (ρ M) := by
    simp only [F.gauge_embed hη hρ]
    exact Approximant.continuous_evolve _ _
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), F.gauge θ (ρ M - A) =
      ((2 * Real.pi : ℝ) : ℂ) • (ρ (neutralMatrix M) - A) := by
    have h2 : ∀ θ, F.gauge θ A = A := hA
    simp only [map_sub, h2]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), F.integral_gauge_embed hη hρ,
      intervalIntegral.integral_const, sub_zero, smul_sub, Complex.coe_smul, Complex.coe_smul]
  have h4 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), F.gauge θ (ρ M - A)‖ ≤
      ‖ρ M - A‖ * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ =>
      (StarAlgEquiv.norm_map (F.gauge θ) _).le
  rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, sub_zero, abs_of_pos hpi, mul_comm] at h4
  exact le_of_mul_le_mul_right h4 hpi

/-- The polynomials are dense in `A_LLL`. -/
lemma dense_orbitalAlgebra : Dense {X : F.lllAlgebra η | (X : 𝔅) ∈ F.orbitalAlgebra η} := by
  rw [Metric.dense_iff]
  intro A ε hε
  have h1 : (A : 𝔅) ∈ closure (F.orbitalAlgebra η : Set 𝔅) := by
    have h2 := (F.lllAlgebra_eq hη).le A.2
    exact h2
  obtain ⟨X, hX, hAX⟩ := Metric.mem_closure_iff.mp h1 ε hε
  have hXS : X ∈ F.lllAlgebra η := by
    rw [F.lllAlgebra_eq hη]
    exact subset_closure hX
  exact ⟨⟨X, hXS⟩, by rw [Metric.mem_ball, dist_comm]; exact hAX, hX⟩

/-- The neutral polynomials are dense in `A_LLL^neut`. -/
lemma dense_neutral : Dense {X : F.neutralAlgebra η | (X : 𝔅) ∈ F.orbitalAlgebra η} := by
  choose ρ hρ _ using fun q => F.exists_embedding hη q
  rw [Metric.dense_iff]
  intro A ε hε
  obtain ⟨X, hX, hXP⟩ := Metric.dense_iff.mp (F.dense_orbitalAlgebra hη) ⟨A, A.2.1⟩ ε hε
  obtain ⟨q₀, hq₀⟩ := F.exists_embed hρ hXP
  obtain ⟨M, hM⟩ := hq₀ q₀ le_rfl
  have h1 := F.norm_neutral_sub_le hη (hρ q₀) M A.2.2
  have h2 := F.embed_mem_orbitalAlgebra (hρ q₀) (neutralMatrix M)
  have h3 : ρ q₀ (neutralMatrix M) ∈ F.lllAlgebra η := by
    rw [F.lllAlgebra_eq hη]
    exact subset_closure h2
  refine ⟨⟨ρ q₀ (neutralMatrix M), h3, F.isNeutral_embed hη (hρ q₀) M⟩, ?_, h2⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  refine h1.trans_lt ?_
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hX
  rwa [hM]

end SlotFermions

end LaughlinFQHE.Plane
