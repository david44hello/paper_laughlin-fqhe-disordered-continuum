/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.Basic

/-! # The quadratic form of a self-adjoint operator on a particle sector, and its gap -/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ}

/-- `⟨u, A ψ⟩ = a ⟨u, ψ⟩` for an eigenvector `u` of a self-adjoint `A`. -/
lemma dot_mulVec_of_eigen {A : FockOp q} (hA : A.IsHermitian) {u : FockVec q} {a : ℝ}
    (hu : A *ᵥ u = (a : ℂ) • u) (ψ : FockVec q) :
    star u ⬝ᵥ (A *ᵥ ψ) = (a : ℂ) * (star u ⬝ᵥ ψ) := by
  have h1 : star u ᵥ* A = (a : ℂ) • star u := by
    have h2 := Matrix.star_mulVec A u
    rw [hA.eq, hu, star_smul, Complex.star_def, Complex.conj_ofReal] at h2
    exact h2.symm
  rw [Matrix.dotProduct_mulVec, h1, smul_dotProduct, smul_eq_mul]

/-- The form of a self-adjoint operator is real. -/
lemma dot_mulVec_eq_qf {A : FockOp q} (hA : A.IsHermitian) (ψ : FockVec q) :
    star ψ ⬝ᵥ (A *ᵥ ψ) = (qf A ψ : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  have h1 : star (A *ᵥ ψ) ⬝ᵥ ψ = star ψ ⬝ᵥ (A *ᵥ ψ) := by
    rw [Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec]
  rw [starRingEnd_apply, ← Matrix.star_dotProduct, h1]

/-- `‖ψ‖² = 0` only for `ψ = 0`. -/
lemma eq_zero_of_sqNorm {ψ : FockVec q} (h : sqNorm ψ ≤ 0) : ψ = 0 := by
  by_contra h0
  exact absurd (sqNorm_pos h0) (not_lt.mpr h)

/-- The inner product of the sector part of `u` with a vector of the sector. -/
lemma dot_sectorPart {n : ℕ} {ψ : FockVec q} (hψ : InSector n ψ) (u : FockVec q) :
    star (sectorPart n u) ⬝ᵥ ψ = star u ⬝ᵥ ψ := by
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S.card = n
  · simp [sectorPart, hS]
  · rw [hψ S hS, mul_zero, mul_zero]

/-- Lower bound of the form on a sector: it is enough to look at the eigenvalues in the sector whose
eigenvectors are not orthogonal to `ψ`. -/
lemma sector_form_ge {A : FockOp q} (hA : A.IsHermitian) (hA0 : Shifts 0 A) {n : ℕ} {ψ : FockVec q}
    (hψ : InSector n ψ) {m : ℝ} (h : ∀ (u : FockVec q) (a : ℝ), InSector n u →
      A *ᵥ u = (a : ℂ) • u → star u ⬝ᵥ ψ ≠ 0 → m ≤ a) : m * sqNorm ψ ≤ qf A ψ := by
  set b := hA.eigenvectorBasis with hb
  have hev : ∀ i, A *ᵥ (b i).ofLp = (hA.eigenvalues i : ℂ) • (b i).ofLp := fun i => by
    have h1 := hA.mulVec_eigenvectorBasis i
    rw [← hb] at h1
    rw [h1]
    ext S
    simp
  have hin : ∀ (x y : FockVec q), inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = star x ⬝ᵥ y :=
    fun x y => by rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hpars : ∀ y : FockVec q, star ψ ⬝ᵥ y =
      ∑ i, star (star (b i).ofLp ⬝ᵥ ψ) * (star (b i).ofLp ⬝ᵥ y) := by
    intro y
    rw [← hin, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hin ψ (b i).ofLp
    have h2 := hin (b i).ofLp y
    rw [WithLp.toLp_ofLp] at h1 h2
    rw [h1, h2, Matrix.star_dotProduct]
  have h1 : sqNorm ψ = ∑ i, ‖star (b i).ofLp ⬝ᵥ ψ‖ ^ 2 := by
    rw [sqNorm, hpars ψ, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : qf A ψ = ∑ i, hA.eigenvalues i * ‖star (b i).ofLp ⬝ᵥ ψ‖ ^ 2 := by
    rw [qf, hpars (A *ᵥ ψ), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dot_mulVec_of_eigen hA (hev i), mul_left_comm, Complex.re_ofReal_mul, Complex.star_def,
      mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h0 : star (b i).ofLp ⬝ᵥ ψ = 0
  · rw [h0]; simp
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine h (sectorPart n (b i).ofLp) _ (inSector_sectorPart n _) ?_ (by rwa [dot_sectorPart hψ])
    rw [hA0.mulVec_sectorPart, hev i, sectorPart_smul]

/-- A vector of the sector that is orthogonal to all eigenvectors in the sector is zero. -/
lemma sector_complete {A : FockOp q} (hA : A.IsHermitian) (hA0 : Shifts 0 A) {n : ℕ} {ψ : FockVec q}
    (hψ : InSector n ψ) (h : ∀ (u : FockVec q) (a : ℝ), InSector n u →
      A *ᵥ u = (a : ℂ) • u → star u ⬝ᵥ ψ = 0) : ψ = 0 := by
  by_contra h0
  have h1 := sqNorm_pos h0
  have h2 := sector_form_ge hA hA0 hψ (m := (qf A ψ + 1) / sqNorm ψ)
    fun u a hu ha hne => absurd (h u a hu ha) hne
  rw [div_mul_cancel₀ _ h1.ne'] at h2
  linarith

/-- The variational principle in the sector of a gapped ground state. -/
lemma IsSectorGround.form_ge {A : FockOp q} (hA : A.IsHermitian) (hA0 : Shifts 0 A) {n : ℕ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) {Ω : FockVec q} (hΩ : IsSectorGround A n Δ Ω) {ψ : FockVec q} (hψ : InSector n ψ) :
    sectorEnergy A n * sqNorm ψ ≤ qf A ψ := by
  refine sector_form_ge hA hA0 hψ fun u a hu ha hne => ?_
  by_cases hE : a = sectorEnergy A n
  · exact hE.ge
  · have hu0 : u ≠ 0 := fun h => hne (by rw [h, star_zero, zero_dotProduct])
    linarith [hΩ.2.2.2.2 a ⟨u, hu0, hu, ha⟩ hE]

/-- The gap: on the orthogonal complement of the ground state in the sector the form is at least
`E₀ + Δ`. -/
lemma IsSectorGround.gap {A : FockOp q} (hA : A.IsHermitian) (hA0 : Shifts 0 A) {n : ℕ} {Δ : ℝ}
    {Ω : FockVec q} (hΩ : IsSectorGround A n Δ Ω) {ψ : FockVec q} (hψ : InSector n ψ)
    (horth : star Ω ⬝ᵥ ψ = 0) : (sectorEnergy A n + Δ) * sqNorm ψ ≤ qf A ψ := by
  refine sector_form_ge hA hA0 hψ fun u a hu ha hne => ?_
  have hu0 : u ≠ 0 := fun h => hne (by rw [h, star_zero, zero_dotProduct])
  refine hΩ.2.2.2.2 a ⟨u, hu0, hu, ha⟩ fun hE => hne ?_
  obtain ⟨c, rfl⟩ := hΩ.2.2.2.1 u hu (by rw [ha, hE])
  rw [star_smul, smul_dotProduct, horth, smul_zero]

/-- A multiple of a null vector does not change the form of a self-adjoint operator. -/
lemma qf_add_null {M : FockOp q} (hM : M.IsHermitian) {Ω : FockVec q} (h : M *ᵥ Ω = 0)
    (ξ : FockVec q) (c : ℂ) : qf M (ξ + c • Ω) = qf M ξ := by
  have h1 : star (c • Ω) ⬝ᵥ (M *ᵥ ξ) = 0 := by
    have h2 := dot_mulVec_of_eigen hM (u := c • Ω) (a := 0)
      (by rw [Matrix.mulVec_smul, h, smul_zero, Complex.ofReal_zero, zero_smul]) ξ
    rw [h2, Complex.ofReal_zero, zero_mul]
  rw [qf, qf, Matrix.mulVec_add, Matrix.mulVec_smul, h, smul_zero, add_zero, star_add,
    add_dotProduct, h1, add_zero]

/-- A form is bounded by the sum of the absolute values of the matrix entries. -/
lemma abs_qf_le (M : FockOp q) (ψ : FockVec q) : |qf M ψ| ≤ (∑ S, ∑ T, ‖M S T‖) * sqNorm ψ := by
  have h0 : ∀ S, ‖ψ S‖ ^ 2 ≤ sqNorm ψ := fun S => by
    rw [sqNorm_eq]
    exact Finset.single_le_sum (f := fun S => ‖ψ S‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ S)
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
  rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
  have h1 : ‖ψ S‖ * ‖ψ T‖ ≤ sqNorm ψ := by
    nlinarith [h0 S, h0 T, sq_nonneg (‖ψ S‖ - ‖ψ T‖)]
  calc ‖ψ S‖ * (‖M S T‖ * ‖ψ T‖) = ‖M S T‖ * (‖ψ S‖ * ‖ψ T‖) := by ring
    _ ≤ ‖M S T‖ * sqNorm ψ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

end LaughlinFQHE.Sphere
