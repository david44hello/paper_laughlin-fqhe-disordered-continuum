/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.SectorForm
public import LaughlinFQHE.Sphere.Basic

/-! # The gap of a finite system as an inequality for commutators -/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix

/-- An operator that keeps the particle number maps the sector to itself. -/
lemma Shifts.inSector_mulVec {q n : ℕ} {M : FockOp q} (hM : Shifts 0 M) {ψ : FockVec q}
    (hψ : InSector n ψ) : InSector n (M *ᵥ ψ) := by
  intro S hS
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : M S T = 0
  · rw [hT, zero_mul]
  · have h1 := hM S T hT
    rw [hψ T (by omega), mul_zero]

/-- Lower bound of the form on the whole Fock space: it is enough to look at the eigenvalues whose
eigenvectors are not orthogonal to `ψ`. -/
private lemma fock_form_ge {q : ℕ} {A : FockOp q} (hA : A.IsHermitian) {ψ : FockVec q} {m : ℝ}
    (h : ∀ (u : FockVec q) (a : ℝ), A *ᵥ u = (a : ℂ) • u → star u ⬝ᵥ ψ ≠ 0 → m ≤ a) :
    m * sqNorm ψ ≤ qf A ψ := by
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
  · exact mul_le_mul_of_nonneg_right (h _ _ (hev i) h0) (by positivity)

/-- The gap on the whole Fock space: on the orthogonal complement of the ground state the form is at
least `inf Spec(A) + Δ`. -/
private lemma IsFockGround.gap {q : ℕ} {A : FockOp q} (hA : A.IsHermitian) {Δ : ℝ} {Ω : FockVec q}
    (hΩ : IsFockGround A Δ Ω) {ψ : FockVec q} (horth : star Ω ⬝ᵥ ψ = 0) :
    (sInf (spec A) + Δ) * sqNorm ψ ≤ qf A ψ := by
  refine fock_form_ge hA fun u a ha hne => ?_
  have hu0 : u ≠ 0 := fun h => hne (by rw [h, star_zero, zero_dotProduct])
  refine hΩ.2.2.2 a ⟨u, hu0, ha⟩ fun hE => hne ?_
  obtain ⟨c, rfl⟩ := hΩ.2.2.1 u (by rw [ha, hE])
  rw [star_smul, smul_dotProduct, horth, smul_zero]

/-- Both statements for a unit eigenvector `Ω` of `A` with eigenvalue `E`, if the form of `A` is at
least `E + Δ` on the part of `M Ω` that is orthogonal to `Ω`. -/
private lemma commutator_form {q : ℕ} {A : FockOp q} (hA : A.IsHermitian) {E Δ : ℝ} {Ω : FockVec q}
    (hone : star Ω ⬝ᵥ Ω = 1) (hE : A *ᵥ Ω = (E : ℂ) • Ω) (M : FockOp q)
    (hgap : star Ω ⬝ᵥ (M *ᵥ Ω - (star Ω ⬝ᵥ (M *ᵥ Ω)) • Ω) = 0 →
      (E + Δ) * sqNorm (M *ᵥ Ω - (star Ω ⬝ᵥ (M *ᵥ Ω)) • Ω) ≤
        qf A (M *ᵥ Ω - (star Ω ⬝ᵥ (M *ᵥ Ω)) • Ω)) :
    star Ω ⬝ᵥ ((A * M - M * A) *ᵥ Ω) = 0 ∧
      Δ * ((star Ω ⬝ᵥ ((Mᴴ * M) *ᵥ Ω)).re - ‖star Ω ⬝ᵥ (M *ᵥ Ω)‖ ^ 2) ≤
        (star Ω ⬝ᵥ ((Mᴴ * (A * M - M * A)) *ᵥ Ω)).re := by
  have hcomm : (A * M - M * A) *ᵥ Ω = A *ᵥ (M *ᵥ Ω) - (E : ℂ) • (M *ᵥ Ω) := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE, Matrix.mulVec_smul]
  have hadj : ∀ x : FockVec q, star Ω ⬝ᵥ (Mᴴ *ᵥ x) = star (M *ᵥ Ω) ⬝ᵥ x := fun x => by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcomm, hadj, hadj]
  generalize M *ᵥ Ω = ψ at hgap ⊢
  refine ⟨by rw [dotProduct_sub, dot_mulVec_of_eigen hA hE, dotProduct_smul, smul_eq_mul, sub_self],
    ?_⟩
  set c := star Ω ⬝ᵥ ψ with hc
  set χ := ψ - c • Ω with hχ
  have horth : star Ω ⬝ᵥ χ = 0 := by
    rw [hχ, dotProduct_sub, dotProduct_smul, hone, smul_eq_mul, mul_one, ← hc, sub_self]
  have horth' : star χ ⬝ᵥ Ω = 0 := by
    rw [Matrix.star_dotProduct, horth, star_zero]
  have hψ : ψ = χ + c • Ω := by rw [hχ, sub_add_cancel]
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm : star ψ ⬝ᵥ ψ = star χ ⬝ᵥ χ + ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [hψ, star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, horth, horth', hone, ← hcc]
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  have hform : star ψ ⬝ᵥ (A *ᵥ ψ) = star χ ⬝ᵥ (A *ᵥ χ) + ((E * ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← hcc]
    conv_lhs => rw [hψ]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hE, star_add, star_smul, add_dotProduct,
      dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
      dot_mulVec_of_eigen hA hE χ, horth]
    simp only [dotProduct_smul, horth', hone, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
    ring
  have h1 := hgap horth
  have h2 : (star ψ ⬝ᵥ ψ).re = sqNorm χ + ‖c‖ ^ 2 := by
    rw [hnorm, Complex.add_re, Complex.ofReal_re, sqNorm]
  have h3 : (star ψ ⬝ᵥ (A *ᵥ ψ)).re = qf A χ + E * ‖c‖ ^ 2 := by
    rw [hform, Complex.add_re, Complex.ofReal_re, qf]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, h2, h3]
  linarith

/-- For the ground vector `Ω` of a sector and an operator `M` that keeps the particle number:
`⟨Ω, [A, M] Ω⟩ = 0` and `Δ (‖M Ω‖² - |⟨Ω, M Ω⟩|²) ≤ ⟨Ω, M* [A, M] Ω⟩`. -/
theorem sectorGround_form {q n : ℕ} {A : FockOp q} (hA : A.IsHermitian) (hA0 : Shifts 0 A) {Δ : ℝ}
    {Ω : FockVec q} (h : IsSectorGround A n Δ Ω) {M : FockOp q} (hM : Shifts 0 M) :
    star Ω ⬝ᵥ ((A * M - M * A) *ᵥ Ω) = 0 ∧
      Δ * ((star Ω ⬝ᵥ ((Mᴴ * M) *ᵥ Ω)).re - ‖star Ω ⬝ᵥ (M *ᵥ Ω)‖ ^ 2) ≤
        (star Ω ⬝ᵥ ((Mᴴ * (A * M - M * A)) *ᵥ Ω)).re := by
  refine commutator_form hA h.1 h.2.2.1 M fun horth => h.gap hA hA0 ?_ horth
  intro S hS
  rw [Pi.sub_apply, Pi.smul_apply, Shifts.inSector_mulVec hM h.2.1 S hS, h.2.1 S hS, smul_zero,
    sub_zero]

/-- The same for the ground vector on the whole Fock space and every operator `M`. -/
theorem fockGround_form {q : ℕ} {A : FockOp q} (hA : A.IsHermitian) {Δ : ℝ} {Ω : FockVec q}
    (h : IsFockGround A Δ Ω) (M : FockOp q) :
    star Ω ⬝ᵥ ((A * M - M * A) *ᵥ Ω) = 0 ∧
      Δ * ((star Ω ⬝ᵥ ((Mᴴ * M) *ᵥ Ω)).re - ‖star Ω ⬝ᵥ (M *ᵥ Ω)‖ ^ 2) ≤
        (star Ω ⬝ᵥ ((Mᴴ * (A * M - M * A)) *ᵥ Ω)).re := by
  exact commutator_form hA h.1 h.2.1 M fun horth => IsFockGround.gap hA h horth

end LaughlinFQHE.Sphere
