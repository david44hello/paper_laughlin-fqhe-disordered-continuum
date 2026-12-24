/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.GroundForm
public import LaughlinFQHE.Sphere.SignIdentity

/-!
# The filtered commutator in a gapped sector ground state

For a ground state `Ω` of the `n`-particle sector with gap `Δ` and a kernel `W` with
`E ∫ W(t) e^{iEt} dt = -i` for `|E| ≥ Δ`, the operator `X = ∫ W(t) e^{itA} [A, N] e^{-itA} dt` acts as
`X Ω = -i (N - ⟨N⟩) Ω`, and from the left in the same way. This is (4.9) in finite volume.
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix
open MeasureTheory

variable {q n : ℕ}

/-- An eigenvector either has the ground energy and overlaps with the sector only through `Ω`, or it
has no overlap with the sector, or its energy is at least `Δ` above the ground energy. -/
lemma sector_eigen_cases {A : FockOp q} (hA0 : Shifts 0 A) {Δ : ℝ} {Ω : FockVec q}
    (h : IsSectorGround A n Δ Ω) {e : ℝ} {b : FockVec q} (hb : A *ᵥ b = (e : ℂ) • b) :
    (e = sectorEnergy A n ∧ ∃ c : ℂ, ∀ χ, InSector n χ → star b ⬝ᵥ χ = c * (star Ω ⬝ᵥ χ)) ∨
      (∀ χ, InSector n χ → star b ⬝ᵥ χ = 0) ∨ Δ ≤ e - sectorEnergy A n := by
  have h1 : A *ᵥ sectorPart n b = (e : ℂ) • sectorPart n b := by
    rw [hA0.mulVec_sectorPart, hb]
    funext S
    by_cases hS : S.card = n <;> simp [sectorPart, hS]
  by_cases h0 : sectorPart n b = 0
  · refine Or.inr (Or.inl fun χ hχ => ?_)
    rw [← dot_sectorPart hχ b, h0]
    simp
  by_cases he : e = sectorEnergy A n
  · obtain ⟨c, hc⟩ := h.2.2.2.1 _ (inSector_sectorPart n b) (by rw [h1, he])
    refine Or.inl ⟨he, star c, fun χ hχ => ?_⟩
    rw [← dot_sectorPart hχ b, hc, star_smul, smul_dotProduct, smul_eq_mul]
  · have h2 := h.2.2.2.2 e ⟨_, h0, inSector_sectorPart n b, h1⟩ he
    exact Or.inr (Or.inr (by linarith))

/-- The pairing in the other order. -/
lemma dot_mulVec_eq_star (N : FockOp q) (x y : FockVec q) :
    star x ⬝ᵥ (N *ᵥ y) = star (star y ⬝ᵥ (Nᴴ *ᵥ x)) := by
  rw [Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

section Coefficients

variable {A : FockOp q} (hA : A.IsHermitian) (hA0 : Shifts 0 A) {Δ : ℝ} (hΔ : 0 < Δ) {Ω : FockVec q}
  (h : IsSectorGround A n Δ Ω) {W : ℝ → ℝ} (hW : Integrable W)
  (htrans : ∀ E : ℝ, Δ ≤ |E| →
    (E : ℂ) * ∫ t : ℝ, (W t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) = -Complex.I)
  {N : FockOp q} (hN : Shifts 0 N)

include hA hA0 hΔ h hW htrans hN

/-- The coefficients of `X Ω` in the eigenvectors of `A`. -/
lemma filterPart_column {e : ℝ} {b : FockVec q} (hb : A *ᵥ b = (e : ℂ) • b) :
    star b ⬝ᵥ (signPart A W N *ᵥ Ω) =
      star b ⬝ᵥ (-Complex.I • (N *ᵥ Ω - (star Ω ⬝ᵥ (N *ᵥ Ω)) • Ω)) := by
  have hNΩ : InSector n (N *ᵥ Ω) := hN.inSector_mulVec h.2.1
  rw [signPart_dot_eigen hA hW hb h.2.2.1 N, dotProduct_smul, dotProduct_sub, dotProduct_smul]
  rcases sector_eigen_cases hA0 h hb with ⟨he, c, hc⟩ | h0 | hgap
  · rw [he, sub_self, Complex.ofReal_zero, zero_mul, zero_mul, hc _ hNΩ, hc _ h.2.1, h.1]
    simp only [smul_eq_mul]
    ring
  · rw [h0 _ hNΩ, h0 _ h.2.1]
    simp
  · have hne : e ≠ sectorEnergy A n := fun h0 => by linarith
    rw [htrans _ (hgap.trans (le_abs_self _)), signPart_eigen_orthogonal hA hb h.2.2.1 hne]
    simp only [smul_eq_mul]
    ring

/-- The coefficients of `Ω* X` in the eigenvectors of `A`. -/
lemma filterPart_row {e : ℝ} {b : FockVec q} (hb : A *ᵥ b = (e : ℂ) • b) :
    star Ω ⬝ᵥ (signPart A W N *ᵥ b) = -Complex.I * (star Ω ⬝ᵥ (N *ᵥ b) -
      (star Ω ⬝ᵥ (N *ᵥ Ω)) * (star Ω ⬝ᵥ b)) := by
  have hNs : Shifts 0 Nᴴ := fun S T hne => by
    have h1 : N T S ≠ 0 := fun h0 => hne (by rw [Matrix.conjTranspose_apply, h0, star_zero])
    have := hN T S h1
    omega
  have hNΩ' : InSector n (Nᴴ *ᵥ Ω) := hNs.inSector_mulVec h.2.1
  have hbΩ : star Ω ⬝ᵥ b = star (star b ⬝ᵥ Ω) := Matrix.star_dotProduct _ _
  rw [signPart_dot_eigen hA hW h.2.2.1 hb N, dot_mulVec_eq_star N Ω b, dot_mulVec_eq_star N Ω Ω, hbΩ]
  rcases sector_eigen_cases hA0 h hb with ⟨he, c, hc⟩ | h0 | hgap
  · rw [he, sub_self, Complex.ofReal_zero, zero_mul, zero_mul, hc _ hNΩ', hc _ h.2.1, h.1]
    simp only [star_mul', mul_one]
    ring
  · rw [h0 _ hNΩ', h0 _ h.2.1]
    simp
  · have hne : e ≠ sectorEnergy A n := fun h0 => by linarith
    rw [htrans _ (hgap.trans (by rw [abs_sub_comm]; exact le_abs_self _)),
      signPart_eigen_orthogonal hA hb h.2.2.1 hne, star_zero]
    ring

/-- The action of the filtered commutator on a gapped sector ground state, from both sides. -/
theorem filterPart_actions :
    signPart A W N *ᵥ Ω = -Complex.I • (N *ᵥ Ω - (star Ω ⬝ᵥ (N *ᵥ Ω)) • Ω) ∧
      star Ω ᵥ* signPart A W N =
        -Complex.I • (star Ω ᵥ* N - (star Ω ⬝ᵥ (N *ᵥ Ω)) • star Ω) := by
  constructor
  · exact signPart_eq_of_eigen_coefficients hA fun i =>
      filterPart_column hA hA0 hΔ h hW htrans hN (hA.mulVec_eigenvectorBasis i)
  · refine signPart_row_eq_of_eigen_coefficients hA fun i => ?_
    rw [← Matrix.dotProduct_mulVec,
      filterPart_row hA hA0 hΔ h hW htrans hN (hA.mulVec_eigenvectorBasis i), smul_dotProduct,
      sub_dotProduct, smul_dotProduct, ← Matrix.dotProduct_mulVec]
    rfl

end Coefficients

/-- **(4.9) in finite volume**, as expectations. -/
theorem filterPart_expectation {A : FockOp q} (hA : A.IsHermitian) (hA0 : Shifts 0 A) {Δ : ℝ}
    (hΔ : 0 < Δ) {Ω : FockVec q} (h : IsSectorGround A n Δ Ω) {W : ℝ → ℝ} (hW : Integrable W)
    (htrans : ∀ E : ℝ, Δ ≤ |E| →
      (E : ℂ) * ∫ t : ℝ, (W t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) = -Complex.I)
    (M : FockOp q) {N : FockOp q} (hN : Shifts 0 N) :
    star Ω ⬝ᵥ ((M * signPart A W N) *ᵥ Ω) =
        -Complex.I * (star Ω ⬝ᵥ ((M * N) *ᵥ Ω) -
          (star Ω ⬝ᵥ (M *ᵥ Ω)) * (star Ω ⬝ᵥ (N *ᵥ Ω))) ∧
      star Ω ⬝ᵥ ((signPart A W N * M) *ᵥ Ω) =
        -Complex.I * (star Ω ⬝ᵥ ((N * M) *ᵥ Ω) -
          (star Ω ⬝ᵥ (M *ᵥ Ω)) * (star Ω ⬝ᵥ (N *ᵥ Ω))) := by
  obtain ⟨hc, hr⟩ := filterPart_actions hA hA0 hΔ h hW htrans hN
  constructor
  · rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hr, smul_dotProduct, sub_dotProduct,
      smul_dotProduct, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    simp only [smul_eq_mul]
    ring

end LaughlinFQHE.Sphere
