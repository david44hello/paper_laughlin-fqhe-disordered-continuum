/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.Basic

/-!
# Correlations of a gapped ground state as expectations of commutators

For the ground vector `Ω` of a finite system with gap `Δ` and an even kernel `j` with transform `1/|E|`
for `|E| ≥ Δ`, the operator `R = ∫ j(t) τ_t([A, N]) dt` satisfies `R Ω = (1 - P) N Ω` and
`R* Ω = -(1 - P) N* Ω`, `P` the projection onto `Ω`.
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix
open MeasureTheory

/-- `R = ∫ j(t) e^{itA} [A, N] e^{-itA} dt`, entry by entry. -/
noncomputable def signPart {q : ℕ} (A : FockOp q) (j : ℝ → ℝ) (N : FockOp q) : FockOp q := fun S T =>
  ∫ t : ℝ, (j t : ℂ) * (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * (A * N - N * A) *
    NormedSpace.exp (-((t : ℂ) * Complex.I) • A)) S T

/-- A normalized Fock ground vector is nonzero. -/
private lemma signPart_ground_ne_zero {q : ℕ} {operator : FockOp q} {gap : ℝ}
    {groundVector : FockVec q} (hground : IsFockGround operator gap groundVector) :
    groundVector ≠ 0 := by
  intro hzero
  have hnormalized := hground.1
  simpa [hzero] using hnormalized

/-- Every vector at the ground energy equals its projection onto the ground vector. -/
private lemma signPart_ground_projection {q : ℕ} {operator : FockOp q} {gap : ℝ}
    {groundVector : FockVec q} (hground : IsFockGround operator gap groundVector)
    (vector : FockVec q)
    (heigen : operator *ᵥ vector = ((sInf (spec operator) : ℝ) : ℂ) • vector) :
    vector = (star groundVector ⬝ᵥ vector) • groundVector := by
  obtain ⟨coefficient, rfl⟩ := hground.2.2.1 vector heigen
  simp only [dotProduct_smul, hground.1, smul_eq_mul, mul_one]

/-- Every other real eigenvalue lies in the region controlled by the kernel transform. -/
private lemma signPart_ground_gap {q : ℕ} {operator : FockOp q} {gap : ℝ}
    {groundVector : FockVec q} (hground : IsFockGround operator gap groundVector)
    {energy : ℝ} {vector : FockVec q} (hvector : vector ≠ 0)
    (heigen : operator *ᵥ vector = (energy : ℂ) • vector)
    (henergy : energy ≠ sInf (spec operator)) :
    gap ≤ |energy - sInf (spec operator)| := by
  have hspectrum : energy ∈ spec operator := ⟨vector, hvector, heigen⟩
  have hseparation := hground.2.2.2 energy hspectrum henergy
  have hbound : gap ≤ energy - sInf (spec operator) := by
    linarith
  exact hbound.trans (le_abs_self _)

/-- Matrix multiplication associates with application to a Fock vector. -/
lemma signPart_mulVec_assoc {q : ℕ}
    (leftOperator rightOperator : FockOp q) (vector : FockVec q) :
    (leftOperator * rightOperator) *ᵥ vector =
      leftOperator *ᵥ (rightOperator *ᵥ vector) := by
  classical
  funext occupation
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

open scoped Matrix.Norms.Operator in
/-- The exponential of a matrix acts exponentially on each eigenvector. -/
private lemma signPart_exp_mulVec_of_eigen {q : ℕ}
    {operator : FockOp q} {vector : FockVec q} {eigenvalue : ℂ}
    (heigen : operator *ᵥ vector = eigenvalue • vector) :
    NormedSpace.exp operator *ᵥ vector = Complex.exp eigenvalue • vector := by
  have hpowers : ∀ degree : ℕ,
      operator ^ degree *ᵥ vector = eigenvalue ^ degree • vector := by
    intro degree
    induction degree with
    | zero => simp
    | succ degree hinduction =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, heigen, Matrix.mulVec_smul,
        hinduction, smul_smul, pow_succ, mul_comm]
  have hseries := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) operator
  have hmatrix :
      HasSum
        (fun degree : ℕ => (((degree.factorial : ℂ)⁻¹) • operator ^ degree) *ᵥ vector)
        (NormedSpace.exp operator *ᵥ vector) :=
    hseries.map
      (AddMonoidHom.mk' (fun matrix : FockOp q => matrix *ᵥ vector)
        fun left right => Matrix.add_mulVec left right vector)
      (Continuous.matrix_mulVec continuous_id continuous_const)
  have hscalar :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) eigenvalue).smul_const vector
  rw [← Complex.exp_eq_exp_ℂ] at hscalar
  refine hmatrix.unique ?_
  convert hscalar using 2 with degree
  rw [Matrix.smul_mulVec, hpowers, smul_smul, smul_eq_mul]

/-- Scaling a matrix scales the eigenvalue in its exponential action. -/
private lemma signPart_exp_smul_mulVec_of_eigen {q : ℕ}
    {operator : FockOp q} {vector : FockVec q} {eigenvalue : ℂ}
    (heigen : operator *ᵥ vector = eigenvalue • vector) (scalar : ℂ) :
    NormedSpace.exp (scalar • operator) *ᵥ vector =
      Complex.exp (scalar * eigenvalue) • vector := by
  apply signPart_exp_mulVec_of_eigen
  rw [Matrix.smul_mulVec, heigen, smul_smul]

/-- The unitary propagator used in the definition of `signPart`. -/
private noncomputable def signPart_propag {q : ℕ}
    (operator : FockOp q) (time : ℝ) : FockOp q :=
  NormedSpace.exp (((time : ℂ) * Complex.I) • operator)

/-- Taking the adjoint of the propagator reverses time. -/
private lemma signPart_propag_conjTranspose {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) (time : ℝ) :
    (signPart_propag operator time)ᴴ =
      NormedSpace.exp (-((time : ℂ) * Complex.I) • operator) := by
  rw [signPart_propag, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    hHermitian.eq]
  congr 2
  simp

/-- The propagator of a Hermitian matrix is unitary. -/
private lemma signPart_propag_mem {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) (time : ℝ) :
    signPart_propag operator time ∈ Matrix.unitaryGroup (Occ q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    signPart_propag_conjTranspose hHermitian, signPart_propag,
    ← Matrix.exp_add_of_commute _ _
      ((Commute.refl _).smul_left _ |>.smul_right _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

open scoped Matrix.Norms.Operator in
/-- The propagator is continuous in time. -/
private lemma signPart_continuous_propag {q : ℕ} (operator : FockOp q) :
    Continuous fun time : ℝ => signPart_propag operator time := by
  unfold signPart_propag
  refine (NormedSpace.exp_continuous (𝔸 := FockOp q)).comp ?_
  fun_prop

/-- The propagator multiplies an eigenvector by its scalar phase. -/
private lemma signPart_propag_eigen {q : ℕ}
    {operator : FockOp q} {vector : FockVec q} {energy : ℝ}
    (heigen : operator *ᵥ vector = (energy : ℂ) • vector) (time : ℝ) :
    signPart_propag operator time *ᵥ vector =
      Complex.exp (((time : ℂ) * Complex.I) * (energy : ℂ)) • vector := by
  exact signPart_exp_smul_mulVec_of_eigen heigen _

/-- The backward propagator has the opposite scalar phase on an eigenvector. -/
private lemma signPart_backward_propag_eigen {q : ℕ}
    {operator : FockOp q} {vector : FockVec q} {energy : ℝ}
    (heigen : operator *ᵥ vector = (energy : ℂ) • vector) (time : ℝ) :
    NormedSpace.exp (-((time : ℂ) * Complex.I) • operator) *ᵥ vector =
      Complex.exp (-((time : ℂ) * Complex.I) * (energy : ℂ)) • vector := by
  exact signPart_exp_smul_mulVec_of_eigen heigen _

/-- The scalar phase in the Fourier transform has norm one. -/
private lemma signPart_phase_norm (energy time : ℝ) :
    ‖Complex.exp (Complex.I * (energy * time : ℝ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- Multiplying the prescribed Fourier transform by the energy gives its sign. -/
private lemma signPart_transform_factor {gap : ℝ} (hgap : 0 < gap)
    {kernel : ℝ → ℝ}
    (htransform : ∀ energy : ℝ, gap ≤ |energy| →
      ∫ time : ℝ, (kernel time : ℂ) *
        Complex.exp (Complex.I * (energy * time : ℝ)) = ((1 / |energy| : ℝ) : ℂ))
    {energy : ℝ} (henergy : gap ≤ |energy|) :
    (energy : ℂ) *
        (∫ time : ℝ, (kernel time : ℂ) *
          Complex.exp (Complex.I * (energy * time : ℝ))) =
      if 0 < energy then (1 : ℂ) else -1 := by
  rw [htransform energy henergy]
  by_cases hpositive : 0 < energy
  · have hnonzero : (energy : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt hpositive
    rw [abs_of_pos hpositive, if_pos hpositive]
    push_cast
    field_simp [hnonzero]
  · have hnonpositive : energy ≤ 0 := le_of_not_gt hpositive
    have hnegative : energy < 0 := by
      have hbound : gap ≤ -energy := by
        simpa [abs_of_nonpos hnonpositive] using henergy
      linarith
    have hnonzero : (energy : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_lt hnegative
    rw [abs_of_neg hnegative, if_neg hpositive]
    push_cast
    field_simp [hnonzero] <;> ring

/-- Constant matrix coefficients can be pulled out of the scalar spectral integral. -/
private lemma signPart_integral_eigenfactor (kernel : ℝ → ℝ)
    (energy : ℝ) (coefficient : ℂ) :
    (∫ time : ℝ, (kernel time : ℂ) *
        (Complex.exp (Complex.I * (energy * time : ℝ)) *
          ((energy : ℂ) * coefficient))) =
      ((energy : ℂ) *
        (∫ time : ℝ, (kernel time : ℂ) *
          Complex.exp (Complex.I * (energy * time : ℝ)))) * coefficient := by
  calc
    _ = ∫ time : ℝ,
        ((energy : ℂ) *
          ((kernel time : ℂ) * Complex.exp (Complex.I * (energy * time : ℝ)))) *
            coefficient := by
      apply integral_congr_ae
      filter_upwards [] with time
      ring
    _ = _ := by
      rw [integral_mul_const, integral_const_mul]

/-- On a nonzero gapped transition the scalar spectral integral gives a signed coefficient. -/
private lemma signPart_integral_gap_factor {gap : ℝ} (hgap : 0 < gap)
    {kernel : ℝ → ℝ}
    (htransform : ∀ energy : ℝ, gap ≤ |energy| →
      ∫ time : ℝ, (kernel time : ℂ) *
        Complex.exp (Complex.I * (energy * time : ℝ)) = ((1 / |energy| : ℝ) : ℂ))
    {energy : ℝ} (henergy : gap ≤ |energy|) (coefficient : ℂ) :
    (∫ time : ℝ, (kernel time : ℂ) *
        (Complex.exp (Complex.I * (energy * time : ℝ)) *
          ((energy : ℂ) * coefficient))) =
      (if 0 < energy then (1 : ℂ) else -1) * coefficient := by
  rw [signPart_integral_eigenfactor,
    signPart_transform_factor hgap htransform henergy]

/-- Every entry of a unitary matrix has norm at most one. -/
private lemma signPart_unitary_entry_bound {q : ℕ}
    (unitaryOperator : Matrix.unitaryGroup (Occ q) ℂ) (row column : Occ q) :
    ‖unitaryOperator row column‖ ≤ 1 := by
  classical
  have hdiagonal := congrArg
    (fun matrix : FockOp q => (matrix column column).re)
    (Unitary.coe_star_mul_self unitaryOperator)
  have hnormSq (entry : ℂ) :
      Complex.normSq entry = entry.re * entry.re + entry.im * entry.im := rfl
  have hsum : ∑ occupation : Occ q, ‖unitaryOperator occupation column‖ ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.star_def,
      ← Complex.normSq_eq_norm_sq, hnormSq] using hdiagonal
  have hsquare : ‖unitaryOperator row column‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (fun occupation _ => sq_nonneg ‖unitaryOperator occupation column‖)
      (Finset.mem_univ row)
  nlinarith [norm_nonneg (unitaryOperator row column)]

/-- Conjugation by the propagator, written using its adjoint. -/
private noncomputable def signPart_evolve {q : ℕ}
    (operator : FockOp q) (time : ℝ) (middleOperator : FockOp q) : FockOp q :=
  signPart_propag operator time * middleOperator * (signPart_propag operator time)ᴴ

/-- Adjoint conjugation agrees with the exponential expression defining `signPart`. -/
private lemma signPart_evolve_eq {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) (time : ℝ) (middleOperator : FockOp q) :
    signPart_evolve operator time middleOperator =
      NormedSpace.exp (((time : ℂ) * Complex.I) • operator) * middleOperator *
        NormedSpace.exp (-((time : ℂ) * Complex.I) • operator) := by
  rw [signPart_evolve, signPart_propag_conjTranspose hHermitian]
  rfl

/-- Entries of a conjugated matrix have a bound that does not depend on time. -/
private lemma signPart_norm_evolve_le {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) (time : ℝ)
    (middleOperator : FockOp q) (row column : Occ q) :
    ‖signPart_evolve operator time middleOperator row column‖ ≤
      ∑ innerColumn, ∑ innerRow, ‖middleOperator innerRow innerColumn‖ := by
  classical
  rw [signPart_evolve, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun innerColumn _ => ?_)
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun innerRow _ => ?_)
  rw [norm_mul, norm_mul, Matrix.conjTranspose_apply, norm_star]
  have hleft : ‖signPart_propag operator time row innerRow‖ ≤ 1 :=
    signPart_unitary_entry_bound
      ⟨_, signPart_propag_mem hHermitian time⟩ row innerRow
  have hright : ‖signPart_propag operator time column innerColumn‖ ≤ 1 :=
    signPart_unitary_entry_bound
      ⟨_, signPart_propag_mem hHermitian time⟩ column innerColumn
  calc
    ‖signPart_propag operator time row innerRow‖ *
          ‖middleOperator innerRow innerColumn‖ *
          ‖signPart_propag operator time column innerColumn‖ ≤
        1 * ‖middleOperator innerRow innerColumn‖ * 1 := by gcongr
    _ = ‖middleOperator innerRow innerColumn‖ := by ring

/-- Each entry of a conjugated matrix is continuous in time. -/
private lemma signPart_continuous_evolve {q : ℕ}
    (operator middleOperator : FockOp q) (row column : Occ q) :
    Continuous fun time : ℝ => signPart_evolve operator time middleOperator row column := by
  unfold signPart_evolve
  exact (((signPart_continuous_propag operator).matrix_mul continuous_const).matrix_mul
    (signPart_continuous_propag operator).matrix_conjTranspose).matrix_elem row column

/-- Multiplying a conjugated matrix entry by the integrable kernel is integrable. -/
private lemma signPart_integrable_evolve {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {kernel : ℝ → ℝ}
    (hintegrable : Integrable kernel) (middleOperator : FockOp q) (row column : Occ q) :
    Integrable fun time : ℝ =>
      (kernel time : ℂ) * signPart_evolve operator time middleOperator row column := by
  refine (hintegrable.norm.mul_const
    (∑ innerColumn, ∑ innerRow, ‖middleOperator innerRow innerColumn‖)).mono'
      ?_ (.of_forall fun time => ?_)
  · exact hintegrable.ofReal.aestronglyMeasurable.mul
      (signPart_continuous_evolve operator middleOperator row column).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left
      (signPart_norm_evolve_le hHermitian time middleOperator row column) (norm_nonneg _)

/-- Matrix coefficients commute with an entrywise integral of integrable matrices. -/
private lemma signPart_dot_integral_mulVec {q : ℕ} {integrand : ℝ → FockOp q}
    (hintegrand : ∀ row column, Integrable fun time => integrand time row column)
    (leftVector rightVector : FockVec q) :
    star leftVector ⬝ᵥ
        ((fun row column => ∫ time, integrand time row column : FockOp q) *ᵥ rightVector) =
      ∫ time, star leftVector ⬝ᵥ (integrand time *ᵥ rightVector) := by
  classical
  simp only [dotProduct, Matrix.mulVec]
  rw [integral_finsetSum _ fun row _ => (integrable_finsetSum _ fun column _ =>
    (hintegrand row column).mul_const _).const_mul _]
  refine Finset.sum_congr rfl fun row _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun column _ =>
    (hintegrand row column).mul_const _]
  congr 1
  exact Finset.sum_congr rfl fun column _ => (integral_mul_const _ _).symm

/-- A Hermitian matrix acts on an eigenvector in the left slot by its real eigenvalue. -/
private lemma signPart_dot_operator_left {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {eigenvector : FockVec q} {energy : ℝ}
    (heigen : operator *ᵥ eigenvector = (energy : ℂ) • eigenvector)
    (vector : FockVec q) :
    star eigenvector ⬝ᵥ (operator *ᵥ vector) =
      (energy : ℂ) * (star eigenvector ⬝ᵥ vector) := by
  have hrow : star eigenvector ᵥ* operator = (energy : ℂ) • star eigenvector := by
    have hstar := Matrix.star_mulVec operator eigenvector
    rw [heigen, hHermitian.eq, star_smul] at hstar
    simpa using hstar.symm
  rw [Matrix.dotProduct_mulVec, hrow, smul_dotProduct, smul_eq_mul]

/-- Between eigenvectors, a commutator contributes the difference of their eigenvalues. -/
private lemma signPart_dot_commutator {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {leftEnergy rightEnergy : ℝ}
    {leftVector rightVector : FockVec q}
    (hleft : operator *ᵥ leftVector = (leftEnergy : ℂ) • leftVector)
    (hright : operator *ᵥ rightVector = (rightEnergy : ℂ) • rightVector)
    (rightOperator : FockOp q) :
    star leftVector ⬝ᵥ ((operator * rightOperator - rightOperator * operator) *ᵥ rightVector) =
      ((leftEnergy - rightEnergy : ℝ) : ℂ) *
        (star leftVector ⬝ᵥ (rightOperator *ᵥ rightVector)) := by
  simp only [Matrix.sub_mulVec, signPart_mulVec_assoc, dotProduct_sub,
    signPart_dot_operator_left hHermitian hleft, hright, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, Complex.ofReal_sub]
  ring

/-- Conjugation contributes the scalar phase of the eigenvalue difference. -/
private lemma signPart_dot_evolve {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {leftEnergy rightEnergy : ℝ}
    {leftVector rightVector : FockVec q}
    (hleft : operator *ᵥ leftVector = (leftEnergy : ℂ) • leftVector)
    (hright : operator *ᵥ rightVector = (rightEnergy : ℂ) • rightVector)
    (time : ℝ) (middleOperator : FockOp q) :
    star leftVector ⬝ᵥ (signPart_evolve operator time middleOperator *ᵥ rightVector) =
      Complex.exp (Complex.I * ((leftEnergy - rightEnergy) * time : ℝ)) *
        (star leftVector ⬝ᵥ (middleOperator *ᵥ rightVector)) := by
  have hbackwardRight : (signPart_propag operator time)ᴴ *ᵥ rightVector =
      Complex.exp (-((time : ℂ) * Complex.I) * rightEnergy) • rightVector := by
    rw [signPart_propag_conjTranspose hHermitian]
    exact signPart_backward_propag_eigen hright time
  have hbackwardLeft : (signPart_propag operator time)ᴴ *ᵥ leftVector =
      Complex.exp (-((time : ℂ) * Complex.I) * leftEnergy) • leftVector := by
    rw [signPart_propag_conjTranspose hHermitian]
    exact signPart_backward_propag_eigen hleft time
  have hrow : star leftVector ᵥ* signPart_propag operator time =
      Complex.exp ((time : ℂ) * Complex.I * leftEnergy) • star leftVector := by
    have hstar := Matrix.star_mulVec (signPart_propag operator time)ᴴ leftVector
    rw [hbackwardLeft, Matrix.conjTranspose_conjTranspose, star_smul,
      Complex.star_def, ← Complex.exp_conj] at hstar
    rw [← hstar]
    congr 2
    simp
  rw [signPart_evolve, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hrow, hbackwardRight, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Scalar multiplication of a Fock matrix is entrywise complex multiplication. -/
private lemma signPart_smul_entry {q : ℕ} (scalar : ℂ) (operator : FockOp q)
    (row column : Occ q) :
    (scalar • operator) row column = scalar * operator row column := by
  rfl

/-- The defining integral can be written using adjoint conjugation. -/
private lemma signPart_eq_integral_evolve {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) (kernel : ℝ → ℝ) (rightOperator : FockOp q) :
    signPart operator kernel rightOperator =
      fun row column => ∫ time : ℝ, (kernel time : ℂ) *
        signPart_evolve operator time
          (operator * rightOperator - rightOperator * operator) row column := by
  funext row column
  unfold signPart
  apply integral_congr_ae
  filter_upwards [] with time
  rw [signPart_evolve_eq hHermitian]

/-- The matrix coefficient of `signPart` is its scalar spectral integral. -/
lemma signPart_dot_eigen {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {kernel : ℝ → ℝ}
    (hintegrable : Integrable kernel) {leftEnergy rightEnergy : ℝ}
    {leftVector rightVector : FockVec q}
    (hleft : operator *ᵥ leftVector = (leftEnergy : ℂ) • leftVector)
    (hright : operator *ᵥ rightVector = (rightEnergy : ℂ) • rightVector)
    (rightOperator : FockOp q) :
    star leftVector ⬝ᵥ (signPart operator kernel rightOperator *ᵥ rightVector) =
      (((leftEnergy - rightEnergy : ℝ) : ℂ) *
        (∫ time : ℝ, (kernel time : ℂ) *
          Complex.exp (Complex.I * ((leftEnergy - rightEnergy) * time : ℝ)))) *
        (star leftVector ⬝ᵥ (rightOperator *ᵥ rightVector)) := by
  have hentryIntegral := signPart_dot_integral_mulVec
    (integrand := fun time => (kernel time : ℂ) •
      signPart_evolve operator time (operator * rightOperator - rightOperator * operator))
    (fun row column => signPart_integrable_evolve hHermitian hintegrable _ row column)
    leftVector rightVector
  have hformula :
      star leftVector ⬝ᵥ (signPart operator kernel rightOperator *ᵥ rightVector) =
        ∫ time : ℝ, (kernel time : ℂ) *
          (star leftVector ⬝ᵥ
            (signPart_evolve operator time
              (operator * rightOperator - rightOperator * operator) *ᵥ rightVector)) := by
    rw [signPart_eq_integral_evolve hHermitian]
    simpa only [Matrix.smul_mulVec, dotProduct_smul,
      signPart_smul_entry, smul_eq_mul] using hentryIntegral
  calc
    _ = ∫ time : ℝ, (kernel time : ℂ) *
        (Complex.exp (Complex.I * ((leftEnergy - rightEnergy) * time : ℝ)) *
          (((leftEnergy - rightEnergy : ℝ) : ℂ) *
            (star leftVector ⬝ᵥ (rightOperator *ᵥ rightVector)))) := by
      rw [hformula]
      apply integral_congr_ae
      filter_upwards [] with time
      rw [signPart_dot_evolve hHermitian hleft hright,
        signPart_dot_commutator hHermitian hleft hright]
    _ = _ := signPart_integral_eigenfactor kernel _ _

/-- Eigenvectors of a Hermitian matrix at distinct real energies are orthogonal. -/
lemma signPart_eigen_orthogonal {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {leftEnergy rightEnergy : ℝ}
    {leftVector rightVector : FockVec q}
    (hleft : operator *ᵥ leftVector = (leftEnergy : ℂ) • leftVector)
    (hright : operator *ᵥ rightVector = (rightEnergy : ℂ) • rightVector)
    (hdistinct : leftEnergy ≠ rightEnergy) :
    star leftVector ⬝ᵥ rightVector = 0 := by
  have hscalar :
      (leftEnergy : ℂ) * (star leftVector ⬝ᵥ rightVector) =
        (rightEnergy : ℂ) * (star leftVector ⬝ᵥ rightVector) := by
    calc
      _ = star leftVector ⬝ᵥ (operator *ᵥ rightVector) :=
        (signPart_dot_operator_left hHermitian hleft rightVector).symm
      _ = _ := by rw [hright, dotProduct_smul, smul_eq_mul]
  have hproduct :
      ((leftEnergy : ℂ) - (rightEnergy : ℂ)) *
        (star leftVector ⬝ᵥ rightVector) = 0 := by
    rw [sub_mul, hscalar, sub_self]
  exact (mul_eq_zero.mp hproduct).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast hdistinct))

/-- Testing the ground column against an eigenvector gives the desired projection formula. -/
private lemma signPart_ground_column_coefficient {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {gap : ℝ} (hgap : 0 < gap)
    {groundVector : FockVec q} (hground : IsFockGround operator gap groundVector)
    {kernel : ℝ → ℝ} (hintegrable : Integrable kernel)
    (htransform : ∀ energy : ℝ, gap ≤ |energy| →
      ∫ time : ℝ, (kernel time : ℂ) *
        Complex.exp (Complex.I * (energy * time : ℝ)) = ((1 / |energy| : ℝ) : ℂ))
    (rightOperator : FockOp q) {energy : ℝ} {vector : FockVec q}
    (heigen : operator *ᵥ vector = (energy : ℂ) • vector) :
    star vector ⬝ᵥ (signPart operator kernel rightOperator *ᵥ groundVector) =
      star vector ⬝ᵥ (rightOperator *ᵥ groundVector -
        (star groundVector ⬝ᵥ (rightOperator *ᵥ groundVector)) • groundVector) := by
  by_cases hvectorZero : vector = 0
  · simp [hvectorZero]
  have hformula := signPart_dot_eigen hHermitian hintegrable heigen hground.2.1 rightOperator
  by_cases henergy : energy = sInf (spec operator)
  · have hzero : star vector ⬝ᵥ (signPart operator kernel rightOperator *ᵥ groundVector) = 0 := by
      simpa only [henergy, sub_self, Complex.ofReal_zero, zero_mul] using hformula
    rw [hzero]
    obtain ⟨coefficient, hequal⟩ := hground.2.2.1 vector
      (by simpa only [henergy] using heigen)
    rw [hequal]
    simp only [star_smul, smul_dotProduct, dotProduct_sub, dotProduct_smul,
      hground.1, smul_eq_mul]
    ring
  · have hbound := signPart_ground_gap hground hvectorZero heigen henergy
    have hpositive : 0 < energy - sInf (spec operator) := by
      have hseparation := hground.2.2.2 energy ⟨vector, hvectorZero, heigen⟩ henergy
      linarith
    have horthogonal := signPart_eigen_orthogonal hHermitian heigen hground.2.1 henergy
    rw [hformula, signPart_transform_factor hgap htransform hbound,
      if_pos hpositive, one_mul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      horthogonal, mul_zero, sub_zero]

/-- Testing the ground row against an eigenvector gives the negative projection formula. -/
private lemma signPart_ground_row_coefficient {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {gap : ℝ} (hgap : 0 < gap)
    {groundVector : FockVec q} (hground : IsFockGround operator gap groundVector)
    {kernel : ℝ → ℝ} (hintegrable : Integrable kernel)
    (htransform : ∀ energy : ℝ, gap ≤ |energy| →
      ∫ time : ℝ, (kernel time : ℂ) *
        Complex.exp (Complex.I * (energy * time : ℝ)) = ((1 / |energy| : ℝ) : ℂ))
    (rightOperator : FockOp q) {energy : ℝ} {vector : FockVec q}
    (heigen : operator *ᵥ vector = (energy : ℂ) • vector) :
    star groundVector ⬝ᵥ (signPart operator kernel rightOperator *ᵥ vector) =
      -(star groundVector ⬝ᵥ (rightOperator *ᵥ vector)) +
        (star groundVector ⬝ᵥ (rightOperator *ᵥ groundVector)) *
          (star groundVector ⬝ᵥ vector) := by
  by_cases hvectorZero : vector = 0
  · simp [hvectorZero]
  have hformula := signPart_dot_eigen hHermitian hintegrable hground.2.1 heigen rightOperator
  by_cases henergy : energy = sInf (spec operator)
  · have hzero : star groundVector ⬝ᵥ (signPart operator kernel rightOperator *ᵥ vector) = 0 := by
      simpa only [henergy, sub_self, Complex.ofReal_zero, zero_mul] using hformula
    rw [hzero]
    obtain ⟨coefficient, hequal⟩ := hground.2.2.1 vector
      (by simpa only [henergy] using heigen)
    rw [hequal]
    simp only [Matrix.mulVec_smul, dotProduct_smul, hground.1, smul_eq_mul]
    ring
  · have hbound : gap ≤ |sInf (spec operator) - energy| := by
      rw [abs_sub_comm]
      exact signPart_ground_gap hground hvectorZero heigen henergy
    have hnotpositive : ¬ 0 < sInf (spec operator) - energy := by
      have hseparation := hground.2.2.2 energy ⟨vector, hvectorZero, heigen⟩ henergy
      linarith
    have horthogonal := signPart_eigen_orthogonal hHermitian hground.2.1 heigen
      (fun hequal => henergy hequal.symm)
    rw [hformula, signPart_transform_factor hgap htransform hbound,
      if_neg hnotpositive, neg_one_mul, horthogonal, mul_zero, add_zero]

/-- Equality of coefficients against an orthonormal eigenbasis implies equality of vectors. -/
lemma signPart_eq_of_eigen_coefficients {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {leftVector rightVector : FockVec q}
    (hcoefficients : ∀ index : Occ q,
      star ⇑(hHermitian.eigenvectorBasis index) ⬝ᵥ leftVector =
        star ⇑(hHermitian.eigenvectorBasis index) ⬝ᵥ rightVector) :
    leftVector = rightVector := by
  classical
  let unitaryOperator : Matrix.unitaryGroup (Occ q) ℂ := hHermitian.eigenvectorUnitary
  have htransformed :
      star (unitaryOperator : FockOp q) *ᵥ leftVector =
        star (unitaryOperator : FockOp q) *ᵥ rightVector := by
    funext index
    simpa [Matrix.mulVec, dotProduct, Matrix.star_eq_conjTranspose,
      unitaryOperator] using hcoefficients index
  have hmultiplied := congrArg
    (fun vector : FockVec q => (unitaryOperator : FockOp q) *ᵥ vector) htransformed
  have hunitary :
      (unitaryOperator : FockOp q) * star (unitaryOperator : FockOp q) = 1 :=
    Unitary.coe_mul_star_self unitaryOperator
  simpa only [Matrix.mulVec_mulVec, hunitary, Matrix.one_mulVec] using hmultiplied

/-- Equality of row evaluations on the eigenbasis implies equality of rows. -/
lemma signPart_row_eq_of_eigen_coefficients {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {leftRow rightRow : FockVec q}
    (hcoefficients : ∀ index : Occ q,
      leftRow ⬝ᵥ ⇑(hHermitian.eigenvectorBasis index) =
        rightRow ⬝ᵥ ⇑(hHermitian.eigenvectorBasis index)) :
    leftRow = rightRow := by
  classical
  let unitaryOperator : Matrix.unitaryGroup (Occ q) ℂ := hHermitian.eigenvectorUnitary
  have htransformed :
      leftRow ᵥ* (unitaryOperator : FockOp q) =
        rightRow ᵥ* (unitaryOperator : FockOp q) := by
    funext index
    simpa [Matrix.vecMul, dotProduct, unitaryOperator] using hcoefficients index
  have hmultiplied := congrArg
    (fun rowVector : FockVec q => rowVector ᵥ* star (unitaryOperator : FockOp q)) htransformed
  have hunitary :
      (unitaryOperator : FockOp q) * star (unitaryOperator : FockOp q) = 1 :=
    Unitary.coe_mul_star_self unitaryOperator
  simpa only [Matrix.vecMul_vecMul, hunitary, Matrix.vecMul_one] using hmultiplied

/-- The ground column and row identities imply both desired expectation identities. -/
private lemma signPart_expectations_of_actions {q : ℕ}
    (groundVector : FockVec q) (leftOperator rightOperator correction : FockOp q)
    (hcolumn : correction *ᵥ groundVector =
      rightOperator *ᵥ groundVector -
        (star groundVector ⬝ᵥ (rightOperator *ᵥ groundVector)) • groundVector)
    (hrow : ∀ vector : FockVec q,
      star groundVector ⬝ᵥ (correction *ᵥ vector) =
        -(star groundVector ⬝ᵥ (rightOperator *ᵥ vector)) +
          (star groundVector ⬝ᵥ (rightOperator *ᵥ groundVector)) *
            (star groundVector ⬝ᵥ vector)) :
    star groundVector ⬝ᵥ ((leftOperator * (rightOperator + correction)) *ᵥ groundVector) =
        2 * (star groundVector ⬝ᵥ ((leftOperator * rightOperator) *ᵥ groundVector)) -
          (star groundVector ⬝ᵥ (leftOperator *ᵥ groundVector)) *
            (star groundVector ⬝ᵥ (rightOperator *ᵥ groundVector)) ∧
      star groundVector ⬝ᵥ (((rightOperator + correction) * leftOperator) *ᵥ groundVector) =
        (star groundVector ⬝ᵥ (leftOperator *ᵥ groundVector)) *
          (star groundVector ⬝ᵥ (rightOperator *ᵥ groundVector)) := by
  constructor
  · rw [signPart_mulVec_assoc, Matrix.add_mulVec, hcolumn]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      signPart_mulVec_assoc]
    ring
  · rw [signPart_mulVec_assoc, Matrix.add_mulVec, dotProduct_add, hrow]
    ring

/-- The remaining spectral step identifies the ground column and row of `signPart`. -/
private lemma signPart_ground_actions {q : ℕ} {operator : FockOp q}
    (hHermitian : operator.IsHermitian) {gap : ℝ} (hgap : 0 < gap)
    {groundVector : FockVec q} (hground : IsFockGround operator gap groundVector)
    {kernel : ℝ → ℝ} (hintegrable : Integrable kernel)
    (heven : ∀ time, kernel (-time) = kernel time)
    (htransform : ∀ energy : ℝ, gap ≤ |energy| →
      ∫ time : ℝ, (kernel time : ℂ) *
        Complex.exp (Complex.I * (energy * time : ℝ)) = ((1 / |energy| : ℝ) : ℂ))
    (rightOperator : FockOp q) :
    signPart operator kernel rightOperator *ᵥ groundVector =
        rightOperator *ᵥ groundVector -
          (star groundVector ⬝ᵥ (rightOperator *ᵥ groundVector)) • groundVector ∧
      ∀ vector : FockVec q,
        star groundVector ⬝ᵥ (signPart operator kernel rightOperator *ᵥ vector) =
          -(star groundVector ⬝ᵥ (rightOperator *ᵥ vector)) +
            (star groundVector ⬝ᵥ (rightOperator *ᵥ groundVector)) *
              (star groundVector ⬝ᵥ vector) := by
  classical
  constructor
  · apply signPart_eq_of_eigen_coefficients hHermitian
    intro index
    exact signPart_ground_column_coefficient hHermitian hgap hground hintegrable
      htransform rightOperator (hHermitian.mulVec_eigenvectorBasis index)
  · have hrow :
        star groundVector ᵥ* signPart operator kernel rightOperator =
          -(star groundVector ᵥ* rightOperator) +
            (star groundVector ⬝ᵥ (rightOperator *ᵥ groundVector)) • star groundVector := by
      apply signPart_row_eq_of_eigen_coefficients hHermitian
      intro index
      simpa only [Matrix.dotProduct_mulVec, add_dotProduct, neg_dotProduct,
        smul_dotProduct, smul_eq_mul] using
        signPart_ground_row_coefficient hHermitian hgap hground hintegrable
          htransform rightOperator (hHermitian.mulVec_eigenvectorBasis index)
    intro vector
    rw [Matrix.dotProduct_mulVec, hrow, add_dotProduct, neg_dotProduct,
      smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec]

/-- `⟨M (N + R)⟩ = 2 ⟨M N⟩ - ⟨M⟩ ⟨N⟩` and `⟨(N + R) M⟩ = ⟨M⟩ ⟨N⟩` in the ground vector. -/
theorem signPart_expectation {q : ℕ} {A : FockOp q} (hA : A.IsHermitian) {Δ : ℝ} (hΔ : 0 < Δ)
    {Ω : FockVec q} (h : IsFockGround A Δ Ω) {j : ℝ → ℝ} (hj : Integrable j)
    (heven : ∀ t, j (-t) = j t)
    (htrans : ∀ E : ℝ, Δ ≤ |E| →
      ∫ t : ℝ, (j t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) = ((1 / |E| : ℝ) : ℂ))
    (M N : FockOp q) :
    star Ω ⬝ᵥ ((M * (N + signPart A j N)) *ᵥ Ω) =
        2 * (star Ω ⬝ᵥ ((M * N) *ᵥ Ω)) - (star Ω ⬝ᵥ (M *ᵥ Ω)) * (star Ω ⬝ᵥ (N *ᵥ Ω)) ∧
      star Ω ⬝ᵥ (((N + signPart A j N) * M) *ᵥ Ω) =
        (star Ω ⬝ᵥ (M *ᵥ Ω)) * (star Ω ⬝ᵥ (N *ᵥ Ω)) := by
  obtain ⟨hcolumn, hrow⟩ := signPart_ground_actions hA hΔ h hj heven htrans N
  exact signPart_expectations_of_actions Ω M N (signPart A j N) hcolumn hrow

/-- The entries of the integrand of `signPart` are integrable. -/
lemma integrable_signPart {q : ℕ} {A : FockOp q} (hA : A.IsHermitian) {j : ℝ → ℝ} (hj : Integrable j)
    (M : FockOp q) (S T : Occ q) :
    Integrable fun t : ℝ => (j t : ℂ) * (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * M *
      NormedSpace.exp (-((t : ℂ) * Complex.I) • A)) S T := by
  simpa only [signPart_evolve_eq hA] using signPart_integrable_evolve hA hj M S T

end LaughlinFQHE.Sphere
