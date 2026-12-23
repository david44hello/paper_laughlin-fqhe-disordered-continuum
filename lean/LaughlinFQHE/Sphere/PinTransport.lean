/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.PinPotential
public import LaughlinFQHE.Sphere.PinRows

/-!
# The flow of the pinning path transports a zero mode

`K(s) = ∫ j(t) e^{itH(s)} V(s) e^{-itH(s)} dt` with the kernel `j` whose transform is `1/|E|` beyond the gap. The flow
`U' = -i K U` maps a zero mode `Φ` to a multiple of `T(s) Φ`, if `Φ` is unique for its particle number and total
angular momentum.
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate Topology
open MeasureTheory

/-- `∫ j(t) e^{itA} M e^{-itA} dt`, by entries. -/
noncomputable def filterOp {q : ℕ} (A M : FockOp q) (j : ℝ → ℝ) : FockOp q := fun S T =>
  ∫ t : ℝ, (j t : ℂ) * (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * M *
    NormedSpace.exp (-((t : ℂ) * Complex.I) • A)) S T

/-- `K(s) = ∫ j(t) e^{itH(s)} V(s) e^{-itH(s)} dt`. -/
noncomputable def pathGen (q : ℕ) (j : ℝ → ℝ) (s : ℝ) : FockOp q :=
  filterOp (pathHam q s) (pathPot q s) j

/-- `U(0) = 1` and `U' = -i K U`, by entries. -/
structure IsMatrixFlow {q : ℕ} (K U : ℝ → FockOp q) : Prop where
  zero : U 0 = 1
  deriv : ∀ (s : ℝ) (S T : Occ q),
    HasDerivAt (fun r => U r S T) ((-Complex.I • (K s * U s)) S T) s

/-! ## 1. Diagonal structure of `logWeight` and `pinDiag` -/

/-- The real diagonal weight `∑_{j ∈ S} ½ log(1 + j)` on an occupation set `S`. -/
private noncomputable def logWeightVal {q : ℕ} (S : Occ q) : ℝ :=
  ∑ j ∈ S, 1 / 2 * Real.log (1 + (j.val : ℝ))

/-- `c_i* c_i` is the diagonal number operator of orbital `i`. -/
private lemma annihilate_conjTranspose_mul_self {q : ℕ} (i : Orbital q) (S T : Occ q) :
    ((annihilate q i)ᴴ * annihilate q i) S T = if S = T ∧ i ∈ S then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : S = T ∧ i ∈ S
  · rcases h with ⟨rfl, hi⟩
    rw [if_pos ⟨rfl, hi⟩, Finset.sum_eq_single (S.erase i)]
    · simp only [Matrix.conjTranspose_apply, annihilate, hi, and_true, if_true,
        star_pow, star_neg, star_one]
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    · intro R _ hR
      simp [Matrix.conjTranspose_apply, annihilate, hR]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun R _ => ?_
    simp only [Matrix.conjTranspose_apply, annihilate]
    split_ifs with h1 h2
    · exfalso
      apply h
      have hST : S = T := by
        rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, ← h1.2, ← h2.2]
      exact ⟨hST, h1.1⟩
    · simp
    · simp
    · simp

/-- The second quantization of a diagonal operator is diagonal with the sums of occupied weights. -/
private lemma secondQuant_diagonal {q : ℕ} (d : Orbital q → ℂ) :
    secondQuant q (Matrix.diagonal d) = Matrix.diagonal fun S => ∑ j ∈ S, d j := by
  ext S T
  simp only [secondQuant, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  have hinner : ∀ i : Orbital q,
      ∑ j : Orbital q, (if i = j then d i else 0) * ((annihilate q i)ᴴ * annihilate q j) S T =
        d i * (if S = T ∧ i ∈ S then 1 else 0) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [annihilate_conjTranspose_mul_self]
    · intro j _ hji; simp [hji.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  by_cases hST : S = T
  · subst hST
    simp only [true_and, mul_ite, mul_one, mul_zero, if_true]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  · simp [hST]

/-- `logWeight q` is diagonal with real entries `logWeightVal S`. -/
private lemma logWeight_eq_diagonal (q : ℕ) :
    logWeight q = Matrix.diagonal fun S => (logWeightVal S : ℂ) := by
  rw [logWeight, secondQuant_diagonal]
  congr 1; ext S
  simp [logWeightVal]

/-- `pinDiag q s` is diagonal with entries `exp(s * logWeightVal S)`. -/
private lemma pinDiag_eq_exp (q : ℕ) (s : ℝ) :
    pinDiag q s = Matrix.diagonal fun S => (Real.exp (s * logWeightVal S) : ℂ) := by
  rw [pinDiag]
  congr 1; ext S; congr 1
  rw [logWeightVal, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : (0 : ℝ) < 1 + (j.val : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hj]
  congr 1; ring

/-- `pinDiag q s` and `pinDiag q (-s)` are mutual inverses. -/
private lemma pinDiag_mul_neg (q : ℕ) (s : ℝ) :
    pinDiag q s * pinDiag q (-s) = 1 ∧ pinDiag q (-s) * pinDiag q s = 1 := by
  have hmul : ∀ a : ℝ, pinDiag q a * pinDiag q (-a) = 1 := by
    intro a
    rw [pinDiag_eq_exp, pinDiag_eq_exp, Matrix.diagonal_mul_diagonal]
    have h1 : (fun S : Occ q =>
        (Real.exp (a * logWeightVal S) : ℂ) * (Real.exp (-a * logWeightVal S) : ℂ)) =
        fun _ => (1 : ℂ) := by
      ext S
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      simp
    rw [h1, Matrix.diagonal_one]
  exact ⟨hmul s, by simpa using hmul (-s)⟩

/-! ## 2. Inner product helpers and matrix exponential in an eigenbasis -/

/-- Scalar multiplication of a matrix pulls out of `mulVec`. -/
private lemma smul_mulVec' {q : ℕ} (c : ℂ) (A : FockOp q) (v : FockVec q) :
    (c • A) *ᵥ v = c • (A *ᵥ v) := by
  ext S; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Scalar multiplication of a vector pulls out of `mulVec`. -/
private lemma mulVec_smul' {q : ℕ} (A : FockOp q) (c : ℂ) (v : FockVec q) :
    A *ᵥ (c • v) = c • (A *ᵥ v) := by
  ext S
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by ring

/-- Adjointness of `conjTranspose` for the Hermitian inner product `star u ⬝ᵥ v`. -/
private lemma star_dotProduct_mulVec {q : ℕ} (A : FockOp q) (u v : FockVec q) :
    star u ⬝ᵥ (A *ᵥ v) = star (Aᴴ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    Complex.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by ring

/-- Conjugating the Hermitian inner product swaps its two arguments. -/
private lemma conj_star_dotProduct {q : ℕ} (u v : FockVec q) :
    conj (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun S _ => mul_comm _ _

/-- For any complex number `z`, `conj z * z` equals `‖z‖²`. -/
private lemma conj_mul_self_eq_norm_sq (z : ℂ) :
    conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  let u : FockVec 0 := fun S => if S = (∅ : Occ 0) then z else 0
  have h1 : sqNorm u = (conj z * z).re := by
    rw [sqNorm]
    congr 1
    simp only [dotProduct, Pi.star_apply, Complex.star_def, u]
    rw [Finset.sum_eq_single (∅ : Occ 0)]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : sqNorm u = ‖z‖ ^ 2 := by
    rw [sqNorm_eq, Finset.sum_eq_single (∅ : Occ 0)]
    · simp [u]
    · intro S _ hS; simp [u, hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply Complex.ext
  · rw [Complex.ofReal_re, ← h2, h1]
  · simp only [Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

/-- The Hermitian inner product of a Fock vector with itself equals its real squared norm. -/
private lemma star_dotProduct_self_eq_sqNorm {q : ℕ} (v : FockVec q) :
    star v ⬝ᵥ v = (sqNorm v : ℂ) := by
  rw [sqNorm_eq, Complex.ofReal_sum]
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  exact Finset.sum_congr rfl fun S _ => conj_mul_self_eq_norm_sq (v S)

/-- Matrix entries of a conjugation `W * B * Wᴴ`. -/
private lemma conj_matrix_apply {q : ℕ} (W B : FockOp q) (S T : Occ q) :
    (W * B * Wᴴ) S T = ∑ k : Occ q, ∑ l : Occ q, W S k * B k l * conj (W T l) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Spectral diagonalization of a Hermitian Fock operator into a unitary matrix and real eigenvalues. -/
private lemma hermitian_diag {q : ℕ} {H : FockOp q} (hH : H.IsHermitian) :
    ∃ (W : FockOp q) (e : Occ q → ℝ), W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      H = W * Matrix.diagonal (fun k => (e k : ℂ)) * Wᴴ := by
  refine ⟨(hH.eigenvectorUnitary : FockOp q), hH.eigenvalues, ?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.prop.2
  · simpa [Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.prop.1
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem

open scoped Matrix.Norms.Operator in
/-- The exponential of a matrix acts exponentially on each eigenvector. -/
private lemma exp_mulVec_of_eigen {q : ℕ}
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

/-- The matrix exponential of a unitarily diagonalized matrix is the unitary conjugation of the complex exponential. -/
private lemma exp_conj_diagonal {q : ℕ} (W : FockOp q) (hWW : W * Wᴴ = 1) (hW'W : Wᴴ * W = 1)
    (d : Occ q → ℂ) :
    NormedSpace.exp (W * Matrix.diagonal d * Wᴴ) =
      W * Matrix.diagonal (fun k => Complex.exp (d k)) * Wᴴ := by
  set M : FockOp q := W * Matrix.diagonal d * Wᴴ
  have hMW : M * W = W * Matrix.diagonal d := by
    simp only [M, Matrix.mul_assoc, hW'W, Matrix.mul_one]
  have heig : ∀ k : Occ q, M *ᵥ (fun S => W S k) = d k • (fun S => W S k) := by
    intro k; ext S
    have hS := congr_fun (congr_fun hMW S) k
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at hS
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [hS, mul_comm]
  have hexpW : NormedSpace.exp M * W = W * Matrix.diagonal (fun k => Complex.exp (d k)) := by
    ext S k
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hk := congr_fun (exp_mulVec_of_eigen (heig k)) S
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
    rw [hk, mul_comm]
  calc NormedSpace.exp M
      = NormedSpace.exp M * (W * Wᴴ) := by rw [hWW, Matrix.mul_one]
    _ = (NormedSpace.exp M * W) * Wᴴ := by rw [Matrix.mul_assoc]
    _ = W * Matrix.diagonal (fun k => Complex.exp (d k)) * Wᴴ := by rw [hexpW]

/-! ## 3. Eigenbasis representation and Hermiticity of the flow generator -/

/-- Fourier transform of the real filter kernel `j` at frequency `E`. -/
private noncomputable def kernelTransform (j : ℝ → ℝ) (E : ℝ) : ℂ :=
  ∫ t : ℝ, (j t : ℂ) * Complex.exp (Complex.I * ((E * t : ℝ) : ℂ))

/-- Multiplying an integrable real kernel by a complex phase `e^{i E t}` stays integrable. -/
private lemma integrable_kernel_phase {j : ℝ → ℝ} (hj : Integrable j) (E : ℝ) :
    Integrable fun t : ℝ => (j t : ℂ) * Complex.exp (Complex.I * ((E * t : ℝ) : ℂ)) := by
  refine hj.norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hj.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]

/-- Conjugating the Fourier transform of a real kernel negates the frequency. -/
private lemma conj_kernelTransform (j : ℝ → ℝ) (E : ℝ) :
    conj (kernelTransform j E) = kernelTransform j (-E) := by
  have h : Complex.conjCLE (∫ t : ℝ, (j t : ℂ) * Complex.exp (Complex.I * ((E * t : ℝ) : ℂ))) =
      ∫ t : ℝ, Complex.conjCLE ((j t : ℂ) * Complex.exp (Complex.I * ((E * t : ℝ) : ℂ))) := by
    first
    | exact Complex.conjCLE.integral_comp_comm _
    | exact (Complex.conjCLE.integral_comp_comm _).symm
  simp only [Complex.conjCLE_apply] at h
  rw [kernelTransform, kernelTransform, h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal]
  first | rw [← Complex.exp_conj] | rw [Complex.exp_conj]
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [show -Complex.I * ((E * t : ℝ) : ℂ) = Complex.I * ((-E * t : ℝ) : ℂ) by push_cast; ring]

/-- Matrix entries of `e^{itH} M e^{-itH}` in a unitary eigenbasis of `H`. -/
private lemma exp_conj_mul_apply {q : ℕ} {H M W : FockOp q} {e : Occ q → ℝ}
    (hWW : W * Wᴴ = 1) (hW'W : Wᴴ * W = 1)
    (hH : H = W * Matrix.diagonal (fun k => (e k : ℂ)) * Wᴴ) (t : ℝ) (S T : Occ q) :
    (NormedSpace.exp (((t : ℂ) * Complex.I) • H) * M *
        NormedSpace.exp (-((t : ℂ) * Complex.I) • H)) S T =
      ∑ k : Occ q, ∑ l : Occ q,
        (W S k * (Wᴴ * M * W) k l * conj (W T l)) *
          Complex.exp (Complex.I * (((e k - e l) * t : ℝ) : ℂ)) := by
  have hpos : ((t : ℂ) * Complex.I) • H =
      W * Matrix.diagonal (fun k => (t : ℂ) * Complex.I * (e k : ℂ)) * Wᴴ := by
    rw [hH, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2; ext a b; simp [Matrix.diagonal_apply]
  have hneg : -((t : ℂ) * Complex.I) • H =
      W * Matrix.diagonal (fun k => -((t : ℂ) * Complex.I * (e k : ℂ))) * Wᴴ := by
    rw [hH, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2; ext a b; simp [Matrix.diagonal_apply]
  rw [hpos, hneg, exp_conj_diagonal W hWW hW'W, exp_conj_diagonal W hWW hW'W]
  have hprod :
      (W * Matrix.diagonal (fun k => Complex.exp ((t : ℂ) * Complex.I * (e k : ℂ))) * Wᴴ) * M *
        (W * Matrix.diagonal (fun k => Complex.exp (-((t : ℂ) * Complex.I * (e k : ℂ)))) * Wᴴ) =
      W * (Matrix.diagonal (fun k => Complex.exp ((t : ℂ) * Complex.I * (e k : ℂ))) *
        (Wᴴ * M * W) *
        Matrix.diagonal (fun k => Complex.exp (-((t : ℂ) * Complex.I * (e k : ℂ))))) * Wᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hprod, conj_matrix_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hexp : Complex.exp ((t : ℂ) * Complex.I * (e k : ℂ)) *
      Complex.exp (-((t : ℂ) * Complex.I * (e l : ℂ))) =
      Complex.exp (Complex.I * (((e k - e l) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc W S k * (Complex.exp ((t : ℂ) * Complex.I * (e k : ℂ)) * (Wᴴ * M * W) k l *
          Complex.exp (-((t : ℂ) * Complex.I * (e l : ℂ)))) * conj (W T l)
      = W S k * (Wᴴ * M * W) k l * conj (W T l) *
          (Complex.exp ((t : ℂ) * Complex.I * (e k : ℂ)) *
            Complex.exp (-((t : ℂ) * Complex.I * (e l : ℂ)))) := by ring
    _ = W S k * (Wᴴ * M * W) k l * conj (W T l) *
          Complex.exp (Complex.I * (((e k - e l) * t : ℝ) : ℂ)) := by rw [hexp]

/-- In a unitary eigenbasis of `H`, `filterOp H M j` acts entrywise by `kernelTransform j (e k - e l)`. -/
private lemma filterOp_eq_conj_hadamard {q : ℕ} {H M W : FockOp q} {e : Occ q → ℝ}
    (hWW : W * Wᴴ = 1) (hW'W : Wᴴ * W = 1)
    (hH : H = W * Matrix.diagonal (fun k => (e k : ℂ)) * Wᴴ)
    {j : ℝ → ℝ} (hj : Integrable j) :
    filterOp H M j =
      W * Matrix.of (fun k l => kernelTransform j (e k - e l) * (Wᴴ * M * W) k l) * Wᴴ := by
  ext S T
  rw [filterOp, conj_matrix_apply]
  have hint : ∀ k l : Occ q, Integrable fun t : ℝ =>
      (W S k * (Wᴴ * M * W) k l * conj (W T l)) *
        ((j t : ℂ) * Complex.exp (Complex.I * (((e k - e l) * t : ℝ) : ℂ))) := fun k l =>
    (integrable_kernel_phase hj (e k - e l)).const_mul _
  have hrew : (fun t : ℝ => (j t : ℂ) * (NormedSpace.exp (((t : ℂ) * Complex.I) • H) * M *
        NormedSpace.exp (-((t : ℂ) * Complex.I) • H)) S T) =
      fun t : ℝ => ∑ k : Occ q, ∑ l : Occ q, (W S k * (Wᴴ * M * W) k l * conj (W T l)) *
        ((j t : ℂ) * Complex.exp (Complex.I * (((e k - e l) * t : ℝ) : ℂ))) := by
    funext t
    rw [exp_conj_mul_apply hWW hW'W hH t S T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hrew, integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hint k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finset_sum _ fun l _ => hint k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, Matrix.of_apply]
  dsimp only [kernelTransform]
  ring

/-- The pinning path potential `V(s) = i[H(s), D]` is Hermitian. -/
private lemma pathPot_isHermitian {q : ℕ} (hq : 1 ≤ q) (s : ℝ) : (pathPot q s).IsHermitian := by
  have hH : (pathHam q s).IsHermitian := (pathHam_symmetry hq s).1
  have hD : (logWeight q).IsHermitian := by
    rw [logWeight_eq_diagonal]
    ext S T
    by_cases hST : S = T
    · subst hST; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hST, Ne.symm hST]
  rw [pathPot_eq hq s, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_I, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hH.eq, hD.eq, ← neg_sub, smul_neg, neg_smul, neg_neg]

/-- The generator `K(s)` of the pinning flow is Hermitian. -/
private lemma pathGen_isHermitian {q : ℕ} (hq : 1 ≤ q) {j : ℝ → ℝ} (hj : Integrable j) (s : ℝ) :
    (pathGen q j s).IsHermitian := by
  obtain ⟨W, e, hWW, hW'W, hH⟩ := hermitian_diag (pathHam_symmetry hq s).1
  have hV : (pathPot q s).IsHermitian := pathPot_isHermitian hq s
  rw [pathGen, filterOp_eq_conj_hadamard hWW hW'W hH hj]
  set B : FockOp q :=
    Matrix.of fun k l => kernelTransform j (e k - e l) * (Wᴴ * pathPot q s * W) k l
  have hB : B.IsHermitian := by
    ext k l
    simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_mul]
    rw [conj_kernelTransform j (e l - e k), neg_sub]
    have hM : conj ((Wᴴ * pathPot q s * W) l k) = (Wᴴ * pathPot q s * W) k l := by
      have h1 : (Wᴴ * pathPot q s * W)ᴴ = Wᴴ * pathPot q s * W := by
        simp [Matrix.conjTranspose_mul, hV.eq, Matrix.mul_assoc]
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using congr_fun (congr_fun h1 k) l
    rw [hM]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]

/-! ## 4. Action of `-i K(s)` on a unique `(N, M)` zero mode -/

/-- Each column `W (·) k` of a diagonalizing unitary is an eigenvector of `H` with eigenvalue `e k`. -/
private lemma mulVec_eigenvector_col {q : ℕ} {H W : FockOp q} {e : Occ q → ℝ}
    (hW'W : Wᴴ * W = 1) (hH : H = W * Matrix.diagonal (fun l => (e l : ℂ)) * Wᴴ) (k : Occ q) :
    H *ᵥ (fun S => W S k) = (e k : ℂ) • (fun S => W S k) := by
  have hmul : H * W = W * Matrix.diagonal (fun l => (e l : ℂ)) := by
    rw [hH, Matrix.mul_assoc, hW'W, Matrix.mul_one]
  ext S
  have hS := congr_fun (congr_fun hmul S) k
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at hS
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [hS, mul_comm]

/-- By the spectral gap `hgap`, every eigenvalue of `pathHam q s` is either `0` or at least `g`. -/
private lemma eigenvalue_eq_zero_or_ge_gap {q : ℕ} (hq : 1 ≤ q) {g : ℝ}
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ψ : FockVec q,
      (∀ χ : FockVec q, pathHam q s *ᵥ χ = 0 → star χ ⬝ᵥ ψ = 0) →
        g * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (pathHam q s *ᵥ ψ)).re)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {W : FockOp q} {e : Occ q → ℝ}
    (hW'W : Wᴴ * W = 1) (hH : pathHam q s = W * Matrix.diagonal (fun l => (e l : ℂ)) * Wᴴ)
    (k : Occ q) : e k = 0 ∨ g ≤ e k := by
  by_cases he : e k = 0
  · exact Or.inl he
  · right
    let b : FockVec q := fun S => W S k
    have hbeig : pathHam q s *ᵥ b = (e k : ℂ) • b := mulVec_eigenvector_col hW'W hH k
    have hbnorm : star b ⬝ᵥ b = 1 := by
      simpa [b, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Complex.star_def] using
        congr_fun (congr_fun hW'W k) k
    have horth : ∀ χ : FockVec q, pathHam q s *ᵥ χ = 0 → star χ ⬝ᵥ b = 0 := by
      intro χ hχ
      have h1 : (e k : ℂ) * (star χ ⬝ᵥ b) = 0 := by
        calc (e k : ℂ) * (star χ ⬝ᵥ b)
            = star χ ⬝ᵥ ((e k : ℂ) • b) := by rw [dotProduct_smul, smul_eq_mul]
          _ = star χ ⬝ᵥ (pathHam q s *ᵥ b) := by rw [hbeig]
          _ = star ((pathHam q s)ᴴ *ᵥ χ) ⬝ᵥ b := star_dotProduct_mulVec _ _ _
          _ = 0 := by rw [(pathHam_symmetry hq s).1.eq, hχ, star_zero, zero_dotProduct]
      exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr he)
    have hle := hgap s hs b horth
    rw [hbeig, dotProduct_smul, smul_eq_mul, hbnorm, mul_one, Complex.one_re, mul_one,
      Complex.ofReal_re] at hle
    exact hle

/-- Projection of a Fock vector onto the subspace with particle number `N` and angular momentum `M`. -/
private def sectorWeightPart {q : ℕ} (N M : ℕ) (ψ : FockVec q) : FockVec q := fun S =>
  if S.card = N ∧ ∑ j ∈ S, j.val = M then ψ S else 0

/-- `pathHam q s` commutes with projection onto the `(N, M)` sector-weight subspace. -/
private lemma pathHam_mulVec_sectorWeightPart {q : ℕ} (hq : 1 ≤ q) (s : ℝ) (N M : ℕ)
    (ψ : FockVec q) :
    pathHam q s *ᵥ sectorWeightPart N M ψ = sectorWeightPart N M (pathHam q s *ᵥ ψ) := by
  obtain ⟨_, hsh, hwt⟩ := pathHam_symmetry hq s
  ext S
  simp only [Matrix.mulVec, dotProduct, sectorWeightPart]
  split_ifs with hS
  · refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hST : pathHam q s S T = 0
    · simp [hST]
    · have hcard : T.card = N := by simpa [hS.1] using (hsh S T hST).symm
      have hsum : ∑ j ∈ T, j.val = M := by rw [← hwt S T hST, hS.2]
      simp [hcard, hsum]
  · refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hST : pathHam q s S T = 0
    · simp [hST]
    · have hT : ¬(T.card = N ∧ ∑ j ∈ T, j.val = M) := fun h =>
        hS ⟨by simpa [h.1] using hsh S T hST, by rw [hwt S T hST, h.2]⟩
      simp [hT]

/-- Taking the inner product with a vector in sector `(N, M)` depends only on the `(N, M)` component. -/
private lemma star_dotProduct_eq_sectorWeightPart {q N M : ℕ} {v : FockVec q}
    (hN : InSector N v) (hM : InWeight M v) (u : FockVec q) :
    star u ⬝ᵥ v = star (sectorWeightPart N M u) ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, sectorWeightPart]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S.card = N ∧ ∑ j ∈ S, j.val = M
  · simp [hS]
  · have hv : v S = 0 := by
      by_cases h1 : S.card = N
      · exact hM S fun h2 => hS ⟨h1, h2⟩
      · exact hN S h1
    simp [hv]

/-- In the eigenbasis of `H(s)`, the `(k, l)` entry of `Wᴴ V(s) W` is `i (e_k - e_l) (Wᴴ D W)_{k,l}`. -/
private lemma conj_pathPot_entry {q : ℕ} (hq : 1 ≤ q) {s : ℝ} {W : FockOp q} {e : Occ q → ℝ}
    (hWW : W * Wᴴ = 1) (hW'W : Wᴴ * W = 1)
    (hH : pathHam q s = W * Matrix.diagonal (fun k => (e k : ℂ)) * Wᴴ) (k l : Occ q) :
    (Wᴴ * pathPot q s * W) k l =
      Complex.I * (((e k : ℂ) - (e l : ℂ)) * (Wᴴ * logWeight q * W) k l) := by
  have hdiag : Wᴴ * pathHam q s * W = Matrix.diagonal (fun m => (e m : ℂ)) := by
    rw [hH]
    calc Wᴴ * (W * Matrix.diagonal (fun m => (e m : ℂ)) * Wᴴ) * W
        = (Wᴴ * W) * Matrix.diagonal (fun m => (e m : ℂ)) * (Wᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun m => (e m : ℂ)) := by rw [hW'W, Matrix.one_mul, Matrix.mul_one]
  have hcomm : Wᴴ * (pathHam q s * logWeight q - logWeight q * pathHam q s) * W =
      Matrix.diagonal (fun m => (e m : ℂ)) * (Wᴴ * logWeight q * W) -
        (Wᴴ * logWeight q * W) * Matrix.diagonal (fun m => (e m : ℂ)) := by
    rw [← hdiag]
    calc Wᴴ * (pathHam q s * logWeight q - logWeight q * pathHam q s) * W
        = Wᴴ * pathHam q s * (W * Wᴴ) * logWeight q * W -
            Wᴴ * logWeight q * (W * Wᴴ) * pathHam q s * W := by
          rw [hWW]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (Wᴴ * pathHam q s * W) * (Wᴴ * logWeight q * W) -
            (Wᴴ * logWeight q * W) * (Wᴴ * pathHam q s * W) := by
          simp only [Matrix.mul_assoc]
  rw [pathPot_eq hq s, mul_smul_comm, smul_mul_assoc, hcomm, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- In the eigenbasis of `H(s)`, the residual `D χ - ⟨χ, D χ⟩ χ` vanishes on `ker H(s)` and agrees with `D χ` outside it. -/
private lemma conj_proj_residual_entry {q N M : ℕ} (hq : 1 ≤ q) {s : ℝ}
    {W : FockOp q} {e : Occ q → ℝ} (hW'W : Wᴴ * W = 1)
    (hH : pathHam q s = W * Matrix.diagonal (fun k => (e k : ℂ)) * Wᴴ)
    {χ : FockVec q} (hχnorm : star χ ⬝ᵥ χ = 1) (hχN : InSector N χ) (hχM : InWeight M χ)
    (hχ0 : pathHam q s *ᵥ χ = 0)
    (hχuniq : ∀ ψ : FockVec q, InSector N ψ → InWeight M ψ → pathHam q s *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • χ)
    (k : Occ q) :
    (Wᴴ *ᵥ (logWeight q *ᵥ χ - (star χ ⬝ᵥ (logWeight q *ᵥ χ)) • χ)) k =
      if e k = 0 then 0 else (Wᴴ *ᵥ (logWeight q *ᵥ χ)) k := by
  let b : FockVec q := fun S => W S k
  let r : FockVec q := logWeight q *ᵥ χ - (star χ ⬝ᵥ (logWeight q *ᵥ χ)) • χ
  have hbeig : pathHam q s *ᵥ b = (e k : ℂ) • b := mulVec_eigenvector_col hW'W hH k
  have hdot : ∀ v : FockVec q, (Wᴴ *ᵥ v) k = star b ⬝ᵥ v := fun v => by
    simp [b, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [hdot r, hdot (logWeight q *ᵥ χ)]
  by_cases he : e k = 0
  · rw [if_pos he]
    have hb0 : pathHam q s *ᵥ b = 0 := by rw [hbeig, he, Complex.ofReal_zero, zero_smul]
    have hψ0 : pathHam q s *ᵥ sectorWeightPart N M b = 0 := by
      rw [pathHam_mulVec_sectorWeightPart hq s N M b, hb0]; ext S; simp [sectorWeightPart]
    have hrN : InSector N r := fun S hS => by
      simp [r, logWeight_eq_diagonal, Matrix.mulVec_diagonal, hχN S hS]
    have hrM : InWeight M r := fun S hS => by
      simp [r, logWeight_eq_diagonal, Matrix.mulVec_diagonal, hχM S hS]
    obtain ⟨c, hc⟩ := hχuniq (sectorWeightPart N M b)
      (fun S hS => by simp [sectorWeightPart, hS]) (fun S hS => by simp [sectorWeightPart, hS]) hψ0
    rw [star_dotProduct_eq_sectorWeightPart hrN hrM b, hc, star_smul, smul_dotProduct, smul_eq_mul]
    have hχr : star χ ⬝ᵥ r = 0 := by simp [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, hχnorm]
    rw [hχr, mul_zero]
  · rw [if_neg he]
    have h1 : (e k : ℂ) * (star χ ⬝ᵥ b) = 0 := by
      calc (e k : ℂ) * (star χ ⬝ᵥ b)
          = star χ ⬝ᵥ ((e k : ℂ) • b) := by rw [dotProduct_smul, smul_eq_mul]
        _ = star χ ⬝ᵥ (pathHam q s *ᵥ b) := by rw [hbeig]
        _ = star ((pathHam q s)ᴴ *ᵥ χ) ⬝ᵥ b := star_dotProduct_mulVec _ _ _
        _ = 0 := by rw [(pathHam_symmetry hq s).1.eq, hχ0, star_zero, zero_dotProduct]
    have hχb : star χ ⬝ᵥ b = 0 := (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr he)
    have hbχ : star b ⬝ᵥ χ = 0 := by rw [← conj_star_dotProduct, hχb, map_zero]
    simp [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, hbχ]

/-- In the eigenbasis of `H(s)`, `-i K(s) χ` scales each coordinate of `D χ` by `J(e_k) e_k` when `H(s) χ = 0`. -/
private lemma conj_neg_I_pathGen_mulVec_apply {q : ℕ} (hq : 1 ≤ q) {j : ℝ → ℝ} (hj : Integrable j)
    {s : ℝ} {W : FockOp q} {e : Occ q → ℝ} (hWW : W * Wᴴ = 1) (hW'W : Wᴴ * W = 1)
    (hH : pathHam q s = W * Matrix.diagonal (fun m => (e m : ℂ)) * Wᴴ)
    {χ : FockVec q} (hχ0 : pathHam q s *ᵥ χ = 0) (k : Occ q) :
    (Wᴴ *ᵥ ((-Complex.I • pathGen q j s) *ᵥ χ)) k =
      kernelTransform j (e k) * (e k : ℂ) * (Wᴴ *ᵥ (logWeight q *ᵥ χ)) k := by
  have hker : ∀ l : Occ q, e l ≠ 0 → (Wᴴ *ᵥ χ) l = 0 := by
    intro l hl
    have h1 : Wᴴ * pathHam q s = Matrix.diagonal (fun m => (e m : ℂ)) * Wᴴ := by
      rw [hH, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW'W, Matrix.one_mul]
    have h0' : (Matrix.diagonal (fun m => (e m : ℂ)) *ᵥ (Wᴴ *ᵥ χ)) l = 0 := by
      rw [Matrix.mulVec_mulVec, ← h1, ← Matrix.mulVec_mulVec, hχ0, Matrix.mulVec_zero, Pi.zero_apply]
    rw [Matrix.mulVec_diagonal] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (Complex.ofReal_ne_zero.mpr hl)
  have hgen : Wᴴ * (-Complex.I • pathGen q j s) =
      (-Complex.I) • (Matrix.of (fun a b =>
        kernelTransform j (e a - e b) * (Wᴴ * pathPot q s * W) a b) * Wᴴ) := by
    rw [pathGen, filterOp_eq_conj_hadamard hWW hW'W hH hj, mul_smul_comm]
    congr 1; simp only [← Matrix.mul_assoc, hW'W, Matrix.one_mul]
  have hsum : (Wᴴ *ᵥ (logWeight q *ᵥ χ)) k =
      ∑ l : Occ q, (Wᴴ * logWeight q * W) k l * (Wᴴ *ᵥ χ) l := by
    have h2 : (Wᴴ * logWeight q * W) *ᵥ (Wᴴ *ᵥ χ) = Wᴴ *ᵥ (logWeight q *ᵥ χ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hWW, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    simpa [Matrix.mulVec, dotProduct] using (congr_fun h2 k).symm
  rw [Matrix.mulVec_mulVec, hgen, smul_mulVec', Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.mulVec, dotProduct, Finset.mul_sum, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.of_apply, conj_pathPot_entry hq hWW hW'W hH k l]
  by_cases hel : e l = 0
  · rw [hel, sub_zero, Complex.ofReal_zero, sub_zero]
    calc -Complex.I * (kernelTransform j (e k) *
            (Complex.I * ((e k : ℂ) * (Wᴴ * logWeight q * W) k l)) * (Wᴴ *ᵥ χ) l)
        = -(Complex.I * Complex.I) * (kernelTransform j (e k) * (e k : ℂ) *
            ((Wᴴ * logWeight q * W) k l * (Wᴴ *ᵥ χ) l)) := by ring
      _ = kernelTransform j (e k) * (e k : ℂ) *
            ((Wᴴ * logWeight q * W) k l * (Wᴴ *ᵥ χ) l) := by rw [Complex.I_mul_I]; ring
  · simp [hker l hel]

/-- On a unique `(N, M)` zero mode `χ` of `H(s)`, `-i K(s) χ = D χ - ⟨χ, D χ⟩ χ`. -/
private lemma neg_I_pathGen_mulVec_zeroMode {q N M : ℕ} (hq : 1 ≤ q) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ψ : FockVec q,
      (∀ χ : FockVec q, pathHam q s *ᵥ χ = 0 → star χ ⬝ᵥ ψ = 0) →
        g * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (pathHam q s *ᵥ ψ)).re)
    {j : ℝ → ℝ} (hj : Integrable j)
    (htrans : ∀ E : ℝ, g ≤ |E| →
      ∫ t : ℝ, (j t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) = ((1 / |E| : ℝ) : ℂ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {χ : FockVec q}
    (hχnorm : star χ ⬝ᵥ χ = 1) (hχN : InSector N χ) (hχM : InWeight M χ)
    (hχ0 : pathHam q s *ᵥ χ = 0)
    (hχuniq : ∀ ψ : FockVec q, InSector N ψ → InWeight M ψ → pathHam q s *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • χ) :
    (-Complex.I • pathGen q j s) *ᵥ χ =
      logWeight q *ᵥ χ - (star χ ⬝ᵥ (logWeight q *ᵥ χ)) • χ := by
  obtain ⟨W, e, hWW, hW'W, hH⟩ := hermitian_diag (pathHam_symmetry hq s).1
  suffices h : Wᴴ *ᵥ ((-Complex.I • pathGen q j s) *ᵥ χ) =
      Wᴴ *ᵥ (logWeight q *ᵥ χ - (star χ ⬝ᵥ (logWeight q *ᵥ χ)) • χ) by
    calc (-Complex.I • pathGen q j s) *ᵥ χ
        = (W * Wᴴ) *ᵥ ((-Complex.I • pathGen q j s) *ᵥ χ) := by rw [hWW, Matrix.one_mulVec]
      _ = W *ᵥ (Wᴴ *ᵥ ((-Complex.I • pathGen q j s) *ᵥ χ)) := by rw [← Matrix.mulVec_mulVec]
      _ = W *ᵥ (Wᴴ *ᵥ (logWeight q *ᵥ χ - (star χ ⬝ᵥ (logWeight q *ᵥ χ)) • χ)) := by rw [h]
      _ = logWeight q *ᵥ χ - (star χ ⬝ᵥ (logWeight q *ᵥ χ)) • χ := by
          rw [Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]
  ext k
  rw [conj_neg_I_pathGen_mulVec_apply hq hj hWW hW'W hH hχ0 k,
    conj_proj_residual_entry hq hW'W hH hχnorm hχN hχM hχ0 hχuniq k]
  by_cases he : e k = 0
  · simp [he]
  · rw [if_neg he]
    have hge : g ≤ e k := (eigenvalue_eq_zero_or_ge_gap hq hgap hs hW'W hH k).resolve_left he
    have hpos : 0 < e k := lt_of_lt_of_le hg hge
    have htr : kernelTransform j (e k) = ((1 / e k : ℝ) : ℂ) := by
      simpa [kernelTransform, abs_of_pos hpos] using htrans (e k) (by rwa [abs_of_pos hpos])
    rw [htr, ← Complex.ofReal_mul, one_div_mul_cancel hpos.ne', Complex.ofReal_one, one_mul]

/-! ## 5. The normalized pinning state `χ(s)` and its derivative -/

/-- The unnormalized transported zero mode `Ψ(s) = T(s) Φ`. -/
private noncomputable def pinState (q : ℕ) (Φ : FockVec q) (s : ℝ) : FockVec q :=
  pinDiag q s *ᵥ Φ

/-- The normalized transported zero mode `χ(s) = T(s) Φ / ‖T(s) Φ‖`. -/
private noncomputable def pinUnit (q : ℕ) (Φ : FockVec q) (s : ℝ) : FockVec q :=
  (((Real.sqrt (sqNorm (pinState q Φ s)))⁻¹ : ℝ) : ℂ) • pinState q Φ s

/-- Entrywise formula for `pinState q Φ s`. -/
private lemma pinState_apply {q : ℕ} (Φ : FockVec q) (s : ℝ) (S : Occ q) :
    pinState q Φ s S = (Real.exp (s * logWeightVal S) : ℂ) * Φ S := by
  simp [pinState, pinDiag_eq_exp, Matrix.mulVec_diagonal]

/-- `pinState q Φ s` has strictly positive squared norm whenever `Φ` is a unit vector. -/
private lemma sqNorm_pinState_pos {q : ℕ} {Φ : FockVec q} (hΦ : star Φ ⬝ᵥ Φ = 1) (s : ℝ) :
    0 < sqNorm (pinState q Φ s) := by
  have hΦne : Φ ≠ 0 := by
    intro h; rw [h, dotProduct_zero] at hΦ; exact zero_ne_one hΦ
  have hne : pinState q Φ s ≠ 0 := by
    intro h
    apply hΦne
    calc Φ = (pinDiag q (-s) * pinDiag q s) *ᵥ Φ := by
          rw [(pinDiag_mul_neg q s).2, Matrix.one_mulVec]
      _ = pinDiag q (-s) *ᵥ pinState q Φ s := by rw [← Matrix.mulVec_mulVec]; rfl
      _ = 0 := by rw [h, Matrix.mulVec_zero]
  exact sqNorm_pos hne

/-- `pinUnit q Φ s` is a unit vector at every `s`. -/
private lemma star_dotProduct_pinUnit {q : ℕ} {Φ : FockVec q} (hΦ : star Φ ⬝ᵥ Φ = 1) (s : ℝ) :
    star (pinUnit q Φ s) ⬝ᵥ pinUnit q Φ s = 1 := by
  have hpos : 0 < sqNorm (pinState q Φ s) := sqNorm_pinState_pos hΦ s
  have hsq : Real.sqrt (sqNorm (pinState q Φ s)) ^ 2 = sqNorm (pinState q Φ s) :=
    Real.sq_sqrt hpos.le
  rw [pinUnit, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    star_dotProduct_self_eq_sqNorm, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hreal : (Real.sqrt (sqNorm (pinState q Φ s)))⁻¹ *
      ((Real.sqrt (sqNorm (pinState q Φ s)))⁻¹ * sqNorm (pinState q Φ s)) = 1 := by
    calc (Real.sqrt (sqNorm (pinState q Φ s)))⁻¹ *
          ((Real.sqrt (sqNorm (pinState q Φ s)))⁻¹ * sqNorm (pinState q Φ s))
        = (Real.sqrt (sqNorm (pinState q Φ s)) ^ 2)⁻¹ * sqNorm (pinState q Φ s) := by ring
      _ = (sqNorm (pinState q Φ s))⁻¹ * sqNorm (pinState q Φ s) := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [hreal, Complex.ofReal_one]

/-- Uniqueness of the `(N, M)` zero mode transfers from `H_q` to `pathHam q s` via `T(s)`. -/
private lemma pinUnit_kernel_unique {q N M : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {Φ : FockVec q} (hΦ : star Φ ⬝ᵥ Φ = 1)
    (huniq : ∀ ψ : FockVec q, InSector N ψ → InWeight M ψ → hamiltonian q *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • Φ)
    {ψ : FockVec q} (hψN : InSector N ψ) (hψM : InWeight M ψ) (hψ0 : pathHam q s *ᵥ ψ = 0) :
    ∃ c : ℂ, ψ = c • pinUnit q Φ s := by
  let φ : FockVec q := pinDiag q (-s) *ᵥ ψ
  have hTφ : pinDiag q s *ᵥ φ = ψ := by
    rw [Matrix.mulVec_mulVec, (pinDiag_mul_neg q s).1, Matrix.one_mulVec]
  have hφ0 : hamiltonian q *ᵥ φ = 0 := (pathHam_mulVec_pinDiag hq hs φ).mp (by rwa [hTφ])
  have hφN : InSector N φ := fun S hS => by
    simp [φ, pinDiag_eq_exp, Matrix.mulVec_diagonal, hψN S hS]
  have hφM : InWeight M φ := fun S hS => by
    simp [φ, pinDiag_eq_exp, Matrix.mulVec_diagonal, hψM S hS]
  obtain ⟨c, hc⟩ := huniq φ hφN hφM hφ0
  refine ⟨c * (Real.sqrt (sqNorm (pinState q Φ s)) : ℂ), ?_⟩
  have hne : (Real.sqrt (sqNorm (pinState q Φ s)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sqNorm_pinState_pos hΦ s)).ne'
  calc ψ = pinDiag q s *ᵥ (c • Φ) := by rw [← hTφ, hc]
    _ = c • pinState q Φ s := mulVec_smul' (pinDiag q s) c Φ
    _ = (c * (Real.sqrt (sqNorm (pinState q Φ s)) : ℂ)) • pinUnit q Φ s := by
        rw [pinUnit, smul_smul]
        congr 1
        rw [mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hne, mul_one]

/-- The Hermitian expectation `⟨ψ, D ψ⟩` equals the real sum `∑_S logWeightVal S * ‖ψ S‖²`. -/
private lemma star_dotProduct_logWeight {q : ℕ} (ψ : FockVec q) :
    star ψ ⬝ᵥ (logWeight q *ᵥ ψ) = ((∑ S : Occ q, logWeightVal S * ‖ψ S‖ ^ 2 : ℝ) : ℂ) := by
  rw [logWeight_eq_diagonal, Complex.ofReal_sum]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.star_def,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  calc conj (ψ S) * ((logWeightVal S : ℂ) * ψ S)
      = (logWeightVal S : ℂ) * (conj (ψ S) * ψ S) := by ring
    _ = (logWeightVal S : ℂ) * ((‖ψ S‖ ^ 2 : ℝ) : ℂ) := by
        rw [conj_mul_self_eq_norm_sq]

/-- The expectation `⟨χ(s), D χ(s)⟩` expressed in terms of the unnormalized state `Ψ(s)`. -/
private lemma star_dotProduct_logWeight_pinUnit {q : ℕ} {Φ : FockVec q} (hΦ : star Φ ⬝ᵥ Φ = 1)
    (s : ℝ) :
    star (pinUnit q Φ s) ⬝ᵥ (logWeight q *ᵥ pinUnit q Φ s) =
      (((∑ R : Occ q, logWeightVal R * ‖pinState q Φ s R‖ ^ 2) / sqNorm (pinState q Φ s) : ℝ) : ℂ) := by
  have hpos : 0 < sqNorm (pinState q Φ s) := sqNorm_pinState_pos hΦ s
  rw [pinUnit, mulVec_smul', star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, star_dotProduct_logWeight, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  set α : ℝ := ∑ R : Occ q, logWeightVal R * ‖pinState q Φ s R‖ ^ 2
  calc (Real.sqrt (sqNorm (pinState q Φ s)))⁻¹ *
        ((Real.sqrt (sqNorm (pinState q Φ s)))⁻¹ * α)
      = (Real.sqrt (sqNorm (pinState q Φ s)) ^ 2)⁻¹ * α := by ring
    _ = (sqNorm (pinState q Φ s))⁻¹ * α := by rw [Real.sq_sqrt hpos.le]
    _ = α / sqNorm (pinState q Φ s) := by rw [div_eq_inv_mul]

/-- Entrywise derivative of `pinState q Φ s = T(s) Φ` is `D T(s) Φ`. -/
private lemma hasDerivAt_pinState {q : ℕ} (Φ : FockVec q) (s : ℝ) (S : Occ q) :
    HasDerivAt (fun r => pinState q Φ r S) ((logWeight q *ᵥ pinState q Φ s) S) s := by
  have h1 : HasDerivAt (fun r : ℝ => r * logWeightVal S) (logWeightVal S) s := by
    simpa using (hasDerivAt_id s).mul_const (logWeightVal S)
  have h2 : HasDerivAt (fun r : ℝ => Real.exp (r * logWeightVal S))
      (Real.exp (s * logWeightVal S) * logWeightVal S) s := h1.exp
  have h3 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h2).mul_const (Φ S)
  have hfun : (fun r => (Complex.ofRealCLM ∘ fun x => Real.exp (x * logWeightVal S)) r * Φ S) =
      fun r => pinState q Φ r S := by
    funext r; simp [pinState_apply]
  rw [hfun] at h3
  convert h3 using 1
  simp only [logWeight_eq_diagonal, Matrix.mulVec_diagonal, pinState_apply,
    Complex.ofRealCLM_apply]
  push_cast; ring

/-- The derivative of `‖T(s) Φ‖²` is `2 ⟨T(s) Φ, D T(s) Φ⟩`. -/
private lemma hasDerivAt_sqNorm_pinState {q : ℕ} (Φ : FockVec q) (s : ℝ) :
    HasDerivAt (fun r => sqNorm (pinState q Φ r))
      (2 * ∑ S : Occ q, logWeightVal S * ‖pinState q Φ s S‖ ^ 2) s := by
  have hterm : ∀ S : Occ q, HasDerivAt (fun r => ‖pinState q Φ r S‖ ^ 2)
      (2 * (logWeightVal S * ‖pinState q Φ s S‖ ^ 2)) s := by
    intro S
    have hnorm : ∀ r : ℝ, ‖pinState q Φ r S‖ ^ 2 =
        Real.exp (r * (2 * logWeightVal S)) * ‖Φ S‖ ^ 2 := by
      intro r
      rw [pinState_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_pow, sq, ← Real.exp_add]
      congr 2; ring
    have h1 : HasDerivAt (fun r : ℝ => r * (2 * logWeightVal S)) (2 * logWeightVal S) s := by
      simpa using (hasDerivAt_id s).mul_const (2 * logWeightVal S)
    have h2 := h1.exp.mul_const (‖Φ S‖ ^ 2)
    have hfun : (fun r => Real.exp (r * (2 * logWeightVal S)) * ‖Φ S‖ ^ 2) =
        fun r => ‖pinState q Φ r S‖ ^ 2 := funext fun r => (hnorm r).symm
    rw [hfun] at h2
    convert h2 using 1
    rw [hnorm s]; ring
  have hsum := HasDerivAt.sum (u := Finset.univ) (A := fun S r => ‖pinState q Φ r S‖ ^ 2)
    fun S _ => hterm S
  convert hsum using 1
  · funext r; simp [sqNorm_eq]
  · rw [Finset.mul_sum]

/-- Entrywise derivative of `χ(s) = T(s) Φ / ‖T(s) Φ‖` is `D χ(s) - ⟨χ(s), D χ(s)⟩ χ(s)`. -/
private lemma hasDerivAt_pinUnit {q : ℕ} {Φ : FockVec q} (hΦ : star Φ ⬝ᵥ Φ = 1)
    (s : ℝ) (S : Occ q) :
    HasDerivAt (fun r => pinUnit q Φ r S)
      ((logWeight q *ᵥ pinUnit q Φ s -
        (star (pinUnit q Φ s) ⬝ᵥ (logWeight q *ᵥ pinUnit q Φ s)) • pinUnit q Φ s) S) s := by
  set α : ℝ := ∑ R : Occ q, logWeightVal R * ‖pinState q Φ s R‖ ^ 2 with hα
  have hpos : 0 < sqNorm (pinState q Φ s) := sqNorm_pinState_pos hΦ s
  have hrt : HasDerivAt (fun r => Real.sqrt (sqNorm (pinState q Φ r)))
      (1 / (2 * Real.sqrt (sqNorm (pinState q Φ s))) * (2 * α)) s :=
    (Real.hasDerivAt_sqrt hpos.ne').comp s (hasDerivAt_sqNorm_pinState Φ s)
  have hinv := hrt.inv (Real.sqrt_pos.mpr hpos).ne'
  have hmul := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hinv).mul
    (hasDerivAt_pinState Φ s S)
  convert hmul using 1
  · funext r
    simp [pinUnit]
  · have hderiv_eq : -(1 / (2 * Real.sqrt (sqNorm (pinState q Φ s))) * (2 * α)) /
        Real.sqrt (sqNorm (pinState q Φ s)) ^ 2 =
        -(α / sqNorm (pinState q Φ s)) * (Real.sqrt (sqNorm (pinState q Φ s)))⁻¹ := by
      have hne : Real.sqrt (sqNorm (pinState q Φ s)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [Real.sq_sqrt hpos.le]
      field_simp [hne, hpos.ne'] <;> ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.inv_apply,
      Complex.ofRealCLM_apply, star_dotProduct_logWeight_pinUnit hΦ s, ← hα, hderiv_eq]
    rw [pinUnit, mulVec_smul']
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast; ring

/-! ## 6. Unitarity of the flow and transport of the zero mode -/

/-- A complex function with zero derivative on `uIcc 0 s` has the same value at `s` and `0`. -/
private lemma eq_at_zero_of_hasDerivAt_zero {f : ℝ → ℂ} {s : ℝ}
    (h : ∀ r ∈ Set.uIcc (0 : ℝ) s, HasDerivAt f 0 r) : f s = f 0 := by
  have hsub : ∫ _ in (0 : ℝ)..s, (0 : ℂ) = f s - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt h intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hsub
  exact sub_eq_zero.mp hsub.symm

/-- The conjugate transpose of a matrix flow with Hermitian generator satisfies `(Uᴴ)' = i Uᴴ K`. -/
private lemma hasDerivAt_flow_conjTranspose {q : ℕ} {K U : ℝ → FockOp q}
    (hU : IsMatrixFlow K U) (hK : ∀ r, (K r).IsHermitian) (r : ℝ) (S T : Occ q) :
    HasDerivAt (fun x => (U x)ᴴ S T) ((Complex.I • ((U r)ᴴ * K r)) S T) r := by
  have h1 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hU.deriv r T S)
  have hfun : (Complex.conjCLE ∘ fun x => U x T S) = fun x => (U x)ᴴ S T := by
    funext x; simp [Matrix.conjTranspose_apply, Complex.star_def]
  rw [hfun] at h1
  convert h1 using 1
  have hmat : (-Complex.I • (K r * U r))ᴴ = Complex.I • ((U r)ᴴ * K r) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (hK r).eq]
    simp [Complex.star_def]
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using
    (congr_fun (congr_fun hmat S) T).symm

/-- The trace of a unitarily diagonalized matrix equals the sum of its eigenvalues. -/
private lemma trace_eq_sum_eigenvalues {q : ℕ} {M W : FockOp q} {e : Occ q → ℝ}
    (hW'W : Wᴴ * W = 1) (hdiag : M = W * Matrix.diagonal (fun k => (e k : ℂ)) * Wᴴ) :
    ∑ S : Occ q, M S S = ∑ k : Occ q, (e k : ℂ) := by
  calc ∑ S : Occ q, M S S
      = ∑ S : Occ q, ∑ k : Occ q, W S k * (e k : ℂ) * conj (W S k) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hdiag, Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
    _ = ∑ k : Occ q, (e k : ℂ) * ∑ S : Occ q, conj (W S k) * W S k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ k : Occ q, (e k : ℂ) * (Wᴴ * W) k k := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    _ = ∑ k : Occ q, (e k : ℂ) := by rw [hW'W]; simp [Matrix.one_apply]

/-- Every eigenvalue of an idempotent unitarily diagonalized matrix is `0` or `1`. -/
private lemma idempotent_eigenvalues_zero_or_one {q : ℕ} {M W : FockOp q} {e : Occ q → ℝ}
    (hWW : W * Wᴴ = 1) (hW'W : Wᴴ * W = 1)
    (hdiag : M = W * Matrix.diagonal (fun l => (e l : ℂ)) * Wᴴ) (hidem : M * M = M)
    (k : Occ q) : e k = 0 ∨ e k = 1 := by
  have h1 : Wᴴ * M * W = Matrix.diagonal (fun l => (e l : ℂ)) := by
    rw [hdiag]
    calc Wᴴ * (W * Matrix.diagonal (fun l => (e l : ℂ)) * Wᴴ) * W
        = (Wᴴ * W) * Matrix.diagonal (fun l => (e l : ℂ)) * (Wᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun l => (e l : ℂ)) := by rw [hW'W, Matrix.one_mul, Matrix.mul_one]
  have hsq : Matrix.diagonal (fun l => (e l : ℂ)) * Matrix.diagonal (fun l => (e l : ℂ)) =
      Matrix.diagonal (fun l => (e l : ℂ)) := by
    rw [← h1]
    calc Wᴴ * M * W * (Wᴴ * M * W)
        = Wᴴ * M * (W * Wᴴ) * M * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (M * M) * W := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * M * W := by rw [hidem]
  have hk := congr_fun (congr_fun hsq k) k
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply,
    if_pos rfl, if_pos rfl, ← Complex.ofReal_mul] at hk
  have hkr : e k * e k = e k := Complex.ofReal_injective hk
  have hfac : e k * (e k - 1) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).imp_right sub_eq_zero.mp

/-- For a finite square complex matrix, `Aᴴ * A = 1` implies `A * Aᴴ = 1`. -/
private lemma mul_conjTranspose_eq_one_of_left {q : ℕ} {A : FockOp q} (hA : Aᴴ * A = 1) :
    A * Aᴴ = 1 := by
  have hM : (A * Aᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨W, e, hWW, hW'W, hdiag⟩ := hermitian_diag hM
  have hidem : (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ := by
    calc (A * Aᴴ) * (A * Aᴴ) = A * (Aᴴ * A) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hA, Matrix.mul_one]
  have he : ∀ k : Occ q, e k = 0 ∨ e k = 1 :=
    idempotent_eigenvalues_zero_or_one hWW hW'W hdiag hidem
  have htr1 : ∑ S : Occ q, (A * Aᴴ) S S = ∑ _ : Occ q, (1 : ℂ) := by
    calc ∑ S : Occ q, (A * Aᴴ) S S
        = ∑ S : Occ q, ∑ T : Occ q, A S T * conj (A S T) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
      _ = ∑ T : Occ q, ∑ S : Occ q, conj (A S T) * A S T := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => mul_comm _ _
      _ = ∑ T : Occ q, (Aᴴ * A) T T := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
      _ = ∑ _ : Occ q, (1 : ℂ) := by rw [hA]; simp [Matrix.one_apply]
  have hsum : ∑ k : Occ q, (1 - e k) = 0 := by
    have hceq : ((∑ k : Occ q, e k : ℝ) : ℂ) = ((∑ _ : Occ q, (1 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simpa [Complex.ofReal_one] using (trace_eq_sum_eigenvalues hW'W hdiag).symm.trans htr1
    rw [Finset.sum_sub_distrib, Complex.ofReal_injective hceq, sub_self]
  have hnn : ∀ l ∈ (Finset.univ : Finset (Occ q)), 0 ≤ 1 - e l := fun l _ => by
    rcases he l with hl | hl <;> linarith
  have hall : ∀ k : Occ q, e k = 1 := fun k => (he k).resolve_left fun h0 => by
    have hge : 1 - e k ≤ ∑ l : Occ q, (1 - e l) :=
      Finset.single_le_sum hnn (Finset.mem_univ k)
    linarith
  rw [hdiag]
  have h1 : (fun k : Occ q => (e k : ℂ)) = fun _ => (1 : ℂ) := by ext k; simp [hall k]
  rw [h1, Matrix.diagonal_one, Matrix.mul_one, hWW]

/-- A matrix flow with Hermitian generator is unitary at every time `s`. -/
private lemma flow_unitary {q : ℕ} {K U : ℝ → FockOp q}
    (hU : IsMatrixFlow K U) (hK : ∀ r, (K r).IsHermitian) (s : ℝ) :
    (U s)ᴴ * U s = 1 ∧ U s * (U s)ᴴ = 1 := by
  have hleft : (U s)ᴴ * U s = 1 := by
    ext S T
    have hconst : ((U s)ᴴ * U s) S T = ((U 0)ᴴ * U 0) S T := by
      refine eq_at_zero_of_hasDerivAt_zero (f := fun x => ((U x)ᴴ * U x) S T) fun r _ => ?_
      have hsum := HasDerivAt.sum (u := Finset.univ) fun R _ =>
        (hasDerivAt_flow_conjTranspose hU hK r S R).mul (hU.deriv r R T)
      convert hsum using 1
      · funext x; simp [Matrix.mul_apply]
      · have hmat : Complex.I • ((U r)ᴴ * K r) * U r + (U r)ᴴ * (-Complex.I • (K r * U r)) = 0 := by
          rw [smul_mul_assoc, mul_smul_comm, neg_smul, Matrix.mul_assoc, add_neg_cancel]
        have hST : (Complex.I • ((U r)ᴴ * K r) * U r) S T +
            ((U r)ᴴ * (-Complex.I • (K r * U r))) S T = 0 := by
          simpa only [Matrix.add_apply, Matrix.zero_apply] using congr_fun (congr_fun hmat S) T
        rw [Matrix.mul_apply, Matrix.mul_apply] at hST
        rw [Finset.sum_add_distrib]
        first | exact hST.symm | (rw [add_comm] at hST; exact hST.symm)
    rw [hconst, hU.zero, Matrix.conjTranspose_one, Matrix.one_mul]
  exact ⟨hleft, mul_conjTranspose_eq_one_of_left hleft⟩

/-- Along `[0, 1]`, `U(s)ᴴ χ(s)` is constant and equals `Φ`. -/
private lemma pinUnit_flow_const {q : ℕ} {K U : ℝ → FockOp q}
    (hU : IsMatrixFlow K U) (hK : ∀ r, (K r).IsHermitian) {Φ : FockVec q}
    (hΦ : star Φ ⬝ᵥ Φ = 1)
    (hchi_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1, (-Complex.I • K r) *ᵥ pinUnit q Φ r =
      logWeight q *ᵥ pinUnit q Φ r -
        (star (pinUnit q Φ r) ⬝ᵥ (logWeight q *ᵥ pinUnit q Φ r)) • pinUnit q Φ r)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (U s)ᴴ *ᵥ pinUnit q Φ s = Φ := by
  ext S
  have hmv : ∀ (A : FockOp q) (v : FockVec q), (A *ᵥ v) S = ∑ R : Occ q, A S R * v R :=
    fun A v => by simp only [Matrix.mulVec, dotProduct]
  have heq : ((U s)ᴴ *ᵥ pinUnit q Φ s) S = ((U 0)ᴴ *ᵥ pinUnit q Φ 0) S := by
    refine eq_at_zero_of_hasDerivAt_zero (f := fun x => ((U x)ᴴ *ᵥ pinUnit q Φ x) S) fun r hr => ?_
    have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hs.1] at hr
      exact ⟨hr.1, hr.2.trans hs.2⟩
    have hchi_deriv : ∀ R : Occ q,
        HasDerivAt (fun x => pinUnit q Φ x R) (((-Complex.I • K r) *ᵥ pinUnit q Φ r) R) r :=
      fun R => by rw [hchi_eq r hr01]; exact hasDerivAt_pinUnit hΦ r R
    have hsum := HasDerivAt.sum (u := Finset.univ) fun R _ =>
      (hasDerivAt_flow_conjTranspose hU hK r S R).mul (hchi_deriv R)
    convert hsum using 1
    · funext x; simp [Matrix.mulVec, dotProduct]
    · have hvec : (Complex.I • ((U r)ᴴ * K r)) *ᵥ pinUnit q Φ r +
          (U r)ᴴ *ᵥ ((-Complex.I • K r) *ᵥ pinUnit q Φ r) = 0 := by
        rw [smul_mulVec', smul_mulVec', mulVec_smul', neg_smul, Matrix.mulVec_mulVec, add_neg_cancel]
      have hS : ((Complex.I • ((U r)ᴴ * K r)) *ᵥ pinUnit q Φ r) S +
          ((U r)ᴴ *ᵥ ((-Complex.I • K r) *ᵥ pinUnit q Φ r)) S = 0 := by
        simpa only [Pi.add_apply, Pi.zero_apply] using congr_fun hvec S
      rw [hmv (Complex.I • ((U r)ᴴ * K r)) (pinUnit q Φ r),
        hmv (U r)ᴴ ((-Complex.I • K r) *ᵥ pinUnit q Φ r)] at hS
      rw [Finset.sum_add_distrib]
      first | exact hS.symm | (rw [add_comm] at hS; exact hS.symm)
  have hzero : pinUnit q Φ 0 = Φ := by
    have hst : pinState q Φ 0 = Φ := by ext R; simp [pinState_apply]
    have hsq : sqNorm Φ = 1 := by simp [sqNorm, hΦ]
    simp [pinUnit, hst, hsq]
  rw [heq, hU.zero, hzero, Matrix.conjTranspose_one, Matrix.one_mulVec]

/-- **Transport of a zero mode along the pinning path.** -/
theorem pathFlow_transports {q : ℕ} (hq : 1 ≤ q) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ψ : FockVec q,
      (∀ χ : FockVec q, pathHam q s *ᵥ χ = 0 → star χ ⬝ᵥ ψ = 0) →
        g * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (pathHam q s *ᵥ ψ)).re)
    {j : ℝ → ℝ} (hj : Integrable j)
    (htrans : ∀ E : ℝ, g ≤ |E| →
      ∫ t : ℝ, (j t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) = ((1 / |E| : ℝ) : ℂ))
    {N M : ℕ} {Φ : FockVec q} (hΦ : star Φ ⬝ᵥ Φ = 1) (hN : InSector N Φ) (hM : InWeight M Φ)
    (h0 : hamiltonian q *ᵥ Φ = 0)
    (huniq : ∀ ψ : FockVec q, InSector N ψ → InWeight M ψ → hamiltonian q *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • Φ)
    {U : ℝ → FockOp q} (hU : IsMatrixFlow (pathGen q j) U) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ U s *ᵥ Φ = (c : ℂ) • (pinDiag q s *ᵥ Φ) := by
  have hK : ∀ r, (pathGen q j r).IsHermitian := pathGen_isHermitian hq hj
  have hunit := flow_unitary hU hK s
  have hchi_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1, (-Complex.I • pathGen q j r) *ᵥ pinUnit q Φ r =
      logWeight q *ᵥ pinUnit q Φ r -
        (star (pinUnit q Φ r) ⬝ᵥ (logWeight q *ᵥ pinUnit q Φ r)) • pinUnit q Φ r := by
    intro r hr
    have hχN : InSector N (pinUnit q Φ r) := fun S hS => by
      simp [pinUnit, pinState_apply, hN S hS]
    have hχM : InWeight M (pinUnit q Φ r) := fun S hS => by
      simp [pinUnit, pinState_apply, hM S hS]
    have hχ0 : pathHam q r *ᵥ pinUnit q Φ r = 0 := by
      rw [pinUnit, mulVec_smul', pinState, (pathHam_mulVec_pinDiag hq hr Φ).mpr h0, smul_zero]
    exact neg_I_pathGen_mulVec_zeroMode hq hg hgap hj htrans hr (star_dotProduct_pinUnit hΦ r)
      hχN hχM hχ0 (fun ψ hψN hψM hψ0 => pinUnit_kernel_unique hq hr hΦ huniq hψN hψM hψ0)
  have hconst := pinUnit_flow_const hU hK hΦ hchi_eq hs
  refine ⟨(Real.sqrt (sqNorm (pinState q Φ s)))⁻¹,
    inv_pos.mpr (Real.sqrt_pos.mpr (sqNorm_pinState_pos hΦ s)), ?_⟩
  calc U s *ᵥ Φ
      = U s *ᵥ ((U s)ᴴ *ᵥ pinUnit q Φ s) := by rw [hconst]
    _ = (U s * (U s)ᴴ) *ᵥ pinUnit q Φ s := by rw [Matrix.mulVec_mulVec]
    _ = pinUnit q Φ s := by rw [hunit.2, Matrix.one_mulVec]
    _ = (((Real.sqrt (sqNorm (pinState q Φ s)))⁻¹ : ℝ) : ℂ) • (pinDiag q s *ᵥ Φ) := rfl

/-! ## 7. Continuity of the pinning path -/

/-- `chartRho z = 1 + ‖z‖² / 2` is continuous on `ℂ`. -/
private lemma continuous_chartRho : Continuous chartRho :=
  continuous_const.add ((continuous_norm.pow 2).div_const 2)

/-- The pinning multiplier `((1 + j) / ρ)^{-s/2}` is jointly continuous in `(s, z)`. -/
private lemma continuous_pinMult (j : ℕ) :
    Continuous fun p : ℝ × ℂ => pinMult p.1 (chartRho p.2) j := by
  unfold pinMult
  have hrho : ∀ z : ℂ, 0 < chartRho z := fun z => by unfold chartRho; positivity
  have hbase : Continuous fun p : ℝ × ℂ => (1 + (j : ℝ)) / chartRho p.2 :=
    continuous_const.div (continuous_chartRho.comp continuous_snd) fun p => (hrho p.2).ne'
  have hexp : Continuous fun p : ℝ × ℂ => -(p.1 / 2) := (continuous_fst.div_const 2).neg
  exact hbase.rpow hexp fun p => Or.inl (div_pos (by positivity) (hrho p.2)).ne'

/-- The rotated coherent orbital coefficients are continuous on `ℂ`. -/
private lemma continuous_coherentVec' (q j : ℕ) : Continuous fun z : ℂ => coherentVec q z j := by
  unfold coherentVec
  have hsq : Continuous fun z : ℂ => Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) :=
    Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.pow 2).div_const _))
  exact (Complex.continuous_ofReal.comp (continuous_const.mul (hsq.pow _))).mul
    ((Complex.continuous_conj.div_const _).pow _)

/-- The rotated first excited orbital coefficients are continuous on `ℂ`. -/
private lemma continuous_excitedVec' (q j : ℕ) : Continuous fun z : ℂ => excitedVec q z j := by
  unfold excitedVec
  have hsq : Continuous fun z : ℂ => (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.pow 2).div_const _)))
  have hconj : Continuous fun z : ℂ => conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ) :=
    Complex.continuous_conj.div_const _
  exact continuous_const.mul
    (((continuous_const.mul (hsq.pow _)).mul (hconj.pow _)).sub
      (((continuous_const.mul (continuous_id.div_const _)).mul (hsq.pow _)).mul (hconj.pow _)))

/-- Matrix entries of `fieldOp` depend continuously on the orbital coefficients. -/
private lemma continuous_fieldOp_apply (q : ℕ) (S T : Occ q) (f : ℝ × ℂ → ℕ → ℂ)
    (hf : ∀ j : ℕ, Continuous fun p : ℝ × ℂ => f p j) :
    Continuous fun p : ℝ × ℂ => fieldOp q (f p) S T := by
  simp only [fieldOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact continuous_finset_sum _ fun j _ =>
    (Complex.continuous_conj.comp (hf j.val)).mul continuous_const

/-- The integrand `((pinPair q s z)ᴴ * pinPair q s z) S T` is jointly continuous in `(s, z)`. -/
private lemma continuous_pinPair_sq_apply (q : ℕ) (S T : Occ q) :
    Continuous fun p : ℝ × ℂ => ((pinPair q p.1 p.2)ᴴ * pinPair q p.1 p.2) S T := by
  have hpair : ∀ A B : Occ q, Continuous fun p : ℝ × ℂ => pinPair q p.1 p.2 A B := by
    intro A B
    simp only [pinPair, Matrix.mul_apply]
    refine continuous_finset_sum _ fun R _ => ?_
    have hexc := continuous_fieldOp_apply q A R
      (fun p j => pinVec p.1 (excitedVec q) p.2 j)
      fun j => (Complex.continuous_ofReal.comp (continuous_pinMult j)).mul
        ((continuous_excitedVec' q j).comp continuous_snd)
    have hcoh := continuous_fieldOp_apply q R B
      (fun p j => pinVec p.1 (coherentVec q) p.2 j)
      fun j => (Complex.continuous_ofReal.comp (continuous_pinMult j)).mul
        ((continuous_coherentVec' q j).comp continuous_snd)
    exact hexc.mul hcoh
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact continuous_finset_sum _ fun R _ => (continuous_star.comp (hpair R S)).mul (hpair R T)

/-- Each matrix entry of `pathHam q s` is continuous in `s`. -/
private lemma continuous_pathHam_apply (q : ℕ) (S T : Occ q) :
    Continuous fun s => pathHam q s S T := by
  refine continuous_iff_continuousAt.mpr fun s₀ => ?_
  set r : ℝ := Real.sqrt (2 * (q : ℝ))
  set μ : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) r)
  haveI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : ℂ) r).measure_lt_top⟩
  have hF : Continuous fun p : ℝ × ℂ => ((pinPair q p.1 p.2)ᴴ * pinPair q p.1 p.2) S T :=
    continuous_pinPair_sq_apply q S T
  have hK : IsCompact (Metric.closedBall s₀ 1 ×ˢ Metric.closedBall (0 : ℂ) r) :=
    (isCompact_closedBall s₀ 1).prod (isCompact_closedBall (0 : ℂ) r)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  change ContinuousAt (fun s => (pairNorm q : ℂ) * ∫ z, ((pinPair q s z)ᴴ * pinPair q s z) S T ∂μ) s₀
  refine continuous_const.continuousAt.mul (continuousAt_of_dominated (bound := fun _ => C) ?_ ?_
    (integrable_const C) ?_)
  · exact Filter.Eventually.of_forall fun s =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.mem_of_superset (Metric.ball_mem_nhds s₀ zero_lt_one) fun s hs => by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact hC (s, z) ⟨Metric.ball_subset_closedBall hs, Metric.ball_subset_closedBall hz⟩
  · exact Filter.Eventually.of_forall fun z =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- The entries of the path are continuous in `s`. -/
theorem continuous_path {q : ℕ} (hq : 1 ≤ q) (S T : Occ q) :
    Continuous (fun s => pathHam q s S T) ∧ Continuous (fun s => pathPot q s S T) := by
  refine ⟨continuous_pathHam_apply q S T, ?_⟩
  have hpot : (fun s => pathPot q s S T) = fun s =>
      Complex.I * ((∑ R : Occ q, pathHam q s S R * logWeight q R T) -
        ∑ R : Occ q, logWeight q S R * pathHam q s R T) := by
    funext s
    have hs := congr_fun (congr_fun (pathPot_eq hq s) S) T
    simpa [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul] using hs
  rw [hpot]
  exact continuous_const.mul
    ((continuous_finset_sum _ fun R _ => (continuous_pathHam_apply q S R).mul continuous_const).sub
      (continuous_finset_sum _ fun R _ => continuous_const.mul (continuous_pathHam_apply q R T)))

end LaughlinFQHE.Sphere
