/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-!
# Basic facts on the finite-sphere Fock space

Particle-number bookkeeping, self-adjointness, existence of eigenvectors in every particle sector,
and the real quadratic form of an operator.
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open MeasureTheory

variable {q : ℕ}

/-! ## 1. Operators that lower the particle number by `k` -/

/-- `M` lowers the particle number by `k`. -/
def Shifts (k : ℕ) (M : FockOp q) : Prop := ∀ S T, M S T ≠ 0 → S.card + k = T.card

lemma shifts_annihilate (j : Orbital q) : Shifts 1 (annihilate q j) := by
  intro S T h
  unfold annihilate at h
  split_ifs at h with hc
  · obtain ⟨hj, rfl⟩ := hc
    exact Finset.card_erase_add_one hj
  · exact absurd rfl h

lemma Shifts.mul {k l : ℕ} {M N : FockOp q} (hM : Shifts k M) (hN : Shifts l N) :
    Shifts (k + l) (M * N) := by
  intro S T h
  rw [Matrix.mul_apply] at h
  obtain ⟨R, _, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM S R (left_ne_zero_of_mul hR)
  have h2 := hN R T (right_ne_zero_of_mul hR)
  omega

lemma Shifts.conjTranspose_mul {k : ℕ} {M N : FockOp q} (hM : Shifts k M) (hN : Shifts k N) :
    Shifts 0 (Mᴴ * N) := by
  intro S T h
  rw [Matrix.mul_apply] at h
  obtain ⟨R, _, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM R S (by
    have := left_ne_zero_of_mul hR
    rw [Matrix.conjTranspose_apply] at this
    exact fun h0 => this (by rw [h0, star_zero]))
  have h2 := hN R T (right_ne_zero_of_mul hR)
  omega

lemma Shifts.zero (k : ℕ) : Shifts k (0 : FockOp q) := fun _ _ h => absurd rfl h

lemma Shifts.add {k : ℕ} {M N : FockOp q} (hM : Shifts k M) (hN : Shifts k N) :
    Shifts k (M + N) := by
  intro S T h
  by_cases h1 : M S T = 0
  · exact hN S T (fun h2 => h (by rw [Matrix.add_apply, h1, h2, add_zero]))
  · exact hM S T h1

lemma Shifts.smul {k : ℕ} {M : FockOp q} (c : ℂ) (hM : Shifts k M) : Shifts k (c • M) := by
  intro S T h
  exact hM S T (fun h1 => h (by rw [Matrix.smul_apply, h1, smul_zero]))

lemma Shifts.sum {ι : Type*} {k : ℕ} (s : Finset ι) {M : ι → FockOp q}
    (hM : ∀ i ∈ s, Shifts k (M i)) : Shifts k (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Shifts.zero (q := q) k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

lemma shifts_pairAnnihilate (p : ℕ) : Shifts 2 (pairAnnihilate q p) := by
  unfold pairAnnihilate
  refine Shifts.sum _ fun i _ => Shifts.sum _ fun j _ => ?_
  split_ifs
  · exact ((shifts_annihilate j).mul (shifts_annihilate i)).smul _
  · exact Shifts.zero 2

lemma shifts_hamiltonian : Shifts 0 (hamiltonian q) :=
  Shifts.sum _ fun p _ => (shifts_pairAnnihilate p).conjTranspose_mul (shifts_pairAnnihilate p)

lemma shifts_secondQuant (T : Matrix (Orbital q) (Orbital q) ℂ) : Shifts 0 (secondQuant q T) :=
  Shifts.sum _ fun i _ => Shifts.sum _ fun j _ =>
    ((shifts_annihilate i).conjTranspose_mul (shifts_annihilate j)).smul _

lemma shifts_perturbed (lam : ℝ) (φ : ℂ → ℝ) : Shifts 0 (perturbed q lam φ) :=
  shifts_hamiltonian.add ((shifts_secondQuant _).smul _)

/-! ## 2. Self-adjointness and positivity -/

lemma hamiltonian_posSemidef : (hamiltonian q).PosSemidef :=
  Matrix.posSemidef_sum _ fun p _ => Matrix.posSemidef_conjTranspose_mul_self (pairAnnihilate q p)

lemma toeplitz_isHermitian (φ : ℂ → ℝ) : (toeplitz q φ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  unfold toeplitz
  rw [← starRingEnd_apply, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

lemma secondQuant_isHermitian {T : Matrix (Orbital q) (Orbital q) ℂ} (hT : T.IsHermitian) :
    (secondQuant q T).IsHermitian := by
  unfold Matrix.IsHermitian secondQuant
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hT.apply]

lemma perturbed_isHermitian (lam : ℝ) (φ : ℂ → ℝ) : (perturbed q lam φ).IsHermitian := by
  unfold perturbed
  refine hamiltonian_posSemidef.isHermitian.add ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, (secondQuant_isHermitian (toeplitz_isHermitian φ)).eq,
    Complex.star_def, Complex.conj_ofReal]

/-! ## 3. Particle sectors -/

/-- The component of `ψ` with `n` particles. -/
def sectorPart (n : ℕ) (ψ : FockVec q) : FockVec q := fun S => if S.card = n then ψ S else 0

lemma inSector_sectorPart (n : ℕ) (ψ : FockVec q) : InSector n (sectorPart n ψ) :=
  fun _ h => if_neg h

lemma sectorPart_eq_self {n : ℕ} {ψ : FockVec q} (h : ∀ m, m ≠ n → sectorPart m ψ = 0) :
    InSector n ψ := by
  intro S hS
  have := congrFun (h S.card hS) S
  simpa [sectorPart] using this

lemma exists_sectorPart_ne_zero {ψ : FockVec q} (h : ψ ≠ 0) :
    ∃ n, n ≤ q + 1 ∧ sectorPart n ψ ≠ 0 := by
  obtain ⟨S, hS⟩ := Function.ne_iff.mp h
  refine ⟨S.card, ?_, fun h0 => hS ?_⟩
  · simpa using Finset.card_le_univ S
  · have := congrFun h0 S
    simpa [sectorPart] using this

lemma Shifts.mulVec_sectorPart {M : FockOp q} (hM : Shifts 0 M) (n : ℕ) (ψ : FockVec q) :
    M *ᵥ sectorPart n ψ = sectorPart n (M *ᵥ ψ) := by
  ext S
  simp only [Matrix.mulVec, dotProduct, sectorPart]
  by_cases hS : S.card = n
  · rw [if_pos hS]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : M S T = 0
    · rw [hT, zero_mul, zero_mul]
    · have := hM S T hT
      rw [if_pos (by omega)]
  · rw [if_neg hS]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hT : M S T = 0
    · rw [hT, zero_mul]
    · have := hM S T hT
      rw [if_neg (by omega), mul_zero]

lemma sectorPart_smul (n : ℕ) (c : ℂ) (ψ : FockVec q) :
    sectorPart n (c • ψ) = c • sectorPart n ψ := by
  ext S
  by_cases hS : S.card = n <;> simp [sectorPart, hS]

lemma number_mulVec {n : ℕ} {ψ : FockVec q} (h : InSector n ψ) :
    number q *ᵥ ψ = (n : ℂ) • ψ := by
  ext S
  rw [number, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hS : S.card = n
  · rw [hS]
  · rw [h S hS, mul_zero, mul_zero]

lemma inSector_of_number {n : ℕ} {ψ : FockVec q} (h : number q *ᵥ ψ = (n : ℂ) • ψ) :
    InSector n ψ := by
  intro S hS
  have h1 := congrFun h S
  rw [number, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : ((S.card : ℂ) - n) * ψ S = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hS
  · exact h3

/-- A self-adjoint operator that preserves the particle number has an eigenvector in every
sector. -/
lemma sectorSpec_nonempty {A : FockOp q} (hA : A.IsHermitian) (hA0 : Shifts 0 A) {n : ℕ}
    (hn : n ≤ q + 1) : (sectorSpec A n).Nonempty := by
  classical
  have hB : (A.submatrix (fun S : {S : Occ q // S.card = n} => S.1)
      (fun S : {S : Occ q // S.card = n} => S.1)).IsHermitian := hA.submatrix _
  obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq
    (show n ≤ (Finset.univ : Finset (Orbital q)).card by simpa using hn)
  let i₀ : {S : Occ q // S.card = n} := ⟨S₀, hS₀⟩
  set v := hB.eigenvectorBasis i₀ with hv
  have hev := hB.mulVec_eigenvectorBasis i₀
  let ψ : FockVec q := fun S => if h : S.card = n then v ⟨S, h⟩ else 0
  have hψ : ∀ S (h : S.card = n), ψ S = v ⟨S, h⟩ := fun S h => dif_pos h
  have hψ0 : ∀ S, S.card ≠ n → ψ S = 0 := fun S h => dif_neg h
  refine ⟨hB.eigenvalues i₀, ψ, ?_, hψ0, ?_⟩
  · intro h0
    have hv0 : v = 0 := by
      ext T
      have := congrFun h0 T.1
      rw [hψ T.1 T.2] at this
      simpa using this
    have h1 := hB.eigenvectorBasis.orthonormal.1 i₀
    rw [← hv, hv0, norm_zero] at h1
    exact zero_ne_one h1
  · ext S
    rw [Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct]
    by_cases hS : S.card = n
    · have h1 := congrFun hev ⟨S, hS⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.smul_apply] at h1
      rw [hψ S hS]
      have h2 : ∑ T, A S T * ψ T = ∑ T : {T : Occ q // T.card = n}, A S T.1 * v T := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Occ q => T.card = n)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter fun T : Occ q => ¬ T.card = n)
          (fun T hT => by rw [hψ0 T (Finset.mem_filter.mp hT).2, mul_zero]), add_zero]
        rw [Finset.sum_subtype (p := fun T : Occ q => T.card = n)
          (Finset.univ.filter fun T : Occ q => T.card = n) (by simp)]
        exact Finset.sum_congr rfl fun T _ => by rw [hψ T.1 T.2]
      rw [h2]
      simpa [hv] using h1
    · rw [hψ0 S hS, mul_zero]
      refine Finset.sum_eq_zero fun T _ => ?_
      by_cases hT : A S T = 0
      · rw [hT, zero_mul]
      · have := hA0 S T hT
        rw [hψ0 T (by omega), mul_zero]

/-! ## 4. The real quadratic form -/

/-- `Re ⟨ψ, M ψ⟩`. -/
def qf (M : FockOp q) (ψ : FockVec q) : ℝ := (star ψ ⬝ᵥ (M *ᵥ ψ)).re

/-- `‖ψ‖²`. -/
def sqNorm (ψ : FockVec q) : ℝ := (star ψ ⬝ᵥ ψ).re

lemma sqNorm_eq (ψ : FockVec q) : sqNorm ψ = ∑ S, ‖ψ S‖ ^ 2 := by
  simp only [sqNorm, dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma sqNorm_nonneg (ψ : FockVec q) : 0 ≤ sqNorm ψ := by
  rw [sqNorm_eq]
  exact Finset.sum_nonneg fun _ _ => by positivity

lemma sqNorm_pos {ψ : FockVec q} (h : ψ ≠ 0) : 0 < sqNorm ψ := by
  obtain ⟨S, hS⟩ := Function.ne_iff.mp h
  rw [sqNorm_eq]
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨S, Finset.mem_univ S, by
    have : 0 < ‖ψ S‖ := norm_pos_iff.mpr hS
    positivity⟩

lemma qf_add (M N : FockOp q) (ψ : FockVec q) : qf (M + N) ψ = qf M ψ + qf N ψ := by
  simp only [qf, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma qf_sub (M N : FockOp q) (ψ : FockVec q) : qf (M - N) ψ = qf M ψ - qf N ψ := by
  simp only [qf, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma qf_smul (c : ℝ) (M : FockOp q) (ψ : FockVec q) : qf ((c : ℂ) • M) ψ = c * qf M ψ := by
  simp only [qf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma qf_of_eigen {M : FockOp q} {ψ : FockVec q} {e : ℝ} (h : M *ᵥ ψ = (e : ℂ) • ψ) :
    qf M ψ = e * sqNorm ψ := by
  simp only [qf, sqNorm, h, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma qf_one (ψ : FockVec q) : qf (1 : FockOp q) ψ = sqNorm ψ := by
  simp only [qf, sqNorm, Matrix.one_mulVec]

lemma qf_nonneg {M : FockOp q} (hM : M.PosSemidef) (ψ : FockVec q) : 0 ≤ qf M ψ :=
  (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg ψ)).1

lemma hasDerivWithinAt_qf {M : ℝ → FockOp q} {D : FockOp q} {I : Set ℝ} {s : ℝ}
    (h : ∀ S T, HasDerivWithinAt (fun t => M t S T) (D S T) I s) (ψ : FockVec q) :
    HasDerivWithinAt (fun t => qf (M t) ψ) (qf D ψ) I s := by
  have h1 : HasDerivWithinAt (fun t => star ψ ⬝ᵥ (M t *ᵥ ψ)) (star ψ ⬝ᵥ (D *ᵥ ψ)) I s := by
    simp only [dotProduct, Matrix.mulVec]
    refine HasDerivWithinAt.fun_sum fun S _ => ?_
    refine HasDerivWithinAt.const_mul _ ?_
    exact HasDerivWithinAt.fun_sum fun T _ => (h S T).mul_const _
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s h1

end LaughlinFQHE.Sphere
