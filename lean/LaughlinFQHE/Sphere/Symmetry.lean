/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.Basic
import LaughlinFQHE.Plane.FieldAux
import all LaughlinFQHE.Sphere.Resolution

/-!
# Rotation symmetry of the clean sphere

The raising operator `L₊ e_j = √((j+1)(q-j)) e_{j+1}` and the diagonal operator `L_z e_j = j e_j` of the
spin `q/2` representation on the orbitals, second quantized, commute with Haldane's Hamiltonian. A
nondegenerate zero-energy vector is annihilated by the raising operator and by its adjoint.
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate
open LaughlinFQHE.Plane

/-- The matrix of the raising operator `L₊ e_j = √((j+1)(q-j)) e_{j+1}`. -/
noncomputable def raiseMatrix (q : ℕ) : Matrix (Orbital q) (Orbital q) ℂ := fun i j =>
  if i.val = j.val + 1 then (Real.sqrt (((j.val : ℝ) + 1) * ((q : ℝ) - j.val)) : ℂ) else 0

/-- The matrix of `e_j ↦ j e_j`. -/
def weightMatrix (q : ℕ) : Matrix (Orbital q) (Orbital q) ℂ := Matrix.diagonal fun j => (j.val : ℂ)

/-! ## 1. The canonical anticommutation relations of the `c_j` -/

/-- An element above `j` does not change the sign. -/
private lemma occSign_insert_of_lt {q : ℕ} {j a : Orbital q} (S : Occ q) (haj : j < a) :
    occSign j (insert a S) = occSign j S := by
  unfold occSign
  rw [Finset.filter_insert, ite_eq_right haj.not_gt]

/-- The entries of `c_i c_j*`. -/
private lemma annihilate_mul_star_apply {q : ℕ} (i j : Orbital q) (S T : Occ q) :
    (annihilate q i * (annihilate q j)ᴴ) S T =
      if j ∈ T then 0 else occSign j T * annihilate q i S (insert j T) := by
  have h := sum_annihilate_conjTranspose_smul j T fun R => annihilate q i S R
  simp only [smul_eq_mul] at h
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun R _ => mul_comm _ _, h]

/-- The entries of `c_j* c_i`. -/
private lemma star_mul_annihilate_apply {q : ℕ} (i j : Orbital q) (S T : Occ q) :
    ((annihilate q j)ᴴ * annihilate q i) S T =
      if i ∈ T then occSign i T * (annihilate q j)ᴴ S (T.erase i) else 0 := by
  have h := sum_annihilate_smul i T fun R => (annihilate q j)ᴴ S R
  simp only [smul_eq_mul] at h
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun R _ => mul_comm _ _, h]

/-- `{c_i, c_i*} = 1`. -/
private lemma annihilate_car_self {q : ℕ} (i : Orbital q) :
    annihilate q i * (annihilate q i)ᴴ + (annihilate q i)ᴴ * annihilate q i = 1 := by
  ext S T
  rw [Matrix.add_apply, annihilate_mul_star_apply, star_mul_annihilate_apply, Matrix.one_apply]
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi, ite_eq_left hi, zero_add, annihilate_conjTranspose_apply,
      Finset.insert_erase hi]
    by_cases hST : S = T
    · rw [ite_eq_left ⟨Finset.notMem_erase i T, hST⟩, ite_eq_left hST,
        ← occSign_insert_self i (T.erase i), Finset.insert_erase hi, occSign_mul_self]
    · rw [ite_eq_right fun h => hST h.2, ite_eq_right hST, mul_zero]
  · rw [ite_eq_right hi, ite_eq_right hi, add_zero, annihilate_apply, Finset.erase_insert hi,
      occSign_insert_self]
    by_cases hST : S = T
    · rw [ite_eq_left ⟨Finset.mem_insert_self i T, hST⟩, ite_eq_left hST, occSign_mul_self]
    · rw [ite_eq_right fun h => hST h.2, ite_eq_right hST, mul_zero]

/-- The signs of `c_i c_j*` and `c_j* c_i` are opposite. -/
private lemma occSign_exchange {q : ℕ} {i j : Orbital q} (hij : i ≠ j) {T : Occ q} (hi : i ∈ T)
    (hj : j ∉ T) :
    occSign j T * occSign i (insert j T) + occSign i T * occSign j (T.erase i) = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · have h1 : occSign j T = -occSign j (T.erase i) := by
      conv_lhs => rw [← Finset.insert_erase hi]
      exact occSign_insert h (Finset.notMem_erase i T)
    rw [occSign_insert_of_lt T h, h1]
    ring
  · have h1 : occSign j T = occSign j (T.erase i) := by
      conv_lhs => rw [← Finset.insert_erase hi]
      exact occSign_insert_of_lt _ h
    rw [occSign_insert h hj, h1]
    ring

/-- `{c_i, c_j*} = 0` for `i ≠ j`. -/
private lemma annihilate_car_of_ne {q : ℕ} {i j : Orbital q} (hij : i ≠ j) :
    annihilate q i * (annihilate q j)ᴴ + (annihilate q j)ᴴ * annihilate q i = 0 := by
  ext S T
  rw [Matrix.add_apply, annihilate_mul_star_apply, star_mul_annihilate_apply, Matrix.zero_apply]
  by_cases hj : j ∈ T
  · rw [ite_eq_left hj, zero_add]
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi, annihilate_conjTranspose_apply,
        ite_eq_right fun h => h.1 (Finset.mem_erase.mpr ⟨hij.symm, hj⟩), mul_zero]
    · rw [ite_eq_right hi]
  · rw [ite_eq_right hj]
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi, annihilate_apply, annihilate_conjTranspose_apply,
        Finset.erase_insert_of_ne hij.symm]
      have hj' : j ∉ T.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      by_cases hS : S = insert j (T.erase i)
      · rw [ite_eq_left ⟨Finset.mem_insert_of_mem hi, hS⟩, ite_eq_left ⟨hj', hS⟩]
        exact occSign_exchange hij hi hj
      · rw [ite_eq_right fun h => hS h.2, ite_eq_right fun h => hS h.2, mul_zero, mul_zero,
          add_zero]
    · rw [ite_eq_right hi, add_zero, annihilate_apply,
        ite_eq_right fun h => (Finset.mem_insert.mp h.1).elim hij hi, mul_zero]

/-- `{c_i, c_j*} = δ_{ij}`. -/
private lemma annihilate_car {q : ℕ} (i j : Orbital q) :
    annihilate q i * (annihilate q j)ᴴ + (annihilate q j)ᴴ * annihilate q i =
      if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact annihilate_car_self i
  · exact annihilate_car_of_ne h

/-- `c_i c_j = - c_j c_i`. -/
private lemma annihilate_anticomm {q : ℕ} (i j : Orbital q) :
    annihilate q i * annihilate q j = -(annihilate q j * annihilate q i) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact annihilate_anticomm_of_lt h
  · rw [annihilate_mul_self, neg_zero]
  · rw [annihilate_anticomm_of_lt h, neg_neg]

/-- `[c_j, c_i* c_k] = δ_{ij} c_k`. -/
private lemma annihilate_bilinear_comm {q : ℕ} (i j k : Orbital q) :
    annihilate q j * ((annihilate q i)ᴴ * annihilate q k) -
      (annihilate q i)ᴴ * annihilate q k * annihilate q j =
        if j = i then annihilate q k else 0 := by
  have h1 : annihilate q j * ((annihilate q i)ᴴ * annihilate q k) -
      (annihilate q i)ᴴ * annihilate q k * annihilate q j =
      (annihilate q j * (annihilate q i)ᴴ + (annihilate q i)ᴴ * annihilate q j) * annihilate q k -
        (annihilate q i)ᴴ *
          (annihilate q j * annihilate q k + annihilate q k * annihilate q j) := by
    noncomm_ring
  rw [h1, annihilate_car, annihilate_anticomm j k, neg_add_cancel, mul_zero, sub_zero, ite_mul,
    one_mul, zero_mul]

/-- The commutator of a second-quantized operator with an annihilation operator:
`[c_j, dΓ(T)] = ∑_k T_{jk} c_k`. -/
theorem annihilate_secondQuant_comm {q : ℕ} (T : Matrix (Orbital q) (Orbital q) ℂ) (j : Orbital q) :
    annihilate q j * secondQuant q T - secondQuant q T * annihilate q j =
      ∑ k, T j k • annihilate q k := by
  simp only [secondQuant, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, annihilate_bilinear_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ## 2. Pair operators -/

/-- `P(v) = ∑_{i,j} v_{ij} c_j c_i`. -/
private def pairForm (q : ℕ) (v : Matrix (Orbital q) (Orbital q) ℂ) : FockOp q :=
  ∑ i : Orbital q, ∑ j : Orbital q, v i j • (annihilate q j * annihilate q i)

/-- `P` is homogeneous. -/
private lemma pairForm_smul {q : ℕ} (c : ℂ) (v : Matrix (Orbital q) (Orbital q) ℂ) :
    pairForm q (c • v) = c • pairForm q v := by
  simp only [pairForm, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

/-- `[c_j c_i, dΓ(T)] = ∑_k (T_{ik} c_j c_k + T_{jk} c_k c_i)`. -/
private lemma pair_secondQuant_comm {q : ℕ} (T : Matrix (Orbital q) (Orbital q) ℂ)
    (i j : Orbital q) :
    annihilate q j * annihilate q i * secondQuant q T -
      secondQuant q T * (annihilate q j * annihilate q i) =
        ∑ k, T i k • (annihilate q j * annihilate q k) +
          ∑ k, T j k • (annihilate q k * annihilate q i) := by
  have h1 : annihilate q j * annihilate q i * secondQuant q T -
      secondQuant q T * (annihilate q j * annihilate q i) =
      annihilate q j * (annihilate q i * secondQuant q T - secondQuant q T * annihilate q i) +
        (annihilate q j * secondQuant q T - secondQuant q T * annihilate q j) * annihilate q i := by
    noncomm_ring
  rw [h1, annihilate_secondQuant_comm, annihilate_secondQuant_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- `[P(v), dΓ(T)] = P(Tᵀ v + v T)`. -/
private lemma pairForm_comm {q : ℕ} (v T : Matrix (Orbital q) (Orbital q) ℂ) :
    pairForm q v * secondQuant q T - secondQuant q T * pairForm q v =
      pairForm q (Tᵀ * v + v * T) := by
  have h1 : pairForm q v * secondQuant q T - secondQuant q T * pairForm q v =
      ∑ i, ∑ j, v i j • (∑ k, T i k • (annihilate q j * annihilate q k) +
        ∑ k, T j k • (annihilate q k * annihilate q i)) := by
    simp only [pairForm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc,
      mul_smul_comm, ← smul_sub, ← pair_secondQuant_comm]
  rw [h1]
  simp only [pairForm, smul_add, Finset.sum_add_distrib, Matrix.add_apply, add_smul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  congr 1
  · rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The matrix of the pair vector `v_p`. -/
private noncomputable def pairMatrix (q p : ℕ) : Matrix (Orbital q) (Orbital q) ℂ := fun i j =>
  (pairCoeff q p i j : ℂ)

/-- `v_p` is antisymmetric. -/
private lemma pairCoeff_swap {q p : ℕ} (i j : Orbital q) :
    pairCoeff q p j i = -pairCoeff q p i j := by
  unfold pairCoeff
  rw [add_comm j.val i.val, mul_comm (q.choose j.val : ℝ)]
  split_ifs
  · ring
  · rw [neg_zero]

/-- `P(v_p) = 2 B(v_p)`. -/
private lemma pairForm_pairMatrix (q p : ℕ) :
    pairForm q (pairMatrix q p) = (2 : ℂ) • pairAnnihilate q p := by
  rw [pairForm, sum_sum_eq_sum_lt _ fun i => by rw [annihilate_mul_self, smul_zero],
    pairAnnihilate]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [pairMatrix, pairMatrix, pairCoeff_swap i j, annihilate_anticomm i j, two_smul,
      Complex.ofReal_neg, smul_neg, neg_smul, neg_neg]
  · rw [smul_zero]

/-- A relation `Tᵀ v_p + v_p T = c v_r` of the coefficients is a relation of the pair operators. -/
private lemma pairAnnihilate_comm {q p r : ℕ} {T : Matrix (Orbital q) (Orbital q) ℂ} {c : ℂ}
    (h : Tᵀ * pairMatrix q p + pairMatrix q p * T = c • pairMatrix q r) :
    pairAnnihilate q p * secondQuant q T =
      secondQuant q T * pairAnnihilate q p + c • pairAnnihilate q r := by
  have h1 := pairForm_comm (pairMatrix q p) T
  rw [h, pairForm_smul, pairForm_pairMatrix, pairForm_pairMatrix, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, smul_comm c (2 : ℂ)] at h1
  exact sub_eq_iff_eq_add'.mp (smul_right_injective _ (two_ne_zero (α := ℂ)) h1)

/-- `dΓ(T)* = dΓ(T*)`. -/
lemma secondQuant_conjTranspose {q : ℕ} (T : Matrix (Orbital q) (Orbital q) ℂ) :
    (secondQuant q T)ᴴ = secondQuant q Tᴴ := by
  unfold secondQuant
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  rfl

/-- The adjoint of a relation `B dΓ(T*) = dΓ(T*) B + c B'` with a real `c`. -/
private lemma pairAnnihilate_star_comm {q p r : ℕ} {T : Matrix (Orbital q) (Orbital q) ℂ} {c : ℝ}
    (h : pairAnnihilate q p * secondQuant q Tᴴ =
      secondQuant q Tᴴ * pairAnnihilate q p + (c : ℂ) • pairAnnihilate q r) :
    (pairAnnihilate q p)ᴴ * secondQuant q T =
      secondQuant q T * (pairAnnihilate q p)ᴴ - (c : ℂ) • (pairAnnihilate q r)ᴴ := by
  have h1 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, secondQuant_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal] at h1
  exact eq_sub_of_add_eq h1.symm

/-! ## 3. The coefficients of the pair vectors under the ladder operators -/

/-- `√((i+1)(n-i)) √binom(n,i+1) = (n-i) √binom(n,i)`. -/
private lemma sqrt_choose_succ {n i : ℕ} (hi : i ≤ n) :
    Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - i)) * Real.sqrt (n.choose (i + 1) : ℝ) =
      ((n : ℝ) - i) * Real.sqrt (n.choose i : ℝ) := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hi)
  have h1 : (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) = (n.choose i : ℝ) * ((n : ℝ) - i) := by
    rw [← Nat.cast_sub hi]
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [← Real.sqrt_mul (by positivity), show ((i : ℝ) + 1) * ((n : ℝ) - i) * (n.choose (i + 1) : ℝ) =
    ((n : ℝ) - i) ^ 2 * (n.choose i : ℝ) by linear_combination ((n : ℝ) - i) * h1,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0]

/-- `√((i+1)(n-i)) √binom(n,i) = (i+1) √binom(n,i+1)`. -/
private lemma sqrt_choose_pred {n i : ℕ} (hi : i ≤ n) :
    Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - i)) * Real.sqrt (n.choose i : ℝ) =
      ((i : ℝ) + 1) * Real.sqrt (n.choose (i + 1) : ℝ) := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hi)
  have h1 : (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) = (n.choose i : ℝ) * ((n : ℝ) - i) := by
    rw [← Nat.cast_sub hi]
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [← Real.sqrt_mul (by positivity), show ((i : ℝ) + 1) * ((n : ℝ) - i) * (n.choose i : ℝ) =
    ((i : ℝ) + 1) ^ 2 * (n.choose (i + 1) : ℝ) by linear_combination (-((i : ℝ) + 1)) * h1,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- `√(C_i C_j) / √(q b_p)`, `C_i = binom(q,i)`, `b_p = binom(2q-2,p)`. -/
private noncomputable def pairWeight (q p i j : ℕ) : ℝ :=
  Real.sqrt (q.choose i : ℝ) * Real.sqrt (q.choose j : ℝ) /
    (Real.sqrt (q : ℝ) * Real.sqrt ((2 * q - 2).choose p : ℝ))

/-- The coefficients `v_p(i,j)` for all natural numbers `i, j`. -/
private noncomputable def pairNat (q p i j : ℕ) : ℝ :=
  if i + j = p + 1 then ((j : ℝ) - i) * pairWeight q p i j else 0

/-- `v_p(i,j) = (j-i) √(C_i C_j) / √(q b_p)`. -/
private lemma pairCoeff_eq {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) (i j : Orbital q) :
    pairCoeff q p i j = pairNat q p i.val j.val := by
  unfold pairCoeff pairNat pairWeight
  rw [pairCoeff_norm hq hp, Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _)]

/-- The extended coefficients are antisymmetric. -/
private lemma pairNat_swap (q p i j : ℕ) : pairNat q p i j = -pairNat q p j i := by
  unfold pairNat pairWeight
  rw [add_comm j i, mul_comm (Real.sqrt (q.choose j : ℝ))]
  split_ifs
  · ring
  · rw [neg_zero]

/-- The factor `μ_p = √(p (2q-1-p))` of the ladder of the pair vectors. -/
private noncomputable def pairStep (q p : ℕ) : ℝ := Real.sqrt ((p : ℝ) * (2 * (q : ℝ) - 1 - p))

/-- `μ_{p+1}` in terms of `2q-2`. -/
private lemma pairStep_succ {q : ℕ} (hq : 1 ≤ q) (p : ℕ) :
    pairStep q (p + 1) = Real.sqrt (((p : ℝ) + 1) * (((2 * q - 2 : ℕ) : ℝ) - p)) := by
  rw [pairStep, Nat.cast_sub (by omega)]
  push_cast
  congr 1
  ring

/-- `μ_{p+1} √(C_i C_j)/√(q b_p) = (2q-2-p) √(C_i C_j)/√(q b_{p+1})`. -/
private lemma pairStep_mul_down {q p : ℕ} (hq : 1 ≤ q) (hp : p + 1 ≤ 2 * q - 2) (i j : ℕ) :
    pairStep q (p + 1) * pairWeight q p i j =
      (((2 * q - 2 : ℕ) : ℝ) - p) * pairWeight q (p + 1) i j := by
  have h1 := sqrt_choose_succ (show p ≤ 2 * q - 2 by omega)
  rw [← pairStep_succ hq] at h1
  have hb : Real.sqrt ((2 * q - 2).choose p : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))).ne'
  have hb' : Real.sqrt ((2 * q - 2).choose (p + 1) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hp)).ne'
  have hq' : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hq)).ne'
  unfold pairWeight
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (mul_ne_zero hq' hb) (mul_ne_zero hq' hb')]
  linear_combination (Real.sqrt (q.choose i : ℝ) * Real.sqrt (q.choose j : ℝ) *
    Real.sqrt (q : ℝ)) * h1

/-- `μ_{p+1} √(C_i C_j)/√(q b_{p+1}) = (p+1) √(C_i C_j)/√(q b_p)`. -/
private lemma pairStep_mul_up {q p : ℕ} (hq : 1 ≤ q) (hp : p + 1 ≤ 2 * q - 2) (i j : ℕ) :
    pairStep q (p + 1) * pairWeight q (p + 1) i j = ((p : ℝ) + 1) * pairWeight q p i j := by
  have h1 := sqrt_choose_pred (show p ≤ 2 * q - 2 by omega)
  rw [← pairStep_succ hq] at h1
  have hb : Real.sqrt ((2 * q - 2).choose p : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))).ne'
  have hb' : Real.sqrt ((2 * q - 2).choose (p + 1) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hp)).ne'
  have hq' : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hq)).ne'
  unfold pairWeight
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (mul_ne_zero hq' hb') (mul_ne_zero hq' hb)]
  linear_combination (Real.sqrt (q.choose i : ℝ) * Real.sqrt (q.choose j : ℝ) *
    Real.sqrt (q : ℝ)) * h1

/-- One index of `v_p` moved up. -/
private lemma pairNat_up {q i : ℕ} (hi : i ≤ q) (p j : ℕ) :
    Real.sqrt (((i : ℝ) + 1) * ((q : ℝ) - i)) * pairNat q p (i + 1) j =
      if i + j = p then ((q : ℝ) - i) * ((j : ℝ) - i - 1) * pairWeight q p i j else 0 := by
  unfold pairNat
  by_cases h : i + j = p
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    unfold pairWeight
    push_cast
    linear_combination (((j : ℝ) - i - 1) * Real.sqrt (q.choose j : ℝ) /
      (Real.sqrt (q : ℝ) * Real.sqrt ((2 * q - 2).choose p : ℝ))) * sqrt_choose_succ hi
  · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

/-- One index of `v_p` moved down. -/
private lemma pairNat_down {q i : ℕ} (hi : i ≤ q) (p j : ℕ) :
    Real.sqrt ((i : ℝ) * ((q : ℝ) + 1 - i)) * pairNat q p (i - 1) j =
      if i + j = p + 2 then (i : ℝ) * ((j : ℝ) - i + 1) * pairWeight q p i j else 0 := by
  cases i with
  | zero => simp
  | succ i =>
    unfold pairNat
    rw [Nat.add_sub_cancel]
    by_cases h : i + 1 + j = p + 2
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      have h1 := sqrt_choose_pred (show i ≤ q by omega)
      unfold pairWeight
      push_cast
      rw [show (q : ℝ) + 1 - ((i : ℝ) + 1) = (q : ℝ) - i by ring]
      linear_combination (((j : ℝ) - i) * Real.sqrt (q.choose j : ℝ) /
        (Real.sqrt (q : ℝ) * Real.sqrt ((2 * q - 2).choose p : ℝ))) * h1
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

/-- `v_p` moves to `μ_p v_{p-1}` under `L₊`. -/
private lemma pairNat_raise {q p i j : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) (hi : i ≤ q)
    (hj : j ≤ q) :
    Real.sqrt (((i : ℝ) + 1) * ((q : ℝ) - i)) * pairNat q p (i + 1) j +
      Real.sqrt (((j : ℝ) + 1) * ((q : ℝ) - j)) * pairNat q p i (j + 1) =
        pairStep q p * pairNat q (p - 1) i j := by
  have hw : pairWeight q p j i = pairWeight q p i j := by
    unfold pairWeight
    rw [mul_comm (Real.sqrt (q.choose j : ℝ))]
  rw [pairNat_swap q p i (j + 1), mul_neg, pairNat_up hi, pairNat_up hj, add_comm j i, hw]
  by_cases h : i + j = p
  · rw [ite_eq_left h, ite_eq_left h]
    cases p with
    | zero =>
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      simp [pairStep]
    | succ p =>
      have h1 := pairStep_mul_down hq hp i j
      have h2 : (i : ℝ) + j = p + 1 := by exact_mod_cast h
      rw [Nat.add_sub_cancel, pairNat, ite_eq_left h, mul_left_comm, h1, Nat.cast_sub (by omega)]
      push_cast
      linear_combination (-((j : ℝ) - i) * pairWeight q (p + 1) i j) * h2
  · rw [ite_eq_right h, ite_eq_right h, neg_zero, add_zero]
    cases p with
    | zero => simp [pairStep]
    | succ p => rw [Nat.add_sub_cancel, pairNat, ite_eq_right h, mul_zero]

/-- `v_p` moves to `μ_{p+1} v_{p+1}` under `L₊*`. -/
private lemma pairNat_lower {q p i j : ℕ} (hq : 1 ≤ q) (hp : p + 1 ≤ 2 * q - 2) (hi : i ≤ q)
    (hj : j ≤ q) :
    Real.sqrt ((i : ℝ) * ((q : ℝ) + 1 - i)) * pairNat q p (i - 1) j +
      Real.sqrt ((j : ℝ) * ((q : ℝ) + 1 - j)) * pairNat q p i (j - 1) =
        pairStep q (p + 1) * pairNat q (p + 1) i j := by
  have hw : pairWeight q p j i = pairWeight q p i j := by
    unfold pairWeight
    rw [mul_comm (Real.sqrt (q.choose j : ℝ))]
  rw [pairNat_swap q p i (j - 1), mul_neg, pairNat_down hi, pairNat_down hj, add_comm j i, hw]
  by_cases h : i + j = p + 2
  · have h1 := pairStep_mul_up hq hp i j
    have h2 : (i : ℝ) + j = p + 2 := by exact_mod_cast h
    rw [ite_eq_left h, ite_eq_left h, pairNat, ite_eq_left h, mul_left_comm, h1]
    linear_combination (((j : ℝ) - i) * pairWeight q p i j) * h2
  · rw [ite_eq_right h, ite_eq_right h, pairNat, ite_eq_right h, neg_zero, add_zero, mul_zero]

/-- The last pair vector `v_{2q-2}` moves to `0` under `L₊*`. -/
private lemma pairNat_lower_last {q i j : ℕ} (hq : 1 ≤ q) (hi : i ≤ q) (hj : j ≤ q) :
    Real.sqrt ((i : ℝ) * ((q : ℝ) + 1 - i)) * pairNat q (2 * q - 2) (i - 1) j +
      Real.sqrt ((j : ℝ) * ((q : ℝ) + 1 - j)) * pairNat q (2 * q - 2) i (j - 1) = 0 := by
  rw [pairNat_swap q _ i (j - 1), mul_neg, pairNat_down hi, pairNat_down hj, add_comm j i]
  by_cases h : i + j = 2 * q - 2 + 2
  · obtain ⟨rfl, rfl⟩ : i = q ∧ j = q := by omega
    ring
  · rw [ite_eq_right h, ite_eq_right h, neg_zero, add_zero]

/-- A column of `L₊` against any family that vanishes above `q`. -/
lemma sum_raise_col {q : ℕ} (f : ℕ → ℂ) (i : Orbital q) :
    ∑ k : Orbital q, raiseMatrix q k i * f k.val =
      (Real.sqrt (((i.val : ℝ) + 1) * ((q : ℝ) - i.val)) : ℂ) * f (i.val + 1) := by
  unfold raiseMatrix
  by_cases hi : i.val + 1 < q + 1
  · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Orbital q)]
    · rw [ite_eq_left rfl]
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Fin.ext h), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · have h1 : i.val = q := by have := i.isLt; omega
    rw [h1, sub_self, mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right (by have := k.isLt; omega), zero_mul]

/-- A row of `L₊` against any family. -/
lemma sum_raise_row {q : ℕ} (f : ℕ → ℂ) (i : Orbital q) :
    ∑ k : Orbital q, raiseMatrix q i k * f k.val =
      (Real.sqrt ((i.val : ℝ) * ((q : ℝ) + 1 - i.val)) : ℂ) * f (i.val - 1) := by
  unfold raiseMatrix
  by_cases hi : i.val = 0
  · rw [hi, Nat.cast_zero, zero_mul, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by omega), zero_mul]
  · have hlt : i.val - 1 < q + 1 := by have := i.isLt; omega
    have hc : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_eq_single (⟨i.val - 1, hlt⟩ : Orbital q)]
    · rw [ite_eq_left (show i.val = i.val - 1 + 1 by omega)]
      simp only [hc]
      rw [sub_add_cancel, show (q : ℝ) - ((i.val : ℝ) - 1) = (q : ℝ) + 1 - i.val by ring]
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Fin.ext (show k.val = i.val - 1 by omega)), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The entries of `L₊` are real. -/
private lemma star_raiseMatrix (q : ℕ) (i j : Orbital q) :
    star (raiseMatrix q i j) = raiseMatrix q i j := by
  unfold raiseMatrix
  split_ifs
  · rw [Complex.star_def, Complex.conj_ofReal]
  · exact star_zero _

/-- `L₊ᵀ v_p + v_p L₊ = μ_p v_{p-1}`. -/
private lemma raise_pairMatrix {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    (raiseMatrix q)ᵀ * pairMatrix q p + pairMatrix q p * raiseMatrix q =
      (pairStep q p : ℂ) • pairMatrix q (p - 1) := by
  ext i j
  have h1 := sum_raise_col (fun k => (pairNat q p k j.val : ℂ)) i
  have h2 := sum_raise_col (fun k => (pairNat q p i.val k : ℂ)) j
  have h3 := pairNat_raise hq hp (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    pairMatrix, pairCoeff_eq hq hp, pairCoeff_eq hq (show p - 1 ≤ 2 * q - 2 by omega), smul_eq_mul]
  rw [h1, Finset.sum_congr rfl fun k _ => mul_comm _ _, h2]
  exact_mod_cast h3

/-- `(L₊*)ᵀ v_p + v_p L₊* = μ_{p+1} v_{p+1}`. -/
private lemma lower_pairMatrix {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    ((raiseMatrix q)ᴴ)ᵀ * pairMatrix q p + pairMatrix q p * (raiseMatrix q)ᴴ =
      (pairStep q (p + 1) : ℂ) • pairMatrix q (p + 1) := by
  ext i j
  have h1 := sum_raise_row (fun k => (pairNat q p k j.val : ℂ)) i
  have h2 := sum_raise_row (fun k => (pairNat q p i.val k : ℂ)) j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, star_raiseMatrix, pairMatrix, pairCoeff_eq hq hp, smul_eq_mul]
  rw [h1, Finset.sum_congr rfl fun k _ => mul_comm _ _, h2]
  have hi := Nat.le_of_lt_succ i.isLt
  have hj := Nat.le_of_lt_succ j.isLt
  rcases Nat.lt_or_ge p (2 * q - 2) with h | h
  · rw [pairCoeff_eq hq (show p + 1 ≤ 2 * q - 2 by omega)]
    exact_mod_cast pairNat_lower hq (show p + 1 ≤ 2 * q - 2 by omega) hi hj
  · obtain rfl : p = 2 * q - 2 := le_antisymm hp h
    rw [pairStep_succ hq, sub_self, mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    exact_mod_cast pairNat_lower_last hq hi hj

/-- `L_zᵀ v_p + v_p L_z = (p+1) v_p`. -/
private lemma weight_pairMatrix (q p : ℕ) :
    (weightMatrix q)ᵀ * pairMatrix q p + pairMatrix q p * weightMatrix q =
      (((p : ℝ) + 1 : ℝ) : ℂ) • pairMatrix q p := by
  ext i j
  rw [weightMatrix, Matrix.diagonal_transpose, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  unfold pairMatrix
  by_cases h : i.val + j.val = p + 1
  · have h1 : (i.val : ℂ) + j.val = p + 1 := by exact_mod_cast h
    push_cast
    linear_combination (pairCoeff q p i j : ℂ) * h1
  · rw [pairCoeff, ite_eq_right h, Complex.ofReal_zero, mul_zero, zero_mul, mul_zero, add_zero]

/-! ## 4. The symmetries of the Hamiltonian -/

/-- `B_p* B_p` against `dΓ(L₊)`, one step of the telescope. -/
private lemma pair_raise_step {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    (pairAnnihilate q p)ᴴ * pairAnnihilate q p * secondQuant q (raiseMatrix q) =
      secondQuant q (raiseMatrix q) * ((pairAnnihilate q p)ᴴ * pairAnnihilate q p) +
        ((pairStep q p : ℂ) • ((pairAnnihilate q p)ᴴ * pairAnnihilate q (p - 1)) -
          (pairStep q (p + 1) : ℂ) • ((pairAnnihilate q (p + 1))ᴴ * pairAnnihilate q p)) := by
  have h1 := pairAnnihilate_comm (raise_pairMatrix hq hp)
  have h2 := pairAnnihilate_star_comm (pairAnnihilate_comm (lower_pairMatrix hq hp))
  rw [mul_assoc, h1, mul_add, ← mul_assoc, h2, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

/-- **`H_q` commutes with the rotations of the sphere.** -/
theorem hamiltonian_comm_raise (q : ℕ) :
    hamiltonian q * secondQuant q (raiseMatrix q) = secondQuant q (raiseMatrix q) * hamiltonian q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [hamiltonian]
  have hlast : pairStep q (2 * q - 1) = 0 := by
    rw [show 2 * q - 1 = 2 * q - 2 + 1 by omega, pairStep_succ hq, sub_self, mul_zero,
      Real.sqrt_zero]
  have hfirst : pairStep q 0 = 0 := by simp [pairStep]
  rw [hamiltonian, Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun p hp =>
    pair_raise_step hq (show p ≤ 2 * q - 2 by have := Finset.mem_range.mp hp; omega),
    Finset.sum_add_distrib, add_eq_left]
  have h := Finset.sum_range_sub' (fun p => (pairStep q p : ℂ) •
    ((pairAnnihilate q p)ᴴ * pairAnnihilate q (p - 1))) (2 * q - 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h, hfirst, hlast, Complex.ofReal_zero, zero_smul, zero_smul, sub_zero]

/-- `H_q` conserves the angular momentum about the polar axis. -/
theorem hamiltonian_comm_weight (q : ℕ) :
    hamiltonian q * secondQuant q (weightMatrix q) =
      secondQuant q (weightMatrix q) * hamiltonian q := by
  have hW : (weightMatrix q)ᴴ = weightMatrix q := by
    rw [weightMatrix, Matrix.diagonal_conjTranspose]
    congr 1
    ext j
    simp
  rw [hamiltonian, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := pairAnnihilate_comm (weight_pairMatrix q p)
  have h2 := pairAnnihilate_star_comm (T := weightMatrix q) (by rw [hW]; exact h1)
  rw [mul_assoc, h1, mul_add, ← mul_assoc, h2, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    sub_add_cancel]

/-! ## 5. The nondegenerate zero-energy vector -/

/-- The weight `∑_{i ∈ S} i` of an occupation set. -/
private def occWeight {q : ℕ} (S : Occ q) : ℤ := ∑ i ∈ S, (i.val : ℤ)

/-- An operator that raises the weight has no eigenvalue but `0`. -/
private lemma eigenvalue_eq_zero_of_raise {q : ℕ} {A : FockOp q} (w : Occ q → ℤ)
    (hA : ∀ S T, A S T ≠ 0 → w T < w S) {Ω : FockVec q} {c : ℂ} (h : A *ᵥ Ω = c • Ω) :
    A *ᵥ Ω = 0 := by
  classical
  by_cases hΩ : Ω = 0
  · rw [hΩ, Matrix.mulVec_zero]
  obtain ⟨S₀, hS₀⟩ := Function.ne_iff.mp hΩ
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun S => Ω S ≠ 0) w
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
  have h1 : (A *ᵥ Ω) S = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_contra h0
    have h2 := hA S T (left_ne_zero_of_mul h0)
    have h3 := hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul h0⟩)
    omega
  rw [h, Pi.smul_apply, smul_eq_mul] at h1
  rw [h, (mul_eq_zero.mp h1).resolve_right (Finset.mem_filter.mp hS).2, zero_smul]

/-- `c_i* c_j` moves the weight by `i - j`. -/
private lemma occWeight_hop {q : ℕ} {i j : Orbital q} {S T : Occ q}
    (h : ((annihilate q i)ᴴ * annihilate q j) S T ≠ 0) :
    occWeight S + j.val = occWeight T + i.val := by
  rw [Matrix.mul_apply] at h
  obtain ⟨R, _, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : annihilate q i R S ≠ 0 := fun h0 => left_ne_zero_of_mul hR (by
    rw [Matrix.conjTranspose_apply, h0, star_zero])
  have h2 := right_ne_zero_of_mul hR
  unfold annihilate at h1 h2
  split_ifs at h1 h2 with h3 h4
  · have e1 := Finset.sum_erase_add S (fun k : Orbital q => (k.val : ℤ)) h3.1
    have e2 := Finset.sum_erase_add T (fun k : Orbital q => (k.val : ℤ)) h4.1
    rw [← h3.2] at e1
    rw [← h4.2] at e2
    unfold occWeight
    omega
  all_goals exact absurd rfl ‹_›

/-- `dΓ(L₊)` raises the weight by one. -/
private lemma occWeight_raise {q : ℕ} (S T : Occ q)
    (h : secondQuant q (raiseMatrix q) S T ≠ 0) : occWeight S = occWeight T + 1 := by
  unfold secondQuant at h
  rw [Matrix.sum_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at hi
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  rw [Matrix.smul_apply, smul_eq_mul] at hj
  have h1 := occWeight_hop (right_ne_zero_of_mul hj)
  have h2 : i.val = j.val + 1 := by
    by_contra h0
    exact left_ne_zero_of_mul hj (ite_eq_right h0)
  omega

/-- A number-preserving operator keeps the particle sector. -/
private lemma inSector_mulVec {q N : ℕ} {A : FockOp q} (hA : Shifts 0 A) {ψ : FockVec q}
    (hψ : InSector N ψ) : InSector N (A *ᵥ ψ) := by
  intro S hS
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_contra h0
  have h1 := hA S T (left_ne_zero_of_mul h0)
  exact right_ne_zero_of_mul h0 (hψ T (by omega))

/-- A number-preserving symmetry of `H_q` maps a nondegenerate zero-energy vector to a multiple. -/
private lemma symmetry_mulVec {q N : ℕ} {Ω : FockVec q} (hN : InSector N Ω)
    (h0 : hamiltonian q *ᵥ Ω = 0)
    (huniq : ∀ ψ : FockVec q, InSector N ψ → hamiltonian q *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • Ω)
    {A : FockOp q} (hA : Shifts 0 A) (hcomm : hamiltonian q * A = A * hamiltonian q) :
    ∃ c : ℂ, A *ᵥ Ω = c • Ω :=
  huniq _ (inSector_mulVec hA hN) (by
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])

open scoped ComplexOrder in
/-- `H_q` is self-adjoint. -/
private lemma hamiltonian_conjTranspose (q : ℕ) : (hamiltonian q)ᴴ = hamiltonian q :=
  hamiltonian_posSemidef.isHermitian.eq

/-- A zero-energy vector that spans the zero-energy space of its sector is annihilated by the raising
operator and by its adjoint, and it is an eigenvector of the angular momentum. -/
theorem raise_mulVec_eq_zero {q N : ℕ} {Ω : FockVec q} (hN : InSector N Ω)
    (h0 : hamiltonian q *ᵥ Ω = 0)
    (huniq : ∀ ψ : FockVec q, InSector N ψ → hamiltonian q *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • Ω) :
    secondQuant q (raiseMatrix q) *ᵥ Ω = 0 ∧ (secondQuant q (raiseMatrix q))ᴴ *ᵥ Ω = 0 ∧
      ∃ m : ℂ, secondQuant q (weightMatrix q) *ᵥ Ω = m • Ω := by
  have hcomm := hamiltonian_comm_raise q
  have hstar : hamiltonian q * (secondQuant q (raiseMatrix q))ᴴ =
      (secondQuant q (raiseMatrix q))ᴴ * hamiltonian q := by
    have h1 := congrArg Matrix.conjTranspose hcomm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hamiltonian_conjTranspose] at h1
    exact h1.symm
  have hshift : Shifts 0 (secondQuant q (raiseMatrix q))ᴴ := by
    rw [secondQuant_conjTranspose]
    exact shifts_secondQuant _
  obtain ⟨c, hc⟩ := symmetry_mulVec hN h0 huniq (shifts_secondQuant _) hcomm
  obtain ⟨d, hd⟩ := symmetry_mulVec hN h0 huniq hshift hstar
  refine ⟨eigenvalue_eq_zero_of_raise occWeight (fun S T h => ?_) hc,
    eigenvalue_eq_zero_of_raise (fun S => -occWeight S) (fun S T h => ?_) hd,
    symmetry_mulVec hN h0 huniq (shifts_secondQuant _) (hamiltonian_comm_weight q)⟩
  · have := occWeight_raise S T h
    omega
  · have := occWeight_raise T S fun h1 => h (by
      rw [Matrix.conjTranspose_apply, h1, star_zero])
    omega

end LaughlinFQHE.Sphere
