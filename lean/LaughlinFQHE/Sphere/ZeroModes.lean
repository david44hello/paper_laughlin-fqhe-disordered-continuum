/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.PinDefs
public import LaughlinFQHE.Sphere.Basic

/-!
# Zero modes of `H_q`: angular momentum and quasiholes at the north pole

A zero mode with `N` particles has total angular momentum between `3N(N-1)/2` and `Nq - 3N(N-1)/2`. At the
upper end the first `q - 3(N-1)` orbitals are empty. A zero mode with an empty orbital `0` is the shift of
`T(1)` of a zero mode at flux `q - 1`.
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate

/-! ## 1. Matrix algebra and zero-mode characterization -/

/-- Matrix-vector multiplication distributes over matrix addition. -/
private lemma add_mulVec_eq {q : ℕ} (A B : FockOp q) (ψ : FockVec q) :
    (A + B) *ᵥ ψ = A *ᵥ ψ + B *ᵥ ψ := by
  ext S
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  change (A S T + B S T) * ψ T = A S T * ψ T + B S T * ψ T
  ring

/-- Matrix-vector multiplication distributes over a finite sum of matrices. -/
private lemma sum_mulVec {ι : Type*} {q : ℕ} (s : Finset ι) (A : ι → FockOp q) (ψ : FockVec q) :
    (∑ i ∈ s, A i) *ᵥ ψ = ∑ i ∈ s, A i *ᵥ ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Matrix.zero_mulVec]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec_eq, ih]

/-- Matrix-vector multiplication distributes over a finite sum of vectors. -/
private lemma mulVec_sum {ι : Type*} {q : ℕ} (s : Finset ι) (A : FockOp q) (f : ι → FockVec q) :
    A *ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, A *ᵥ f i := by
  ext S
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Scalar multiplication of a matrix commutes with matrix-vector multiplication. -/
private lemma smul_mulVec_eq {q : ℕ} (c : ℂ) (A : FockOp q) (ψ : FockVec q) :
    (c • A) *ᵥ ψ = c • (A *ᵥ ψ) := by
  ext S
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  change c * A S T * ψ T = c * (A S T * ψ T)
  ring

/-- Matrix-vector multiplication commutes with scalar multiplication of vectors. -/
private lemma mulVec_smul_eq {q : ℕ} (A : FockOp q) (c : ℂ) (ψ : FockVec q) :
    A *ᵥ (c • ψ) = c • (A *ᵥ ψ) := by
  ext S
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by ring

/-- Matrix multiplication corresponds to composition of matrix-vector multiplications. -/
private lemma mul_mulVec_eq {q : ℕ} (A B : FockOp q) (ψ : FockVec q) :
    (A * B) *ᵥ ψ = A *ᵥ (B *ᵥ ψ) := by
  ext S
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun T _ => by ring

/-- The conjugate transpose is the adjoint for the standard Hermitian inner product. -/
private lemma dotProduct_conjTranspose_mulVec {q : ℕ} (A : FockOp q) (ψ φ : FockVec q) :
    star ψ ⬝ᵥ (Aᴴ *ᵥ φ) = star (A *ᵥ ψ) ⬝ᵥ φ := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by ring

/-- The dot product distributes over a finite sum on the right. -/
private lemma dotProduct_finset_sum {ι : Type*} {q : ℕ} (s : Finset ι) (u : FockVec q)
    (v : ι → FockVec q) : u ⬝ᵥ (∑ i ∈ s, v i) = ∑ i ∈ s, u ⬝ᵥ v i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The quadratic form of `H_q` is the sum of squared norms of the pair annihilators. -/
private lemma qf_hamiltonian {q : ℕ} (ψ : FockVec q) :
    qf (hamiltonian q) ψ = ∑ p ∈ Finset.range (2 * q - 1), sqNorm (pairAnnihilate q p *ᵥ ψ) := by
  unfold qf hamiltonian
  rw [sum_mulVec, dotProduct_finset_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_mulVec_eq, dotProduct_conjTranspose_mulVec]
  rfl

/-- A vector is a zero mode of `H_q` iff every pair annihilator `B(v_p)` kills it. -/
private lemma hamiltonian_mulVec_eq_zero_iff {q : ℕ} {ψ : FockVec q} :
    hamiltonian q *ᵥ ψ = 0 ↔ ∀ p < 2 * q - 1, pairAnnihilate q p *ᵥ ψ = 0 := by
  constructor
  · intro h p hp
    have hqf : ∑ k ∈ Finset.range (2 * q - 1), sqNorm (pairAnnihilate q k *ᵥ ψ) = 0 := by
      rw [← qf_hamiltonian, qf, h, dotProduct_zero, Complex.zero_re]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sqNorm_nonneg _).mp hqf p
      (Finset.mem_range.mpr hp)
    by_contra hne
    exact (sqNorm_pos hne).ne' hzero
  · intro h
    rw [hamiltonian, sum_mulVec]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mul_mulVec_eq, h p (Finset.mem_range.mp hp), Matrix.mulVec_zero]

/-! ## 2. Annihilation operators and commutation with pair annihilators -/

/-- The natural-number value of orbital `0` is `0`. -/
private lemma orbital_zero_val {q : ℕ} : (0 : Orbital q).val = 0 := by simp

/-- Action of `c_j` on a Fock vector in the occupation basis. -/
private lemma annihilate_mulVec_apply {q : ℕ} (j : Orbital q) (ψ : FockVec q) (S : Occ q) :
    (annihilate q j *ᵥ ψ) S =
      if j ∉ S then (-1 : ℂ) ^ (S.filter (fun i => i < j)).card * ψ (insert j S) else 0 := by
  simp only [Matrix.mulVec, dotProduct, annihilate]
  by_cases hj : j ∈ S
  · rw [if_neg (not_not.mpr hj)]
    refine Finset.sum_eq_zero fun T _ => ?_
    have hcond : ¬ (j ∈ T ∧ S = T.erase j) := by
      rintro ⟨_, hS⟩
      rw [hS] at hj
      exact (Finset.mem_erase.mp hj).1 rfl
    rw [if_neg hcond, zero_mul]
  · rw [if_pos hj, Finset.sum_eq_single (insert j S)]
    · have herase : S = (insert j S).erase j := (Finset.erase_insert hj).symm
      have hfilt : (insert j S).filter (fun i => i < j) = S.filter (fun i => i < j) := by
        rw [Finset.filter_insert, if_neg (lt_irrefl j)]
      rw [if_pos ⟨Finset.mem_insert_self j S, herase⟩, hfilt]
    · intro T _ hT
      have hcond : ¬ (j ∈ T ∧ S = T.erase j) := by
        rintro ⟨hjT, rfl⟩
        exact hT (Finset.insert_erase hjT).symm
      rw [if_neg hcond, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `c_j ψ = 0` iff every occupation set in the support of `ψ` omits orbital `j`. -/
private lemma annihilate_mulVec_eq_zero_iff {q : ℕ} (j : Orbital q) (ψ : FockVec q) :
    annihilate q j *ᵥ ψ = 0 ↔ ∀ T : Occ q, j ∈ T → ψ T = 0 := by
  constructor
  · intro h T hjT
    have hS := congrFun h (T.erase j)
    rw [annihilate_mulVec_apply, Pi.zero_apply, if_pos (by simp [Finset.mem_erase]),
      Finset.insert_erase hjT] at hS
    exact (mul_eq_zero.mp hS).resolve_left (pow_ne_zero _ (by norm_num))
  · intro h
    ext S
    rw [annihilate_mulVec_apply, Pi.zero_apply]
    by_cases hj : j ∈ S
    · rw [if_neg (not_not.mpr hj)]
    · rw [if_pos hj, h (insert j S) (Finset.mem_insert_self j S), mul_zero]

/-- `EmptyBelow r ψ` iff `c_j ψ = 0` for every orbital `j < r`. -/
private lemma emptyBelow_iff_annihilate {q r : ℕ} (ψ : FockVec q) :
    EmptyBelow r ψ ↔ ∀ j : Orbital q, j.val < r → annihilate q j *ᵥ ψ = 0 := by
  simp only [EmptyBelow, annihilate_mulVec_eq_zero_iff]
  constructor
  · intro h j hj T hjT; exact h T ⟨j, hjT, hj⟩
  · rintro h T ⟨j, hjT, hj⟩; exact h j hj T hjT

/-- `c_0 ψ = 0` implies `EmptyBelow 1 ψ`. -/
private lemma emptyBelow_one_of_annihilate_zero {q : ℕ} {ψ : FockVec q}
    (h0 : annihilate q 0 *ᵥ ψ = 0) : EmptyBelow 1 ψ := by
  rw [emptyBelow_iff_annihilate]
  intro j hj
  have hj0 : j = 0 := Fin.ext (by rw [orbital_zero_val]; omega)
  rwa [hj0]

/-- `c_i (c_i ψ) = 0`. -/
private lemma annihilate_mulVec_self {q : ℕ} (i : Orbital q) (ψ : FockVec q) :
    annihilate q i *ᵥ (annihilate q i *ᵥ ψ) = 0 := by
  ext S
  rw [annihilate_mulVec_apply, Pi.zero_apply]
  by_cases hi : i ∈ S
  · rw [if_neg (not_not.mpr hi)]
  · rw [if_pos hi, annihilate_mulVec_apply,
      if_neg (not_not.mpr (Finset.mem_insert_self i S)), mul_zero]

/-- `c_i (c_j ψ) = - c_j (c_i ψ)` for `i < j`. -/
private lemma annihilate_mulVec_anticomm_of_lt {q : ℕ} {i j : Orbital q} (hij : i < j)
    (ψ : FockVec q) :
    annihilate q i *ᵥ (annihilate q j *ᵥ ψ) = -(annihilate q j *ᵥ (annihilate q i *ᵥ ψ)) := by
  ext S
  simp only [Pi.neg_apply, annihilate_mulVec_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [hi, hj]
  · have hi' : i ∈ insert j S := Finset.mem_insert_of_mem hi
    simp [hi, hj, hi']
  · have hj' : j ∈ insert i S := Finset.mem_insert_of_mem hj
    simp [hi, hj, hj']
  · have hi' : i ∉ insert j S := fun h =>
      (Finset.mem_insert.mp h).elim hij.ne hi
    have hj' : j ∉ insert i S := fun h =>
      (Finset.mem_insert.mp h).elim hij.ne' hj
    rw [if_pos hi, if_pos hj', if_pos hj, if_pos hi', Finset.insert_comm]
    have hf1 : (insert i S).filter (fun k => k < j) = insert i (S.filter (fun k => k < j)) := by
      rw [Finset.filter_insert, if_pos hij]
    have hf2 : (insert j S).filter (fun k => k < i) = S.filter (fun k => k < i) := by
      rw [Finset.filter_insert, if_neg (lt_asymm hij)]
    have hni : i ∉ S.filter (fun k => k < j) := fun h => hi (Finset.mem_filter.mp h).1
    rw [hf1, hf2, Finset.card_insert_eq_ite, if_neg hni, pow_succ]
    ring

/-- `c_i` anticommutes with `c_j` for `i ≠ j`. -/
private lemma annihilate_mulVec_swap {q : ℕ} {i j : Orbital q} (hne : i ≠ j) (ψ : FockVec q) :
    annihilate q i *ᵥ (annihilate q j *ᵥ ψ) = -(annihilate q j *ᵥ (annihilate q i *ᵥ ψ)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact annihilate_mulVec_anticomm_of_lt h ψ
  · rw [annihilate_mulVec_anticomm_of_lt h ψ, neg_neg]

/-- Every annihilation operator commutes with every pair product `c_j c_i`. -/
private lemma annihilate_mulVec_comm_pair {q : ℕ} (k i j : Orbital q) (ψ : FockVec q) :
    annihilate q k *ᵥ (annihilate q j *ᵥ (annihilate q i *ᵥ ψ)) =
      annihilate q j *ᵥ (annihilate q i *ᵥ (annihilate q k *ᵥ ψ)) := by
  by_cases hkj : k = j
  · subst hkj
    rw [annihilate_mulVec_self]
    by_cases hki : k = i
    · subst hki; rw [annihilate_mulVec_self]
    · rw [annihilate_mulVec_swap (Ne.symm hki), Matrix.mulVec_neg, annihilate_mulVec_self, neg_zero]
  · rw [annihilate_mulVec_swap hkj]
    by_cases hki : k = i
    · subst hki; rw [annihilate_mulVec_self, Matrix.mulVec_zero, neg_zero]
    · rw [annihilate_mulVec_swap hki, Matrix.mulVec_neg, neg_neg]

/-- Every annihilation operator commutes with `pairAnnihilate q p`. -/
private lemma annihilate_mulVec_pairAnnihilate {q p : ℕ} (k : Orbital q) (ψ : FockVec q) :
    annihilate q k *ᵥ (pairAnnihilate q p *ᵥ ψ) = pairAnnihilate q p *ᵥ (annihilate q k *ᵥ ψ) := by
  simp only [pairAnnihilate, sum_mulVec, mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [smul_mulVec_eq, mulVec_smul_eq, mul_mulVec_eq]
    rw [annihilate_mulVec_comm_pair]
  · simp only [Matrix.zero_mulVec, Matrix.mulVec_zero]

/-- Annihilating any orbital preserves the kernel of `H_q`. -/
private lemma hamiltonian_annihilate {q : ℕ} {ψ : FockVec q} (h : hamiltonian q *ᵥ ψ = 0)
    (k : Orbital q) : hamiltonian q *ᵥ (annihilate q k *ᵥ ψ) = 0 := by
  rw [hamiltonian_mulVec_eq_zero_iff] at h ⊢
  intro p hp
  rw [← annihilate_mulVec_pairAnnihilate, h p hp, Matrix.mulVec_zero]

/-! ## 3. The shift map `shiftVec`, the diagonal operator `pinDiag`, and `pairCoeff` scaling -/

/-- Applying `Fin.succEmb` is `Fin.succ`. -/
private lemma succEmb_apply {n : ℕ} (j : Fin n) : Fin.succEmb n j = j.succ := rfl

/-- Evaluating `shiftVec φ` on a shifted occupation set recovers `φ`. -/
private lemma shiftVec_map {q : ℕ} (φ : FockVec q) (T : Occ q) :
    shiftVec φ (T.map (Fin.succEmb (q + 1))) = φ T := by
  unfold shiftVec
  simp [Finset.map_inj]

/-- `shiftVec φ` vanishes on every occupation set containing orbital `0`. -/
private lemma shiftVec_of_zero_mem {q : ℕ} (φ : FockVec q) {S : Occ (q + 1)}
    (h0 : (0 : Orbital (q + 1)) ∈ S) : shiftVec φ S = 0 := by
  unfold shiftVec
  refine Finset.sum_eq_zero fun T _ => if_neg fun hEq => ?_
  rw [hEq] at h0
  rcases Finset.mem_map.mp h0 with ⟨j, _, hj⟩
  exact Fin.succ_ne_zero j hj

/-- An occupation set omitting orbital `0` is the image of a set at flux `q`. -/
private lemma exists_map_succEmb_of_not_mem_zero {q : ℕ} {S : Occ (q + 1)}
    (h0 : (0 : Orbital (q + 1)) ∉ S) : ∃ T : Occ q, S = T.map (Fin.succEmb (q + 1)) := by
  refine ⟨Finset.univ.filter (fun j : Orbital q => j.succ ∈ S), ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, succEmb_apply]
  constructor
  · refine Fin.cases (fun hx => absurd hx h0) (fun j hx => ⟨j, hx, rfl⟩) x
  · rintro ⟨j, hj, rfl⟩
    exact hj

/-- Every shifted vector has orbital `0` empty. -/
private lemma shiftVec_emptyBelow_one {q : ℕ} (φ : FockVec q) : EmptyBelow 1 (shiftVec φ) := by
  intro S ⟨j, hjS, hj1⟩
  have hj0 : j = 0 := Fin.ext (by rw [orbital_zero_val]; omega)
  exact shiftVec_of_zero_mem φ (hj0 ▸ hjS)

/-- `shiftVec` is injective. -/
private lemma shiftVec_injective {q : ℕ} {φ ψ : FockVec q} (h : shiftVec φ = shiftVec ψ) :
    φ = ψ := by
  ext T
  rw [← shiftVec_map φ T, ← shiftVec_map ψ T, h]

/-- `shiftVec` maps `0` to `0`. -/
private lemma shiftVec_zero {q : ℕ} : shiftVec (0 : FockVec q) = 0 := by
  ext S; simp [shiftVec]

/-- `shiftVec` commutes with scalar multiplication. -/
private lemma shiftVec_smul {q : ℕ} (c : ℂ) (φ : FockVec q) :
    shiftVec (c • φ) = c • shiftVec φ := by
  ext S
  simp only [shiftVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring

/-- `shiftVec` distributes over finite sums. -/
private lemma shiftVec_sum {ι : Type*} {q : ℕ} (s : Finset ι) (f : ι → FockVec q) :
    shiftVec (∑ i ∈ s, f i) = ∑ i ∈ s, shiftVec (f i) := by
  ext S
  simp only [shiftVec, Finset.sum_apply]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp

/-- Every vector with orbital `0` empty is `shiftVec` of a vector at flux `q`. -/
private lemma exists_shiftVec_of_emptyBelow_one {q : ℕ} {ψ : FockVec (q + 1)}
    (h0 : EmptyBelow 1 ψ) : ∃ φ : FockVec q, ψ = shiftVec φ := by
  refine ⟨fun T => ψ (T.map (Fin.succEmb (q + 1))), ?_⟩
  ext S
  by_cases h0S : (0 : Orbital (q + 1)) ∈ S
  · rw [shiftVec_of_zero_mem _ h0S]
    exact h0 S ⟨0, h0S, Nat.zero_lt_one⟩
  · rcases exists_map_succEmb_of_not_mem_zero h0S with ⟨T, rfl⟩
    rw [shiftVec_map]

/-- `c_0` kills every shifted vector. -/
private lemma annihilate_zero_shiftVec {q : ℕ} (φ : FockVec q) :
    annihilate (q + 1) 0 *ᵥ shiftVec φ = 0 :=
  (emptyBelow_iff_annihilate (shiftVec φ)).mp (shiftVec_emptyBelow_one φ) 0 Nat.zero_lt_one

/-- `c_{j+1}` on a shifted vector is the shift of `c_j`. -/
private lemma annihilate_succ_shiftVec {q : ℕ} (j : Orbital q) (φ : FockVec q) :
    annihilate (q + 1) j.succ *ᵥ shiftVec φ = shiftVec (annihilate q j *ᵥ φ) := by
  ext S
  by_cases h0S : (0 : Orbital (q + 1)) ∈ S
  · rw [shiftVec_of_zero_mem _ h0S, annihilate_mulVec_apply]
    by_cases hjS : j.succ ∈ S
    · rw [if_neg (not_not.mpr hjS)]
    · rw [if_pos hjS, shiftVec_of_zero_mem _ (Finset.mem_insert_of_mem h0S), mul_zero]
  · rcases exists_map_succEmb_of_not_mem_zero h0S with ⟨T, rfl⟩
    rw [shiftVec_map, annihilate_mulVec_apply, annihilate_mulVec_apply]
    have hmem : j.succ ∈ T.map (Fin.succEmb (q + 1)) ↔ j ∈ T := by
      simp only [Finset.mem_map, succEmb_apply, Fin.succ_inj, exists_eq_right]
    have hins : insert j.succ (T.map (Fin.succEmb (q + 1))) =
        (insert j T).map (Fin.succEmb (q + 1)) := by
      rw [Finset.map_insert]; rfl
    have hfilt : (T.map (Fin.succEmb (q + 1))).filter (fun k => k < j.succ) =
        (T.filter (fun k => k < j)).map (Fin.succEmb (q + 1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, succEmb_apply]
      constructor
      · rintro ⟨⟨k, hkT, rfl⟩, hlt⟩
        exact ⟨k, ⟨hkT, Fin.succ_lt_succ_iff.mp hlt⟩, rfl⟩
      · rintro ⟨k, ⟨hkT, hlt⟩, rfl⟩
        exact ⟨⟨k, hkT, rfl⟩, Fin.succ_lt_succ_iff.mpr hlt⟩
    by_cases hj : j ∈ T
    · rw [if_neg (not_not.mpr (hmem.mpr hj)), if_neg (not_not.mpr hj)]
    · rw [if_pos (mt hmem.mp hj), if_pos hj, hins, shiftVec_map, hfilt, Finset.card_map]

/-- The positive diagonal weight `∏_{j ∈ S} (1 + j)^{s/2}` of `pinDiag q s`. -/
private noncomputable def pinDiagWeight {q : ℕ} (s : ℝ) (S : Occ q) : ℝ :=
  ∏ j ∈ S, (1 + (j.val : ℝ)) ^ (s / 2)

/-- Every diagonal entry of `pinDiag q s` is strictly positive. -/
private lemma pinDiagWeight_pos {q : ℕ} (s : ℝ) (S : Occ q) : 0 < pinDiagWeight s S := by
  refine Finset.prod_pos fun j _ => Real.rpow_pos_of_pos ?_ _
  positivity

/-- Entrywise action of `pinDiag q s`. -/
private lemma pinDiag_mulVec_apply {q : ℕ} (s : ℝ) (χ : FockVec q) (S : Occ q) :
    (pinDiag q s *ᵥ χ) S = (pinDiagWeight s S : ℂ) * χ S := by
  rw [pinDiag, Matrix.mulVec_diagonal]
  rfl

/-- `pinDiag q s` is surjective on Fock vectors. -/
private lemma exists_pinDiag_mulVec {q : ℕ} (s : ℝ) (φ : FockVec q) :
    ∃ χ : FockVec q, pinDiag q s *ᵥ χ = φ := by
  refine ⟨fun S => (pinDiagWeight s S : ℂ)⁻¹ * φ S, ?_⟩
  ext S
  rw [pinDiag_mulVec_apply,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (pinDiagWeight_pos s S).ne')]

/-- `pinDiag q s` is injective on Fock vectors. -/
private lemma pinDiag_mulVec_injective {q : ℕ} (s : ℝ) {χ₁ χ₂ : FockVec q}
    (h : pinDiag q s *ᵥ χ₁ = pinDiag q s *ᵥ χ₂) : χ₁ = χ₂ := by
  ext S
  have hS := congrFun h S
  rw [pinDiag_mulVec_apply, pinDiag_mulVec_apply] at hS
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (pinDiagWeight_pos s S).ne') hS

/-- `c_j (T(1) χ) = √(1 + j) • T(1) (c_j χ)`. -/
private lemma annihilate_pinDiag_one {q : ℕ} (j : Orbital q) (χ : FockVec q) :
    annihilate q j *ᵥ (pinDiag q 1 *ᵥ χ) =
      (Real.sqrt (1 + (j.val : ℝ)) : ℂ) • (pinDiag q 1 *ᵥ (annihilate q j *ᵥ χ)) := by
  ext S
  simp only [Pi.smul_apply, smul_eq_mul, pinDiag_mulVec_apply, annihilate_mulVec_apply]
  by_cases hj : j ∈ S
  · rw [if_neg (not_not.mpr hj), if_neg (not_not.mpr hj)]; ring
  · rw [if_pos hj, if_pos hj]
    have hwt : pinDiagWeight 1 (insert j S) = Real.sqrt (1 + (j.val : ℝ)) * pinDiagWeight 1 S := by
      unfold pinDiagWeight
      rw [Finset.prod_insert hj, ← Real.sqrt_eq_rpow]
    rw [hwt, Complex.ofReal_mul]
    ring

/-- The normalization denominator `Z(q, p)` appearing in `pairCoeff`. -/
private noncomputable def pairDenom (q p : ℕ) : ℝ :=
  ((p : ℝ) + 1) * (2 * (q : ℝ) - ((p : ℝ) + 1)) / (2 * (2 * (q : ℝ) - 1)) *
    ((2 * q).choose (p + 1) : ℝ)

/-- `pairDenom q p > 0` for `1 ≤ q` and `p < 2 * q - 1`. -/
private lemma pairDenom_pos {q p : ℕ} (hq : 1 ≤ q) (hp : p < 2 * q - 1) :
    0 < pairDenom q p := by
  unfold pairDenom
  have h1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * (q : ℝ) - ((p : ℝ) + 1) := by
    have : ((p + 1 : ℕ) : ℝ) < ((2 * q : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    push_cast at this; linarith
  have h3 : (0 : ℝ) < 2 * (2 * (q : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    linarith
  have h4 : (0 : ℝ) < ((2 * q).choose (p + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  positivity

/-- `pairCoeff q p i j > 0` whenever `i < j` and `i + j = p + 1`. -/
private lemma pairCoeff_pos {q p : ℕ} {i j : Orbital q} (hij : i < j)
    (hsum : i.val + j.val = p + 1) : 0 < pairCoeff q p i j := by
  have hi := i.isLt; have hj := j.isLt; have hij' : i.val < j.val := hij
  have hq : 1 ≤ q := by omega
  have hp : p < 2 * q - 1 := by omega
  rw [pairCoeff, if_pos hsum]
  have hdiff : (0 : ℝ) < (j.val : ℝ) - (i.val : ℝ) := by
    have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij'
    linarith
  have hci : (0 : ℝ) < (q.choose i.val : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcj : (0 : ℝ) < (q.choose j.val : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden : 0 < pairDenom q p := pairDenom_pos hq hp
  exact mul_pos hdiff (Real.sqrt_pos.mpr (div_pos (mul_pos hci hcj) hden))

/-- `(q + 1) * C(q, k) = C(q + 1, k + 1) * (k + 1)` over `ℕ`. -/
private lemma add_one_mul_choose (q k : ℕ) :
    (q + 1) * q.choose k = (q + 1).choose (k + 1) * (k + 1) := by
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [Nat.choose]
  | succ q ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hc1 : (q + 1).choose (k + 1) = q.choose k + q.choose (k + 1) := rfl
      have hc2 : (q + 1 + 1).choose (k + 1 + 1) =
          (q + 1).choose (k + 1) + (q + 1).choose (k + 1 + 1) := rfl
      calc (q + 1 + 1) * (q + 1).choose (k + 1)
          = (q + 1) * (q.choose k + q.choose (k + 1)) + (q + 1).choose (k + 1) := by
              rw [← hc1]; ring
        _ = (q + 1) * q.choose k + (q + 1) * q.choose (k + 1) +
              (q + 1).choose (k + 1) := by ring
        _ = (q + 1).choose (k + 1) * (k + 1) +
              (q + 1).choose (k + 1 + 1) * (k + 1 + 1) +
              (q + 1).choose (k + 1) := by rw [h1, h2]
        _ = ((q + 1).choose (k + 1) + (q + 1).choose (k + 1 + 1)) * (k + 1 + 1) := by ring
        _ = (q + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1) := by rw [← hc2]

/-- `(q + 1) * C(q, k) = C(q + 1, k + 1) * (1 + k)` over `ℝ`. -/
private lemma choose_succ_mul_real (q k : ℕ) :
    ((q + 1).choose (k + 1) : ℝ) * (1 + (k : ℝ)) = ((q : ℝ) + 1) * (q.choose k : ℝ) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (add_one_mul_choose q k)
  push_cast at h
  rw [add_comm (1 : ℝ) (k : ℝ)]
  exact h.symm

/-- The positive scaling factor relating `pairCoeff (q + 1) (p + 2)` to `pairCoeff q p`. -/
private noncomputable def shiftScale (q p : ℕ) : ℝ :=
  ((q : ℝ) + 1) * Real.sqrt (pairDenom q p / pairDenom (q + 1) (p + 2))

/-- `shiftScale q p > 0` for `1 ≤ q` and `p < 2 * q - 1`. -/
private lemma shiftScale_pos {q p : ℕ} (hq : 1 ≤ q) (hp : p < 2 * q - 1) :
    0 < shiftScale q p := by
  unfold shiftScale
  have hd1 : 0 < pairDenom q p := pairDenom_pos hq hp
  have hd2 : 0 < pairDenom (q + 1) (p + 2) := pairDenom_pos (by omega) (by omega)
  positivity

/-- Square-root scaling identity relating `pairCoeff (q + 1) (p + 2)` to `pairCoeff q p`. -/
private lemma pairCoeff_succ_sqrt_identity {q p i j : ℕ} (hd1 : 0 < pairDenom q p)
    (hd2 : 0 < pairDenom (q + 1) (p + 2)) :
    Real.sqrt (((q + 1).choose (i + 1) : ℝ) * ((q + 1).choose (j + 1) : ℝ) /
        pairDenom (q + 1) (p + 2)) *
        (Real.sqrt (1 + (i : ℝ)) * Real.sqrt (1 + (j : ℝ))) =
      shiftScale q p * Real.sqrt ((q.choose i : ℝ) * (q.choose j : ℝ) / pairDenom q p) := by
  unfold shiftScale
  have h1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + (i : ℝ)),
    ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq h1,
    ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  have hci := choose_succ_mul_real q i
  have hcj := choose_succ_mul_real q j
  have hnum : ((q + 1).choose (i + 1) : ℝ) * ((q + 1).choose (j + 1) : ℝ) *
      ((1 + (i : ℝ)) * (1 + (j : ℝ))) =
      ((q : ℝ) + 1) ^ 2 * ((q.choose i : ℝ) * (q.choose j : ℝ)) := by
    linear_combination
      ((q + 1).choose (j + 1) : ℝ) * (1 + (j : ℝ)) * hci +
      ((q : ℝ) + 1) * (q.choose i : ℝ) * hcj
  have hd1' : pairDenom q p ≠ 0 := hd1.ne'
  have hd2' : pairDenom (q + 1) (p + 2) ≠ 0 := hd2.ne'
  calc ((q + 1).choose (i + 1) : ℝ) * ((q + 1).choose (j + 1) : ℝ) /
        pairDenom (q + 1) (p + 2) * ((1 + (i : ℝ)) * (1 + (j : ℝ)))
      = ((q + 1).choose (i + 1) : ℝ) * ((q + 1).choose (j + 1) : ℝ) *
          ((1 + (i : ℝ)) * (1 + (j : ℝ))) / pairDenom (q + 1) (p + 2) := by ring
    _ = ((q : ℝ) + 1) ^ 2 * ((q.choose i : ℝ) * (q.choose j : ℝ)) /
          pairDenom (q + 1) (p + 2) := by rw [hnum]
    _ = ((q : ℝ) + 1) ^ 2 * (pairDenom q p / pairDenom (q + 1) (p + 2)) *
          ((q.choose i : ℝ) * (q.choose j : ℝ) / pairDenom q p) := by
        field_simp <;> ring

/-- Scaling of `pairCoeff` under shifting both orbitals by `1`. -/
private lemma pairCoeff_succ_mul_sqrt {q p : ℕ} {i j : Orbital q} (hij : i < j) :
    pairCoeff (q + 1) (p + 2) i.succ j.succ *
        (Real.sqrt (1 + (i.val : ℝ)) * Real.sqrt (1 + (j.val : ℝ))) =
      shiftScale q p * pairCoeff q p i j := by
  by_cases hsum : i.val + j.val = p + 1
  · have hi := i.isLt; have hj := j.isLt; have hij' : i.val < j.val := hij
    have hq : 1 ≤ q := by omega
    have hp : p < 2 * q - 1 := by omega
    have hsum' : i.succ.val + j.succ.val = (p + 2) + 1 := by simp [Fin.val_succ]; omega
    have hd1 : 0 < pairDenom q p := pairDenom_pos hq hp
    have hd2 : 0 < pairDenom (q + 1) (p + 2) := pairDenom_pos (by omega) (by omega)
    rw [pairCoeff, if_pos hsum', pairCoeff, if_pos hsum]
    have hdiff : (j.succ.val : ℝ) - (i.succ.val : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    have hsqrt : Real.sqrt (((q + 1).choose i.succ.val : ℝ) * ((q + 1).choose j.succ.val : ℝ) /
        pairDenom (q + 1) (p + 2)) *
        (Real.sqrt (1 + (i.val : ℝ)) * Real.sqrt (1 + (j.val : ℝ))) =
        shiftScale q p * Real.sqrt ((q.choose i.val : ℝ) * (q.choose j.val : ℝ) / pairDenom q p) :=
      pairCoeff_succ_sqrt_identity hd1 hd2
    change (((j.succ.val : ℝ) - (i.succ.val : ℝ)) *
      Real.sqrt (((q + 1).choose i.succ.val : ℝ) * ((q + 1).choose j.succ.val : ℝ) /
        pairDenom (q + 1) (p + 2))) *
      (Real.sqrt (1 + (i.val : ℝ)) * Real.sqrt (1 + (j.val : ℝ))) =
      shiftScale q p * (((j.val : ℝ) - (i.val : ℝ)) *
        Real.sqrt ((q.choose i.val : ℝ) * (q.choose j.val : ℝ) / pairDenom q p))
    rw [hdiff]
    linear_combination ((j.val : ℝ) - (i.val : ℝ)) * hsqrt
  · have hsum' : ¬ (i.succ.val + j.succ.val = (p + 2) + 1) := by simp [Fin.val_succ]; omega
    rw [pairCoeff, if_neg hsum', pairCoeff, if_neg hsum]
    ring

/-- Shifting `T(1) χ` intertwines `pairAnnihilate q p` with `pairAnnihilate (q + 1) (p + 2)`. -/
private lemma pairAnnihilate_shiftVec_pinDiag {q p : ℕ} (χ : FockVec q) :
    pairAnnihilate (q + 1) (p + 2) *ᵥ shiftVec (pinDiag q 1 *ᵥ χ) =
      (shiftScale q p : ℂ) • shiftVec (pinDiag q 1 *ᵥ (pairAnnihilate q p *ᵥ χ)) := by
  simp only [pairAnnihilate, sum_mulVec, mulVec_sum, shiftVec_sum, Finset.smul_sum]
  rw [Fin.sum_univ_succ]
  have hzero : ∑ j' : Orbital (q + 1),
      (if (0 : Orbital (q + 1)) < j' then
        (pairCoeff (q + 1) (p + 2) 0 j' : ℂ) •
          (annihilate (q + 1) j' * annihilate (q + 1) 0) else 0) *ᵥ
        shiftVec (pinDiag q 1 *ᵥ χ) = 0 := by
    refine Finset.sum_eq_zero fun j' _ => ?_
    split_ifs
    · rw [smul_mulVec_eq, mul_mulVec_eq, annihilate_zero_shiftVec, Matrix.mulVec_zero, smul_zero]
    · exact Matrix.zero_mulVec _
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  have hzero' : (if i.succ < (0 : Orbital (q + 1)) then
      (pairCoeff (q + 1) (p + 2) i.succ 0 : ℂ) •
        (annihilate (q + 1) 0 * annihilate (q + 1) i.succ) else 0) *ᵥ
      shiftVec (pinDiag q 1 *ᵥ χ) = 0 := by
    have hnotlt : ¬ (i.succ < (0 : Orbital (q + 1))) := by
      rw [Fin.lt_def, orbital_zero_val]; omega
    rw [if_neg hnotlt, Matrix.zero_mulVec]
  rw [hzero', zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.succ_lt_succ_iff]
  split_ifs with hij
  · simp only [smul_mulVec_eq, mulVec_smul_eq, mul_mulVec_eq, annihilate_succ_shiftVec,
      annihilate_pinDiag_one, shiftVec_smul, smul_smul]
    refine congrArg (· • _) ?_
    have hc := congrArg (fun x : ℝ => (x : ℂ)) (pairCoeff_succ_mul_sqrt (p := p) hij)
    push_cast at hc
    linear_combination hc
  · simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, shiftVec_zero, smul_zero]

/-- The pair annihilators `p = 0, 1` kill every vector with orbital `0` empty. -/
private lemma pairAnnihilate_eq_zero_of_lt_two {q p : ℕ} (hp : p < 2) {ψ : FockVec q}
    (h0 : EmptyBelow 1 ψ) : pairAnnihilate q p *ᵥ ψ = 0 := by
  simp only [pairAnnihilate, sum_mulVec]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · by_cases hsum : i.val + j.val = p + 1
    · have hij' : i.val < j.val := hij
      have hi0 : i = 0 := Fin.ext (by rw [orbital_zero_val]; omega)
      rw [hi0, smul_mulVec_eq, mul_mulVec_eq,
        (emptyBelow_iff_annihilate ψ).mp h0 0 Nat.zero_lt_one, Matrix.mulVec_zero, smul_zero]
    · rw [pairCoeff, if_neg hsum, Complex.ofReal_zero, zero_smul, Matrix.zero_mulVec]
  · exact Matrix.zero_mulVec _

/-- `T(1)` followed by the shift maps zero modes at flux `q` to zero modes at flux `q + 1`. -/
theorem hamiltonian_shiftVec {q : ℕ} {χ : FockVec q} (h : hamiltonian q *ᵥ χ = 0) :
    hamiltonian (q + 1) *ᵥ shiftVec (pinDiag q 1 *ᵥ χ) = 0 := by
  rw [hamiltonian_mulVec_eq_zero_iff] at h ⊢
  intro p' hp'
  by_cases hp2 : p' < 2
  · exact pairAnnihilate_eq_zero_of_lt_two hp2 (shiftVec_emptyBelow_one _)
  · obtain ⟨p, rfl⟩ : ∃ p, p' = p + 2 := ⟨p' - 2, by omega⟩
    rw [pairAnnihilate_shiftVec_pinDiag, h p (by omega), Matrix.mulVec_zero, shiftVec_zero,
      smul_zero]

/-- Every zero mode at flux `q + 1` with an empty orbital `0` arises in this way. -/
theorem exists_shiftVec {q : ℕ} {ψ : FockVec (q + 1)} (h : hamiltonian (q + 1) *ᵥ ψ = 0)
    (h0 : EmptyBelow 1 ψ) : ∃ χ : FockVec q, hamiltonian q *ᵥ χ = 0 ∧ ψ = shiftVec (pinDiag q 1 *ᵥ χ) := by
  rcases exists_shiftVec_of_emptyBelow_one h0 with ⟨φ, rfl⟩
  rcases exists_pinDiag_mulVec 1 φ with ⟨χ, rfl⟩
  refine ⟨χ, ?_, rfl⟩
  rw [hamiltonian_mulVec_eq_zero_iff] at h ⊢
  intro p hp
  have hq : 1 ≤ q := by omega
  have hrow := h (p + 2) (by omega)
  rw [pairAnnihilate_shiftVec_pinDiag] at hrow
  have hsc : (shiftScale q p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (shiftScale_pos hq hp).ne'
  have h1 : shiftVec (pinDiag q 1 *ᵥ (pairAnnihilate q p *ᵥ χ)) = 0 :=
    (smul_eq_zero.mp hrow).resolve_left hsc
  have h2 : pinDiag q 1 *ᵥ (pairAnnihilate q p *ᵥ χ) = 0 :=
    shiftVec_injective (h1.trans shiftVec_zero.symm)
  exact pinDiag_mulVec_injective 1 (h2.trans (Matrix.mulVec_zero _).symm)

/-! ## 4. Weight components, low pair rows, and angular-momentum bounds -/

/-- The component of `ψ` on occupation sets with total angular momentum `M`. -/
private def weightPart {q : ℕ} (M : ℕ) (ψ : FockVec q) : FockVec q :=
  fun S => if ∑ j ∈ S, j.val = M then ψ S else 0

/-- `weightPart M ψ` has total angular momentum `M`. -/
private lemma inWeight_weightPart {q : ℕ} (M : ℕ) (ψ : FockVec q) : InWeight M (weightPart M ψ) := by
  intro S hS; simp [weightPart, hS]

/-- `weightPart` preserves the particle sector. -/
private lemma inSector_weightPart {q N : ℕ} (M : ℕ) {ψ : FockVec q} (hN : InSector N ψ) :
    InSector N (weightPart M ψ) := by
  intro S hS; simp [weightPart, hN S hS]

/-- Action of a pair product `c_j c_i` on `weightPart M ψ`. -/
private lemma annihilate_pair_weightPart {q M : ℕ} (i j : Orbital q) (ψ : FockVec q) (S : Occ q) :
    (annihilate q j *ᵥ (annihilate q i *ᵥ weightPart M ψ)) S =
      if (∑ k ∈ S, k.val) + (i.val + j.val) = M then
        (annihilate q j *ᵥ (annihilate q i *ᵥ ψ)) S else 0 := by
  simp only [annihilate_mulVec_apply]
  by_cases hj : j ∈ S
  · simp [hj]
  · by_cases hi : i ∈ insert j S
    · simp [hj, hi]
    · have hsum : ∑ k ∈ insert i (insert j S), k.val = (∑ k ∈ S, k.val) + (i.val + j.val) := by
        rw [Finset.sum_insert hi, Finset.sum_insert hj]; omega
      rw [if_pos hj, if_pos hi, weightPart, hsum]
      split_ifs <;> ring

/-- Action of `pairAnnihilate q p` on `weightPart M ψ`. -/
private lemma pairAnnihilate_weightPart_apply {q p M : ℕ} (ψ : FockVec q) (S : Occ q) :
    (pairAnnihilate q p *ᵥ weightPart M ψ) S =
      if (∑ k ∈ S, k.val) + (p + 1) = M then (pairAnnihilate q p *ᵥ ψ) S else 0 := by
  simp only [pairAnnihilate, sum_mulVec, Finset.sum_apply]
  split_ifs with hM
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · by_cases hsum : i.val + j.val = p + 1
      · simp only [smul_mulVec_eq, mul_mulVec_eq, Pi.smul_apply, annihilate_pair_weightPart,
          hsum, if_pos hM]
      · simp only [pairCoeff, if_neg hsum, Complex.ofReal_zero, zero_smul, Matrix.zero_mulVec]
    · simp only [Matrix.zero_mulVec]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · by_cases hsum : i.val + j.val = p + 1
      · simp only [smul_mulVec_eq, mul_mulVec_eq, Pi.smul_apply, annihilate_pair_weightPart,
          hsum, if_neg hM, smul_zero]
      · simp only [pairCoeff, if_neg hsum, Complex.ofReal_zero, zero_smul, Matrix.zero_mulVec,
          Pi.zero_apply]
    · simp only [Matrix.zero_mulVec, Pi.zero_apply]

/-- Every weight component of a zero mode is again a zero mode. -/
private lemma hamiltonian_weightPart {q : ℕ} (M : ℕ) {ψ : FockVec q}
    (h : hamiltonian q *ᵥ ψ = 0) : hamiltonian q *ᵥ weightPart M ψ = 0 := by
  rw [hamiltonian_mulVec_eq_zero_iff] at h ⊢
  intro p hp
  ext S
  rw [pairAnnihilate_weightPart_apply, h p hp, Pi.zero_apply]
  split_ifs <;> rfl

/-- For `p < 2` and `j.val = p + 1`, `pairAnnihilate q p` is a scalar multiple of `c_j c_0`. -/
private lemma pairAnnihilate_lt_two_mulVec {q p : ℕ} (hp : p < 2) {j : Orbital q}
    (hj : j.val = p + 1) (ψ : FockVec q) :
    pairAnnihilate q p *ᵥ ψ =
      (pairCoeff q p 0 j : ℂ) • (annihilate q j *ᵥ (annihilate q 0 *ᵥ ψ)) := by
  simp only [pairAnnihilate, sum_mulVec]
  rw [Finset.sum_eq_single (0 : Orbital q)]
  · rw [Finset.sum_eq_single j]
    · have h0j : (0 : Orbital q) < j := by rw [Fin.lt_def, orbital_zero_val]; omega
      rw [if_pos h0j, smul_mulVec_eq, mul_mulVec_eq]
    · intro k _ hkj
      split_ifs with h0k
      · have hne : (0 : Orbital q).val + k.val ≠ p + 1 := by
          intro h; rw [orbital_zero_val] at h; exact hkj (Fin.ext (by omega))
        rw [pairCoeff, if_neg hne, Complex.ofReal_zero, zero_smul, Matrix.zero_mulVec]
      · exact Matrix.zero_mulVec _
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi0
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hik
    · have hik' : i.val < k.val := hik
      have hi1 : 1 ≤ i.val := by
        by_contra h; exact hi0 (Fin.ext (by rw [orbital_zero_val]; omega))
      have hne : i.val + k.val ≠ p + 1 := by omega
      rw [pairCoeff, if_neg hne, Complex.ofReal_zero, zero_smul, Matrix.zero_mulVec]
    · exact Matrix.zero_mulVec _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For any zero mode `ψ`, the vector `c_0 ψ` has orbitals `0`, `1`, and `2` empty. -/
private lemma emptyBelow_three_annihilate_zero {q : ℕ} {ψ : FockVec q}
    (h : hamiltonian q *ᵥ ψ = 0) : EmptyBelow 3 (annihilate q 0 *ᵥ ψ) := by
  rw [emptyBelow_iff_annihilate]
  intro j hj
  by_cases hj0 : j.val = 0
  · have : j = 0 := Fin.ext (by rw [orbital_zero_val]; exact hj0)
    rw [this, annihilate_mulVec_self]
  · have hj_isLt := j.isLt
    let p := j.val - 1
    have hp2 : p < 2 := by omega
    have hjp : j.val = p + 1 := by omega
    have hpq : p < 2 * q - 1 := by omega
    have hrow : pairAnnihilate q p *ᵥ ψ = 0 := (hamiltonian_mulVec_eq_zero_iff.mp h) p hpq
    rw [pairAnnihilate_lt_two_mulVec hp2 hjp] at hrow
    have h0j : (0 : Orbital q) < j := by rw [Fin.lt_def, orbital_zero_val]; omega
    have hsum : (0 : Orbital q).val + j.val = p + 1 := by rw [orbital_zero_val, zero_add]; exact hjp
    have hpos : 0 < pairCoeff q p 0 j := pairCoeff_pos h0j hsum
    exact (smul_eq_zero.mp hrow).resolve_left (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- Non-vanishing of `shiftVec (pinDiag q 1 *ᵥ χ)` implies non-vanishing of `χ`. -/
private lemma ne_zero_of_shiftVec_pinDiag {q : ℕ} {χ : FockVec q}
    (h : shiftVec (pinDiag q 1 *ᵥ χ) ≠ 0) : χ ≠ 0 := by
  intro hχ; apply h; rw [hχ, Matrix.mulVec_zero, shiftVec_zero]

/-- `InSector N` pulls back along `shiftVec (pinDiag q 1 *ᵥ _)`. -/
private lemma inSector_of_shiftVec_pinDiag {q N : ℕ} {χ : FockVec q}
    (h : InSector N (shiftVec (pinDiag q 1 *ᵥ χ))) : InSector N χ := by
  intro T hT
  have h1 := h (T.map (Fin.succEmb (q + 1))) (by rwa [Finset.card_map])
  rw [shiftVec_map, pinDiag_mulVec_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr (pinDiagWeight_pos 1 T).ne')

/-- Total angular momentum of a shifted occupation set increases by its cardinality. -/
private lemma sum_val_map_succEmb {q : ℕ} (T : Occ q) :
    ∑ j ∈ T.map (Fin.succEmb (q + 1)), j.val = (∑ j ∈ T, j.val) + T.card := by
  rw [Finset.sum_map]
  simp only [succEmb_apply, Fin.val_succ, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one]

/-- `InWeight M` pulls back along `shiftVec (pinDiag q 1 *ᵥ _)` to weight `M - N`, with `N ≤ M`. -/
private lemma inWeight_of_shiftVec_pinDiag {q N M : ℕ} {χ : FockVec q} (hχ : χ ≠ 0)
    (hN : InSector N χ) (hM : InWeight M (shiftVec (pinDiag q 1 *ᵥ χ))) :
    N ≤ M ∧ InWeight (M - N) χ := by
  have hNM : N ≤ M := by
    have ⟨T₀, hT₀⟩ : ∃ T₀, χ T₀ ≠ 0 := by by_contra h; push_neg at h; exact hχ (funext h)
    have hcard : T₀.card = N := by by_contra hc; exact hT₀ (hN T₀ hc)
    have hne : shiftVec (pinDiag q 1 *ᵥ χ) (T₀.map (Fin.succEmb (q + 1))) ≠ 0 := by
      rw [shiftVec_map, pinDiag_mulVec_apply]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pinDiagWeight_pos 1 T₀).ne') hT₀
    have hsum : ∑ j ∈ T₀.map (Fin.succEmb (q + 1)), j.val = M := by
      by_contra hs; exact hne (hM _ hs)
    rw [sum_val_map_succEmb, hcard] at hsum
    omega
  refine ⟨hNM, fun T hT => ?_⟩
  by_cases hcard : T.card = N
  · have hsum : ∑ j ∈ T.map (Fin.succEmb (q + 1)), j.val ≠ M := by
      rw [sum_val_map_succEmb, hcard]; omega
    have h1 := hM (T.map (Fin.succEmb (q + 1))) hsum
    rw [shiftVec_map, pinDiag_mulVec_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr (pinDiagWeight_pos 1 T).ne')
  · exact hN T hcard

/-- `EmptyBelow (r + 1)` pulls back along `shiftVec (pinDiag q 1 *ᵥ _)` to `EmptyBelow r`. -/
private lemma emptyBelow_of_shiftVec_pinDiag {q r : ℕ} {χ : FockVec q}
    (h : EmptyBelow (r + 1) (shiftVec (pinDiag q 1 *ᵥ χ))) : EmptyBelow r χ := by
  intro T ⟨j, hjT, hjr⟩
  have h1 := h (T.map (Fin.succEmb (q + 1)))
    ⟨j.succ, Finset.mem_map.mpr ⟨j, hjT, rfl⟩, by simp [Fin.val_succ]; omega⟩
  rw [shiftVec_map, pinDiag_mulVec_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr (pinDiagWeight_pos 1 T).ne')

/-- `EmptyBelow r χ` pushes forward to `EmptyBelow (r + 1) (shiftVec (pinDiag q 1 *ᵥ χ))`. -/
private lemma emptyBelow_shiftVec_pinDiag {q r : ℕ} {χ : FockVec q} (h : EmptyBelow r χ) :
    EmptyBelow (r + 1) (shiftVec (pinDiag q 1 *ᵥ χ)) := by
  intro S ⟨j, hjS, hjr⟩
  by_cases h0S : (0 : Orbital (q + 1)) ∈ S
  · exact shiftVec_of_zero_mem _ h0S
  · rcases exists_map_succEmb_of_not_mem_zero h0S with ⟨T, rfl⟩
    rw [shiftVec_map, pinDiag_mulVec_apply]
    rcases Finset.mem_map.mp hjS with ⟨i, hiT, rfl⟩
    have hir : i.val < r := by simp only [succEmb_apply, Fin.val_succ] at hjr; omega
    rw [h T ⟨i, hiT, hir⟩, mul_zero]

/-- A nonzero vector in sector `N ≥ 1` with `EmptyBelow r` requires flux `r ≤ q`. -/
private lemma le_flux_of_emptyBelow {q N r : ℕ} {ψ : FockVec q} (hN1 : 1 ≤ N) (hψ : ψ ≠ 0)
    (hN : InSector N ψ) (hr : EmptyBelow r ψ) : r ≤ q := by
  have ⟨S, hS⟩ : ∃ S, ψ S ≠ 0 := by by_contra h; push_neg at h; exact hψ (funext h)
  have hcard : S.card = N := by by_contra hc; exact hS (hN S hc)
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨j, hjS⟩
  have hge : r ≤ j.val := by
    by_contra hlt
    exact hS (hr S ⟨j, hjS, by omega⟩)
  have := j.isLt
  omega

/-- Unshifting a nonzero zero mode with `EmptyBelow (r + 1)` by one flux quantum. -/
private lemma unshift_zeroMode {q N M r : ℕ} {ψ : FockVec (q + 1)} (hψ : ψ ≠ 0)
    (hN : InSector N ψ) (hM : InWeight M ψ) (h : hamiltonian (q + 1) *ᵥ ψ = 0)
    (hr : EmptyBelow (r + 1) ψ) :
    ∃ χ : FockVec q, χ ≠ 0 ∧ InSector N χ ∧ N ≤ M ∧ InWeight (M - N) χ ∧
      hamiltonian q *ᵥ χ = 0 ∧ EmptyBelow r χ := by
  have h0 : EmptyBelow 1 ψ := fun S ⟨j, hjS, hj1⟩ => hr S ⟨j, hjS, by omega⟩
  rcases exists_shiftVec h h0 with ⟨χ, hχ, rfl⟩
  have hχne := ne_zero_of_shiftVec_pinDiag hψ
  have hχN := inSector_of_shiftVec_pinDiag hN
  rcases inWeight_of_shiftVec_pinDiag hχne hχN hM with ⟨hNM, hχM⟩
  exact ⟨χ, hχne, hχN, hNM, hχM, hχ, emptyBelow_of_shiftVec_pinDiag hr⟩

/-- Unshifting a nonzero zero mode with `EmptyBelow 3` by three flux quanta. -/
private lemma unshift_three_zeroMode {q' N M : ℕ} {φ : FockVec (q' + 3)} (hφ : φ ≠ 0)
    (hN : InSector N φ) (hM : InWeight M φ) (h : hamiltonian (q' + 3) *ᵥ φ = 0)
    (h3 : EmptyBelow 3 φ) :
    ∃ χ : FockVec q', χ ≠ 0 ∧ InSector N χ ∧ 3 * N ≤ M ∧ InWeight (M - 3 * N) χ ∧
      hamiltonian q' *ᵥ χ = 0 := by
  rcases unshift_zeroMode hφ hN hM h h3 with ⟨φ₁, h1ne, h1N, h1le, h1M, h1H, h1e⟩
  rcases unshift_zeroMode h1ne h1N h1M h1H h1e with ⟨φ₂, h2ne, h2N, h2le, h2M, h2H, h2e⟩
  rcases unshift_zeroMode h2ne h2N h2M h2H h2e with ⟨χ, h3ne, h3N, h3le, h3M, h3H, _⟩
  refine ⟨χ, h3ne, h3N, by omega, ?_, h3H⟩
  have heq : M - 3 * N = M - N - N - N := by omega
  rwa [heq]

/-- `c_0` lowers the particle sector by `1`. -/
private lemma inSector_annihilate_zero {q N : ℕ} {ψ : FockVec q} (hN : InSector N ψ) :
    InSector (N - 1) (annihilate q 0 *ᵥ ψ) := by
  intro S hS
  rw [annihilate_mulVec_apply]
  by_cases h0 : (0 : Orbital q) ∈ S
  · rw [if_neg (not_not.mpr h0)]
  · rw [if_pos h0]
    have hcard : (insert (0 : Orbital q) S).card ≠ N := by
      rw [Finset.card_insert_eq_ite, if_neg h0]; omega
    rw [hN _ hcard, mul_zero]

/-- `c_0` preserves the total angular momentum weight `M`. -/
private lemma inWeight_annihilate_zero {q M : ℕ} {ψ : FockVec q} (hM : InWeight M ψ) :
    InWeight M (annihilate q 0 *ᵥ ψ) := by
  intro S hS
  rw [annihilate_mulVec_apply]
  by_cases h0 : (0 : Orbital q) ∈ S
  · rw [if_neg (not_not.mpr h0)]
  · rw [if_pos h0]
    have hsum : ∑ j ∈ insert (0 : Orbital q) S, j.val ≠ M := by
      rw [Finset.sum_insert h0, orbital_zero_val, zero_add]; exact hS
    rw [hM _ hsum, mul_zero]

/-- Arithmetic step lifting the `N - 1` bounds at flux `q'` to the `N` bounds at flux `q' + 3`. -/
private lemma arith_caseB {N q' M : ℕ} (hN2 : 2 ≤ N) (h3le : 3 * (N - 1) ≤ M)
    (k1 : 3 * (N - 1 - 1) ≤ q')
    (k2 : 3 * ((N - 1) * (N - 1 - 1)) ≤ 2 * (M - 3 * (N - 1)))
    (k3 : 2 * (M - 3 * (N - 1)) + 3 * ((N - 1) * (N - 1 - 1)) ≤ 2 * ((N - 1) * q')) :
    3 * (N - 1) ≤ q' + 3 ∧
    3 * (N * (N - 1)) ≤ 2 * M ∧
    2 * M + 3 * (N * (N - 1)) ≤ 2 * (N * (q' + 3)) ∧
    2 * M + 3 * (N * (N - 1)) + 2 * (q' + 3 - 3 * (N - 1)) ≤ 2 * (N * (q' + 3)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hsub1 : n + 2 - 1 = n + 1 := by omega
  have hsub2 : n + 1 - 1 = n := by omega
  rw [hsub1] at h3le k1 k2 k3 ⊢
  rw [hsub2] at k1 k2 k3
  have hq : 3 * (n + 1) ≤ q' + 3 := by omega
  have hlow : 3 * ((n + 2) * (n + 1)) ≤ 2 * M := by
    zify [h3le] at k2 ⊢; ring_nf at k2 ⊢; linarith
  have hsharp : 2 * M + 3 * ((n + 2) * (n + 1)) + 2 * (q' + 3 - 3 * (n + 1)) ≤
      2 * ((n + 2) * (q' + 3)) := by
    zify [h3le, hq] at k3 ⊢; ring_nf at k3 ⊢; linarith
  exact ⟨hq, hlow, by omega, hsharp⟩

/-- Flux and angular-momentum bounds for a nonzero 1-particle vector with `c_0 ψ ≠ 0`. -/
private lemma zeroMode_weight_bounds_one {q M : ℕ} {ψ : FockVec q}
    (hN : InSector 1 ψ) (hM : InWeight M ψ) (h0 : annihilate q 0 *ᵥ ψ ≠ 0) :
    3 * (1 - 1) ≤ q ∧
    3 * (1 * (1 - 1)) ≤ 2 * M ∧
    2 * M + 3 * (1 * (1 - 1)) ≤ 2 * (1 * q) ∧
    (annihilate q 0 *ᵥ ψ ≠ 0 →
      2 * M + 3 * (1 * (1 - 1)) + 2 * (q - 3 * (1 - 1)) ≤ 2 * (1 * q)) := by
  have hφN : InSector 0 (annihilate q 0 *ᵥ ψ) := inSector_annihilate_zero hN
  have hφM : InWeight M (annihilate q 0 *ᵥ ψ) := inWeight_annihilate_zero hM
  have ⟨S, hS⟩ : ∃ S, (annihilate q 0 *ᵥ ψ) S ≠ 0 := by
    by_contra hc; push_neg at hc; exact h0 (funext hc)
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by by_contra hc; exact hS (hφN S hc))
  have hM0 : M = 0 := by
    have hsum : ∑ j ∈ S, j.val = M := by by_contra hs; exact hS (hφM S hs)
    rw [hS0, Finset.sum_empty] at hsum; exact hsum.symm
  subst hM0
  exact ⟨by omega, by omega, by omega, fun _ => by omega⟩

/-- Flux and angular-momentum bounds for a nonzero zero mode with fixed particle number and weight. -/
private lemma zeroMode_weight_bounds (N : ℕ) :
    ∀ (q M : ℕ) (ψ : FockVec q),
      1 ≤ N → ψ ≠ 0 → InSector N ψ → InWeight M ψ → hamiltonian q *ᵥ ψ = 0 →
        3 * (N - 1) ≤ q ∧
        3 * (N * (N - 1)) ≤ 2 * M ∧
        2 * M + 3 * (N * (N - 1)) ≤ 2 * (N * q) ∧
        (annihilate q 0 *ᵥ ψ ≠ 0 →
          2 * M + 3 * (N * (N - 1)) + 2 * (q - 3 * (N - 1)) ≤ 2 * (N * q)) := by
  refine Nat.strongRecOn N fun N ihN q => ?_
  refine Nat.strongRecOn q fun q ihq M ψ hN1 hψ hN hM h => ?_
  by_cases h0 : annihilate q 0 *ᵥ ψ = 0
  · have hE1 : EmptyBelow 1 ψ := emptyBelow_one_of_annihilate_zero h0
    have hq1 : 1 ≤ q := le_flux_of_emptyBelow hN1 hψ hN hE1
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rcases unshift_zeroMode (r := 0) hψ hN hM h hE1 with ⟨χ, hχne, hχN, hNM, hχM, hχH, _⟩
    rcases ihq q' (Nat.lt_succ_self q') (M - N) χ hN1 hχne hχN hχM hχH with ⟨b1, b2, b3, _⟩
    have hmul : N * (q' + 1) = N * q' + N := by rw [mul_add, mul_one]
    exact ⟨by omega, by omega, by omega, fun hne => absurd h0 hne⟩
  · rcases eq_or_lt_of_le hN1 with rfl | hN2
    · exact zeroMode_weight_bounds_one hN hM h0
    · have hφN : InSector (N - 1) (annihilate q 0 *ᵥ ψ) := inSector_annihilate_zero hN
      have hφM : InWeight M (annihilate q 0 *ᵥ ψ) := inWeight_annihilate_zero hM
      have hφH : hamiltonian q *ᵥ (annihilate q 0 *ᵥ ψ) = 0 := hamiltonian_annihilate h 0
      have hφ3 : EmptyBelow 3 (annihilate q 0 *ᵥ ψ) := emptyBelow_three_annihilate_zero h
      have hq3 : 3 ≤ q := le_flux_of_emptyBelow (by omega) h0 hφN hφ3
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
      rcases unshift_three_zeroMode h0 hφN hφM hφH hφ3 with ⟨χ, hχne, hχN, h3le, hχM, hχH⟩
      rcases ihN (N - 1) (by omega) q' (M - 3 * (N - 1)) χ (by omega) hχne hχN hχM hχH with
        ⟨k1, k2, k3, _⟩
      rcases arith_caseB hN2 h3le k1 k2 k3 with ⟨r1, r2, r3, r4⟩
      exact ⟨r1, r2, r3, fun _ => r4⟩

/-- The bounds for the total angular momentum of a zero mode with `N` particles. -/
theorem zeroMode_support {q N : ℕ} {ψ : FockVec q} (hN : InSector N ψ) (h : hamiltonian q *ᵥ ψ = 0)
    (S : Occ q) (hS : ψ S ≠ 0) : 3 * (N * (N - 1)) ≤ 2 * ∑ j ∈ S, j.val ∧
      2 * (∑ j ∈ S, j.val) + 3 * (N * (N - 1)) ≤ 2 * (N * q) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by by_contra hc; exact hS (hN S hc))
    rw [hS0, Finset.sum_empty]
    omega
  · let M := ∑ j ∈ S, j.val
    have hne : weightPart M ψ ≠ 0 := by
      intro h0
      have h1 := congrFun h0 S
      rw [weightPart, if_pos rfl] at h1
      exact hS h1
    rcases zeroMode_weight_bounds N q M (weightPart M ψ) (by omega) hne
      (inSector_weightPart M hN) (inWeight_weightPart M ψ) (hamiltonian_weightPart M h) with
      ⟨_, b2, b3, _⟩
    exact ⟨b2, b3⟩

/-- Maximal total angular momentum pulls back along `shiftVec (pinDiag _ 1 *ᵥ _)`. -/
private lemma inWeight_max_of_shiftVec {N r : ℕ} {χ : FockVec (3 * (N - 1) + r)}
    (hχN : InSector N χ)
    (hM : ∀ S, shiftVec (pinDiag (3 * (N - 1) + r) 1 *ᵥ χ) S ≠ 0 →
      2 * (∑ j ∈ S, j.val) + 3 * (N * (N - 1)) = 2 * (N * (3 * (N - 1) + (r + 1)))) :
    ∀ T, χ T ≠ 0 →
      2 * (∑ j ∈ T, j.val) + 3 * (N * (N - 1)) = 2 * (N * (3 * (N - 1) + r)) := by
  intro T hT
  have hcard : T.card = N := by by_contra hc; exact hT (hχN T hc)
  have hne : shiftVec (pinDiag (3 * (N - 1) + r) 1 *ᵥ χ)
      (T.map (Fin.succEmb (3 * (N - 1) + r + 1))) ≠ 0 := by
    rw [shiftVec_map, pinDiag_mulVec_apply]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pinDiagWeight_pos 1 T).ne') hT
  have hMT := hM _ hne
  rw [sum_val_map_succEmb T, hcard] at hMT
  have hmul : N * (3 * (N - 1) + (r + 1)) = N * (3 * (N - 1) + r) + N := by
    rw [← add_assoc, mul_add, mul_one]
  omega

/-- Inductive proof of `zeroMode_emptyBelow` at flux `3 * (N - 1) + r`. -/
private lemma zeroMode_emptyBelow_aux {N : ℕ} (hN1 : 1 ≤ N) :
    ∀ (r : ℕ) (ψ : FockVec (3 * (N - 1) + r)), InSector N ψ →
      hamiltonian (3 * (N - 1) + r) *ᵥ ψ = 0 →
      (∀ S, ψ S ≠ 0 → 2 * (∑ j ∈ S, j.val) + 3 * (N * (N - 1)) = 2 * (N * (3 * (N - 1) + r))) →
      EmptyBelow r ψ := by
  intro r
  induction r with
  | zero =>
    intro ψ _ _ _ S ⟨_, _, hj⟩
    exact absurd hj (Nat.not_lt_zero _)
  | succ r ih =>
    intro ψ hN h hM
    by_cases hψ : ψ = 0
    · intro S _; rw [hψ]; rfl
    · have ⟨S₀, hS₀⟩ : ∃ S₀, ψ S₀ ≠ 0 := by
        by_contra hc; push_neg at hc; exact hψ (funext hc)
      let M := ∑ j ∈ S₀, j.val
      have hM0 : 2 * M + 3 * (N * (N - 1)) = 2 * (N * (3 * (N - 1) + (r + 1))) := hM S₀ hS₀
      have hWM : InWeight M ψ := by
        intro S hS; by_contra hne; have := hM S hne; omega
      have h0 : annihilate (3 * (N - 1) + (r + 1)) 0 *ᵥ ψ = 0 := by
        by_contra hne
        have h4 := (zeroMode_weight_bounds N (3 * (N - 1) + (r + 1)) M ψ hN1 hψ hN hWM h).2.2.2 hne
        omega
      rcases exists_shiftVec (q := 3 * (N - 1) + r) h (emptyBelow_one_of_annihilate_zero h0) with
        ⟨χ, hχH, rfl⟩
      have hχN : InSector N χ := inSector_of_shiftVec_pinDiag hN
      have hχM := inWeight_max_of_shiftVec hχN hM
      exact emptyBelow_shiftVec_pinDiag (ih χ hχN hχH hχM)

/-- A zero mode with the largest total angular momentum has the first `r` orbitals empty,
`q = 3(N-1) + r`. -/
theorem zeroMode_emptyBelow {N r q : ℕ} (hN1 : 1 ≤ N) (hq : q = 3 * (N - 1) + r) {ψ : FockVec q}
    (hN : InSector N ψ) (h : hamiltonian q *ᵥ ψ = 0)
    (hM : ∀ S, ψ S ≠ 0 → 2 * (∑ j ∈ S, j.val) + 3 * (N * (N - 1)) = 2 * (N * q)) : EmptyBelow r ψ := by
  subst hq
  exact zeroMode_emptyBelow_aux hN1 r ψ hN h hM

end LaughlinFQHE.Sphere
