/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Sphere.ZeroModes

/-! # The quasihole vectors of the spheres -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Matrix
open Sphere

/-- The total angular momentum of a vector is the largest one that a zero mode with `N` particles can have:
`2 ∑_{j ∈ S} j + 3N(N-1) = 2Nq` on its support. -/
def IsTopWeight {q : ℕ} (N : ℕ) (ψ : FockVec q) : Prop :=
  ∀ S : Occ q, ψ S ≠ 0 → 2 * (∑ j ∈ S, j.val) + 3 * (N * (N - 1)) = 2 * (N * q)

/-- A Fock vector has zero squared norm iff it is zero. -/
private lemma sqNorm_eq_zero_iff {q : ℕ} {ψ : FockVec q} : sqNorm ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (sqNorm_pos hne).ne' h
  · rintro rfl
    simp [sqNorm]

/-- The Hermitian inner product `star ψ ⬝ᵥ ψ` equals `(sqNorm ψ : ℂ)`. -/
private lemma dotProduct_self_eq_sqNorm {q : ℕ} (ψ : FockVec q) :
    star ψ ⬝ᵥ ψ = (sqNorm ψ : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [dotProduct]
    exact Finset.sum_eq_zero fun _ _ => by ring

/-- Scaling a Fock vector scales `sqNorm` by `‖c‖ ^ 2`. -/
private lemma sqNorm_smul {q : ℕ} (c : ℂ) (ψ : FockVec q) :
    sqNorm (c • ψ) = ‖c‖ ^ 2 * sqNorm ψ := by
  simp only [sqNorm_eq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Any nonzero Fock vector can be scaled by a nonzero scalar to a unit vector. -/
private lemma exists_unit_smul {q : ℕ} {ψ : FockVec q} (hψ : ψ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ star (c • ψ) ⬝ᵥ (c • ψ) = 1 := by
  have hpos : 0 < sqNorm ψ := sqNorm_pos hψ
  refine ⟨((Real.sqrt (sqNorm ψ))⁻¹ : ℝ), ?_, ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  · rw [dotProduct_self_eq_sqNorm, sqNorm_smul]
    have hnorm : ‖(((Real.sqrt (sqNorm ψ))⁻¹ : ℝ) : ℂ)‖ = (Real.sqrt (sqNorm ψ))⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rw [hnorm, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

/-- If two unit Fock vectors satisfy `Ψ' = c • Ψ`, then `‖c‖ = 1`. -/
private lemma norm_eq_one_of_unit_smul {q : ℕ} {Ψ Ψ' : FockVec q} {c : ℂ}
    (h1 : star Ψ ⬝ᵥ Ψ = 1) (h2 : star Ψ' ⬝ᵥ Ψ' = 1) (heq : Ψ' = c • Ψ) : ‖c‖ = 1 := by
  have hsq : sqNorm Ψ = 1 := by rw [sqNorm, h1]; simp
  have hsq' : sqNorm Ψ' = 1 := by rw [sqNorm, h2]; simp
  rw [heq, sqNorm_smul, hsq, mul_one] at hsq'
  rcases sq_eq_one_iff.mp hsq' with hc | hc
  · exact hc
  · linarith [norm_nonneg c]

/-- A unit Fock vector is nonzero. -/
private lemma ne_zero_of_unit {q : ℕ} {ψ : FockVec q} (h : star ψ ⬝ᵥ ψ = 1) : ψ ≠ 0 := by
  rintro rfl
  simp at h

/-- The conjugate transpose is the adjoint for the standard Hermitian inner product. -/
private lemma dotProduct_conjTranspose_mulVec {q : ℕ} (A : FockOp q) (ψ φ : FockVec q) :
    star ψ ⬝ᵥ (Aᴴ *ᵥ φ) = star (A *ᵥ ψ) ⬝ᵥ φ := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => ?_
  ring

/-- The quadratic form of `Aᴴ * A` is the squared norm of `A *ᵥ ψ`. -/
private lemma qf_conjTranspose_mul {q : ℕ} (A : FockOp q) (ψ : FockVec q) :
    qf (Aᴴ * A) ψ = sqNorm (A *ᵥ ψ) := by
  rw [qf, sqNorm, ← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]

/-- The quadratic form distributes over a finite sum of operators. -/
private lemma qf_sum {ι : Type*} {q : ℕ} (s : Finset ι) (M : ι → FockOp q) (ψ : FockVec q) :
    qf (∑ i ∈ s, M i) ψ = ∑ i ∈ s, qf (M i) ψ := by
  induction s using Finset.cons_induction with
  | empty => simp [qf]
  | cons a s ha ih =>
    rw [Finset.sum_cons, qf_add, ih, Finset.sum_cons]

/-- Matrix-vector multiplication distributes over a finite sum of operators. -/
private lemma sum_mulVec {ι : Type*} {q : ℕ} (s : Finset ι) (M : ι → FockOp q) (ψ : FockVec q) :
    (∑ i ∈ s, M i) *ᵥ ψ = ∑ i ∈ s, M i *ᵥ ψ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Matrix.add_mulVec, ih, Finset.sum_cons]

/-- The quadratic form of `H_q` is the sum of squared norms of the pair annihilators. -/
private lemma qf_hamiltonian {q : ℕ} (ψ : FockVec q) :
    qf (hamiltonian q) ψ = ∑ p ∈ Finset.range (2 * q - 1), sqNorm (pairAnnihilate q p *ᵥ ψ) := by
  rw [hamiltonian, qf_sum]
  exact Finset.sum_congr rfl fun p _ => qf_conjTranspose_mul (pairAnnihilate q p) ψ

/-- The quadratic form of `H_q` vanishes iff `H_q *ᵥ ψ = 0`. -/
private lemma qf_hamiltonian_eq_zero_iff {q : ℕ} (ψ : FockVec q) :
    qf (hamiltonian q) ψ = 0 ↔ hamiltonian q *ᵥ ψ = 0 := by
  constructor
  · intro h
    have hsum : ∑ p ∈ Finset.range (2 * q - 1), sqNorm (pairAnnihilate q p *ᵥ ψ) = 0 := by
      rw [← qf_hamiltonian]; exact h
    have hp : ∀ p ∈ Finset.range (2 * q - 1), pairAnnihilate q p *ᵥ ψ = 0 := fun p hpr =>
      sqNorm_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => sqNorm_nonneg _)).mp hsum p hpr)
    rw [hamiltonian, sum_mulVec]
    refine Finset.sum_eq_zero fun p hpr => ?_
    rw [← Matrix.mulVec_mulVec, hp p hpr, Matrix.mulVec_zero]
  · intro h
    rw [qf, h, dotProduct_zero, Complex.zero_re]

/-- `c_j ψ = 0` iff `ψ` vanishes on every occupation set containing orbital `j`. -/
private lemma annihilate_mulVec_eq_zero_iff {q : ℕ} (j : Orbital q) (ψ : FockVec q) :
    annihilate q j *ᵥ ψ = 0 ↔ ∀ T : Occ q, j ∈ T → ψ T = 0 := by
  constructor
  · intro h T hT
    have hS : (annihilate q j *ᵥ ψ) (T.erase j) = 0 := congrFun h (T.erase j)
    simp only [Matrix.mulVec, dotProduct] at hS
    rw [Finset.sum_eq_single T] at hS
    · dsimp only [annihilate] at hS
      rw [if_pos ⟨hT, rfl⟩] at hS
      exact (mul_eq_zero.mp hS).resolve_left (pow_ne_zero _ (by norm_num))
    · intro U _ hUT
      dsimp only [annihilate]
      split_ifs with hU
      · exfalso
        exact hUT (by rw [← Finset.insert_erase hU.1, ← hU.2, Finset.insert_erase hT])
      · exact zero_mul _
    · intro hTabs
      exact absurd (Finset.mem_univ T) hTabs
  · intro h
    ext S
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    dsimp only [annihilate]
    split_ifs with hT
    · rw [h T hT.1, mul_zero]
    · exact zero_mul _

/-- `EmptyBelow k ψ` iff every annihilation operator `c_j` with `j < k` kills `ψ`. -/
private lemma emptyBelow_iff_annihilate {q k : ℕ} (ψ : FockVec q) :
    EmptyBelow k ψ ↔ ∀ j : Orbital q, j.val < k → annihilate q j *ᵥ ψ = 0 := by
  simp only [EmptyBelow, annihilate_mulVec_eq_zero_iff]
  constructor
  · intro h j hj T hT
    exact h T ⟨j, hT, hj⟩
  · rintro h S ⟨j, hjS, hjk⟩
    exact h j hjk S hjS

/-- The quadratic form of `pinning q k` is the sum of squared norms of `c_j ψ` for `j < k`. -/
private lemma qf_pinning {q k : ℕ} (ψ : FockVec q) :
    qf (pinning q k) ψ =
      ∑ j : Orbital q, if j.val < k then sqNorm (annihilate q j *ᵥ ψ) else 0 := by
  rw [pinning, qf_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact qf_conjTranspose_mul (annihilate q j) ψ
  · simp [qf]

/-- The quadratic form of `pinning q k` is nonnegative. -/
private lemma qf_pinning_nonneg {q k : ℕ} (ψ : FockVec q) : 0 ≤ qf (pinning q k) ψ := by
  rw [qf_pinning]
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact sqNorm_nonneg _
  · exact le_rfl

/-- The quadratic form of `pinning q k` vanishes iff `EmptyBelow k ψ`. -/
private lemma qf_pinning_eq_zero_iff {q k : ℕ} (ψ : FockVec q) :
    qf (pinning q k) ψ = 0 ↔ EmptyBelow k ψ := by
  rw [qf_pinning, emptyBelow_iff_annihilate, Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h j hj
      have hterm := h j (Finset.mem_univ j)
      rw [if_pos hj] at hterm
      exact sqNorm_eq_zero_iff.mp hterm
    · intro h j _
      split_ifs with hj
      · exact sqNorm_eq_zero_iff.mpr (h j hj)
      · rfl
  · intro j _
    split_ifs
    · exact sqNorm_nonneg _
    · exact le_rfl

/-- `(H_q + pinning q k) ψ = 0` iff `H_q ψ = 0` and `EmptyBelow k ψ`. -/
private lemma hamiltonian_add_pinning_eq_zero_iff {q k : ℕ} (ψ : FockVec q) :
    (hamiltonian q + pinning q k) *ᵥ ψ = 0 ↔ hamiltonian q *ᵥ ψ = 0 ∧ EmptyBelow k ψ := by
  constructor
  · intro h
    have hqf : qf (hamiltonian q) ψ + qf (pinning q k) ψ = 0 := by
      rw [← qf_add, qf, h, dotProduct_zero, Complex.zero_re]
    have hH0 : 0 ≤ qf (hamiltonian q) ψ := qf_nonneg hamiltonian_posSemidef ψ
    have hP0 : 0 ≤ qf (pinning q k) ψ := qf_pinning_nonneg ψ
    exact ⟨(qf_hamiltonian_eq_zero_iff ψ).mp (by linarith),
      (qf_pinning_eq_zero_iff ψ).mp (by linarith)⟩
  · rintro ⟨hH, hE⟩
    rw [Matrix.add_mulVec, hH, zero_add, pinning, sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [← Matrix.mulVec_mulVec, (emptyBelow_iff_annihilate ψ).mp hE j hj, Matrix.mulVec_zero]
    · exact Matrix.zero_mulVec ψ

/-- Entrywise action of `pinDiag q 1`. -/
private lemma pinDiag_one_mulVec_apply {q : ℕ} (χ : FockVec q) (S : Occ q) :
    (pinDiag q 1 *ᵥ χ) S = ((∏ j ∈ S, (1 + (j.val : ℝ)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * χ S := by
  simp only [pinDiag, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single S]
  · rw [if_pos rfl]
  · intro T _ hTS
    rw [if_neg hTS.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- Every diagonal weight of `pinDiag q 1` is nonzero. -/
private lemma pinDiag_one_weight_ne_zero {q : ℕ} (S : Occ q) :
    ((∏ j ∈ S, (1 + (j.val : ℝ)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
  refine Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun j _ => ?_).ne'
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `pinDiag q 1 *ᵥ χ` has the same support as `χ`. -/
private lemma pinDiag_one_mulVec_ne_zero_iff {q : ℕ} (χ : FockVec q) (S : Occ q) :
    (pinDiag q 1 *ᵥ χ) S ≠ 0 ↔ χ S ≠ 0 := by
  rw [pinDiag_one_mulVec_apply, mul_ne_zero_iff]
  exact and_iff_right (pinDiag_one_weight_ne_zero S)

/-- Evaluating `shiftVec φ` on a shifted occupation set recovers `φ`. -/
private lemma shiftVec_map {q : ℕ} (φ : FockVec q) (T : Occ q) :
    shiftVec φ (T.map (Fin.succEmb (q + 1))) = φ T := by
  dsimp only [shiftVec]
  rw [Finset.sum_eq_single T]
  · rw [if_pos rfl]
  · intro U _ hUT
    rw [if_neg]
    intro h
    exact hUT (Finset.map_injective (Fin.succEmb (q + 1)) h.symm)
  · intro h
    exact absurd (Finset.mem_univ T) h

/-- Every occupation set in the support of `shiftVec φ` is a shifted set in the support of `φ`. -/
private lemma exists_of_shiftVec_ne_zero {q : ℕ} {φ : FockVec q} {S : Occ (q + 1)}
    (hS : shiftVec φ S ≠ 0) :
    ∃ T : Occ q, S = T.map (Fin.succEmb (q + 1)) ∧ φ T ≠ 0 := by
  dsimp only [shiftVec] at hS
  obtain ⟨T, _, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  split_ifs at hT with hEq
  · exact ⟨T, hEq, hT⟩
  · exact absurd rfl hT

/-- `shiftVec` commutes with scalar multiplication. -/
private lemma shiftVec_smul {q : ℕ} (c : ℂ) (φ : FockVec q) :
    shiftVec (c • φ) = c • shiftVec φ := by
  ext S
  simp only [shiftVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs <;> simp

/-- Shifting `T(1) χ` preserves non-vanishing. -/
private lemma shiftVec_pinDiag_ne_zero {q : ℕ} {χ : FockVec q} (hχ : χ ≠ 0) :
    shiftVec (pinDiag q 1 *ᵥ χ) ≠ 0 := by
  obtain ⟨T, hT⟩ := Function.ne_iff.mp hχ
  intro hzero
  have h1 : (pinDiag q 1 *ᵥ χ) T = 0 := by
    rw [← shiftVec_map (pinDiag q 1 *ᵥ χ) T, hzero, Pi.zero_apply]
  exact ((pinDiag_one_mulVec_ne_zero_iff χ T).mpr hT) h1

/-- `shiftVec (pinDiag q 1 *ᵥ χ)` lies in sector `N` iff `χ` lies in sector `N`. -/
private lemma inSector_shiftVec_pinDiag_iff {q N : ℕ} (χ : FockVec q) :
    InSector N (shiftVec (pinDiag q 1 *ᵥ χ)) ↔ InSector N χ := by
  constructor
  · intro h T hT
    by_contra hχT
    have hcard : (T.map (Fin.succEmb (q + 1))).card ≠ N := by simpa using hT
    have h0 := h (T.map (Fin.succEmb (q + 1))) hcard
    rw [shiftVec_map] at h0
    exact (pinDiag_one_mulVec_ne_zero_iff χ T).mpr hχT h0
  · intro h S hS
    by_contra hne
    obtain ⟨T, rfl, hT⟩ := exists_of_shiftVec_ne_zero hne
    have hcard : T.card ≠ N := by simpa using hS
    exact (pinDiag_one_mulVec_ne_zero_iff χ T).mp hT (h T hcard)

/-- `EmptyBelow (k + 1)` on `shiftVec (pinDiag q 1 *ᵥ χ)` is equivalent to `EmptyBelow k` on `χ`. -/
private lemma emptyBelow_shiftVec_pinDiag_iff {q k : ℕ} (χ : FockVec q) :
    EmptyBelow (k + 1) (shiftVec (pinDiag q 1 *ᵥ χ)) ↔ EmptyBelow k χ := by
  constructor
  · intro h T ⟨j, hjT, hjk⟩
    by_contra hχT
    have hmem : j.succ ∈ T.map (Fin.succEmb (q + 1)) :=
      Finset.mem_map.mpr ⟨j, hjT, rfl⟩
    have h0 := h (T.map (Fin.succEmb (q + 1))) ⟨j.succ, hmem, Nat.succ_lt_succ hjk⟩
    rw [shiftVec_map] at h0
    exact (pinDiag_one_mulVec_ne_zero_iff χ T).mpr hχT h0
  · intro h S ⟨i, hiS, hik⟩
    by_contra hne
    obtain ⟨T, rfl, hT⟩ := exists_of_shiftVec_ne_zero hne
    obtain ⟨j, hjT, rfl⟩ := Finset.mem_map.mp hiS
    have hval : (Fin.succEmb (q + 1) j).val = j.val + 1 := rfl
    have hjk : j.val < k := by omega
    exact (pinDiag_one_mulVec_ne_zero_iff χ T).mp hT (h T ⟨j, hjT, hjk⟩)

/-- Shifting every orbital in `T` by `1` increases the sum of orbital indices by `T.card`. -/
private lemma sum_val_map_succEmb {q : ℕ} (T : Occ q) :
    ∑ j ∈ T.map (Fin.succEmb (q + 1)), j.val = (∑ j ∈ T, j.val) + T.card := by
  rw [Finset.sum_map]
  have h : (fun j : Orbital q => (Fin.succEmb (q + 1) j).val) = fun j => j.val + 1 := rfl
  rw [h, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

/-- In sector `N`, `shiftVec (pinDiag q 1 *ᵥ χ)` has top weight at flux `q + 1` iff `χ` has top weight at flux `q`. -/
private lemma isTopWeight_shiftVec_pinDiag_iff {q N : ℕ} {χ : FockVec q} (hχN : InSector N χ) :
    IsTopWeight N (shiftVec (pinDiag q 1 *ᵥ χ)) ↔ IsTopWeight N χ := by
  constructor
  · intro h T hχT
    have hcard : T.card = N := by
      by_contra hne
      exact hχT (hχN T hne)
    have hne : shiftVec (pinDiag q 1 *ᵥ χ) (T.map (Fin.succEmb (q + 1))) ≠ 0 := by
      rw [shiftVec_map]
      exact (pinDiag_one_mulVec_ne_zero_iff χ T).mpr hχT
    have htop := h (T.map (Fin.succEmb (q + 1))) hne
    rw [sum_val_map_succEmb, hcard] at htop
    have hmul : 2 * (N * (q + 1)) = 2 * (N * q) + 2 * N := by ring
    omega
  · intro h S hS
    obtain ⟨T, rfl, hT⟩ := exists_of_shiftVec_ne_zero hS
    have hχT : χ T ≠ 0 := (pinDiag_one_mulVec_ne_zero_iff χ T).mp hT
    have hcard : T.card = N := by
      by_contra hne
      exact hχT (hχN T hne)
    have htop := h T hχT
    rw [sum_val_map_succEmb, hcard]
    have hmul : 2 * (N * (q + 1)) = 2 * (N * q) + 2 * N := by ring
    omega

/-- Scalar multiplication preserves `InSector N`. -/
private lemma inSector_smul {q N : ℕ} (c : ℂ) {ψ : FockVec q} (h : InSector N ψ) :
    InSector N (c • ψ) := fun S hS => by
  rw [Pi.smul_apply, h S hS, smul_zero]

/-- Scalar multiplication preserves `IsTopWeight N`. -/
private lemma isTopWeight_smul {q N : ℕ} (c : ℂ) {ψ : FockVec q} (h : IsTopWeight N ψ) :
    IsTopWeight N (c • ψ) := fun S hS =>
  h S fun h0 => hS (by rw [Pi.smul_apply, h0, smul_zero])

/-- Scalar multiplication preserves `EmptyBelow k`. -/
private lemma emptyBelow_smul {q k : ℕ} (c : ℂ) {ψ : FockVec q} (h : EmptyBelow k ψ) :
    EmptyBelow k (c • ψ) := fun S hS => by
  rw [Pi.smul_apply, h S hS, smul_zero]

/-- `EmptyBelow` is antitone in the cutoff `r`. -/
private lemma emptyBelow_mono {q r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {ψ : FockVec q}
    (h : EmptyBelow r₂ ψ) : EmptyBelow r₁ ψ :=
  fun S ⟨j, hjS, hj⟩ => h S ⟨j, hjS, lt_of_lt_of_le hj hr⟩

/-- Every Fock vector trivially satisfies `EmptyBelow 0`. -/
private lemma emptyBelow_zero {q : ℕ} (ψ : FockVec q) : EmptyBelow 0 ψ := by
  rintro S ⟨j, _, hj⟩
  omega

/-- Every zero mode in sector `N` at the Laughlin flux `3(N - 1)` has top weight. -/
private lemma isTopWeight_of_laughlinFlux {N : ℕ} {ψ : FockVec (laughlinFlux N)}
    (hN : InSector N ψ) (hH : hamiltonian (laughlinFlux N) *ᵥ ψ = 0) : IsTopWeight N ψ := by
  intro S hS
  have ⟨h1, h2⟩ := zeroMode_support hN hH S hS
  have hmul : 2 * (N * laughlinFlux N) = 3 * (N * (N - 1)) + 3 * (N * (N - 1)) := by
    unfold laughlinFlux
    ring
  omega

/-- In sector `N` at the Laughlin flux, every zero mode is a scalar multiple of the clean ground vector. -/
private lemma clean_gap_unique {N : ℕ} {Ω : FockVec (laughlinFlux N)}
    (hΩ1 : star Ω ⬝ᵥ Ω = 1) (hΩN : InSector N Ω) (hΩH : hamiltonian (laughlinFlux N) *ᵥ Ω = 0)
    (hgap : ∀ ψ : FockVec (laughlinFlux N), InSector N ψ → star Ω ⬝ᵥ ψ = 0 →
      1 / 25 * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (hamiltonian (laughlinFlux N) *ᵥ ψ)).re)
    {ψ : FockVec (laughlinFlux N)} (hψN : InSector N ψ)
    (hψH : hamiltonian (laughlinFlux N) *ᵥ ψ = 0) : ∃ c : ℂ, ψ = c • Ω := by
  let c : ℂ := star Ω ⬝ᵥ ψ
  let φ : FockVec (laughlinFlux N) := ψ - c • Ω
  have hφN : InSector N φ := fun S hS => by
    simp only [φ, Pi.sub_apply, Pi.smul_apply, hψN S hS, hΩN S hS, smul_zero, sub_self]
  have hφH : hamiltonian (laughlinFlux N) *ᵥ φ = 0 := by
    simp only [φ, Matrix.mulVec_sub, Matrix.mulVec_smul, hψH, hΩH, smul_zero, sub_self]
  have hφorth : star Ω ⬝ᵥ φ = 0 := by
    show star Ω ⬝ᵥ (ψ - c • Ω) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hΩ1, mul_one, sub_self]
  have hle := hgap φ hφN hφorth
  rw [hφH, dotProduct_zero, Complex.zero_re] at hle
  have hsq0 : sqNorm φ = 0 := by
    have hnn : 0 ≤ sqNorm φ := sqNorm_nonneg φ
    rw [sqNorm] at hnn ⊢
    linarith
  exact ⟨c, sub_eq_zero.mp (sqNorm_eq_zero_iff.mp hsq0)⟩

/-- Lifting a unique top-weight zero mode from `k` to `k + 1` quasiholes via `shiftVec ∘ pinDiag`. -/
private lemma topWeight_step {N k : ℕ} (hN1 : 1 ≤ N) {Ψ : FockVec (holeFlux N k)}
    (h1 : star Ψ ⬝ᵥ Ψ = 1) (hsec : InSector N Ψ) (hH : hamiltonian (holeFlux N k) *ᵥ Ψ = 0)
    (htop : IsTopWeight N Ψ) (hE : EmptyBelow k Ψ)
    (huniq : ∀ ψ : FockVec (holeFlux N k), InSector N ψ → IsTopWeight N ψ →
      hamiltonian (holeFlux N k) *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • Ψ) :
    ∃ Ψ' : FockVec (holeFlux N (k + 1)),
      star Ψ' ⬝ᵥ Ψ' = 1 ∧ InSector N Ψ' ∧ hamiltonian (holeFlux N (k + 1)) *ᵥ Ψ' = 0 ∧
      IsTopWeight N Ψ' ∧ EmptyBelow (k + 1) Ψ' ∧
      ∀ ψ : FockVec (holeFlux N (k + 1)), InSector N ψ → IsTopWeight N ψ →
        hamiltonian (holeFlux N (k + 1)) *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • Ψ' := by
  let Φ : FockVec (holeFlux N (k + 1)) := shiftVec (pinDiag (holeFlux N k) 1 *ᵥ Ψ)
  have hΦne : Φ ≠ 0 := shiftVec_pinDiag_ne_zero (ne_zero_of_unit h1)
  have hΦsec : InSector N Φ := (inSector_shiftVec_pinDiag_iff Ψ).mpr hsec
  have hΦH : hamiltonian (holeFlux N (k + 1)) *ᵥ Φ = 0 := hamiltonian_shiftVec hH
  have hΦtop : IsTopWeight N Φ := (isTopWeight_shiftVec_pinDiag_iff hsec).mpr htop
  have hΦE : EmptyBelow (k + 1) Φ := (emptyBelow_shiftVec_pinDiag_iff Ψ).mpr hE
  obtain ⟨a, ha, ha1⟩ := exists_unit_smul hΦne
  refine ⟨a • Φ, ha1, inSector_smul a hΦsec, ?_, isTopWeight_smul a hΦtop, emptyBelow_smul a hΦE, ?_⟩
  · rw [Matrix.mulVec_smul, hΦH, smul_zero]
  · intro ψ hψsec hψtop hψH
    have hψE : EmptyBelow (k + 1) ψ := zeroMode_emptyBelow (r := k + 1) hN1 rfl hψsec hψH hψtop
    obtain ⟨χ, hχH, hψeq⟩ := exists_shiftVec (q := holeFlux N k) hψH
      (emptyBelow_mono (Nat.succ_pos k) hψE)
    rw [hψeq] at hψsec hψtop
    have hχsec : InSector N χ := (inSector_shiftVec_pinDiag_iff χ).mp hψsec
    have hχtop : IsTopWeight N χ := (isTopWeight_shiftVec_pinDiag_iff hχsec).mp hψtop
    obtain ⟨c, hc⟩ := huniq χ hχsec hχtop hχH
    have h1eq : shiftVec (pinDiag (holeFlux N k) 1 *ᵥ χ) =
        c • shiftVec (pinDiag (holeFlux N k) 1 *ᵥ Ψ) := by
      rw [hc, Matrix.mulVec_smul, shiftVec_smul]
    have hψeq' : ψ = c • Φ := hψeq.trans h1eq
    have h2eq : c • Φ = (c * a⁻¹) • (a • Φ) := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    exact ⟨c * a⁻¹, hψeq'.trans h2eq⟩

/-- At flux `holeFlux N k`, there is a unit top-weight zero mode with `EmptyBelow k` spanning all top-weight zero modes in sector `N`. -/
private lemma exists_unique_topWeight {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ} (hN : NStar ≤ N) :
    ∀ k : ℕ, ∃ Ψ : FockVec (holeFlux N k),
      star Ψ ⬝ᵥ Ψ = 1 ∧ InSector N Ψ ∧ hamiltonian (holeFlux N k) *ᵥ Ψ = 0 ∧
      IsTopWeight N Ψ ∧ EmptyBelow k Ψ ∧
      ∀ ψ : FockVec (holeFlux N k), InSector N ψ → IsTopWeight N ψ →
        hamiltonian (holeFlux N k) *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • Ψ
  | 0 => by
      obtain ⟨Ω, hΩ1, hΩN, hΩH, hgap⟩ := hS.clean_gap N hN
      exact ⟨Ω, hΩ1, hΩN, hΩH, isTopWeight_of_laughlinFlux hΩN hΩH, emptyBelow_zero Ω,
        fun ψ hψN _ hψH => clean_gap_unique hΩ1 hΩN hΩH hgap hψN hψH⟩
  | k + 1 => by
      obtain ⟨Ψ, h1, hsec, hH, htop, hE, huniq⟩ := exists_unique_topWeight hS hN k
      have hN1 : 1 ≤ N := by
        have := hS.two_le_NStar
        omega
      exact topWeight_step hN1 h1 hsec hH htop hE huniq

/-- Every zero mode in sector `N` at flux `holeFlux N k` with `EmptyBelow k` has top weight. -/
private lemma isTopWeight_of_emptyBelow {N : ℕ} :
    ∀ (k : ℕ) {ψ : FockVec (holeFlux N k)},
      InSector N ψ → hamiltonian (holeFlux N k) *ᵥ ψ = 0 → EmptyBelow k ψ →
        IsTopWeight N ψ
  | 0, _, hN, hH, _ => isTopWeight_of_laughlinFlux hN hH
  | k + 1, ψ, hN, hH, hE => by
      have hE1 : EmptyBelow 1 ψ := emptyBelow_mono (Nat.succ_pos k) hE
      obtain ⟨χ, hχH, hψ⟩ := exists_shiftVec hH hE1
      rw [hψ] at hN hE ⊢
      have hχN : InSector N χ := (inSector_shiftVec_pinDiag_iff χ).mp hN
      have hχE : EmptyBelow k χ := (emptyBelow_shiftVec_pinDiag_iff χ).mp hE
      exact (isTopWeight_shiftVec_pinDiag_iff hχN).mpr (isTopWeight_of_emptyBelow k hχN hχH hχE)

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
  (hS : StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ} (hN : NStar ≤ N) (k : ℕ)
include hS hN

/-- The quasihole vector exists. -/
theorem exists_quasihole : ∃ Ψ, IsQuasihole N k Ψ := by
  obtain ⟨Ψ, h1, hsec, hH, _, hE, _⟩ := exists_unique_topWeight hS hN k
  exact ⟨Ψ, h1, hsec, (hamiltonian_add_pinning_eq_zero_iff Ψ).mpr ⟨hH, hE⟩⟩

/-- A quasihole vector is a zero mode of `H_q` with the largest total angular momentum, its first `k` orbitals
are empty, and all zero modes with `N` particles and this angular momentum are multiples of it. -/
theorem quasihole_zeroMode {Ψ : FockVec (holeFlux N k)} (h : IsQuasihole N k Ψ) :
    hamiltonian (holeFlux N k) *ᵥ Ψ = 0 ∧ IsTopWeight N Ψ ∧ EmptyBelow k Ψ ∧
      ∀ ψ : FockVec (holeFlux N k), InSector N ψ → IsTopWeight N ψ →
        hamiltonian (holeFlux N k) *ᵥ ψ = 0 → ∃ c : ℂ, ψ = c • Ψ := by
  rcases h with ⟨h1, hsec, hHP⟩
  have ⟨hH, hE⟩ := (hamiltonian_add_pinning_eq_zero_iff Ψ).mp hHP
  have htop : IsTopWeight N Ψ := isTopWeight_of_emptyBelow k hsec hH hE
  refine ⟨hH, htop, hE, ?_⟩
  obtain ⟨Ψ₀, _, _, _, _, _, huniq⟩ := exists_unique_topWeight hS hN k
  obtain ⟨a, ha⟩ := huniq Ψ hsec htop hH
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact ne_zero_of_unit h1 (by simpa using ha)
  intro ψ hψsec hψtop hψH
  obtain ⟨b, hb⟩ := huniq ψ hψsec hψtop hψH
  refine ⟨b * a⁻¹, ?_⟩
  rw [hb, ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]

/-- The quasihole vector is unique up to a phase. -/
theorem quasihole_unique {Ψ Ψ' : FockVec (holeFlux N k)} (h : IsQuasihole N k Ψ)
    (h' : IsQuasihole N k Ψ') : ∃ c : ℂ, ‖c‖ = 1 ∧ Ψ' = c • Ψ := by
  have ⟨_, _, _, huniq⟩ := quasihole_zeroMode hS hN k h
  have ⟨hH', htop', _, _⟩ := quasihole_zeroMode hS hN k h'
  obtain ⟨c, hc⟩ := huniq Ψ' h'.2.1 htop' hH'
  exact ⟨c, norm_eq_one_of_unit_smul h.1 h'.1 hc, hc⟩

/-- **One more quasihole:** the vector with `k + 1` quasiholes is the shift of `T(1)` of the vector with `k`
quasiholes. -/
theorem quasihole_succ {Ψ : FockVec (holeFlux N k)} {Ψ' : FockVec (holeFlux N (k + 1))}
    (h : IsQuasihole N k Ψ) (h' : IsQuasihole N (k + 1) Ψ') :
    ∃ c : ℂ, c ≠ 0 ∧ Ψ' = c • shiftVec (pinDiag (holeFlux N k) 1 *ᵥ Ψ) := by
  have ⟨hH, htop, _, _⟩ := quasihole_zeroMode hS hN k h
  have ⟨_, _, _, huniq'⟩ := quasihole_zeroMode hS hN (k + 1) h'
  let Φ : FockVec (holeFlux N (k + 1)) := shiftVec (pinDiag (holeFlux N k) 1 *ᵥ Ψ)
  have hΦne : Φ ≠ 0 := shiftVec_pinDiag_ne_zero (ne_zero_of_unit h.1)
  have hΦN : InSector N Φ := (inSector_shiftVec_pinDiag_iff Ψ).mpr h.2.1
  have hΦtop : IsTopWeight N Φ := (isTopWeight_shiftVec_pinDiag_iff h.2.1).mpr htop
  have hΦH : hamiltonian (holeFlux N (k + 1)) *ᵥ Φ = 0 := hamiltonian_shiftVec hH
  obtain ⟨a, ha⟩ := huniq' Φ hΦN hΦtop hΦH
  have ha_ne : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hΦne ha
  have hΨ'eq : Ψ' = a⁻¹ • Φ := by
    rw [ha, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
  exact ⟨a⁻¹, inv_ne_zero ha_ne, hΨ'eq⟩

end LaughlinFQHE.Plane
