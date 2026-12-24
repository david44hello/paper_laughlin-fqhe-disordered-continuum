/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Plane.FieldAux

/-! # The finite CAR algebra: any `q + 1` fermion modes carry the Fock matrices -/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix
open LaughlinFQHE.Plane

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {q : ℕ}

-- The projection onto the vectors with the modes of `U` empty. An element that commutes with all
-- modes and fixes this projection is the unit.
private lemma exists_vacuum {c : Orbital q → 𝔅} (anti : ∀ i j, c i * c j + c j * c i = 0)
    (car : ∀ i j, c i * star (c j) + star (c j) * c i = if i = j then 1 else 0)
    (U : Finset (Orbital q)) :
    ∃ p : 𝔅, star p = p ∧ p * p = p ∧ (∀ j ∈ U, c j * p = 0) ∧ (∀ j ∉ U, c j * p = p * c j) ∧
      ∀ E : 𝔅, (∀ j, E * c j = c j * E) → (∀ j, E * star (c j) = star (c j) * E) →
        E * p = p → E = 1 := by
  induction U using Finset.induction_on with
  | empty => exact ⟨1, star_one _, one_mul 1, by simp, by simp, fun E _ _ h => by simpa using h⟩
  | insert j U hj ih =>
    obtain ⟨p, hs, hp, h0, h1, hE⟩ := ih
    have hcc : c j * c j = 0 := by
      have h := anti j j
      rw [← two_smul ℂ] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    have hcar : c j * star (c j) + star (c j) * c j = 1 := by simpa using car j j
    have hcp : c j * p = p * c j := h1 j hj
    have hdp : star (c j) * p = p * star (c j) := by
      have h := congrArg star hcp
      rw [star_mul, star_mul, hs] at h
      exact h.symm
    have hcdc : c j * star (c j) * c j = c j := by
      rw [eq_sub_of_add_eq hcar, sub_mul, one_mul, mul_assoc, hcc, mul_zero, sub_zero]
    have hnp : c j * star (c j) * p = p * (c j * star (c j)) := by
      rw [mul_assoc, hdp, ← mul_assoc, hcp, mul_assoc]
    refine ⟨p * (c j * star (c j)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [star_mul, star_mul, star_star, hs, hnp]
    · calc p * (c j * star (c j)) * (p * (c j * star (c j)))
          = p * (c j * star (c j) * p) * (c j * star (c j)) := by simp only [mul_assoc]
        _ = p * p * (c j * star (c j) * c j * star (c j)) := by rw [hnp]; simp only [mul_assoc]
        _ = p * (c j * star (c j)) := by rw [hp, hcdc]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [← mul_assoc, hcp, mul_assoc, ← mul_assoc (c i), hcc, zero_mul, mul_zero]
      · rw [← mul_assoc, h0 i hi, zero_mul]
    · intro i hi
      have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self i U)
      have h2 : c i * c j = -(c j * c i) := eq_neg_of_add_eq_zero_left (anti i j)
      have h3 : c i * star (c j) = -(star (c j) * c i) :=
        eq_neg_of_add_eq_zero_left (by rw [car i j, ite_eq_right hij])
      rw [← mul_assoc, h1 i fun h => hi (Finset.mem_insert_of_mem h), mul_assoc, mul_assoc,
        ← mul_assoc (c i), h2, neg_mul, mul_assoc (c j), h3]
      simp only [mul_neg, neg_neg, mul_assoc]
    · intro E hc hd h
      refine hE E hc hd ?_
      have h2 : E * p * (star (c j) * c j) = p * (star (c j) * c j) := by
        calc E * p * (star (c j) * c j)
            = E * (p * star (c j)) * (c j * star (c j) * c j) := by
              rw [hcdc]; simp only [mul_assoc]
          _ = E * star (c j) * (p * (c j * star (c j))) * c j := by
              rw [← hdp]; simp only [mul_assoc]
          _ = star (c j) * (E * (p * (c j * star (c j)))) * c j := by
              rw [hd]; simp only [mul_assoc]
          _ = star (c j) * p * (c j * star (c j) * c j) := by rw [h]; simp only [mul_assoc]
          _ = p * (star (c j) * c j) := by rw [hcdc, hdp, mul_assoc]
      calc E * p = E * p * (c j * star (c j) + star (c j) * c j) := by rw [hcar, mul_one]
        _ = p * (c j * star (c j) + star (c j) * c j) := by
            rw [mul_add, h2, mul_assoc, h, ← mul_add]
        _ = p := by rw [hcar, mul_one]

-- A family with `v_S* v_T = δ_{S,T} p` and `∑ v_S v_S* = 1` carries the matrix algebra.
private lemma exists_starAlgHom_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → 𝔅}
    {p : 𝔅} (hv : ∀ S T, star (v S) * v T = if S = T then p else 0) (hp : ∀ S, v S * p = v S)
    (h1 : ∑ S, v S * star (v S) = 1) :
    ∃ ρ : Matrix ι ι ℂ →⋆ₐ[ℂ] 𝔅, ∀ M, ρ M = ∑ S, ∑ T, M S T • (v S * star (v T)) := by
  have hone : ∑ S, ∑ T, (1 : Matrix ι ι ℂ) S T • (v S * star (v T)) = 1 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Matrix.one_apply, ite_smul]
  have hmul : ∀ M N : Matrix ι ι ℂ, ∑ S, ∑ T, (M * N) S T • (v S * star (v T)) =
      (∑ S, ∑ T, M S T • (v S * star (v T))) * ∑ S, ∑ T, N S T • (v S * star (v T)) := by
    intro M N
    have hE : ∀ S T S' T', v S * star (v T) * (v S' * star (v T')) =
        if T = S' then v S * star (v T') else 0 := by
      intro S T S' T'
      rw [mul_assoc, ← mul_assoc (star (v T)), hv]
      by_cases h : T = S'
      · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, hp]
      · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hE, smul_ite, smul_zero,
      Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    refine Finset.sum_congr rfl fun T' _ => ?_
    simp
  refine ⟨{
    toFun := fun M => ∑ S, ∑ T, M S T • (v S * star (v T))
    map_one' := hone
    map_mul' := hmul
    map_zero' := by simp
    map_add' := fun M N => by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    commutes' := fun z => by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← hone]
      simp only [Matrix.smul_apply, smul_assoc, Finset.smul_sum]
    map_star' := fun M => by
      simp only [star_sum, star_smul, star_mul, star_star, Matrix.star_apply]
      exact Finset.sum_comm }, fun M => rfl⟩

-- A mode on the vectors `c*_S p` over the vacuum `p`.
private lemma mode_mul {c : Orbital q → 𝔅}
    (car : ∀ i j, c i * star (c j) + star (c j) * c i = if i = j then 1 else 0) {p : 𝔅}
    (hc : ∀ j, c j * p = 0) (j : Orbital q) (S : Occ q) :
    c j * (orderedProd (fun i => star (c i)) S * p) =
      if j ∈ S then occSign j S • (orderedProd (fun i => star (c i)) (S.erase j) * p) else 0 := by
  rw [← mul_assoc, annihilate_mul_orderedProd (d := fun i => star (c i)) car j S, add_mul,
    smul_mul_assoc, mul_assoc _ (c j), hc, mul_zero, smul_zero, add_zero, ite_mul, zero_mul,
    smul_mul_assoc]

-- The vectors `c*_S p` are orthonormal over the vacuum projection `p`.
private lemma frame_gram {c : Orbital q → 𝔅}
    (car : ∀ i j, c i * star (c j) + star (c j) * c i = if i = j then 1 else 0) {p : 𝔅}
    (hs : star p = p) (hp : p * p = p) (hc : ∀ j, c j * p = 0) (T S : Occ q) :
    star (orderedProd (fun i => star (c i)) T * p) * (orderedProd (fun i => star (c i)) S * p) =
      if T = S then p else 0 := by
  induction T using Finset.induction_on_min generalizing S with
  | empty =>
    rw [orderedProd_empty, one_mul, hs]
    induction S using Finset.induction_on_min with
    | empty => rw [orderedProd_empty, one_mul, hp, ite_eq_left rfl]
    | insert a S haS _ =>
      have h := congrArg star (hc a)
      rw [star_mul, hs, star_zero] at h
      rw [orderedProd_insert _ haS, ite_eq_right (Finset.insert_ne_empty a S).symm, mul_assoc,
        ← mul_assoc, h, zero_mul]
  | insert a T haT ih =>
    have ha : a ∉ T := fun h => lt_irrefl a (haT a h)
    rw [orderedProd_insert _ haT, mul_assoc, star_mul, star_star, mul_assoc, mode_mul car hc]
    by_cases haS : a ∈ S
    · rw [ite_eq_left haS, mul_smul_comm, ih]
      by_cases hT : T = S.erase a
      · have hS : insert a T = S := by rw [hT, Finset.insert_erase haS]
        rw [ite_eq_left hT, ite_eq_left hS, ← hS, occSign_insert_self,
          occSign_of_le fun b hb => (haT b hb).le, one_smul]
      · rw [ite_eq_right hT, smul_zero, ite_eq_right]
        rintro rfl
        exact hT (Finset.erase_insert ha).symm
    · rw [ite_eq_right haS, mul_zero, ite_eq_right]
      rintro rfl
      exact haS (Finset.mem_insert_self a T)

-- The projections onto the vectors `c*_S p` add up to the unit.
private lemma frame_complete {c : Orbital q → 𝔅} (anti : ∀ i j, c i * c j + c j * c i = 0)
    (car : ∀ i j, c i * star (c j) + star (c j) * c i = if i = j then 1 else 0) {p : 𝔅}
    (hs : star p = p) (hp : p * p = p) (hc : ∀ j, c j * p = 0)
    (hE : ∀ E : 𝔅, (∀ j, E * c j = c j * E) → (∀ j, E * star (c j) = star (c j) * E) →
      E * p = p → E = 1) :
    ∑ S : Occ q, orderedProd (fun i => star (c i)) S * p *
      star (orderedProd (fun i => star (c i)) S * p) = 1 := by
  set v : Occ q → 𝔅 := fun S => orderedProd (fun i => star (c i)) S * p with hv
  have anti' : ∀ i j, star (c i) * star (c j) + star (c j) * star (c i) = 0 := fun i j => by
    rw [← star_mul, ← star_mul, ← star_add, anti, star_zero]
  have hann : ∀ j T, c j * v T = ∑ S, annihilate q j S T • v S := fun j T => by
    rw [sum_annihilate_smul]
    exact mode_mul car hc j T
  have hcre : ∀ j T, star (c j) * v T = ∑ S, (annihilate q j)ᴴ S T • v S := fun j T => by
    rw [sum_annihilate_conjTranspose_smul]
    simp only [hv]
    rw [← mul_assoc, mul_orderedProd (d := fun i => star (c i)) anti' j T, ite_mul, zero_mul,
      smul_mul_assoc]
  have hstar : star (∑ S, v S * star (v S)) = ∑ S, v S * star (v S) := by
    simp only [star_sum, star_mul, star_star]
  -- both sides are the double sum over the entries of `c_j*`
  have hcomm : ∀ j, (∑ S, v S * star (v S)) * star (c j) = star (c j) * ∑ S, v S * star (v S) := by
    intro j
    have h : ∀ S, v S * star (v S) * star (c j) =
        ∑ T, (annihilate q j)ᴴ S T • (v S * star (v T)) := fun S => by
      rw [mul_assoc, ← star_mul, hann, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [star_smul, mul_smul_comm, Matrix.conjTranspose_apply]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun S _ => h S, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mul_assoc, hcre, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => (smul_mul_assoc _ _ _).symm
  refine hE _ (fun j => ?_) hcomm ?_
  · have h := congrArg star (hcomm j)
    rw [star_mul, star_mul, hstar, star_star] at h
    exact h.symm
  · have h0 : v ∅ = p := by simp only [hv, orderedProd_empty, one_mul]
    have h : ∀ S, v S * star (v S) * p = if S = ∅ then p else 0 := fun S => by
      have h2 : star (v S) * v ∅ = if S = ∅ then p else 0 := frame_gram car hs hp hc S ∅
      rw [h0] at h2
      rw [mul_assoc, h2]
      by_cases hS : S = ∅
      · rw [ite_eq_left hS, hS, h0, hp]
      · rw [ite_eq_right hS, mul_zero]
    rw [Finset.sum_mul, Finset.sum_congr rfl fun S _ => h S]
    simp

/-- `q + 1` elements of a unital complex *-algebra with the canonical anticommutation relations are the
images of the Fock matrices `c_j` under a unital *-homomorphism. -/
theorem exists_carHom {𝔅 : Type*} [CStarAlgebra 𝔅] {q : ℕ} (c : Orbital q → 𝔅)
    (anti : ∀ i j, c i * c j + c j * c i = 0)
    (car : ∀ i j, c i * star (c j) + star (c j) * c i = if i = j then 1 else 0) :
    ∃ ρ : FockOp q →⋆ₐ[ℂ] 𝔅, ∀ j, ρ (annihilate q j) = c j := by
  obtain ⟨p, hs, hp, h0, -, hE⟩ := exists_vacuum anti car Finset.univ
  have hc : ∀ j, c j * p = 0 := fun j => h0 j (Finset.mem_univ j)
  have h1 := frame_complete anti car hs hp hc hE
  obtain ⟨ρ, hρ⟩ := exists_starAlgHom_of_frame (frame_gram car hs hp hc)
    (fun S => by rw [mul_assoc, hp]) h1
  refine ⟨ρ, fun j => ?_⟩
  rw [hρ, Finset.sum_comm]
  calc _ = ∑ T : Occ q, c j * (orderedProd (fun i => star (c i)) T * p *
        star (orderedProd (fun i => star (c i)) T * p)) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← mul_assoc, mode_mul car hc,
          ← sum_annihilate_smul j T fun S => orderedProd (fun i => star (c i)) S * p,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun S _ => (smul_mul_assoc _ _ _).symm
    _ = c j := by rw [← Finset.mul_sum, h1, mul_one]

end LaughlinFQHE.Sphere
