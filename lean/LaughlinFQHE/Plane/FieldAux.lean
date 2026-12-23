/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-!
# Ordered products of fermion modes, and generation of the Fock matrices

The two algebraic tools for the sphere states: the action of a mode on an ordered product of
creation operators, and an induction principle for the matrices on the Fock space of the sphere.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Matrix

/-! ## 1. Ordered products -/

section Ordered

variable {ι 𝔅 : Type*} [LinearOrder ι]

/-- The product `d_{i₁} ... d_{iₙ}` over a finite set `i₁ < ... < iₙ`. -/
def orderedProd [Monoid 𝔅] (d : ι → 𝔅) (S : Finset ι) : 𝔅 := ((S.sort (· ≤ ·)).map d).prod

/-- The sign `(-1)^(number of elements of S below j)`. -/
def occSign (j : ι) (S : Finset ι) : ℂ := (-1 : ℂ) ^ (S.filter (fun i => i < j)).card

-- The empty product.
lemma orderedProd_empty [Monoid 𝔅] (d : ι → 𝔅) : orderedProd d ∅ = 1 := by
  simp [orderedProd]

-- The least element comes first.
lemma orderedProd_insert [Monoid 𝔅] (d : ι → 𝔅) {a : ι} {S : Finset ι} (h : ∀ b ∈ S, a < b) :
    orderedProd d (insert a S) = d a * orderedProd d S := by
  unfold orderedProd
  rw [Finset.sort_insert _ (fun b hb => (h b hb).le) (fun ha => lt_irrefl a (h a ha)),
    List.map_cons, List.prod_cons]

-- No sign if `j` is below all elements.
lemma occSign_of_le {j : ι} {S : Finset ι} (h : ∀ b ∈ S, j ≤ b) : occSign j S = 1 := by
  unfold occSign
  rw [Finset.filter_eq_empty_iff.mpr fun b hb => not_lt.mpr (h b hb), Finset.card_empty, pow_zero]

-- One more element below `j` flips the sign.
lemma occSign_insert {j a : ι} {S : Finset ι} (haj : a < j) (ha : a ∉ S) :
    occSign j (insert a S) = -occSign j S := by
  unfold occSign
  rw [Finset.filter_insert, ite_eq_left haj, Finset.card_insert_of_notMem
    (fun h => ha (Finset.mem_of_mem_filter a h)), pow_succ, mul_neg_one]

-- The element `j` itself does not count.
lemma occSign_insert_self (j : ι) (S : Finset ι) : occSign j (insert j S) = occSign j S := by
  unfold occSign
  rw [Finset.filter_insert, ite_eq_right (lt_irrefl j)]

-- A sign squares to one.
lemma occSign_mul_self (j : ι) (S : Finset ι) : occSign j S * occSign j S = 1 := by
  unfold occSign
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

-- A sign is real.
lemma star_occSign (j : ι) (S : Finset ι) : star (occSign j S) = occSign j S := by
  unfold occSign
  rw [star_pow, star_neg, star_one]

variable [Ring 𝔅] [Algebra ℂ 𝔅]

-- `d_j d_S = ± d_{S ∪ j}`, or `0` if `j ∈ S`.
lemma mul_orderedProd {d : ι → 𝔅} (anti : ∀ i j, d i * d j + d j * d i = 0) (j : ι)
    (S : Finset ι) :
    d j * orderedProd d S = if j ∈ S then 0 else occSign j S • orderedProd d (insert j S) := by
  have hsq : ∀ i, d i * d i = 0 := fun i => by
    have h := anti i i
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  induction S using Finset.induction_on_min with
  | empty =>
    rw [ite_eq_right (Finset.notMem_empty j), occSign_of_le (by simp), one_smul,
      orderedProd_insert d (by simp)]
  | insert a S haS ih =>
    have ha : a ∉ S := fun h => lt_irrefl a (haS a h)
    rcases lt_trichotomy j a with hj | rfl | hj
    · have hlt : ∀ b ∈ insert a S, j < b := fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hj
        · exact hj.trans (haS b hb)
      rw [ite_eq_right fun h => lt_irrefl j (hlt j h), occSign_of_le fun b hb => (hlt b hb).le,
        one_smul, orderedProd_insert d hlt]
    · rw [ite_eq_left (Finset.mem_insert_self _ _), orderedProd_insert d haS, ← mul_assoc,
        hsq, zero_mul]
    · rw [orderedProd_insert d haS, ← mul_assoc, eq_neg_of_add_eq_zero_left (anti j a), neg_mul,
        mul_assoc, ih]
      by_cases hjS : j ∈ S
      · rw [ite_eq_left hjS, ite_eq_left (Finset.mem_insert_of_mem hjS), mul_zero, neg_zero]
      · have hlt : ∀ b ∈ insert j S, a < b := fun b hb => by
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hj
          · exact haS b hb
        have hjS' : j ∉ insert a S := fun h => (Finset.mem_insert.mp h).elim hj.ne' hjS
        rw [ite_eq_right hjS, ite_eq_right hjS', occSign_insert hj ha, Finset.insert_comm,
          orderedProd_insert d hlt, mul_smul_comm, neg_smul]

-- `c_j d_S = ± d_{S \ j} ± d_S c_j`: the mode moves to the right end.
lemma annihilate_mul_orderedProd {c d : ι → 𝔅}
    (car : ∀ i j, c i * d j + d j * c i = if i = j then 1 else 0) (j : ι) (S : Finset ι) :
    c j * orderedProd d S = (if j ∈ S then occSign j S • orderedProd d (S.erase j) else 0) +
      (-1 : ℂ) ^ S.card • (orderedProd d S * c j) := by
  induction S using Finset.induction_on_min with
  | empty => simp [orderedProd_empty]
  | insert a S haS ih =>
    have ha : a ∉ S := fun h => lt_irrefl a (haS a h)
    rw [orderedProd_insert d haS, ← mul_assoc, eq_sub_of_add_eq (car j a), sub_mul, mul_assoc, ih,
      mul_add, mul_smul_comm, Finset.card_insert_of_notMem ha, pow_succ, mul_neg_one, neg_smul,
      mul_assoc]
    rcases eq_or_ne j a with rfl | hja
    · rw [ite_eq_left rfl, ite_eq_right ha, ite_eq_left (Finset.mem_insert_self _ _),
        Finset.erase_insert ha, occSign_of_le fun b hb => ?_]
      · rw [one_mul, one_smul, mul_zero, zero_add, sub_eq_add_neg]
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact le_rfl
        · exact (haS b hb).le
    · rw [ite_eq_right hja, zero_mul, zero_sub, neg_add]
      congr 1
      by_cases hjS : j ∈ S
      · have hlt : ∀ b ∈ S.erase j, a < b := fun b hb => haS b (Finset.mem_of_mem_erase hb)
        rw [ite_eq_left hjS, ite_eq_left (Finset.mem_insert_of_mem hjS),
          occSign_insert (haS j hjS) ha, Finset.erase_insert_of_ne hja.symm,
          orderedProd_insert d hlt, mul_smul_comm, neg_smul]
      · rw [ite_eq_right hjS, ite_eq_right fun h => (Finset.mem_insert.mp h).elim hja hjS,
          mul_zero, neg_zero]

end Ordered

/-! ## 2. The Fock matrices are generated by the `c_j` and their adjoints -/

section Fock

variable {q : ℕ}

-- The entries of `c_j`.
lemma annihilate_apply (j : Sphere.Orbital q) (S T : Sphere.Occ q) :
    Sphere.annihilate q j S T = if j ∈ T ∧ S = T.erase j then occSign j T else 0 := rfl

-- The entries of `c_j*`.
lemma annihilate_conjTranspose_apply (j : Sphere.Orbital q) (S T : Sphere.Occ q) :
    (Sphere.annihilate q j)ᴴ S T = if j ∉ T ∧ S = insert j T then occSign j T else 0 := by
  rw [Matrix.conjTranspose_apply, annihilate_apply, apply_ite star, star_occSign, star_zero]
  by_cases h : j ∈ S ∧ T = S.erase j
  · obtain ⟨hj, rfl⟩ := h
    rw [ite_eq_left ⟨hj, rfl⟩, ite_eq_left ⟨Finset.notMem_erase j S, (Finset.insert_erase hj).symm⟩,
      ← occSign_insert_self j (S.erase j), Finset.insert_erase hj]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨hj, rfl⟩
    exact h ⟨Finset.mem_insert_self j T, (Finset.erase_insert hj).symm⟩

-- A column of `c_j` against any family.
lemma sum_annihilate_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (j : Sphere.Orbital q)
    (T : Sphere.Occ q) (f : Sphere.Occ q → V) :
    ∑ S, Sphere.annihilate q j S T • f S =
      if j ∈ T then occSign j T • f (T.erase j) else 0 := by
  by_cases hj : j ∈ T
  · simp [annihilate_apply, hj, ite_smul]
  · simp [annihilate_apply, hj]

-- A column of `c_j*` against any family.
lemma sum_annihilate_conjTranspose_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (j : Sphere.Orbital q) (T : Sphere.Occ q) (f : Sphere.Occ q → V) :
    ∑ S, (Sphere.annihilate q j)ᴴ S T • f S =
      if j ∈ T then 0 else occSign j T • f (insert j T) := by
  simp only [annihilate_conjTranspose_apply]
  by_cases hj : j ∈ T
  · simp [hj]
  · simp [hj, ite_smul]

-- `c_j c_j*` is the projection onto the vectors with `e_j` empty.
private lemma annihilate_mul_conjTranspose (j : Sphere.Orbital q) :
    Sphere.annihilate q j * (Sphere.annihilate q j)ᴴ =
      Matrix.diagonal fun S : Sphere.Occ q => if j ∈ S then (0 : ℂ) else 1 := by
  ext S T
  have h := sum_annihilate_conjTranspose_smul j T fun R => Sphere.annihilate q j S R
  simp only [smul_eq_mul] at h
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun R _ => mul_comm _ _, h, Matrix.diagonal_apply]
  by_cases hj : j ∈ T
  · rw [ite_eq_left hj]
    by_cases hST : S = T
    · rw [ite_eq_left hST, hST, ite_eq_left hj]
    · rw [ite_eq_right hST]
  · rw [ite_eq_right hj, annihilate_apply, Finset.erase_insert hj, occSign_insert_self]
    by_cases hST : S = T
    · rw [ite_eq_left ⟨Finset.mem_insert_self j T, hST⟩, occSign_mul_self,
        ite_eq_left hST, hST, ite_eq_right hj]
    · rw [ite_eq_right fun h => hST h.2, mul_zero, ite_eq_right hST]

-- `c_j*` fills an orbital of the row index.
private lemma single_insert_left {j : Sphere.Orbital q} {S : Sphere.Occ q} (hj : j ∉ S)
    (R : Sphere.Occ q) : Matrix.single (insert j S) R (1 : ℂ) =
      occSign j S • ((Sphere.annihilate q j)ᴴ * Matrix.single S R 1) := by
  ext A B
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hB : R = B
  · subst hB
    rw [Matrix.mul_single_apply_same, annihilate_conjTranspose_apply, Matrix.single_apply, mul_one]
    by_cases hA : insert j S = A
    · rw [ite_eq_left ⟨hA, rfl⟩, ite_eq_left ⟨hj, hA.symm⟩, occSign_mul_self]
    · rw [ite_eq_right fun h => hA h.1, ite_eq_right fun h => hA h.2.symm, mul_zero]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hB), Matrix.single_apply,
      ite_eq_right fun h => hB h.2, mul_zero]

/-- A property of Fock matrices that holds for the unit, the `c_j` and the `c_j*`, and is stable
under sums, multiples and products, holds for every matrix. -/
theorem fockOp_induction {P : Sphere.FockOp q → Prop} (one : P 1)
    (add : ∀ M N, P M → P N → P (M + N)) (smul : ∀ (z : ℂ) M, P M → P (z • M))
    (mul : ∀ M N, P M → P N → P (M * N)) (ann : ∀ j, P (Sphere.annihilate q j))
    (cre : ∀ j, P (Sphere.annihilate q j)ᴴ) (M : Sphere.FockOp q) : P M := by
  -- the projection onto the vectors with the orbitals of `U` empty
  have h1 : ∀ U : Sphere.Occ q,
      P (Matrix.diagonal fun S : Sphere.Occ q => if Disjoint U S then (1 : ℂ) else 0) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simpa using one
    | insert j U hj ih =>
      have h := mul _ _ (mul _ _ (ann j) (cre j)) ih
      rw [annihilate_mul_conjTranspose, Matrix.diagonal_mul_diagonal] at h
      convert h using 3 with S
      by_cases hS : j ∈ S <;> simp [Finset.disjoint_insert_left, hS]
  -- the projection onto the vacuum
  have h2 : P (Matrix.single ∅ ∅ 1) := by
    convert h1 Finset.univ using 1
    ext S T
    rw [Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hST : S = T
    · subst hST
      by_cases hS : S = ∅
      · simp [hS]
      · have : ¬ Disjoint Finset.univ S := fun h => hS
          (Finset.eq_empty_of_forall_notMem fun x hx =>
            Finset.disjoint_left.mp h (Finset.mem_univ x) hx)
        rw [ite_eq_right fun h => hS h.1.symm, ite_eq_left rfl, ite_eq_right this]
    · rw [ite_eq_right fun h => hST (h.1.symm.trans h.2), ite_eq_right hST]
  have h3 : ∀ S R : Sphere.Occ q, P (Matrix.single ∅ R 1) → P (Matrix.single S R 1) := by
    intro S R h0
    induction S using Finset.induction_on with
    | empty => exact h0
    | insert j S hj ih =>
      rw [single_insert_left hj]
      exact smul _ _ (mul _ _ (cre j) ih)
  have h4 : ∀ T : Sphere.Occ q, P (Matrix.single ∅ T 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact h2
    | insert j T hj ih =>
      have h := congrArg Matrix.conjTranspose (single_insert_left hj ∅)
      rw [Matrix.conjTranspose_single, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_single, star_one] at h
      rw [h]
      exact smul _ _ (mul _ _ ih (ann j))
  have h5 : ∀ (S T : Sphere.Occ q) (z : ℂ), P (Matrix.single S T z) := by
    intro S T z
    have h := smul z _ (h3 S T (h4 T))
    rwa [Matrix.smul_single, smul_eq_mul, mul_one] at h
  have h0 : P 0 := by simpa using smul 0 _ one
  rw [Matrix.matrix_eq_sum_single M]
  exact Finset.sum_induction _ P add h0 fun S _ => Finset.sum_induction _ P add h0 fun T _ =>
    h5 S T _

end Fock

end LaughlinFQHE.Plane
