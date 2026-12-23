/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.PinRows

/-! # Exchange of the poles and the gap of the pinning path -/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate

/-! ## 1. Pole exchange on orbitals and occupation sets -/

/-- The reversed orbital `j ↦ q - j` exchanging the north and south poles. -/
private def revOrb (q : ℕ) (j : Orbital q) : Orbital q := ⟨q - j.val, by omega⟩

/-- Reversing an orbital twice returns the original orbital. -/
private lemma revOrb_invol (q : ℕ) (j : Orbital q) : revOrb q (revOrb q j) = j := by
  ext
  have hj := j.isLt
  dsimp only [revOrb]
  omega

/-- The pole-exchange map on orbitals is injective. -/
private lemma revOrb_injective (q : ℕ) : Function.Injective (revOrb q) :=
  Function.Involutive.injective (revOrb_invol q)

/-- The pole-exchange map on orbitals as an equivalence. -/
private def revOrbEquiv (q : ℕ) : Orbital q ≃ Orbital q :=
  ⟨revOrb q, revOrb q, revOrb_invol q, revOrb_invol q⟩

/-- Application of `revOrbEquiv` is `revOrb`. -/
private lemma revOrbEquiv_apply (q : ℕ) (j : Orbital q) : revOrbEquiv q j = revOrb q j := rfl

/-- The pole-exchange map on orbitals reverses the strict order. -/
private lemma revOrb_lt_revOrb (q : ℕ) (i j : Orbital q) :
    revOrb q j < revOrb q i ↔ i < j := by
  have hi := i.isLt
  have hj := j.isLt
  change (revOrb q j).val < (revOrb q i).val ↔ i.val < j.val
  dsimp only [revOrb]
  omega

/-- The pole-exchange map on occupation sets, sending `S` to `{q - j | j ∈ S}`. -/
private def revOcc (q : ℕ) (S : Occ q) : Occ q := S.map ⟨revOrb q, revOrb_injective q⟩

/-- Membership in the reversed occupation set. -/
private lemma mem_revOcc {q : ℕ} {S : Occ q} {j : Orbital q} :
    j ∈ revOcc q S ↔ revOrb q j ∈ S := by
  simp only [revOcc, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa only [revOrb_invol] using ha
  · intro h
    exact ⟨revOrb q j, h, revOrb_invol q j⟩

/-- Reversing an occupation set twice returns the original set. -/
private lemma revOcc_invol (q : ℕ) (S : Occ q) : revOcc q (revOcc q S) = S := by
  ext j
  simp only [mem_revOcc, revOrb_invol]

/-- Reversing an occupation set preserves its cardinality. -/
private lemma revOcc_card (q : ℕ) (S : Occ q) : (revOcc q S).card = S.card :=
  Finset.card_map _

/-- Reversing an occupation set commutes with erasing an orbital. -/
private lemma revOcc_erase (q : ℕ) (S : Occ q) (j : Orbital q) :
    revOcc q (S.erase j) = (revOcc q S).erase (revOrb q j) := by
  ext k
  simp only [mem_revOcc, Finset.mem_erase]
  exact and_congr_left'
    ⟨fun h hk => h (by rw [hk, revOrb_invol]), fun h hk => h (by rw [← hk, revOrb_invol])⟩

/-- Equivalence `S = revOcc q T ↔ T = revOcc q S`. -/
private lemma revOcc_eq_iff {q : ℕ} {S T : Occ q} : S = revOcc q T ↔ T = revOcc q S :=
  ⟨fun h => by rw [h, revOcc_invol], fun h => by rw [h, revOcc_invol]⟩

/-! ## 2. The pole-exchange unitary on Fock space -/

/-- The parity sign `(-1)^{n(n-1)/2}` of reversing a sequence of `n` fermions. -/
private def revSign (n : ℕ) : ℂ := (-1 : ℂ) ^ (n * (n - 1) / 2)

/-- The pole-exchange operator `R` on Fock space. -/
private def poleOp (q : ℕ) : FockOp q := fun S T =>
  if S = revOcc q T then revSign T.card else 0

/-- The reversal sign is self-conjugate. -/
private lemma star_revSign (n : ℕ) : star (revSign n) = revSign n := by
  simp [revSign]

/-- The reversal sign squares to one. -/
private lemma revSign_mul_self (n : ℕ) : revSign n * revSign n = 1 := by
  rw [revSign, ← mul_pow]
  simp

/-- The pole-exchange operator is Hermitian. -/
private lemma poleOp_conjTranspose (q : ℕ) : (poleOp q)ᴴ = poleOp q := by
  ext S T
  simp only [Matrix.conjTranspose_apply, poleOp]
  by_cases h : S = revOcc q T
  · have h' : T = revOcc q S := revOcc_eq_iff.mp h
    rw [if_pos h', if_pos h, star_revSign, h, revOcc_card]
  · have h' : T ≠ revOcc q S := mt revOcc_eq_iff.mpr h
    rw [if_neg h', if_neg h, star_zero]

/-- The pole-exchange operator squares to the identity. -/
private lemma poleOp_mul_self (q : ℕ) : poleOp q * poleOp q = 1 := by
  ext S U
  simp only [Matrix.mul_apply, Matrix.one_apply, poleOp]
  rw [Finset.sum_eq_single (revOcc q U)]
  · rw [revOcc_invol, revOcc_card, if_pos rfl]
    split_ifs
    · exact revSign_mul_self U.card
    · simp
  · intro T _ hT
    simp [hT]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `Rᴴ * R = 1` for the pole-exchange operator. -/
private lemma poleOp_conjTranspose_mul (q : ℕ) : (poleOp q)ᴴ * poleOp q = 1 := by
  rw [poleOp_conjTranspose, poleOp_mul_self]

/-- `R * Rᴴ = 1` for the pole-exchange operator. -/
private lemma poleOp_mul_conjTranspose (q : ℕ) : poleOp q * (poleOp q)ᴴ = 1 := by
  rw [poleOp_conjTranspose, poleOp_mul_self]

/-- Adding `m` to the triangular number `m(m-1)/2` yields `(m+1)m/2`. -/
private lemma triangular_succ (m : ℕ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => simp
  | succ k =>
    have h : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h, Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by omega)]

/-- For `j ∈ T`, orbitals below `j` and reversed orbitals below `revOrb q j` sum to `|T| - 1`. -/
private lemma card_filter_lt_add_rev {q : ℕ} {T : Occ q} {j : Orbital q} (hj : j ∈ T) :
    (T.filter (fun i => i < j)).card +
      ((revOcc q T).filter (fun i => i < revOrb q j)).card = T.card - 1 := by
  have hrev : (revOcc q T).filter (fun i => i < revOrb q j) =
      revOcc q (T.filter (fun i => j < i)) := by
    ext k
    simp only [Finset.mem_filter, mem_revOcc]
    have hk : k < revOrb q j ↔ j < revOrb q k := by
      rw [← revOrb_lt_revOrb, revOrb_invol]
    rw [hk]
  rw [hrev, revOcc_card]
  have hdisj : Disjoint (T.filter (fun i => i < j)) (T.filter (fun i => j < i)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    exact lt_asymm hi1.2 hi2.2
  have hunion : T.filter (fun i => i < j) ∪ T.filter (fun i => j < i) = T.erase j := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hi, hlt⟩ | ⟨hi, hgt⟩)
      · exact ⟨ne_of_lt hlt, hi⟩
      · exact ⟨ne_of_gt hgt, hi⟩
    · rintro ⟨hne, hi⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hi, hlt⟩
      · exact Or.inr ⟨hi, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hj]

/-- Sign matching for `poleOp q * annihilate q j = annihilate q (revOrb q j) * poleOp q`. -/
private lemma revSign_annihilate_eq {q : ℕ} {T : Occ q} {j : Orbital q} (hj : j ∈ T) :
    revSign (T.erase j).card * (-1 : ℂ) ^ (T.filter (fun i => i < j)).card =
      (-1 : ℂ) ^ ((revOcc q T).filter (fun i => i < revOrb q j)).card * revSign T.card := by
  set b := (T.filter (fun i => i < j)).card
  set a := ((revOcc q T).filter (fun i => i < revOrb q j)).card
  have hab : b + a = T.card - 1 := card_filter_lt_add_rev hj
  have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨j, hj⟩
  set m := T.card - 1
  have hcard : T.card = m + 1 := by omega
  have herase : (T.erase j).card = m := Finset.card_erase_of_mem hj
  rw [herase, hcard, revSign, revSign, ← pow_add, ← pow_add, Nat.add_sub_cancel, triangular_succ m]
  have hexp : a + (m * (m - 1) / 2 + m) = (m * (m - 1) / 2 + b) + 2 * a := by omega
  have heven : (-1 : ℂ) ^ (2 * a) = 1 := by
    rw [pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
  rw [hexp]
  symm
  rw [pow_add, heven, mul_one]

/-- The pole-exchange operator conjugates `c_j` to `c_{q - j}`. -/
private lemma poleOp_mul_annihilate (q : ℕ) (j : Orbital q) :
    poleOp q * annihilate q j = annihilate q (revOrb q j) * poleOp q := by
  ext S T
  simp only [Matrix.mul_apply, poleOp, annihilate]
  rw [Finset.sum_eq_single (T.erase j)]
  · rw [Finset.sum_eq_single (revOcc q T)]
    · by_cases hj : j ∈ T
      · by_cases hS : S = revOcc q (T.erase j)
        · rw [if_pos hS, if_pos ⟨hj, rfl⟩,
            if_pos ⟨mem_revOcc.mpr (by rwa [revOrb_invol]), by rwa [← revOcc_erase]⟩, if_pos rfl]
          exact revSign_annihilate_eq hj
        · simp [hj, hS, mem_revOcc, revOrb_invol, ← revOcc_erase]
      · simp [hj, mem_revOcc, revOrb_invol]
    · intro U _ hU; simp [hU]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro U _ hU; simp [hU]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The pole-exchange operator conjugates `c_j c_i` to `c_{q - j} c_{q - i}`. -/
private lemma poleOp_conj_annihilate_mul (q : ℕ) (i j : Orbital q) :
    poleOp q * (annihilate q j * annihilate q i) * (poleOp q)ᴴ =
      annihilate q (revOrb q j) * annihilate q (revOrb q i) := by
  calc poleOp q * (annihilate q j * annihilate q i) * (poleOp q)ᴴ
      = (poleOp q * annihilate q j) * annihilate q i * (poleOp q)ᴴ := by simp only [Matrix.mul_assoc]
    _ = annihilate q (revOrb q j) * (poleOp q * annihilate q i) * (poleOp q)ᴴ := by
        rw [poleOp_mul_annihilate]; simp only [Matrix.mul_assoc]
    _ = annihilate q (revOrb q j) * annihilate q (revOrb q i) * (poleOp q * (poleOp q)ᴴ) := by
        rw [poleOp_mul_annihilate]; simp only [Matrix.mul_assoc]
    _ = annihilate q (revOrb q j) * annihilate q (revOrb q i) := by
        rw [poleOp_mul_conjTranspose, Matrix.mul_one]

/-- Annihilation operators anticommute: `c_i c_j = - c_j c_i` for `i < j`. -/
private lemma annihilate_anticomm {q : ℕ} {i j : Orbital q} (hij : i < j) :
    annihilate q i * annihilate q j = -(annihilate q j * annihilate q i) := by
  ext S T
  simp only [Matrix.mul_apply, Matrix.neg_apply, annihilate]
  rw [Finset.sum_eq_single (T.erase j)]
  · rw [Finset.sum_eq_single (T.erase i)]
    · by_cases hj : j ∈ T
      · by_cases hi : i ∈ T
        · have hne : i ≠ j := ne_of_lt hij
          have hi' : i ∈ T.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
          have hj' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
          have hcomm : (T.erase j).erase i = (T.erase i).erase j := by
            ext k; simp only [Finset.mem_erase]; tauto
          by_cases hS : S = (T.erase j).erase i
          · rw [if_pos ⟨hi', hS⟩, if_pos ⟨hj, rfl⟩, if_pos ⟨hj', hS.trans hcomm⟩, if_pos ⟨hi, rfl⟩]
            have hf1 : (T.erase j).filter (fun k => k < i) = T.filter (fun k => k < i) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, hk⟩, hlt⟩ => ⟨hk, hlt⟩,
                fun ⟨hk, hlt⟩ => ⟨⟨ne_of_lt (lt_trans hlt hij), hk⟩, hlt⟩⟩
            have hf2 : (T.erase i).filter (fun k => k < j) = (T.filter (fun k => k < j)).erase i := by
              ext k; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            have him : i ∈ T.filter (fun k => k < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
            have hpos : 1 ≤ (T.filter (fun k => k < j)).card := Finset.one_le_card.mpr ⟨i, him⟩
            have hcard : (T.filter (fun k => k < j)).card =
                ((T.erase i).filter (fun k => k < j)).card + 1 := by
              rw [hf2, Finset.card_erase_of_mem him]; omega
            rw [hf1, hcard, pow_succ]
            ring
          · have hS' : S ≠ (T.erase i).erase j := by rwa [← hcomm]
            simp [hS, hS']
        · have hi' : i ∉ T.erase j := fun h => hi (Finset.mem_erase.mp h).2
          simp [hi, hi']
      · have hj' : j ∉ T.erase i := fun h => hj (Finset.mem_erase.mp h).2
        simp [hj, hj']
    · intro U _ hU; simp [hU]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro U _ hU; simp [hU]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 3. Symmetry of the pair coefficients, weights, and rows -/

/-- `pairCoeff q (2q - 2 - p) (q - j) (q - i) = pairCoeff q p i j` for `p ≤ 2q - 2`. -/
private lemma pairCoeff_rev {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) (i j : Orbital q) :
    pairCoeff q (2 * q - 2 - p) (revOrb q j) (revOrb q i) = pairCoeff q p i j := by
  have hi : i.val ≤ q := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val ≤ q := Nat.lt_succ_iff.mp j.isLt
  have hcond : (revOrb q j).val + (revOrb q i).val = 2 * q - 2 - p + 1 ↔ i.val + j.val = p + 1 := by
    dsimp only [revOrb]; omega
  unfold pairCoeff
  by_cases h : i.val + j.val = p + 1
  · rw [if_pos (hcond.mpr h), if_pos h]
    have hdiff : ((revOrb q i).val : ℝ) - ((revOrb q j).val : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
      dsimp only [revOrb]; rw [Nat.cast_sub hi, Nat.cast_sub hj]; ring
    have hp1 : 2 * q - 2 - p + 1 = 2 * q - (p + 1) := by omega
    have hpreal : ((2 * q - 2 - p : ℕ) : ℝ) + 1 = 2 * (q : ℝ) - ((p : ℝ) + 1) := by
      have hle : p + 2 ≤ 2 * q := by omega
      rw [show 2 * q - 2 - p = 2 * q - (p + 2) by omega, Nat.cast_sub hle]
      push_cast; ring
    have hchoose_p : (2 * q).choose (2 * q - 2 - p + 1) = (2 * q).choose (p + 1) := by
      rw [hp1, Nat.choose_symm (by omega)]
    have hchoose_i : q.choose (revOrb q i).val = q.choose i.val := by
      dsimp only [revOrb]; exact Nat.choose_symm hi
    have hchoose_j : q.choose (revOrb q j).val = q.choose j.val := by
      dsimp only [revOrb]; exact Nat.choose_symm hj
    have hdenom : (2 * (q : ℝ) - ((p : ℝ) + 1)) * (2 * (q : ℝ) - (2 * (q : ℝ) - ((p : ℝ) + 1))) =
        ((p : ℝ) + 1) * (2 * (q : ℝ) - ((p : ℝ) + 1)) := by ring
    rw [hdiff, hchoose_i, hchoose_j, hchoose_p, hpreal, hdenom,
      mul_comm (q.choose j.val : ℝ) (q.choose i.val : ℝ)]
  · rw [if_neg (mt hcond.mp h), if_neg h]

/-- The pinning weight at the reversed orbital `q - j` is `½ log((1 + j) / (q + 1))`. -/
private lemma pinWeight_rev (q : ℕ) (j : Orbital q) :
    pinWeight (q + 1) (revOrb q j).val =
      1 / 2 * Real.log ((1 + (j.val : ℝ)) / ((q : ℝ) + 1)) := by
  have hj : j.val ≤ q := Nat.lt_succ_iff.mp j.isLt
  simp only [pinWeight, revOrb]
  rw [Nat.cast_sub hj]
  push_cast
  have hnum : (q : ℝ) + 1 - ((q : ℝ) - (j.val : ℝ)) = 1 + (j.val : ℝ) := by ring
  rw [hnum]

/-- Exponential of `t` times the sum of reversed pinning weights. -/
private lemma exp_pinWeight_rev (q : ℕ) (t : ℝ) (i j : Orbital q) :
    Real.exp (t * (pinWeight (q + 1) (revOrb q j).val + pinWeight (q + 1) (revOrb q i).val)) =
      ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (t / 2) * ((q : ℝ) + 1) ^ (-t) := by
  have hi : (0 : ℝ) < 1 + (i.val : ℝ) := by positivity
  have hj : (0 : ℝ) < 1 + (j.val : ℝ) := by positivity
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [pinWeight_rev, pinWeight_rev,
    Real.log_div hj.ne' hq.ne', Real.log_div hi.ne' hq.ne',
    Real.rpow_def_of_pos (mul_pos hi hj), Real.rpow_def_of_pos hq,
    ← Real.exp_add, Real.log_mul hi.ne' hj.ne']
  congr 1
  ring

/-- `northNormSq` is nonnegative. -/
private lemma northNormSq_nonneg (q : ℕ) (s : ℝ) (p : ℕ) : 0 ≤ northNormSq q s p := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  · exact le_rfl

/-- Reindexing a double sum over orbitals via `(a, b) ↦ (q - j, q - i)`. -/
private lemma sum_orbital_rev {q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Orbital q → Orbital q → M) :
    ∑ a : Orbital q, ∑ b : Orbital q, f a b =
      ∑ i : Orbital q, ∑ j : Orbital q, f (revOrb q j) (revOrb q i) := by
  conv_lhs =>
    rw [Finset.sum_comm, ← (revOrbEquiv q).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    rw [← (revOrbEquiv q).sum_comp]
  rfl

/-- Unfolding `pinNormSq (q + 1)` with `Orbital q` indices. -/
private lemma pinNormSq_succ_eq (q : ℕ) (s : ℝ) (p : ℕ) :
    pinNormSq (q + 1) s p = ∑ a : Orbital q, ∑ b : Orbital q, if a < b then
      (pairCoeff q p a b) ^ 2 *
        Real.exp (-2 * s * (pinWeight (q + 1) a.val + pinWeight (q + 1) b.val)) else 0 := rfl

/-- Unfolding `pinAnnihilate (q + 1)` with `Orbital q` indices. -/
private lemma pinAnnihilate_succ_eq (q : ℕ) (s : ℝ) (p : ℕ) :
    pinAnnihilate (q + 1) s p = ∑ a : Orbital q, ∑ b : Orbital q, if a < b then
      ((pairCoeff q p a b * Real.exp (-s * (pinWeight (q + 1) a.val + pinWeight (q + 1) b.val)) /
        Real.sqrt (pinNormSq (q + 1) s p) : ℝ) : ℂ) •
          (annihilate q b * annihilate q a) else 0 := rfl

/-- The pinning norm squared at channel `2q - 2 - p` equals `(q + 1)^{2s}` times `northNormSq`. -/
private lemma pinNormSq_rev {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) (s : ℝ) :
    pinNormSq (q + 1) s (2 * q - 2 - p) = (((q : ℝ) + 1) ^ s) ^ 2 * northNormSq q s p := by
  rw [pinNormSq_succ_eq, sum_orbital_rev, northNormSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [revOrb_lt_revOrb]
  split_ifs
  · rw [pairCoeff_rev hq hp, exp_pinWeight_rev]
    have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hpow : ((q : ℝ) + 1) ^ (-(-2 * s)) = (((q : ℝ) + 1) ^ s) ^ 2 := by
      rw [Real.rpow_def_of_pos hqpos, Real.rpow_def_of_pos hqpos, sq, ← Real.exp_add]
      congr 1; ring
    have hdiv : (-2 * s) / 2 = -s := by ring
    rw [hpow, hdiv]
    ring
  · simp

/-- Square root of the pinning norm squared at channel `2q - 2 - p`. -/
private lemma sqrt_pinNormSq_rev {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) (s : ℝ) :
    Real.sqrt (pinNormSq (q + 1) s (2 * q - 2 - p)) =
      ((q : ℝ) + 1) ^ s * Real.sqrt (northNormSq q s p) := by
  have hpos : 0 ≤ ((q : ℝ) + 1) ^ s := Real.rpow_nonneg (by positivity) _
  rw [pinNormSq_rev hq hp s, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]

/-- The normalized pinning coefficient at channel `2q - 2 - p` and `(q - j, q - i)` matches `northRow`. -/
private lemma pinCoeff_rev {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) (s : ℝ)
    (i j : Orbital q) :
    pairCoeff q (2 * q - 2 - p) (revOrb q j) (revOrb q i) *
        Real.exp (-s * (pinWeight (q + 1) (revOrb q j).val + pinWeight (q + 1) (revOrb q i).val)) /
        Real.sqrt (pinNormSq (q + 1) s (2 * q - 2 - p)) =
      (Real.sqrt (northNormSq q s p))⁻¹ *
        (pairCoeff q p i j * ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2))) := by
  have hqpos : (0 : ℝ) < ((q : ℝ) + 1) ^ s := Real.rpow_pos_of_pos (by positivity) _
  have hdiv : (-s) / 2 = -(s / 2) := by ring
  rw [pairCoeff_rev hq hp, exp_pinWeight_rev, sqrt_pinNormSq_rev hq hp, neg_neg, hdiv]
  rw [show pairCoeff q p i j *
        (((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2)) * ((q : ℝ) + 1) ^ s) =
      (pairCoeff q p i j * ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2))) *
        ((q : ℝ) + 1) ^ s by ring]
  rw [mul_comm (((q : ℝ) + 1) ^ s), mul_div_mul_right _ _ hqpos.ne', div_eq_inv_mul]

/-- The pole-exchange operator conjugates `northRow` to `-√(northNormSq) • pinAnnihilate` at `2q - 2 - p`. -/
private lemma pinAnnihilate_rev {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) (s : ℝ) :
    pinAnnihilate (q + 1) s (2 * q - 2 - p) =
      (-(((Real.sqrt (northNormSq q s p))⁻¹ : ℝ) : ℂ)) •
        (poleOp q * northRow q s p * (poleOp q)ᴴ) := by
  rw [pinAnnihilate_succ_eq, sum_orbital_rev, northRow]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [revOrb_lt_revOrb]
  split_ifs with hij
  · have hop : annihilate q (revOrb q i) * annihilate q (revOrb q j) =
        -(poleOp q * (annihilate q j * annihilate q i) * (poleOp q)ᴴ) := by
      rw [poleOp_conj_annihilate_mul]
      have hlt : revOrb q j < revOrb q i := (revOrb_lt_revOrb q i j).mpr hij
      rw [annihilate_anticomm hlt, neg_neg]
    rw [pinCoeff_rev hq hp s i j, hop, Complex.ofReal_mul]
    simp only [mul_smul_comm, smul_mul_assoc, smul_neg, neg_mul, neg_smul, smul_smul]
  · simp

/-- Conjugating the normalized `northRow` square by `poleOp` yields the reflected `pinAnnihilate` square. -/
private lemma poleOp_conj_northRow_sq {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) (s : ℝ) :
    poleOp q * ((((northNormSq q s p)⁻¹ : ℝ) : ℂ) • ((northRow q s p)ᴴ * northRow q s p)) *
        (poleOp q)ᴴ =
      (pinAnnihilate (q + 1) s (2 * q - 2 - p))ᴴ * pinAnnihilate (q + 1) s (2 * q - 2 - p) := by
  rw [pinAnnihilate_rev hq hp s]
  set r : ℝ := (Real.sqrt (northNormSq q s p))⁻¹
  set B : FockOp q := poleOp q * northRow q s p * (poleOp q)ᴴ
  have hstar : star (-(r : ℂ)) = -(r : ℂ) := by simp
  have hr2 : r * r = (northNormSq q s p)⁻¹ := by
    simp only [r, ← mul_inv, Real.mul_self_sqrt (northNormSq_nonneg q s p)]
  have hBB : Bᴴ * B = poleOp q * ((northRow q s p)ᴴ * northRow q s p) * (poleOp q)ᴴ := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (poleOp q)ᴴ (poleOp q), poleOp_conjTranspose_mul, Matrix.one_mul]
  simp only [Matrix.conjTranspose_smul, hstar, smul_mul_assoc, mul_smul_comm, smul_smul, hBB]
  congr 1
  rw [neg_mul_neg, ← Complex.ofReal_mul, hr2]

/-- The exchange `e_j ↦ e_{q-j}` of the poles is a unitary operator that maps the normalized rows with the
zero at the north pole to the rows of [OAI26b, (4.4)] at flux `q + 1`. -/
theorem exists_pole_exchange {q : ℕ} (hq : 1 ≤ q) (s : ℝ) : ∃ R : FockOp q, Rᴴ * R = 1 ∧ R * Rᴴ = 1 ∧
    R * (∑ p ∈ Finset.range (2 * q - 1), (((northNormSq q s p)⁻¹ : ℝ) : ℂ) •
      ((northRow q s p)ᴴ * northRow q s p)) * Rᴴ = (pinHamiltonian (q + 1) s : FockOp q) := by
  refine ⟨poleOp q, poleOp_conjTranspose_mul q, poleOp_mul_conjTranspose q, ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  have hcongr : ∑ p ∈ Finset.range (2 * q - 1),
      poleOp q * ((((northNormSq q s p)⁻¹ : ℝ) : ℂ) • ((northRow q s p)ᴴ * northRow q s p)) *
        (poleOp q)ᴴ =
      ∑ p ∈ Finset.range (2 * q - 1),
        (pinAnnihilate (q + 1) s (2 * q - 1 - 1 - p))ᴴ *
          pinAnnihilate (q + 1) s (2 * q - 1 - 1 - p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p ≤ 2 * q - 2 := by
      have := Finset.mem_range.mp hp
      omega
    have hsub : 2 * q - 1 - 1 - p = 2 * q - 2 - p := by omega
    rw [hsub]
    exact poleOp_conj_northRow_sq hq hp' s
  rw [hcongr]
  unfold pinHamiltonian
  exact Finset.sum_range_reflect
    (fun p => (pinAnnihilate (q + 1) s p)ᴴ * pinAnnihilate (q + 1) s p) (2 * q - 1)

/-! ## 4. Quadratic forms, kernels, and the gap of the pinning path -/

/-- `star (A *ᵥ v) = star v ᵥ* Aᴴ`. -/
private lemma star_mulVec_eq_vecMul_conjTranspose {q : ℕ} (A : FockOp q) (v : FockVec q) :
    star (A *ᵥ v) = star v ᵥ* Aᴴ := by
  ext S
  simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul]

/-- Adjoint identity `⟨u, Aᴴ v⟩ = ⟨A u, v⟩`. -/
private lemma dotProduct_conjTranspose_mulVec {q : ℕ} (A : FockOp q) (u v : FockVec q) :
    star u ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, star_mulVec_eq_vecMul_conjTranspose]

/-- `⟨v, Aᴴ A v⟩ = ⟨A v, A v⟩`. -/
private lemma dotProduct_conjTranspose_mul_mulVec {q : ℕ} (A : FockOp q) (v : FockVec q) :
    star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]

/-- Matrix-vector multiplication distributes over finite sums of operators. -/
private lemma sum_mulVec {q : ℕ} {ι : Type*} (t : Finset ι) (M : ι → FockOp q) (v : FockVec q) :
    (∑ i ∈ t, M i) *ᵥ v = ∑ i ∈ t, M i *ᵥ v := by
  induction t using Finset.cons_induction with
  | empty => simp [Matrix.zero_mulVec]
  | cons a s ha ih => simp only [Finset.sum_cons, Matrix.add_mulVec, ih]

/-- Scalar multiplication pulls out of matrix-vector multiplication. -/
private lemma smul_mulVec_eq {q : ℕ} (c : ℂ) (M : FockOp q) (v : FockVec q) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext S
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- The real quadratic form is additive over finite sums of operators. -/
private lemma qf_sum {q : ℕ} {ι : Type*} (t : Finset ι) (M : ι → FockOp q) (v : FockVec q) :
    qf (∑ i ∈ t, M i) v = ∑ i ∈ t, qf (M i) v := by
  induction t using Finset.cons_induction with
  | empty => simp [qf, Matrix.zero_mulVec]
  | cons a s ha ih => simp only [Finset.sum_cons, qf_add, ih]

/-- The real quadratic form of `Aᴴ * A` is `‖A v‖²`. -/
private lemma qf_conjTranspose_mul {q : ℕ} (A : FockOp q) (v : FockVec q) :
    qf (Aᴴ * A) v = sqNorm (A *ᵥ v) := by
  simp only [qf, sqNorm, dotProduct_conjTranspose_mul_mulVec]

/-- The real quadratic form of a weighted sum of squares `∑ w_i A_iᴴ A_i`. -/
private lemma qf_sum_sq {q : ℕ} {ι : Type*} (t : Finset ι) (w : ι → ℝ) (A : ι → FockOp q)
    (v : FockVec q) :
    qf (∑ i ∈ t, (w i : ℂ) • ((A i)ᴴ * A i)) v = ∑ i ∈ t, w i * sqNorm (A i *ᵥ v) := by
  rw [qf_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qf_smul, qf_conjTranspose_mul]

/-- A vector lies in the kernel of `∑ w_i A_iᴴ A_i` (with `w_i > 0`) iff every `A_i` annihilates it. -/
private lemma sum_sq_mulVec_eq_zero_iff {q : ℕ} {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (A : ι → FockOp q) (hw : ∀ i ∈ t, 0 < w i) (χ : FockVec q) :
    (∑ i ∈ t, (w i : ℂ) • ((A i)ᴴ * A i)) *ᵥ χ = 0 ↔ ∀ i ∈ t, A i *ᵥ χ = 0 := by
  constructor
  · intro h
    have hqf : ∑ i ∈ t, w i * sqNorm (A i *ᵥ χ) = 0 := by
      rw [← qf_sum_sq, qf, h]
      simp
    have hnonneg : ∀ i ∈ t, 0 ≤ w i * sqNorm (A i *ᵥ χ) :=
      fun i hi => mul_nonneg (hw i hi).le (sqNorm_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hqf
    intro i hi
    have hzero : sqNorm (A i *ᵥ χ) = 0 :=
      (mul_eq_zero.mp (hall i hi)).resolve_left (hw i hi).ne'
    by_contra hne
    exact (sqNorm_pos hne).ne' hzero
  · intro h
    rw [sum_mulVec]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [smul_mulVec_eq, ← Matrix.mulVec_mulVec, h i hi, Matrix.mulVec_zero, smul_zero]

/-- A unitary operator preserves `‖ψ‖²`. -/
private lemma sqNorm_unitary_mulVec {q : ℕ} {R : FockOp q} (hR1 : Rᴴ * R = 1) (ψ : FockVec q) :
    sqNorm (R *ᵥ ψ) = sqNorm ψ := by
  simp only [sqNorm, ← dotProduct_conjTranspose_mul_mulVec, hR1, Matrix.one_mulVec]

/-- Unitary conjugation `R Q Rᴴ` has the same quadratic form at `R ψ` as `Q` at `ψ`. -/
private lemma qf_unitary_conj {q : ℕ} {R : FockOp q} (hR1 : Rᴴ * R = 1) (Q : FockOp q)
    (ψ : FockVec q) :
    qf (R * Q * Rᴴ) (R *ᵥ ψ) = qf Q ψ := by
  simp only [qf]
  have h1 : (R * Q * Rᴴ) *ᵥ (R *ᵥ ψ) = R *ᵥ (Q *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (R * Q), hR1, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [h1, ← dotProduct_conjTranspose_mulVec, Matrix.mulVec_mulVec, hR1, Matrix.one_mulVec]

/-- If `(R Q Rᴴ) χ' = 0` and `Rᴴ R = 1`, then `Q (Rᴴ χ') = 0`. -/
private lemma unitary_conj_kernel {q : ℕ} {R Q : FockOp q} (hR1 : Rᴴ * R = 1) {χ' : FockVec q}
    (hχ' : (R * Q * Rᴴ) *ᵥ χ' = 0) : Q *ᵥ (Rᴴ *ᵥ χ') = 0 := by
  have h1 : Rᴴ *ᵥ ((R * Q * Rᴴ) *ᵥ χ') = Q *ᵥ (Rᴴ *ᵥ χ') := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR1, Matrix.one_mul,
      ← Matrix.mulVec_mulVec]
  rw [← h1, hχ', Matrix.mulVec_zero]

/-- **The gap of the pinning path** with the zero at the north pole. -/
theorem pathHam_gap {qPin : ℕ} {gammaPin : ℝ} (hP : PinningInput qPin gammaPin) {q : ℕ} (hq : 1 ≤ q)
    (hqP : qPin ≤ q + 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ψ : FockVec q)
    (hψ : ∀ χ : FockVec q, pathHam q s *ᵥ χ = 0 → star χ ⬝ᵥ ψ = 0) :
    gammaPin / 5 * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (pathHam q s *ᵥ ψ)).re := by
  obtain ⟨κ, hκ, hH⟩ := pathHam_eq_sum hq hs
  set Q : FockOp q := ∑ p ∈ Finset.range (2 * q - 1),
    (((northNormSq q s p)⁻¹ : ℝ) : ℂ) • ((northRow q s p)ᴴ * northRow q s p)
  have hinv_pos : ∀ p ∈ Finset.range (2 * q - 1), 0 < (northNormSq q s p)⁻¹ :=
    fun p hp => inv_pos.mpr (hκ p (Finset.mem_range.mp hp)).1
  have hκ_pos : ∀ p ∈ Finset.range (2 * q - 1), 0 < κ p := fun p hp => by
    have ⟨hn, hk⟩ := hκ p (Finset.mem_range.mp hp)
    exact lt_of_lt_of_le (by positivity) hk
  have hker : ∀ χ : FockVec q, Q *ᵥ χ = 0 → pathHam q s *ᵥ χ = 0 := fun χ hQ => by
    rw [hH, sum_sq_mulVec_eq_zero_iff _ _ _ hκ_pos]
    exact (sum_sq_mulVec_eq_zero_iff _ _ _ hinv_pos χ).mp hQ
  have hqf_le : qf Q ψ / 5 ≤ qf (pathHam q s) ψ := by
    rw [hH, qf_sum_sq, qf_sum_sq, Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    have ⟨_, hk⟩ := hκ p (Finset.mem_range.mp hp)
    have hEq : (northNormSq q s p)⁻¹ * sqNorm (northRow q s p *ᵥ ψ) / 5 =
        1 / (5 * northNormSq q s p) * sqNorm (northRow q s p *ᵥ ψ) := by
      rw [one_div, mul_inv, div_eq_mul_inv]; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hk (sqNorm_nonneg _)
  obtain ⟨R, hR1, _, hRQ⟩ := exists_pole_exchange hq s
  have hψ' : ∀ χ' : FockVec q, pinHamiltonian (q + 1) s *ᵥ χ' = 0 →
      star χ' ⬝ᵥ (R *ᵥ ψ) = 0 := by
    intro χ' hχ'
    have hQχ : Q *ᵥ (Rᴴ *ᵥ χ') = 0 := unitary_conj_kernel hR1 (by rwa [hRQ])
    have hdot := hψ (Rᴴ *ᵥ χ') (hker _ hQχ)
    rw [← dotProduct_conjTranspose_mulVec, Matrix.conjTranspose_conjTranspose] at hdot
    exact hdot
  have hgap := hP.gap (q + 1) hqP s hs (R *ᵥ ψ) hψ'
  change gammaPin * sqNorm (R *ᵥ ψ) ≤ qf (pinHamiltonian (q + 1) s) (R *ᵥ ψ) at hgap
  rw [sqNorm_unitary_mulVec hR1, ← hRQ, qf_unitary_conj hR1] at hgap
  change gammaPin / 5 * sqNorm ψ ≤ qf (pathHam q s) ψ
  linarith

end LaughlinFQHE.Sphere
