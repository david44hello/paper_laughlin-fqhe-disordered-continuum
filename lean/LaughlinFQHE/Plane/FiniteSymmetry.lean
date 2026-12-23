/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.FieldAux
public import LaughlinFQHE.Sphere.Symmetry

/-!
# The symmetries of the clean sphere on products of fields

The skew-adjoint one-particle matrices of an infinitesimal magnetic translation near the pole and of
a rotation about the pole, their commutators with the fields, and the one-particle density matrix of
an `SU(2)`-invariant state.
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ}

/-! ## 1. Second quantization is linear -/

lemma secondQuant_add (S T : Matrix (Orbital q) (Orbital q) ℂ) :
    secondQuant q (S + T) = secondQuant q S + secondQuant q T := by
  simp only [secondQuant, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma secondQuant_smul (c : ℂ) (T : Matrix (Orbital q) (Orbital q) ℂ) :
    secondQuant q (c • T) = c • secondQuant q T := by
  simp only [secondQuant, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma secondQuant_neg (T : Matrix (Orbital q) (Orbital q) ℂ) :
    secondQuant q (-T) = -secondQuant q T := by
  rw [← neg_one_smul ℂ T, secondQuant_smul, neg_one_smul]

/-- `[dΓ(T), ∑ f_j c_j] = -∑_k (∑_j f_j T_{jk}) c_k`. -/
lemma secondQuant_comm_sum (T : Matrix (Orbital q) (Orbital q) ℂ) (f : Orbital q → ℂ) :
    secondQuant q T * (∑ j, f j • annihilate q j) - (∑ j, f j • annihilate q j) * secondQuant q T =
      -∑ k, (∑ j, f j * T j k) • annihilate q k := by
  have h : ∀ j, secondQuant q T * (f j • annihilate q j) - f j • annihilate q j * secondQuant q T =
      -∑ k, (f j * T j k) • annihilate q k := fun j => by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← neg_sub, annihilate_secondQuant_comm, smul_neg,
      Finset.smul_sum]
    simp only [smul_smul]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => h j,
    Finset.sum_neg_distrib, Finset.sum_comm]
  simp only [Finset.sum_smul]

/-! ## 2. Commutators have expectation zero in an invariant vector -/

lemma star_dotProduct_mulVec (T : FockOp q) (Ω ψ : FockVec q) :
    star Ω ⬝ᵥ (T *ᵥ ψ) = star (Tᴴ *ᵥ Ω) ⬝ᵥ ψ := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

/-- `⟨Ω, [T, M] Ω⟩ = 0` for an eigenvector `Ω` of a skew-adjoint `T`. -/
lemma expect_comm {T : FockOp q} (hT : Tᴴ = -T) {Ω : FockVec q} {c : ℂ} (h : T *ᵥ Ω = c • Ω)
    (h1 : star Ω ⬝ᵥ Ω = 1) (M : FockOp q) : star Ω ⬝ᵥ ((T * M - M * T) *ᵥ Ω) = 0 := by
  have hs : Tᴴ *ᵥ Ω = (-c) • Ω := by rw [hT, Matrix.neg_mulVec, h, neg_smul]
  have h2 := star_dotProduct_mulVec T Ω Ω
  rw [h, hs, dotProduct_smul, star_smul, smul_dotProduct, h1, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h2
  rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, star_dotProduct_mulVec T, hs,
    star_smul, ← h2, smul_dotProduct, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul,
    dotProduct_smul, sub_self]

/-- `⟨Ω, [T, M] Ω⟩ = 0` if `T Ω = 0` and `T* Ω = 0`. -/
lemma expect_comm_of_zero {T : FockOp q} {Ω : FockVec q} (h : T *ᵥ Ω = 0) (h' : Tᴴ *ᵥ Ω = 0)
    (M : FockOp q) : star Ω ⬝ᵥ ((T * M - M * T) *ᵥ Ω) = 0 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, star_dotProduct_mulVec T, h',
    star_zero, zero_dotProduct, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, dotProduct_zero,
    sub_self]

/-! ## 3. The two one-particle generators -/

/-- The infinitesimal magnetic translation `q^{-1/2} (β L₊ - β̄ L₋)` near the pole. -/
noncomputable def transMatrix (q : ℕ) (β : ℂ) : Matrix (Orbital q) (Orbital q) ℂ :=
  ((Real.sqrt (q : ℝ))⁻¹ : ℂ) • (β • raiseMatrix q - conj β • (raiseMatrix q)ᴴ)

/-- The infinitesimal rotation `-i θ L_z`. -/
noncomputable def rotMatrix (q : ℕ) (θ : ℝ) : Matrix (Orbital q) (Orbital q) ℂ :=
  (-((θ : ℂ) * Complex.I)) • weightMatrix q

lemma transMatrix_skew (q : ℕ) (β : ℂ) :
    (secondQuant q (transMatrix q β))ᴴ = -secondQuant q (transMatrix q β) := by
  rw [secondQuant_conjTranspose, ← secondQuant_neg]
  congr 1
  rw [transMatrix, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, ← smul_neg, neg_sub,
    ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]

lemma rotMatrix_skew (q : ℕ) (θ : ℝ) :
    (secondQuant q (rotMatrix q θ))ᴴ = -secondQuant q (rotMatrix q θ) := by
  have h : (weightMatrix q)ᴴ = weightMatrix q := by
    rw [weightMatrix, Matrix.diagonal_conjTranspose]
    congr 1
    ext j
    simp
  rw [secondQuant_conjTranspose, ← secondQuant_neg]
  congr 1
  rw [rotMatrix, Matrix.conjTranspose_smul, h, ← neg_smul]
  congr 1
  simp

/-- An infinitesimal translation kills a vector that `L₊` and `L₋` kill. -/
lemma transMatrix_mulVec {Ω : FockVec q} (h1 : secondQuant q (raiseMatrix q) *ᵥ Ω = 0)
    (h2 : (secondQuant q (raiseMatrix q))ᴴ *ᵥ Ω = 0) (β : ℂ) :
    secondQuant q (transMatrix q β) *ᵥ Ω = (0 : ℂ) • Ω := by
  rw [transMatrix, secondQuant_smul, sub_eq_add_neg, secondQuant_add, secondQuant_neg,
    secondQuant_smul, secondQuant_smul, ← secondQuant_conjTranspose, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, h1, h2]
  simp

lemma rotMatrix_mulVec {Ω : FockVec q} {m : ℂ} (h : secondQuant q (weightMatrix q) *ᵥ Ω = m • Ω)
    (θ : ℝ) : secondQuant q (rotMatrix q θ) *ᵥ Ω = (-((θ : ℂ) * Complex.I) * m) • Ω := by
  rw [rotMatrix, secondQuant_smul, Matrix.smul_mulVec, h, smul_smul]

/-- `(f · transMatrix)_k` for a row `f`. -/
lemma sum_mul_transMatrix (β : ℂ) (f : ℕ → ℂ) (k : Orbital q) :
    ∑ j : Orbital q, f j.val * transMatrix q β j k =
      ((Real.sqrt (q : ℝ))⁻¹ : ℂ) *
        (β * ((Real.sqrt (((k.val : ℝ) + 1) * ((q : ℝ) - k.val)) : ℂ) * f (k.val + 1)) -
          conj β * ((Real.sqrt ((k.val : ℝ) * ((q : ℝ) + 1 - k.val)) : ℂ) * f (k.val - 1))) := by
  rw [← sum_raise_col f k, ← sum_raise_row f k, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : star (raiseMatrix q k j) = raiseMatrix q k j := by
    rw [raiseMatrix]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  rw [transMatrix, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, h]
  simp only [smul_eq_mul]
  ring

lemma sum_mul_rotMatrix (θ : ℝ) (f : ℕ → ℂ) (k : Orbital q) :
    ∑ j : Orbital q, f j.val * rotMatrix q θ j k = -((θ : ℂ) * Complex.I) * (k.val * f k.val) := by
  rw [Finset.sum_eq_single k]
  · rw [rotMatrix, Matrix.smul_apply, weightMatrix, Matrix.diagonal_apply_eq, smul_eq_mul]
    ring
  · intro j _ hj
    rw [rotMatrix, Matrix.smul_apply, weightMatrix, Matrix.diagonal_apply_ne _ hj, smul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ## 4. The one-particle density matrix of an invariant vector -/

/-- `[dΓ(T), c_i* c_l] = ∑_k T_{ki} c_k* c_l - ∑_k T_{lk} c_i* c_k`. -/
lemma secondQuant_comm_hop (T : Matrix (Orbital q) (Orbital q) ℂ) (i l : Orbital q) :
    secondQuant q T * ((annihilate q i)ᴴ * annihilate q l) -
        ((annihilate q i)ᴴ * annihilate q l) * secondQuant q T =
      ∑ k, T k i • ((annihilate q k)ᴴ * annihilate q l) -
        ∑ k, T l k • ((annihilate q i)ᴴ * annihilate q k) := by
  have h1 := annihilate_secondQuant_comm T l
  have h2 := congrArg Matrix.conjTranspose (annihilate_secondQuant_comm Tᴴ i)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← secondQuant_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum] at h2
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_apply, star_star] at h2
  calc _ = (secondQuant q T * (annihilate q i)ᴴ - (annihilate q i)ᴴ * secondQuant q T) *
          annihilate q l - (annihilate q i)ᴴ * (annihilate q l * secondQuant q T -
            secondQuant q T * annihilate q l) := by noncomm_ring
    _ = _ := by
      rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
      simp only [smul_mul_assoc, mul_smul_comm]

open Plane in
/-- `∑_i c_i* c_i` is the number operator. -/
lemma sum_hop_eq_number : ∑ i, (annihilate q i)ᴴ * annihilate q i = number q := by
  ext S T
  have h : ∀ i, ((annihilate q i)ᴴ * annihilate q i) S T =
      if S = T then (if i ∈ T then 1 else 0) else 0 := fun i => by
    have h1 := sum_annihilate_smul i T fun R => (annihilate q i)ᴴ S R
    rw [Matrix.mul_apply]
    simp only [smul_eq_mul] at h1
    rw [Finset.sum_congr rfl fun R _ => mul_comm _ _, h1]
    by_cases hi : i ∈ T
    · have h2 := occSign_insert_self i (T.erase i)
      rw [Finset.insert_erase hi] at h2
      rw [ite_eq_left hi, annihilate_conjTranspose_apply, Finset.insert_erase hi, ← h2]
      by_cases hS : S = T
      · rw [ite_eq_left ⟨Finset.notMem_erase i T, hS⟩, occSign_mul_self, ite_eq_left hS, ite_eq_left hi]
      · rw [ite_eq_right fun h => hS h.2, mul_zero, ite_eq_right hS]
    · simp [hi]
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun i _ => h i, number]
  by_cases hS : S = T
  · subst hS
    simp
  · simp [hS]

/-- The one-particle density matrix of a normalized `N`-particle vector that is invariant under
`SU(2)` is `N/(q+1)` times the identity. -/
theorem hop_expect {N : ℕ} {Ω : FockVec q} (h0 : star Ω ⬝ᵥ Ω = 1) (hN : InSector N Ω)
    (h1 : secondQuant q (raiseMatrix q) *ᵥ Ω = 0) (h2 : (secondQuant q (raiseMatrix q))ᴴ *ᵥ Ω = 0)
    {m : ℂ} (h3 : secondQuant q (weightMatrix q) *ᵥ Ω = m • Ω) (i l : Orbital q) :
    star Ω ⬝ᵥ (((annihilate q i)ᴴ * annihilate q l) *ᵥ Ω) =
      if i = l then (N : ℂ) / ((q : ℂ) + 1) else 0 := by
  set E : Orbital q → Orbital q → ℂ := fun i l =>
    star Ω ⬝ᵥ (((annihilate q i)ᴴ * annihilate q l) *ᵥ Ω) with hE
  have hlin : ∀ (g : Orbital q → ℂ) (M : Orbital q → FockOp q),
      star Ω ⬝ᵥ ((∑ k, g k • M k) *ᵥ Ω) = ∑ k, g k * (star Ω ⬝ᵥ (M k *ᵥ Ω)) := fun g M => by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hT : ∀ (T : Matrix (Orbital q) (Orbital q) ℂ) (i l : Orbital q),
      star Ω ⬝ᵥ ((secondQuant q T * ((annihilate q i)ᴴ * annihilate q l) -
        ((annihilate q i)ᴴ * annihilate q l) * secondQuant q T) *ᵥ Ω) =
          ∑ k, T k i * E k l - ∑ k, T l k * E i k := fun T i l => by
    rw [secondQuant_comm_hop, Matrix.sub_mulVec, dotProduct_sub, hlin, hlin]
  -- different orbitals: the weights differ
  have hoff : ∀ i l, i ≠ l → E i l = 0 := fun i l hil => by
    have h4 := hT (rotMatrix q 1) i l
    rw [expect_comm (rotMatrix_skew q 1) (rotMatrix_mulVec h3 1) h0, Finset.sum_eq_single i,
      Finset.sum_eq_single l] at h4
    · simp only [rotMatrix, Matrix.smul_apply, weightMatrix, Matrix.diagonal_apply_eq, smul_eq_mul,
        Complex.ofReal_one, one_mul] at h4
      have h5 : Complex.I * ((i.val : ℂ) - l.val) * E i l = 0 := by linear_combination h4
      rcases mul_eq_zero.mp h5 with h6 | h6
      · rcases mul_eq_zero.mp h6 with h7 | h7
        · exact absurd h7 Complex.I_ne_zero
        · exact absurd (Fin.ext (by exact_mod_cast sub_eq_zero.mp h7)) hil
      · exact h6
    · intro k _ hk
      rw [rotMatrix, Matrix.smul_apply, weightMatrix, Matrix.diagonal_apply_ne _ hk.symm, smul_zero,
        zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro k _ hk
      rw [rotMatrix, Matrix.smul_apply, weightMatrix, Matrix.diagonal_apply_ne _ hk, smul_zero,
        zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  -- neighbours: raising
  have hstep : ∀ (k : ℕ) (hk : k + 1 < q + 1), E ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ =
      E ⟨k, by omega⟩ ⟨k, by omega⟩ := fun k hk => by
    have h4 := hT (raiseMatrix q) ⟨k, by omega⟩ ⟨k + 1, hk⟩
    rw [expect_comm_of_zero h1 h2, Finset.sum_eq_single (⟨k + 1, hk⟩ : Orbital q),
      Finset.sum_eq_single (⟨k, by omega⟩ : Orbital q)] at h4
    · simp only [raiseMatrix, if_true] at h4
      have h5 : (0 : ℝ) < ((k : ℝ) + 1) * ((q : ℝ) - k) := by
        have : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : k + 1 ≤ q)
        push_cast at this
        exact mul_pos (by positivity) (by linarith)
      have h6 : (Real.sqrt (((k : ℝ) + 1) * ((q : ℝ) - k)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h5).ne'
      exact mul_left_cancel₀ h6 (sub_eq_zero.mp h4.symm)
    · intro r _ hr
      have : ¬ (k + 1 = r.val + 1) := fun h => hr (Fin.ext (by simpa using h.symm))
      simp only [raiseMatrix]
      rw [ite_eq_right this, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro r _ hr
      have : ¬ (r.val = k + 1) := fun h => hr (Fin.ext h)
      simp only [raiseMatrix]
      rw [ite_eq_right this, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hall : ∀ (k : ℕ) (hk : k < q + 1), E ⟨k, hk⟩ ⟨k, hk⟩ =
      E ⟨0, q.succ_pos⟩ ⟨0, q.succ_pos⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun hk => (hstep k hk).trans (ih (by omega))
  have hsum : ∑ k, E k k = N := by
    have h4 := hlin (fun _ => 1) fun k => (annihilate q k)ᴴ * annihilate q k
    simp only [one_smul, one_mul] at h4
    rw [← h4, sum_hop_eq_number, number_mulVec hN, dotProduct_smul, h0, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun k _ => hall k.val k.isLt, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  change E i l = _
  by_cases hil : i = l
  · subst hil
    rw [ite_eq_left rfl, hall i.val i.isLt, ← hsum]
    have h5 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast q.succ_ne_zero
    push_cast
    rw [mul_div_cancel_left₀ _ h5]
  · rw [ite_eq_right hil, hoff i l hil]

end LaughlinFQHE.Sphere
