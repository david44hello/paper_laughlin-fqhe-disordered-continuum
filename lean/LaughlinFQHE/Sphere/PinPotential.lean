/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.PinDefs
public import LaughlinFQHE.Sphere.Basic

/-! # The potential of the pinning path is a commutator -/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-- `½ log(1 + j)`, the single-orbital logarithmic weight. -/
private noncomputable def logHalf (j : ℕ) : ℝ := 1 / 2 * Real.log (1 + (j : ℝ))

/-- The diagonal Fock operator `dΓ(b)` for a real weight `b` on orbitals. -/
private def diagSum (q : ℕ) (b : ℕ → ℝ) : FockOp q :=
  Matrix.diagonal fun S : Occ q => ∑ j ∈ S, (b j.val : ℂ)

/-- `c_i* c_i` is the diagonal indicator of `i ∈ S`. -/
private lemma annihilate_conjTranspose_mul_self (q : ℕ) (i : Orbital q) (S T : Occ q) :
    ((annihilate q i)ᴴ * annihilate q i) S T = if S = T ∧ i ∈ S then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hST : S = T
  · subst hST
    by_cases hi : i ∈ S
    · rw [if_pos ⟨rfl, hi⟩, Finset.sum_eq_single (S.erase i)]
      · simp only [Matrix.conjTranspose_apply, annihilate]
        rw [if_pos ⟨hi, trivial⟩, star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, mul_one,
          one_pow]
      · intro R _ hR
        simp [Matrix.conjTranspose_apply, annihilate, hR]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg (by simp [hi])]
      exact Finset.sum_eq_zero fun R _ => by simp [Matrix.conjTranspose_apply, annihilate, hi]
  · rw [if_neg (by simp [hST])]
    refine Finset.sum_eq_zero fun R _ => ?_
    simp only [Matrix.conjTranspose_apply, annihilate]
    split_ifs with h1 h2
    · exfalso
      exact hST (by rw [← Finset.insert_erase h1.1, ← Finset.insert_erase h2.1, ← h1.2, ← h2.2])
    · simp
    · simp
    · simp

/-- Second quantization of a diagonal operator is diagonal with entry `∑_{j ∈ S} d j`. -/
private lemma secondQuant_diagonal (q : ℕ) (d : Orbital q → ℂ) :
    secondQuant q (Matrix.diagonal d) = Matrix.diagonal fun S : Occ q => ∑ j ∈ S, d j := by
  ext S T
  simp only [secondQuant, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  have hterm : ∀ i : Orbital q,
      (∑ j : Orbital q, (if i = j then d i else 0) * ((annihilate q i)ᴴ * annihilate q j) S T) =
        if S = T ∧ i ∈ S then d i else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [annihilate_conjTranspose_mul_self]
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm]
  by_cases hST : S = T
  · subst hST
    simp [Finset.sum_ite_mem]
  · simp [hST]

/-- Matrix entry of the commutator `[M, dΓ(b)]` for a diagonal orbital weight `b`. -/
private lemma comm_diagSum_apply {q : ℕ} (M : FockOp q) (b : ℕ → ℝ) (S T : Occ q) :
    (M * diagSum q b - diagSum q b * M) S T =
      M S T * ((∑ j ∈ T, (b j.val : ℂ)) - (∑ j ∈ S, (b j.val : ℂ))) := by
  simp only [Matrix.sub_apply, diagSum, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- `dΓ(b)` is self-adjoint for a real orbital weight `b`. -/
private lemma diagSum_isHermitian (q : ℕ) (b : ℕ → ℝ) : (diagSum q b).IsHermitian := by
  ext S T
  simp only [Matrix.conjTranspose_apply, diagSum, Matrix.diagonal_apply]
  by_cases h : S = T
  · subst h
    simp [Complex.star_def]
  · have h' : T ≠ S := Ne.symm h
    simp [h, h']

/-- `[c_j, dΓ(b)] = b(j) c_j` for a real orbital weight `b`. -/
private lemma annihilate_comm_diagSum (q : ℕ) (b : ℕ → ℝ) (j : Orbital q) :
    annihilate q j * diagSum q b - diagSum q b * annihilate q j =
      (b j.val : ℂ) • annihilate q j := by
  ext S T
  rw [comm_diagSum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : j ∈ T ∧ S = T.erase j
  · rcases h with ⟨hj, rfl⟩
    have hsum : (∑ k ∈ T, (b k.val : ℂ)) = (b j.val : ℂ) + ∑ k ∈ T.erase j, (b k.val : ℂ) :=
      (Finset.add_sum_erase T (fun k => (b k.val : ℂ)) hj).symm
    rw [hsum]
    ring
  · have hzero : annihilate q j S T = 0 := if_neg h
    rw [hzero]
    ring

/-- `[c(u), dΓ(b)] = c(b · u)` for a real orbital weight `b`. -/
private lemma fieldOp_comm_diagSum (q : ℕ) (b : ℕ → ℝ) (u : ℕ → ℂ) :
    fieldOp q u * diagSum q b - diagSum q b * fieldOp q u =
      fieldOp q (fun j => (b j : ℂ) * u j) := by
  simp only [fieldOp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, annihilate_comm_diagSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  rw [map_mul, Complex.conj_ofReal, mul_comm]

/-- `[L_z(s), dΓ(a_z)] = L'_z(s)` by the product rule. -/
private lemma pinPair_comm_diagSum (q : ℕ) (s : ℝ) (z : ℂ) :
    pinPair q s z * diagSum q (pinCurv (chartRho z)) -
      diagSum q (pinCurv (chartRho z)) * pinPair q s z = pinPairCurv q s z := by
  set A := fieldOp q (pinVec s (excitedVec q) z)
  set B := fieldOp q (pinVec s (coherentVec q) z)
  set D := diagSum q (pinCurv (chartRho z))
  have hprod : A * B * D - D * (A * B) = (A * D - D * A) * B + A * (B * D - D * B) := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  calc pinPair q s z * D - D * pinPair q s z
      = (A * D - D * A) * B + A * (B * D - D * B) := hprod
    _ = pinPairCurv q s z := by
        simp only [A, B, D, fieldOp_comm_diagSum, pinPairCurv]
        rfl

/-- `L* L' - L'* L = [L* L, dΓ(a_z)]`. -/
private lemma pinPair_curv_comm (q : ℕ) (s : ℝ) (z : ℂ) :
    (pinPair q s z)ᴴ * pinPairCurv q s z - (pinPairCurv q s z)ᴴ * pinPair q s z =
      ((pinPair q s z)ᴴ * pinPair q s z) * diagSum q (pinCurv (chartRho z)) -
        diagSum q (pinCurv (chartRho z)) * ((pinPair q s z)ᴴ * pinPair q s z) := by
  set L := pinPair q s z
  set D := diagSum q (pinCurv (chartRho z))
  have hL' : pinPairCurv q s z = L * D - D * L := (pinPair_comm_diagSum q s z).symm
  have hD : Dᴴ = D := diagSum_isHermitian q (pinCurv (chartRho z))
  rw [hL', Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

/-- `fieldOp q f` lowers the particle number by `1`. -/
private lemma shifts_fieldOp (q : ℕ) (f : ℕ → ℂ) : Shifts 1 (fieldOp q f) :=
  Shifts.sum _ fun j _ => Shifts.smul _ (shifts_annihilate j)

/-- `(pinPair q s z)ᴴ * pinPair q s z` preserves the particle number. -/
private lemma shifts_pinPair_sq (q : ℕ) (s : ℝ) (z : ℂ) :
    Shifts 0 ((pinPair q s z)ᴴ * pinPair q s z) :=
  ((shifts_fieldOp q _).mul (shifts_fieldOp q _)).conjTranspose_mul
    ((shifts_fieldOp q _).mul (shifts_fieldOp q _))

/-- `chartRho` is continuous. -/
private lemma continuous_chartRho : Continuous chartRho :=
  continuous_const.add ((continuous_norm.pow 2).div_const 2)

/-- `1 ≤ chartRho z`. -/
private lemma one_le_chartRho (z : ℂ) : 1 ≤ chartRho z := by
  unfold chartRho
  linarith [sq_nonneg ‖z‖]

/-- `0 < chartRho z`. -/
private lemma chartRho_pos (z : ℂ) : 0 < chartRho z :=
  lt_of_lt_of_le zero_lt_one (one_le_chartRho z)

/-- Decomposition of `pinCurv ρ j` into `½ log(1 + j)`, a constant in `j`, and `-j / (2 ρ)`. -/
private lemma pinCurv_eq {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    pinCurv ρ j = logHalf j + 1 / 2 * (1 - Real.log ρ - 1 / ρ) - 1 / (2 * ρ) * (j : ℝ) := by
  unfold pinCurv logHalf
  rw [Real.log_div (by positivity) hρ.ne']
  have hρ0 : ρ ≠ 0 := hρ.ne'
  field_simp
  ring

/-- Difference of real `pinCurv` sums over equal-cardinality occupation sets. -/
private lemma sum_pinCurv_sub_real {q : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {S T : Occ q}
    (hcard : S.card = T.card) :
    (∑ j ∈ T, pinCurv ρ j.val) - (∑ j ∈ S, pinCurv ρ j.val) =
      ((∑ j ∈ T, logHalf j.val) - (∑ j ∈ S, logHalf j.val)) -
        1 / (2 * ρ) * (((∑ j ∈ T, j.val : ℕ) : ℝ) - ((∑ j ∈ S, j.val : ℕ) : ℝ)) := by
  have hterm : ∀ U : Occ q, (∑ j ∈ U, pinCurv ρ j.val) =
      (∑ j ∈ U, logHalf j.val) + (U.card : ℝ) * (1 / 2 * (1 - Real.log ρ - 1 / ρ)) -
        1 / (2 * ρ) * ((∑ j ∈ U, j.val : ℕ) : ℝ) := by
    intro U
    simp_rw [pinCurv_eq hρ]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.cast_sum]
  rw [hterm T, hterm S, hcard]
  ring

/-- Difference of complex-cast `pinCurv` sums over equal-cardinality occupation sets. -/
private lemma sum_pinCurv_sub {q : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {S T : Occ q}
    (hcard : S.card = T.card) :
    (∑ j ∈ T, (pinCurv ρ j.val : ℂ)) - (∑ j ∈ S, (pinCurv ρ j.val : ℂ)) =
      ((∑ j ∈ T, (logHalf j.val : ℂ)) - (∑ j ∈ S, (logHalf j.val : ℂ))) -
        ((1 / (2 * ρ) : ℝ) : ℂ) *
          (((∑ j ∈ T, j.val : ℕ) : ℂ) - ((∑ j ∈ S, j.val : ℕ) : ℂ)) := by
  have h := congrArg ((↑) : ℝ → ℂ) (sum_pinCurv_sub_real hρ hcard)
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast] at h
  exact h

/-- Pointwise decomposition of the potential integrand into logarithmic and angular-momentum terms. -/
private lemma pinPair_curv_entry (q : ℕ) (s : ℝ) (z : ℂ) (S T : Occ q) :
    (Complex.I • ((pinPair q s z)ᴴ * pinPairCurv q s z -
        (pinPairCurv q s z)ᴴ * pinPair q s z)) S T =
      (Complex.I * ((∑ j ∈ T, (logHalf j.val : ℂ)) - (∑ j ∈ S, (logHalf j.val : ℂ)))) *
        ((pinPair q s z)ᴴ * pinPair q s z) S T -
      (Complex.I * (((∑ j ∈ T, j.val : ℕ) : ℂ) - ((∑ j ∈ S, j.val : ℕ) : ℂ))) *
        (((1 / (2 * chartRho z) : ℝ) : ℂ) * ((pinPair q s z)ᴴ * pinPair q s z) S T) := by
  rw [Matrix.smul_apply, smul_eq_mul, pinPair_curv_comm, comm_diagSum_apply]
  by_cases hcard : S.card = T.card
  · rw [sum_pinCurv_sub (chartRho_pos z) hcard]
    ring
  · have hzero : ((pinPair q s z)ᴴ * pinPair q s z) S T = 0 := by
      by_contra hne
      have h := shifts_pinPair_sq q s z S T hne
      exact hcard (by simpa using h)
    rw [hzero]
    ring

/-- The unit complex number `e^{i θ}`. -/
private noncomputable def rotUnit (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

/-- `|e^{i θ}| = 1`. -/
private lemma norm_rotUnit (θ : ℝ) : ‖rotUnit θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- `e^{i θ} · conj(e^{i θ}) = 1`. -/
private lemma rotUnit_mul_conj (θ : ℝ) : rotUnit θ * conj (rotUnit θ) = 1 := by
  unfold rotUnit
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  simp

/-- `conj(e^{i θ}) · e^{i θ} = 1`. -/
private lemma conj_mul_rotUnit (θ : ℝ) : conj (rotUnit θ) * rotUnit θ = 1 := by
  rw [mul_comm, rotUnit_mul_conj]

/-- `chartRho` is rotation-invariant. -/
private lemma chartRho_rot (θ : ℝ) (z : ℂ) : chartRho (rotUnit θ * z) = chartRho z := by
  simp [chartRho, norm_rotUnit]

/-- A rotation multiplies `coherentVec` by `conj(e^{i θ})^j`. -/
private lemma coherentVec_rot (q : ℕ) (θ : ℝ) (z : ℂ) (j : ℕ) :
    coherentVec q (rotUnit θ * z) j = conj (rotUnit θ) ^ j * coherentVec q z j := by
  unfold coherentVec
  simp only [norm_mul, norm_rotUnit, one_mul, map_mul, mul_div_assoc, mul_pow]
  ring

/-- `(j : ℂ) * conj(e^{i θ})^(j - 1) = (j : ℂ) * (e^{i θ} * conj(e^{i θ})^j)`. -/
private lemma natCast_mul_conj_rotUnit_pred (θ : ℝ) (j : ℕ) :
    (j : ℂ) * conj (rotUnit θ) ^ (j - 1) = (j : ℂ) * (rotUnit θ * conj (rotUnit θ) ^ j) := by
  cases j with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ']
    rw [← mul_assoc (rotUnit θ), rotUnit_mul_conj, one_mul]

/-- A rotation multiplies `excitedVec` by `e^{i θ} conj(e^{i θ})^j`. -/
private lemma excitedVec_rot (q : ℕ) (θ : ℝ) (z : ℂ) (j : ℕ) :
    excitedVec q (rotUnit θ * z) j = rotUnit θ * conj (rotUnit θ) ^ j * excitedVec q z j := by
  unfold excitedVec
  simp only [norm_mul, norm_rotUnit, one_mul, map_mul, mul_div_assoc, mul_pow]
  have h1 : (j : ℂ) * (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j + 1) *
      (conj (rotUnit θ) ^ (j - 1) * (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (j - 1)) =
      rotUnit θ * conj (rotUnit θ) ^ j * ((j : ℂ) *
        (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j + 1) *
        (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (j - 1)) := by
    calc _ = (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j + 1) *
          ((j : ℂ) * conj (rotUnit θ) ^ (j - 1)) *
          (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (j - 1) := by ring
      _ = (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j + 1) *
          ((j : ℂ) * (rotUnit θ * conj (rotUnit θ) ^ j)) *
          (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (j - 1) := by
            rw [natCast_mul_conj_rotUnit_pred]
      _ = _ := by ring
  rw [h1]
  ring

/-- Diagonal phase operator `S ↦ w^(∑_{j ∈ S} j)`. -/
private def phaseDiag (q : ℕ) (w : ℂ) : FockOp q :=
  Matrix.diagonal fun S : Occ q => w ^ (∑ j ∈ S, j.val)

/-- `phaseDiag q (rotUnit θ) * phaseDiag q (conj (rotUnit θ)) = 1`. -/
private lemma phaseDiag_mul_conj (q : ℕ) (θ : ℝ) :
    phaseDiag q (rotUnit θ) * phaseDiag q (conj (rotUnit θ)) = 1 := by
  ext S T
  simp only [phaseDiag, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    rw [← mul_pow, rotUnit_mul_conj, one_pow]
  · ring

/-- `(phaseDiag q w)ᴴ = phaseDiag q (conj w)`. -/
private lemma phaseDiag_conjTranspose (q : ℕ) (w : ℂ) :
    (phaseDiag q w)ᴴ = phaseDiag q (conj w) := by
  ext S T
  simp only [phaseDiag, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : S = T
  · subst h
    simp [Complex.star_def]
  · have h' : T ≠ S := Ne.symm h
    simp [h, h']

/-- Conjugating `annihilate q j` by `phaseDiag` pulls out `(rotUnit θ)^j`. -/
private lemma phaseDiag_conj_annihilate (q : ℕ) (θ : ℝ) (j : Orbital q) :
    phaseDiag q (conj (rotUnit θ)) * annihilate q j * phaseDiag q (rotUnit θ) =
      rotUnit θ ^ j.val • annihilate q j := by
  ext S T
  simp only [phaseDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : j ∈ T ∧ S = T.erase j
  · rcases h with ⟨hj, rfl⟩
    have hsum : ∑ k ∈ T, k.val = j.val + ∑ k ∈ T.erase j, k.val :=
      (Finset.add_sum_erase T (fun k => k.val) hj).symm
    rw [hsum, pow_add]
    calc conj (rotUnit θ) ^ (∑ k ∈ T.erase j, k.val) * annihilate q j (T.erase j) T *
          (rotUnit θ ^ j.val * rotUnit θ ^ (∑ k ∈ T.erase j, k.val))
        = rotUnit θ ^ j.val * ((conj (rotUnit θ) * rotUnit θ) ^ (∑ k ∈ T.erase j, k.val)) *
            annihilate q j (T.erase j) T := by rw [mul_pow]; ring
      _ = rotUnit θ ^ j.val * annihilate q j (T.erase j) T := by
            rw [conj_mul_rotUnit, one_pow, mul_one]
  · have hzero : annihilate q j S T = 0 := if_neg h
    rw [hzero]
    ring

/-- Conjugation by `phaseDiag` accounts for orbital phase factors in `fieldOp`. -/
private lemma fieldOp_phase (q : ℕ) (θ : ℝ) (c : ℂ) (f : ℕ → ℂ) :
    fieldOp q (fun j => c * conj (rotUnit θ) ^ j * f j) =
      conj c • (phaseDiag q (conj (rotUnit θ)) * fieldOp q f * phaseDiag q (rotUnit θ)) := by
  simp only [fieldOp, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phaseDiag_conj_annihilate, smul_smul, smul_smul]
  congr 1
  simp only [map_mul, map_pow, Complex.conj_conj]
  ring

/-- Rotating `z` conjugates `pinPair q s z` by `phaseDiag` up to a scalar phase. -/
private lemma pinPair_rot (q : ℕ) (s θ : ℝ) (z : ℂ) :
    pinPair q s (rotUnit θ * z) =
      conj (rotUnit θ) •
        (phaseDiag q (conj (rotUnit θ)) * pinPair q s z * phaseDiag q (rotUnit θ)) := by
  have hcoh : pinVec s (coherentVec q) (rotUnit θ * z) =
      fun j => 1 * conj (rotUnit θ) ^ j * pinVec s (coherentVec q) z j := by
    funext j
    simp only [pinVec, chartRho_rot, coherentVec_rot, one_mul]
    ring
  have hexc : pinVec s (excitedVec q) (rotUnit θ * z) =
      fun j => rotUnit θ * conj (rotUnit θ) ^ j * pinVec s (excitedVec q) z j := by
    funext j
    simp only [pinVec, chartRho_rot, excitedVec_rot]
    ring
  unfold pinPair
  rw [hexc, hcoh, fieldOp_phase, fieldOp_phase, map_one, one_smul, Matrix.smul_mul]
  congr 1
  calc phaseDiag q (conj (rotUnit θ)) * fieldOp q (pinVec s (excitedVec q) z) *
        phaseDiag q (rotUnit θ) *
        (phaseDiag q (conj (rotUnit θ)) * fieldOp q (pinVec s (coherentVec q) z) *
          phaseDiag q (rotUnit θ))
      = phaseDiag q (conj (rotUnit θ)) * fieldOp q (pinVec s (excitedVec q) z) *
        (phaseDiag q (rotUnit θ) * phaseDiag q (conj (rotUnit θ))) *
        fieldOp q (pinVec s (coherentVec q) z) * phaseDiag q (rotUnit θ) := by
          simp only [mul_assoc]
    _ = phaseDiag q (conj (rotUnit θ)) *
        (fieldOp q (pinVec s (excitedVec q) z) * fieldOp q (pinVec s (coherentVec q) z)) *
        phaseDiag q (rotUnit θ) := by
          rw [phaseDiag_mul_conj, mul_one]
          simp only [mul_assoc]

/-- Rotating `z` multiplies `((L_z)* L_z)(S, T)` by `e^{i θ (∑ T - ∑ S)}`. -/
private lemma pinPair_sq_rot (q : ℕ) (s θ : ℝ) (z : ℂ) (S T : Occ q) :
    ((pinPair q s (rotUnit θ * z))ᴴ * pinPair q s (rotUnit θ * z)) S T =
      rotUnit θ ^ (∑ j ∈ T, j.val) * conj (rotUnit θ) ^ (∑ j ∈ S, j.val) *
        ((pinPair q s z)ᴴ * pinPair q s z) S T := by
  have hmat : (pinPair q s (rotUnit θ * z))ᴴ * pinPair q s (rotUnit θ * z) =
      phaseDiag q (conj (rotUnit θ)) * ((pinPair q s z)ᴴ * pinPair q s z) *
        phaseDiag q (rotUnit θ) := by
    rw [pinPair_rot, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_conj,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, phaseDiag_conjTranspose,
      phaseDiag_conjTranspose, Complex.conj_conj, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, rotUnit_mul_conj, one_smul]
    calc phaseDiag q (conj (rotUnit θ)) * ((pinPair q s z)ᴴ * phaseDiag q (rotUnit θ)) *
          (phaseDiag q (conj (rotUnit θ)) * pinPair q s z * phaseDiag q (rotUnit θ))
        = phaseDiag q (conj (rotUnit θ)) * (pinPair q s z)ᴴ *
            (phaseDiag q (rotUnit θ) * phaseDiag q (conj (rotUnit θ))) *
            pinPair q s z * phaseDiag q (rotUnit θ) := by simp only [mul_assoc]
      _ = phaseDiag q (conj (rotUnit θ)) * ((pinPair q s z)ᴴ * pinPair q s z) *
            phaseDiag q (rotUnit θ) := by
            rw [phaseDiag_mul_conj, mul_one]
            simp only [mul_assoc]
  rw [hmat]
  simp only [phaseDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- The `ℝ`-linear map of multiplication by `e^{i θ}` on `ℂ`. -/
private noncomputable def rotLinearMap (θ : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := rotUnit θ * z
  map_add' x y := mul_add _ x y
  map_smul' r x := by
    simp only [RingHom.id_apply, Complex.real_smul]
    ring

/-- Multiplication by `e^{i θ}` has real determinant `1`. -/
private lemma det_rotLinearMap (θ : ℝ) : (rotLinearMap θ).det = 1 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, rotLinearMap, rotUnit, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Multiplication by `e^{i θ}` preserves Lebesgue measure on `ℂ`. -/
private lemma measurePreserving_rot (θ : ℝ) :
    MeasurePreserving (fun z : ℂ => rotUnit θ * z) volume volume := by
  have hmeas : Measurable fun z : ℂ => rotUnit θ * z :=
    (continuous_const.mul continuous_id).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hdet : (rotLinearMap θ).det = 1 := det_rotLinearMap θ
  have hdet0 : (rotLinearMap θ).det ≠ 0 := by rw [hdet]; norm_num
  have hpre := Measure.addHaar_preimage_linearMap (volume : Measure ℂ) hdet0 s
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_mul] at hpre
  simpa [rotLinearMap] using hpre

/-- The integral over a centered disk is invariant under rotation by `e^{i θ}`. -/
private lemma disk_integral_rot (r θ : ℝ) (f : ℂ → ℂ) :
    ∫ z in Metric.ball (0 : ℂ) r, f (rotUnit θ * z) =
      ∫ z in Metric.ball (0 : ℂ) r, f z := by
  let e : ℂ ≃ᵐ ℂ :=
    { toFun := fun z => rotUnit θ * z
      invFun := fun z => conj (rotUnit θ) * z
      left_inv := fun z => by dsimp only; rw [← mul_assoc, conj_mul_rotUnit, one_mul]
      right_inv := fun z => by dsimp only; rw [← mul_assoc, rotUnit_mul_conj, one_mul]
      measurable_toFun := (continuous_const.mul continuous_id).measurable
      measurable_invFun := (continuous_const.mul continuous_id).measurable }
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  have hind : (Metric.ball (0 : ℂ) r).indicator (fun z => f (rotUnit θ * z)) =
      fun z => (Metric.ball (0 : ℂ) r).indicator f (rotUnit θ * z) := by
    ext z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) r
    · have hez : rotUnit θ * z ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, norm_rotUnit] using hz
      simp [hz, hez]
    · have hez : rotUnit θ * z ∉ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, norm_rotUnit] using hz
      simp [hz, hez]
  rw [hind]
  exact (measurePreserving_rot θ).integral_comp e.measurableEmbedding
    ((Metric.ball (0 : ℂ) r).indicator f)

/-- There exists a rotation angle `θ` making `e^{i θ a} conj(e^{i θ})^b = -1` when `a ≠ b`. -/
private lemma exists_rotUnit_phase_eq_neg_one {a b : ℕ} (hab : a ≠ b) :
    ∃ θ : ℝ, rotUnit θ ^ a * conj (rotUnit θ) ^ b = -1 := by
  have hpow : ∀ n : ℕ, n ≠ 0 → rotUnit (Real.pi / (n : ℝ)) ^ n = -1 := by
    intro n hn
    unfold rotUnit
    rw [← Complex.exp_nat_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have harg : (n : ℂ) * (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast
      field_simp [hnC]
    rw [harg, Complex.exp_pi_mul_I]
  rcases lt_or_gt_of_ne hab with h | h
  · set n := b - a
    set θ := Real.pi / (n : ℝ)
    refine ⟨θ, ?_⟩
    have hb : b = a + n := (Nat.add_sub_of_le h.le).symm
    have hne : n ≠ 0 := Nat.sub_ne_zero_of_lt h
    have hθpow : rotUnit θ ^ n = -1 := hpow n hne
    rw [hb, pow_add, ← mul_assoc, ← mul_pow, rotUnit_mul_conj, one_pow, one_mul,
      ← map_pow, hθpow, map_neg, map_one]
  · set n := a - b
    set θ := Real.pi / (n : ℝ)
    refine ⟨θ, ?_⟩
    have ha : a = n + b := (Nat.sub_add_cancel h.le).symm
    have hne : n ≠ 0 := Nat.sub_ne_zero_of_lt h
    have hθpow : rotUnit θ ^ n = -1 := hpow n hne
    rw [ha, pow_add, mul_assoc, ← mul_pow, rotUnit_mul_conj, one_pow, mul_one, hθpow]

/-- A function with nonzero angular-momentum phase integrates to zero on any centered disk. -/
private lemma disk_integral_eq_zero_of_phase {r : ℝ} {a b : ℕ} (hab : a ≠ b) {F : ℂ → ℂ}
    (hF : ∀ θ z, F (rotUnit θ * z) = rotUnit θ ^ a * conj (rotUnit θ) ^ b * F z) :
    ∫ z in Metric.ball (0 : ℂ) r, F z = 0 := by
  obtain ⟨θ, hθ⟩ := exists_rotUnit_phase_eq_neg_one hab
  have hneg : ∫ z in Metric.ball (0 : ℂ) r, F z = -(∫ z in Metric.ball (0 : ℂ) r, F z) := by
    calc ∫ z in Metric.ball (0 : ℂ) r, F z
        = ∫ z in Metric.ball (0 : ℂ) r, F (rotUnit θ * z) := (disk_integral_rot r θ F).symm
      _ = ∫ z in Metric.ball (0 : ℂ) r, -F z := by simp_rw [hF θ, hθ, neg_one_mul]
      _ = -(∫ z in Metric.ball (0 : ℂ) r, F z) := integral_neg _
  have h2 : (2 : ℂ) * (∫ z in Metric.ball (0 : ℂ) r, F z) = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The weight `pinMult s (chartRho z) j` is continuous in `z`. -/
private lemma continuous_pinMult (s : ℝ) (j : ℕ) :
    Continuous fun z => (pinMult s (chartRho z) j : ℂ) := by
  unfold pinMult
  exact Complex.continuous_ofReal.comp <|
    (continuous_const.div continuous_chartRho fun z => (chartRho_pos z).ne').rpow_const
      fun z => Or.inl (div_pos (by positivity) (chartRho_pos z)).ne'

/-- The coherent orbital coefficients are continuous in `z`. -/
private lemma continuous_coherentVec (q j : ℕ) : Continuous fun z => coherentVec q z j := by
  unfold coherentVec
  exact (Complex.continuous_ofReal.comp <| continuous_const.mul <|
    (Real.continuous_sqrt.comp <| continuous_const.sub <|
      (continuous_norm.pow 2).div_const _).pow _).mul
    ((Complex.continuous_conj.div_const _).pow _)

/-- The excited orbital coefficients are continuous in `z`. -/
private lemma continuous_excitedVec (q j : ℕ) : Continuous fun z => excitedVec q z j := by
  unfold excitedVec
  have hs : Continuous fun z : ℂ => (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) :=
    Complex.continuous_ofReal.comp <| Real.continuous_sqrt.comp <|
      continuous_const.sub <| (continuous_norm.pow 2).div_const _
  have hw : Continuous fun z : ℂ => conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ) :=
    Complex.continuous_conj.div_const _
  exact continuous_const.mul <|
    ((continuous_const.mul (hs.pow _)).mul (hw.pow _)).sub
      (((continuous_const.mul (continuous_id.div_const _)).mul (hs.pow _)).mul (hw.pow _))

/-- Every matrix entry of `fieldOp q (f z)` is continuous when `f` is continuous in `z`. -/
private lemma continuous_fieldOp_entry {q : ℕ} {f : ℂ → ℕ → ℂ}
    (hf : ∀ j, Continuous fun z => f z j) (S T : Occ q) :
    Continuous fun z => fieldOp q (f z) S T := by
  have heq : (fun z => fieldOp q (f z) S T) =
      fun z => ∑ j : Orbital q, conj (f z j.val) * annihilate q j S T := by
    funext z
    simp only [fieldOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact continuous_finset_sum _ fun j _ =>
    (Complex.continuous_conj.comp (hf j.val)).mul continuous_const

/-- Every matrix entry of `pinPair q s z` is continuous in `z`. -/
private lemma continuous_pinPair_entry (q : ℕ) (s : ℝ) (S T : Occ q) :
    Continuous fun z => pinPair q s z S T := by
  have hexc : ∀ j, Continuous fun z => pinVec s (excitedVec q) z j := fun j =>
    (continuous_pinMult s j).mul (continuous_excitedVec q j)
  have hcoh : ∀ j, Continuous fun z => pinVec s (coherentVec q) z j := fun j =>
    (continuous_pinMult s j).mul (continuous_coherentVec q j)
  have heq : (fun z => pinPair q s z S T) = fun z =>
      ∑ R : Occ q, fieldOp q (pinVec s (excitedVec q) z) S R *
        fieldOp q (pinVec s (coherentVec q) z) R T := by
    funext z
    simp [pinPair, Matrix.mul_apply]
  rw [heq]
  exact continuous_finset_sum _ fun R _ =>
    (continuous_fieldOp_entry hexc S R).mul (continuous_fieldOp_entry hcoh R T)

/-- Every matrix entry of `(pinPair q s z)ᴴ * pinPair q s z` is continuous in `z`. -/
private lemma continuous_pinPair_sq_entry (q : ℕ) (s : ℝ) (S T : Occ q) :
    Continuous fun z => ((pinPair q s z)ᴴ * pinPair q s z) S T := by
  have heq : (fun z => ((pinPair q s z)ᴴ * pinPair q s z) S T) = fun z =>
      ∑ R : Occ q, conj (pinPair q s z R S) * pinPair q s z R T := by
    funext z
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  rw [heq]
  exact continuous_finset_sum _ fun R _ =>
    (Complex.continuous_conj.comp (continuous_pinPair_entry q s R S)).mul
      (continuous_pinPair_entry q s R T)

/-- A globally continuous function is integrable on every open disk. -/
private lemma integrableOn_disk {f : ℂ → ℂ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (Metric.ball (0 : ℂ) r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
    Metric.ball_subset_closedBall

/-- The angular-momentum term in the potential integrand integrates to zero over the disk. -/
private lemma pathPot_angular_term_zero (q : ℕ) (s : ℝ) (S T : Occ q) :
    (Complex.I * (((∑ j ∈ T, j.val : ℕ) : ℂ) - ((∑ j ∈ S, j.val : ℕ) : ℂ))) *
      ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
        ((1 / (2 * chartRho z) : ℝ) : ℂ) * ((pinPair q s z)ᴴ * pinPair q s z) S T = 0 := by
  by_cases hM : ∑ j ∈ S, j.val = ∑ j ∈ T, j.val
  · simp [hM]
  · have hint0 : ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
        ((1 / (2 * chartRho z) : ℝ) : ℂ) * ((pinPair q s z)ᴴ * pinPair q s z) S T = 0 := by
      refine disk_integral_eq_zero_of_phase (Ne.symm hM) fun θ z => ?_
      rw [chartRho_rot, pinPair_sq_rot]
      ring
    rw [hint0, mul_zero]

/-- `C_q ∫ i(L* L' - L'* L) d²z = i[H(s), D]`: the affine part of the weight `½ log(1+j)` at `1 + j = ρ` drops
out by particle number conservation and rotation symmetry. -/
theorem pathPot_eq {q : ℕ} (hq : 1 ≤ q) (s : ℝ) :
    pathPot q s = Complex.I • (pathHam q s * logWeight q - logWeight q * pathHam q s) := by
  let _ := hq
  ext S T
  have hlog : logWeight q = diagSum q logHalf := secondQuant_diagonal q _
  rw [Matrix.smul_apply, smul_eq_mul, hlog, comm_diagSum_apply]
  unfold pathPot pathHam
  set r := Real.sqrt (2 * (q : ℝ))
  have hf : IntegrableOn (fun z => ((pinPair q s z)ᴴ * pinPair q s z) S T)
      (Metric.ball (0 : ℂ) r) :=
    integrableOn_disk (continuous_pinPair_sq_entry q s S T) r
  have hrho : Continuous fun z => ((1 / (2 * chartRho z) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp <|
      continuous_const.div (continuous_const.mul continuous_chartRho) fun z =>
        mul_ne_zero two_ne_zero (chartRho_pos z).ne'
  have hg : IntegrableOn (fun z =>
      ((1 / (2 * chartRho z) : ℝ) : ℂ) * ((pinPair q s z)ᴴ * pinPair q s z) S T)
      (Metric.ball (0 : ℂ) r) :=
    integrableOn_disk (hrho.mul (continuous_pinPair_sq_entry q s S T)) r
  have hfun : (fun z => (Complex.I • ((pinPair q s z)ᴴ * pinPairCurv q s z -
        (pinPairCurv q s z)ᴴ * pinPair q s z)) S T) =
      fun z =>
        (Complex.I * ((∑ j ∈ T, (logHalf j.val : ℂ)) - (∑ j ∈ S, (logHalf j.val : ℂ)))) *
          ((pinPair q s z)ᴴ * pinPair q s z) S T -
        (Complex.I * (((∑ j ∈ T, j.val : ℕ) : ℂ) - ((∑ j ∈ S, j.val : ℕ) : ℂ))) *
          (((1 / (2 * chartRho z) : ℝ) : ℂ) * ((pinPair q s z)ᴴ * pinPair q s z) S T) :=
    funext fun z => pinPair_curv_entry q s z S T
  rw [hfun, integral_sub (hf.const_mul _) (hg.const_mul _),
    integral_const_mul, integral_const_mul, pathPot_angular_term_zero q s S T, sub_zero]
  ring

/-- The pinning-path Hamiltonian is self-adjoint. -/
private lemma pathHam_isHermitian (q : ℕ) (s : ℝ) : (pathHam q s).IsHermitian := by
  ext S T
  simp only [Matrix.conjTranspose_apply, pathHam, Complex.star_def, map_mul, Complex.conj_ofReal]
  congr 1
  have hint : IntegrableOn (fun z => ((pinPair q s z)ᴴ * pinPair q s z) T S)
      (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :=
    integrableOn_disk (continuous_pinPair_sq_entry q s T S) _
  have hconj : ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      conj (((pinPair q s z)ᴴ * pinPair q s z) T S) =
      conj (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
        ((pinPair q s z)ᴴ * pinPair q s z) T S) := by
    simpa using Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  have hpt : (fun z => conj (((pinPair q s z)ᴴ * pinPair q s z) T S)) =
      fun z => ((pinPair q s z)ᴴ * pinPair q s z) S T := by
    funext z
    have hH : ((pinPair q s z)ᴴ * pinPair q s z)ᴴ = (pinPair q s z)ᴴ * pinPair q s z := by
      simp [Matrix.conjTranspose_mul]
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      congrArg (fun M : FockOp q => M S T) hH
  rw [← hconj, hpt]

/-- The Hamiltonian of the path is self-adjoint and preserves the particle number and the total angular
momentum. -/
theorem pathHam_symmetry {q : ℕ} (hq : 1 ≤ q) (s : ℝ) : (pathHam q s).IsHermitian ∧
    Shifts 0 (pathHam q s) ∧ ∀ S T : Occ q, pathHam q s S T ≠ 0 → ∑ j ∈ S, j.val = ∑ j ∈ T, j.val := by
  let _ := hq
  refine ⟨pathHam_isHermitian q s, ?_, ?_⟩
  · intro S T hne
    by_contra hcard
    apply hne
    have h0 : ∀ z, ((pinPair q s z)ᴴ * pinPair q s z) S T = 0 := fun z => by
      by_contra hz
      exact hcard (shifts_pinPair_sq q s z S T hz)
    simp [pathHam, h0]
  · intro S T hne
    by_contra hM
    apply hne
    have hint0 : ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
        ((pinPair q s z)ᴴ * pinPair q s z) S T = 0 :=
      disk_integral_eq_zero_of_phase (Ne.symm hM) fun θ z => pinPair_sq_rot q s θ z S T
    unfold pathHam
    rw [hint0, mul_zero]

end LaughlinFQHE.Sphere
