/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CohRules

/-!
# The adjoint of a second quantization

`dΓ(A)* = dΓ(A*)` for an operator `A` of `H_LLL` that is given by localized coherent rows.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {A A' : (ℂ → ℂ) → ℂ → ℂ}

/-- The identity map is a bounded self-adjoint operator on `H_LLL` with norm bound `1`. -/
private lemma isLLLOp_id : IsLLLOp id id 1 where
  lll _ hvec := hvec
  lll' _ hvec := hvec
  adj _ _ _ _ := rfl
  nonneg := zero_le_one
  bound _ _ := by simp
  bound' _ _ := by simp

/-- The remainder of a smeared field after subtracting its first `cutoff` orbital terms. -/
private noncomputable def fieldRem (η : ℝ → ℝ) (vec : ℂ → ℂ) (cutoff : ℕ) : 𝔅 :=
  F.field η vec -
    ∑ idx ∈ Finset.range cutoff,
      conj (braket (fockBargmann idx) vec) • F.field η (fockBargmann idx)

include hη in
/-- Every smeared field expands as the series of its Fock-Bargmann orbital projections. -/
private lemma hasSum_field_fock {vec : ℂ → ℂ} (hvec : IsLLL vec) :
    HasSum (fun idx : ℕ => conj (braket (fockBargmann idx) vec) • F.field η (fockBargmann idx))
      (F.field η vec) :=
  F.hasSum_field_op hη isLLLOp_id hvec

include hη in
/-- Each orbital-expansion remainder has norm at most that of the smeared field. -/
private lemma norm_fieldRem_le {vec : ℂ → ℂ} (hvec : IsLLL vec) (cutoff : ℕ) :
    ‖F.fieldRem η vec cutoff‖ ≤ ‖F.field η vec‖ :=
  F.norm_field_sub_partial_le hη hvec (Finset.range cutoff)

include hη in
/-- The norm of each orbital-expansion remainder tends to zero as the cutoff grows. -/
private lemma tendsto_norm_fieldRem_zero {vec : ℂ → ℂ} (hvec : IsLLL vec) :
    Tendsto (fun cutoff => ‖F.fieldRem η vec cutoff‖) atTop (𝓝 0) := by
  have hsum : Tendsto (fun cutoff => ∑ idx ∈ Finset.range cutoff,
      conj (braket (fockBargmann idx) vec) • F.field η (fockBargmann idx))
      atTop (𝓝 (F.field η vec)) :=
    (F.hasSum_field_fock hη hvec).tendsto_sum_nat
  have hconst : Tendsto (fun _ : ℕ => F.field η vec) atTop (𝓝 (F.field η vec)) :=
    tendsto_const_nhds
  have hsub : Tendsto (fun cutoff => F.fieldRem η vec cutoff) atTop (𝓝 0) := by
    simpa [fieldRem, sub_self] using hconst.sub hsum
  simpa using hsub.norm

/-- Adjointness relates the orbital matrix elements of `A` and `A'` by complex conjugation. -/
private lemma braket_adj_eq (hA : IsCohOp A A') (row col : ℕ) :
    braket (fockBargmann row) (A' (fockBargmann col)) =
      conj (braket (fockBargmann col) (A (fockBargmann row))) := by
  rw [hA.adj _ _ (isLLL_fockBargmann col) (isLLL_fockBargmann row), conj_braket]

/-- Each truncated adjoint row sum splits into the finite matrix block plus a remainder sum. -/
private lemma star_partial_split (cutoff : ℕ) :
    (∑ row ∈ Finset.range cutoff,
        star (F.field η (fockBargmann row)) * F.field η (A (fockBargmann row))) =
      (∑ row ∈ Finset.range cutoff, ∑ col ∈ Finset.range cutoff,
        conj (braket (fockBargmann col) (A (fockBargmann row))) •
          (star (F.field η (fockBargmann row)) * F.field η (fockBargmann col))) +
      ∑ row ∈ Finset.range cutoff,
        star (F.field η (fockBargmann row)) * F.fieldRem η (A (fockBargmann row)) cutoff := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun row _ => ?_
  have hsplit : F.field η (A (fockBargmann row)) =
      (∑ col ∈ Finset.range cutoff,
        conj (braket (fockBargmann col) (A (fockBargmann row))) • F.field η (fockBargmann col)) +
        F.fieldRem η (A (fockBargmann row)) cutoff := by
    unfold fieldRem
    abel
  rw [hsplit, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [mul_smul_comm]

/-- Each truncated row sum for `A'` splits into the same finite block plus a remainder sum. -/
private lemma partial_split (hA : IsCohOp A A') (cutoff : ℕ) :
    (∑ col ∈ Finset.range cutoff,
        star (F.field η (A' (fockBargmann col))) * F.field η (fockBargmann col)) =
      (∑ row ∈ Finset.range cutoff, ∑ col ∈ Finset.range cutoff,
        conj (braket (fockBargmann col) (A (fockBargmann row))) •
          (star (F.field η (fockBargmann row)) * F.field η (fockBargmann col))) +
      ∑ col ∈ Finset.range cutoff,
        star (F.fieldRem η (A' (fockBargmann col)) cutoff) * F.field η (fockBargmann col) := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun col _ => ?_
  have hsplit : F.field η (A' (fockBargmann col)) =
      (∑ row ∈ Finset.range cutoff,
        conj (braket (fockBargmann row) (A' (fockBargmann col))) • F.field η (fockBargmann row)) +
        F.fieldRem η (A' (fockBargmann col)) cutoff := by
    unfold fieldRem
    abel
  rw [hsplit, star_add, add_mul, star_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun row _ => ?_
  have hconj : star (conj (braket (fockBargmann row) (A' (fockBargmann col)))) =
      braket (fockBargmann row) (A' (fockBargmann col)) := by
    rw [starRingEnd_apply, star_star]
  rw [star_smul, hconj, smul_mul_assoc, braket_adj_eq hA row col]

/-- The difference of the two truncated row sums reduces to the two remainder sums. -/
private lemma partial_sub_eq (hA : IsCohOp A A') (cutoff : ℕ) :
    (∑ row ∈ Finset.range cutoff,
        star (F.field η (fockBargmann row)) * F.field η (A (fockBargmann row))) -
      (∑ col ∈ Finset.range cutoff,
        star (F.field η (A' (fockBargmann col))) * F.field η (fockBargmann col)) =
      (∑ row ∈ Finset.range cutoff,
        star (F.field η (fockBargmann row)) * F.fieldRem η (A (fockBargmann row)) cutoff) -
      (∑ col ∈ Finset.range cutoff,
        star (F.fieldRem η (A' (fockBargmann col)) cutoff) * F.field η (fockBargmann col)) := by
  rw [F.star_partial_split (η := η) (A := A) cutoff,
      F.partial_split (η := η) hA cutoff, add_sub_add_left_eq_sub]

include hη in
/-- The adjoint row partial sums converge to `star (dΓ(A))`. -/
private lemma tendsto_star_partial (hA : IsCohOp A A') :
    Tendsto (fun cutoff => ∑ row ∈ Finset.range cutoff,
        star (F.field η (fockBargmann row)) * F.field η (A (fockBargmann row)))
      atTop (𝓝 (star (F.secondQuant η A))) := by
  have hsum := (F.hasSum_rows hη hA).tendsto_sum_nat
  have hstar := (continuous_star.tendsto (F.secondQuant η A)).comp hsum
  refine hstar.congr fun cutoff => ?_
  simp [Function.comp_apply, star_sum, star_mul]

include hη in
/-- The row partial sums for a coherent operator converge to its second quantization. -/
private lemma tendsto_partial (hA : IsCohOp A A') :
    Tendsto (fun cutoff => ∑ col ∈ Finset.range cutoff,
        star (F.field η (A (fockBargmann col))) * F.field η (fockBargmann col))
      atTop (𝓝 (F.secondQuant η A)) :=
  (F.hasSum_rows hη hA).tendsto_sum_nat

include hη in
/-- A tail block of remainder norms is bounded by the tail of the majorant series. -/
private lemma sum_Ico_norm_fieldRem_le {op : (ℂ → ℂ) → ℂ → ℂ}
    (hop : ∀ row, IsLLL (op (fockBargmann row)))
    (hsum : Summable fun row : ℕ => ‖F.field η (op (fockBargmann row))‖)
    {tailIdx cutoff : ℕ} (hleTail : tailIdx ≤ cutoff) :
    ∑ row ∈ Finset.Ico tailIdx cutoff, ‖F.fieldRem η (op (fockBargmann row)) cutoff‖ ≤
      (∑' row, ‖F.field η (op (fockBargmann row))‖) -
        ∑ row ∈ Finset.range tailIdx, ‖F.field η (op (fockBargmann row))‖ := by
  have hle1 : ∑ row ∈ Finset.Ico tailIdx cutoff,
      ‖F.fieldRem η (op (fockBargmann row)) cutoff‖ ≤
      ∑ row ∈ Finset.Ico tailIdx cutoff, ‖F.field η (op (fockBargmann row))‖ :=
    Finset.sum_le_sum fun row _ => F.norm_fieldRem_le hη (hop row) cutoff
  have hle2 := hsum.sum_le_tsum (Finset.range cutoff) (fun _ _ => norm_nonneg _)
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun row => ‖F.field η (op (fockBargmann row))‖) hleTail
  linarith

include hη in
/-- Summing the remainder norms over the first `cutoff` orbitals vanishes as `cutoff → ∞`. -/
private lemma tendsto_sum_norm_fieldRem {op : (ℂ → ℂ) → ℂ → ℂ}
    (hop : ∀ row, IsLLL (op (fockBargmann row)))
    (hsum : Summable fun row : ℕ => ‖F.field η (op (fockBargmann row))‖) :
    Tendsto (fun cutoff => ∑ row ∈ Finset.range cutoff,
        ‖F.fieldRem η (op (fockBargmann row)) cutoff‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨tailIdx, htail⟩ :=
    (Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat) (eps / 2) (half_pos heps)
  have hheadLim : Tendsto (fun cutoff => ∑ row ∈ Finset.range tailIdx,
      ‖F.fieldRem η (op (fockBargmann row)) cutoff‖) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.range tailIdx)
      (fun row _ => F.tendsto_norm_fieldRem_zero hη (hop row))
  obtain ⟨headIdx, hhead⟩ := (Metric.tendsto_atTop.mp hheadLim) (eps / 2) (half_pos heps)
  refine ⟨max tailIdx headIdx, fun cutoff hcut => ?_⟩
  have hleTail : tailIdx ≤ cutoff := le_trans (le_max_left _ _) hcut
  have hleHead : headIdx ≤ cutoff := le_trans (le_max_right _ _) hcut
  have hnonneg : 0 ≤ ∑ row ∈ Finset.range cutoff,
      ‖F.fieldRem η (op (fockBargmann row)) cutoff‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, ← Finset.sum_range_add_sum_Ico _ hleTail]
  have hheadLt : ∑ row ∈ Finset.range tailIdx,
      ‖F.fieldRem η (op (fockBargmann row)) cutoff‖ < eps / 2 := by
    have h1 := hhead cutoff hleHead
    have hnn : 0 ≤ ∑ row ∈ Finset.range tailIdx,
        ‖F.fieldRem η (op (fockBargmann row)) cutoff‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  have htailLe := F.sum_Ico_norm_fieldRem_le hη hop hsum hleTail
  have htailLt : (∑' row, ‖F.field η (op (fockBargmann row))‖) -
      ∑ row ∈ Finset.range tailIdx, ‖F.field η (op (fockBargmann row))‖ < eps / 2 := by
    have h1 := htail tailIdx le_rfl
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  linarith

include hη in
/-- The left-weighted remainder sum converges to zero in norm. -/
private lemma tendsto_rem_left {op : (ℂ → ℂ) → ℂ → ℂ}
    (hop : ∀ row, IsLLL (op (fockBargmann row)))
    (hsum : Summable fun row : ℕ => ‖F.field η (op (fockBargmann row))‖) :
    Tendsto (fun cutoff => ∑ row ∈ Finset.range cutoff,
        star (F.field η (fockBargmann row)) * F.fieldRem η (op (fockBargmann row)) cutoff)
      atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun cutoff => ?_) (F.tendsto_sum_norm_fieldRem hη hop hsum)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun row _ => ?_)
  calc ‖star (F.field η (fockBargmann row)) * F.fieldRem η (op (fockBargmann row)) cutoff‖
      ≤ ‖star (F.field η (fockBargmann row))‖ * ‖F.fieldRem η (op (fockBargmann row)) cutoff‖ :=
        norm_mul_le _ _
    _ = ‖F.field η (fockBargmann row)‖ * ‖F.fieldRem η (op (fockBargmann row)) cutoff‖ := by
        rw [norm_star]
    _ ≤ 1 * ‖F.fieldRem η (op (fockBargmann row)) cutoff‖ :=
        mul_le_mul_of_nonneg_right (F.norm_orb_le hη row) (norm_nonneg _)
    _ = ‖F.fieldRem η (op (fockBargmann row)) cutoff‖ := one_mul _

include hη in
/-- The right-weighted remainder sum converges to zero in norm. -/
private lemma tendsto_rem_right {op : (ℂ → ℂ) → ℂ → ℂ}
    (hop : ∀ col, IsLLL (op (fockBargmann col)))
    (hsum : Summable fun col : ℕ => ‖F.field η (op (fockBargmann col))‖) :
    Tendsto (fun cutoff => ∑ col ∈ Finset.range cutoff,
        star (F.fieldRem η (op (fockBargmann col)) cutoff) * F.field η (fockBargmann col))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun cutoff => ?_) (F.tendsto_sum_norm_fieldRem hη hop hsum)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun col _ => ?_)
  calc ‖star (F.fieldRem η (op (fockBargmann col)) cutoff) * F.field η (fockBargmann col)‖
      ≤ ‖star (F.fieldRem η (op (fockBargmann col)) cutoff)‖ * ‖F.field η (fockBargmann col)‖ :=
        norm_mul_le _ _
    _ = ‖F.fieldRem η (op (fockBargmann col)) cutoff‖ * ‖F.field η (fockBargmann col)‖ := by
        rw [norm_star]
    _ ≤ ‖F.fieldRem η (op (fockBargmann col)) cutoff‖ * 1 :=
        mul_le_mul_of_nonneg_left (F.norm_orb_le hη col) (norm_nonneg _)
    _ = ‖F.fieldRem η (op (fockBargmann col)) cutoff‖ := mul_one _

include hη in
/-- The norms of the smeared row fields `c(A ϕ_j)` are summable for a coherent operator `A`. -/
private lemma summable_norm_field_cohOp (hA : IsCohOp A A') :
    Summable fun row : ℕ => ‖F.field η (A (fockBargmann row))‖ := by
  have hrow : RowSummable A := rowSummable_cohOp hη F hA
  refine Summable.congr hrow fun row => ?_
  have hsq : ‖F.field η (A (fockBargmann row))‖ ^ 2 =
      (braket (A (fockBargmann row)) (A (fockBargmann row))).re :=
    F.norm_field hη (hA.lll _ (isLLL_fockBargmann row))
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

include hη in
/-- `dΓ(A)* = dΓ(A*)`. -/
theorem star_secondQuant (hA : IsCohOp A A') (hA' : IsCohOp A' A) :
    star (F.secondQuant η A) = F.secondQuant η A' := by
  have hS := F.tendsto_star_partial hη hA
  have hT := F.tendsto_partial hη hA'
  have hsubLim := hS.sub hT
  have hremLeft := F.tendsto_rem_left hη (fun row => hA.lll _ (isLLL_fockBargmann row))
    (F.summable_norm_field_cohOp hη hA)
  have hremRight := F.tendsto_rem_right hη (fun col => hA'.lll _ (isLLL_fockBargmann col))
    (F.summable_norm_field_cohOp hη hA')
  have hsubZero : Tendsto (fun cutoff =>
      (∑ row ∈ Finset.range cutoff,
          star (F.field η (fockBargmann row)) * F.field η (A (fockBargmann row))) -
        (∑ col ∈ Finset.range cutoff,
          star (F.field η (A' (fockBargmann col))) * F.field η (fockBargmann col)))
      atTop (𝓝 0) := by
    have hdiff : Tendsto (fun cutoff =>
        (∑ row ∈ Finset.range cutoff,
            star (F.field η (fockBargmann row)) * F.fieldRem η (A (fockBargmann row)) cutoff) -
          (∑ col ∈ Finset.range cutoff,
            star (F.fieldRem η (A' (fockBargmann col)) cutoff) * F.field η (fockBargmann col)))
        atTop (𝓝 0) := by
      simpa [sub_self] using hremLeft.sub hremRight
    exact hdiff.congr fun cutoff => (F.partial_sub_eq (η := η) hA cutoff).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique hsubLim hsubZero)

end LaughlinFQHE.Plane.SlotFermions
