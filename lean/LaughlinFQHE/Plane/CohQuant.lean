/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Plane.Conc
public import LaughlinFQHE.Plane.FieldLocal

/-!
# Second quantization through coherent states

For an operator `A` on `H_LLL` whose images `A k_z` are concentrated at `z` and decay in `z`,
`dΓ(A) = ∑_j c*(A ϕ_j) c(ϕ_j) = (1/2π) ∫ c*(A k_z) c(k_z) d²z`. So `dΓ(A)` is a rapidly local neutral
element of `A_LLL`, and it depends continuously on `A`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- `A` is an operator on `H_LLL` with adjoint `A'`, and `A k_z` is concentrated at `z` with a
constant that decays in `z` faster than every power. -/
structure IsCohOp (A A' : (ℂ → ℂ) → ℂ → ℂ) : Prop where
  lll : ∀ u, IsLLL u → IsLLL (A u)
  lll' : ∀ u, IsLLL u → IsLLL (A' u)
  adj : ∀ u v, IsLLL u → IsLLL v → braket u (A v) = braket (A' u) v
  decay : ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z,
    Conc D (C * ((1 + ‖z‖) ^ D)⁻¹) z (A (coherentState z))

/-- The reproducing identity evaluates the bracket with a coherent state. -/
private lemma braket_coherentState_eval {wave : ℂ → ℂ}
    (hwave : IsLLL wave) (center : ℂ) :
    braket (coherentState center) wave =
      (Real.sqrt (2 * Real.pi) : ℂ) * wave center := by
  have sqrt_ne_zero : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast
      (ne_of_gt (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)))
  have reproduction := congrFun (bergProj_self hwave) center
  rw [bergProj_eq_braket] at reproduction
  calc
    braket (coherentState center) wave =
        (Real.sqrt (2 * Real.pi) : ℂ) *
          ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            braket (coherentState center) wave) := by
      rw [← mul_assoc, mul_inv_cancel₀ sqrt_ne_zero, one_mul]
    _ = (Real.sqrt (2 * Real.pi) : ℂ) * wave center := by
      rw [reproduction]

/-- Two coherent-state brackets reproduce the pointwise inner-product integrand. -/
private lemma coherent_braket_product {wave : ℂ → ℂ}
    (hwave : IsLLL wave) (center : ℂ) (index : ℕ) :
    braket (coherentState center) (fockBargmann index) *
        braket wave (coherentState center) =
      ((2 * Real.pi : ℝ) : ℂ) *
        (conj (wave center) * fockBargmann index center) := by
  have squareRootSquare :
      (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = ((2 * Real.pi : ℝ) : ℂ) := by
    exact_mod_cast
      (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  rw [← conj_braket (coherentState center) wave,
    braket_coherentState_eval (isLLL_fockBargmann index) center,
    braket_coherentState_eval hwave center]
  simp only [map_mul, Complex.conj_ofReal]
  calc
    (Real.sqrt (2 * Real.pi) : ℂ) * fockBargmann index center *
        ((Real.sqrt (2 * Real.pi) : ℂ) * conj (wave center)) =
      (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 *
        (conj (wave center) * fockBargmann index center) := by ring
    _ = _ := by rw [squareRootSquare]

/-- Magnetic translation preserves the normalization of a coherent state. -/
private lemma braket_coherentState_self (center : ℂ) :
    braket (coherentState center) (coherentState center) = 1 := by
  simpa [coherentState_eq_magTrans, braket_fockBargmann] using
    (braket_magTrans (isLLL_fockBargmann 0) (isLLL_fockBargmann 0) center)

/-- Squaring the coherent recursion gives the Poisson recursion for coefficient masses. -/
private lemma coherentCoeff_norm_step (center : ℂ) (index : ℕ) :
    ((index : ℝ) + 1) * ‖coherentCoeff center (index + 1)‖ ^ 2 =
      (‖center‖ ^ 2 / 2) * ‖coherentCoeff center index‖ ^ 2 := by
  have step := (isCoherent_coherentCoeff center).step index (by simp)
  simp only [zero_mul, sub_zero, Real.sqrt_one, Complex.ofReal_one, mul_one] at step
  have stepNorm :
      Real.sqrt ((index : ℝ) + 1) * ‖coherentCoeff center (index + 1)‖ =
        (‖center‖ / Real.sqrt 2) * ‖coherentCoeff center index‖ := by
    simpa only [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] using congrArg norm step
  have squaredStep :
      (Real.sqrt ((index : ℝ) + 1) *
        ‖coherentCoeff center (index + 1)‖) ^ (2 : ℕ) =
      ((‖center‖ / Real.sqrt 2) *
        ‖coherentCoeff center index‖) ^ (2 : ℕ) :=
    congrArg (fun value : ℝ => value ^ (2 : ℕ)) stepNorm
  rw [mul_pow, mul_pow, div_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (index : ℝ) + 1),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at squaredStep
  exact squaredStep

/-- The first moment of every initial coefficient section is bounded by the mean. -/
private lemma coherentCoeff_first_moment_le (center : ℂ) (count : ℕ) :
    ∑ index ∈ Finset.range count,
      (index : ℝ) * ‖coherentCoeff center index‖ ^ 2 ≤ ‖center‖ ^ 2 / 2 := by
  rcases count with _ | count
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, zero_add]
    simp_rw [coherentCoeff_norm_step]
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity)
      ((isCoherent_coherentCoeff center).bound (Finset.range count))

/-- The second-moment summand also satisfies a shifted first-moment identity. -/
private lemma coherentCoeff_second_step (center : ℂ) (index : ℕ) :
    ((index : ℝ) + 1) ^ 2 * ‖coherentCoeff center (index + 1)‖ ^ 2 =
      (‖center‖ ^ 2 / 2) *
        ((index : ℝ) * ‖coherentCoeff center index‖ ^ 2 +
          ‖coherentCoeff center index‖ ^ 2) := by
  calc
    ((index : ℝ) + 1) ^ 2 * ‖coherentCoeff center (index + 1)‖ ^ 2 =
        ((index : ℝ) + 1) *
          (((index : ℝ) + 1) * ‖coherentCoeff center (index + 1)‖ ^ 2) := by
      ring
    _ = (‖center‖ ^ 2 / 2) *
        ((index : ℝ) * ‖coherentCoeff center index‖ ^ 2 +
          ‖coherentCoeff center index‖ ^ 2) := by
      rw [coherentCoeff_norm_step]
      ring

/-- The second moment of every initial coefficient section is bounded by `m(m+1)`. -/
private lemma coherentCoeff_second_moment_le (center : ℂ) (count : ℕ) :
    ∑ index ∈ Finset.range count,
      (index : ℝ) ^ 2 * ‖coherentCoeff center index‖ ^ 2 ≤
        (‖center‖ ^ 2 / 2) * (‖center‖ ^ 2 / 2 + 1) := by
  have meanNonneg : (0 : ℝ) ≤ ‖center‖ ^ 2 / 2 := by positivity
  rcases count with _ | count
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_pow,
      zero_mul, add_zero, zero_add]
    simp_rw [coherentCoeff_second_step]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simpa using
      (mul_le_mul_of_nonneg_left
        (add_le_add (coherentCoeff_first_moment_le center count)
          ((isCoherent_coherentCoeff center).bound (Finset.range count)))
        meanNonneg)

/-- Combining the first two moments controls the squared linear weight on initial sections. -/
private lemma coherentCoeff_weighted_range_le (center : ℂ) (count : ℕ) :
    ∑ index ∈ Finset.range count,
      ((index : ℝ) + 1) ^ 2 * ‖coherentCoeff center index‖ ^ 2 ≤
        (‖center‖ ^ 2 / 2) ^ 2 + 3 * (‖center‖ ^ 2 / 2) + 1 := by
  have split (index : ℕ) :
      ((index : ℝ) + 1) ^ 2 * ‖coherentCoeff center index‖ ^ 2 =
        (index : ℝ) ^ 2 * ‖coherentCoeff center index‖ ^ 2 +
          2 * ((index : ℝ) * ‖coherentCoeff center index‖ ^ 2) +
          ‖coherentCoeff center index‖ ^ 2 := by
    ring
  simp_rw [split, Finset.sum_add_distrib, ← Finset.mul_sum]
  have firstMoment := coherentCoeff_first_moment_le center count
  have secondMoment := coherentCoeff_second_moment_le center count
  have mass := (isCoherent_coherentCoeff center).bound (Finset.range count)
  nlinarith

/-- Nonnegativity extends the weighted moment estimate to arbitrary finite sections. -/
private lemma coherentCoeff_weighted_sum_le (center : ℂ) (indices : Finset ℕ) :
    ∑ index ∈ indices,
      ((index : ℝ) + 1) ^ 2 * ‖coherentCoeff center index‖ ^ 2 ≤
        (‖center‖ ^ 2 / 2) ^ 2 + 3 * (‖center‖ ^ 2 / 2) + 1 := by
  have subsetRange : indices ⊆ Finset.range (indices.sup id + 1) := by
    intro index hindex
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hindex))
  calc
    _ ≤ ∑ index ∈ Finset.range (indices.sup id + 1),
        ((index : ℝ) + 1) ^ 2 * ‖coherentCoeff center index‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg subsetRange (fun _ _ _ => by positivity)
    _ ≤ _ := coherentCoeff_weighted_range_le center _

/-- The reciprocal squared linear weights have a finite total mass. -/
private noncomputable def coherentInverseWeightSum : ℝ :=
  ∑' index : ℕ, (((index : ℝ) + 1) ^ 2)⁻¹

/-- The reciprocal-weight total is nonnegative. -/
private lemma coherentInverseWeightSum_nonneg : 0 ≤ coherentInverseWeightSum := by
  exact tsum_nonneg fun _ => by positivity

/-- Every finite reciprocal-weight sum is bounded by the total mass. -/
private lemma coherent_inverse_weight_sum_le (indices : Finset ℕ) :
    ∑ index ∈ indices, (((index : ℝ) + 1) ^ 2)⁻¹ ≤
      coherentInverseWeightSum := by
  have summableWeights :
      Summable (fun index : ℕ => (((index : ℝ) + 1) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).2
        (Real.summable_nat_pow_inv.2 (by norm_num : 1 < (2 : ℕ))))
  exact summableWeights.sum_le_tsum indices (fun _ _ => by positivity)

/-- Weighted Cauchy–Schwarz bounds the square of a finite absolute coefficient sum. -/
private lemma sum_norm_coherentCoeff_sq_le (center : ℂ) (indices : Finset ℕ) :
    (∑ index ∈ indices, ‖coherentCoeff center index‖) ^ 2 ≤
      coherentInverseWeightSum *
        ((‖center‖ ^ 2 / 2) ^ 2 + 3 * (‖center‖ ^ 2 / 2) + 1) := by
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq indices
    (fun index => ((index : ℝ) + 1)⁻¹)
    (fun index => ((index : ℝ) + 1) * ‖coherentCoeff center index‖)
  have productIdentity :
      (∑ index ∈ indices,
        ((index : ℝ) + 1)⁻¹ *
          (((index : ℝ) + 1) * ‖coherentCoeff center index‖)) =
        ∑ index ∈ indices, ‖coherentCoeff center index‖ := by
    apply Finset.sum_congr rfl
    intro index _
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (index : ℝ) + 1 ≠ 0), one_mul]
  rw [productIdentity] at cauchy
  simp only [mul_pow, inv_pow] at cauchy
  exact cauchy.trans
    (mul_le_mul (coherent_inverse_weight_sum_le indices)
      (coherentCoeff_weighted_sum_le center indices)
      (Finset.sum_nonneg fun _ _ => by positivity)
      coherentInverseWeightSum_nonneg)

/-- The Poisson moment polynomial is bounded by a quartic radial weight. -/
private lemma coherent_mean_polynomial_le (center : ℂ) :
    (‖center‖ ^ 2 / 2) ^ 2 + 3 * (‖center‖ ^ 2 / 2) + 1 ≤
      2 * (1 + ‖center‖) ^ 4 := by
  have normNonneg := norm_nonneg center
  nlinarith [sq_nonneg (‖center‖ ^ 2), pow_nonneg normNonneg 3]

/-- The coefficients of a coherent state are absolutely summable, with a polynomial bound. -/
theorem sum_norm_coherentCoeff_le : ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (S : Finset ℕ),
    ∑ j ∈ S, ‖coherentCoeff z j‖ ≤ C * (1 + ‖z‖) ^ 2 := by
  have weightNonneg := coherentInverseWeightSum_nonneg
  refine ⟨coherentInverseWeightSum + 1, by positivity, ?_⟩
  intro center indices
  have scalarBound :
      2 * coherentInverseWeightSum ≤ (coherentInverseWeightSum + 1) ^ 2 := by
    nlinarith [sq_nonneg coherentInverseWeightSum]
  have squaredBound :
      (∑ index ∈ indices, ‖coherentCoeff center index‖) ^ 2 ≤
        ((coherentInverseWeightSum + 1) * (1 + ‖center‖) ^ 2) ^ 2 := by
    calc
      _ ≤ coherentInverseWeightSum *
          ((‖center‖ ^ 2 / 2) ^ 2 + 3 * (‖center‖ ^ 2 / 2) + 1) :=
        sum_norm_coherentCoeff_sq_le center indices
      _ ≤ coherentInverseWeightSum * (2 * (1 + ‖center‖) ^ 4) :=
        mul_le_mul_of_nonneg_left (coherent_mean_polynomial_le center) weightNonneg
      _ = (2 * coherentInverseWeightSum) * ((1 + ‖center‖) ^ 2) ^ 2 := by
        ring
      _ ≤ (coherentInverseWeightSum + 1) ^ 2 * ((1 + ‖center‖) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right scalarBound (sq_nonneg _)
      _ = ((coherentInverseWeightSum + 1) * (1 + ‖center‖) ^ 2) ^ 2 := by
        ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp squaredBound

/-- Reversing a coherent-state bracket does not change the coefficient norm. -/
private lemma norm_braket_coherent_fock (center : ℂ) (index : ℕ) :
    ‖braket (coherentState center) (fockBargmann index)‖ =
      ‖coherentCoeff center index‖ := by
  rw [← conj_braket (fockBargmann index) (coherentState center),
    Complex.norm_conj, coeff_coherentState]

/-- Each coefficient of a normalized coherent state has norm at most one. -/
private lemma norm_coherentCoeff_le_one (center : ℂ) (index : ℕ) :
    ‖coherentCoeff center index‖ ≤ 1 := by
  have massBound := (isCoherent_coherentCoeff center).bound {index}
  simp only [Finset.sum_singleton] at massBound
  nlinarith [norm_nonneg (coherentCoeff center index)]

/-- Concentration at a larger order implies concentration at every smaller order. -/
private lemma conc_lower_order {lowerOrder upperOrder : ℕ}
    {constant : ℝ} {center : ℂ} {wave : ℂ → ℂ}
    (horder : lowerOrder ≤ upperOrder) (hconstant : 0 ≤ constant)
    (hconcentration : Conc upperOrder constant center wave) :
    Conc lowerOrder constant center wave := by
  intro position
  have baseAtLeastOne : 1 ≤ 1 + ‖position - center‖ := by
    linarith [norm_nonneg (position - center)]
  have powerBound :
      (1 + ‖position - center‖) ^ lowerOrder ≤
        (1 + ‖position - center‖) ^ upperOrder :=
    pow_le_pow_right₀ baseAtLeastOne horder
  have inverseBound :
      ((1 + ‖position - center‖) ^ upperOrder)⁻¹ ≤
        ((1 + ‖position - center‖) ^ lowerOrder)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa only [one_mul] using powerBound
  exact (hconcentration position).trans
    (mul_le_mul_of_nonneg_left inverseBound hconstant)

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {A A' : (ℂ → ℂ) → ℂ → ℂ}

/-- The smeared fields `c(A k_z)` are localized at `z`, with constants that decay in `z`. -/
theorem locBd_field_conc (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (z : ℂ) (C : ℝ) (u : ℂ → ℂ), 0 < C →
    Conc (D + 8) C z u → (F.roof hη).LocBd z D (c * C) (F.field η u) := by
  obtain ⟨coefficientConstant, coefficientConstant_pos, coefficientBound⟩ :=
    conc_coeff hη (D + 4)
  obtain ⟨smearConstant, smearConstant_pos, smearBound⟩ :=
    F.locBd_smear hη D
  refine ⟨smearConstant * coefficientConstant,
    mul_pos smearConstant_pos coefficientConstant_pos, ?_⟩
  intro z C u hC hu
  have concentration : Conc ((D + 4) + 4) C z u := by
    simpa only [Nat.add_assoc] using hu
  have coefficientDecay : ∀ slot : Slot,
      ‖braket u (atomFn η slot)‖ ≤
        (coefficientConstant * C) * ((1 + ‖z - slot.center‖) ^ (D + 4))⁻¹ := by
    intro slot
    exact coefficientBound z C u slot hC.le concentration
  have localization :=
    (smearBound z (coefficientConstant * C)
      (fun slot => braket u (atomFn η slot))
      (mul_pos coefficientConstant_pos hC) coefficientDecay).2
  simpa only [field, mul_assoc] using localization

/-- A pointwise convergent slot sum with continuous scalar coefficients is strongly measurable. -/
private lemma stronglyMeasurable_slot_sum
    (coefficients : ℂ → Slot → ℂ) (modes : Slot → 𝔅)
    (hcoefficients : ∀ slot, Continuous fun center => coefficients center slot)
    (hsummable : ∀ center,
      Summable fun slot => coefficients center slot • modes slot) :
    StronglyMeasurable fun center => ∑' slot, coefficients center slot • modes slot := by
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset Slot))
    (f := fun finiteSlots center =>
      ∑ slot ∈ finiteSlots, coefficients center slot • modes slot)
    (fun finiteSlots => ?_)
    (tendsto_pi_nhds.mpr fun center => (hsummable center).hasSum)
  exact Finset.stronglyMeasurable_fun_sum _ fun slot _ =>
    (hcoefficients slot).stronglyMeasurable.smul_const _

include hη in
/-- Adjointness turns a field coefficient into evaluation of an LLL function. -/
private lemma cohOp_field_coefficient (hA : IsCohOp A A')
    (center : ℂ) (slot : Slot) :
    braket (A (coherentState center)) (atomFn η slot) =
      (Real.sqrt (2 * Real.pi) : ℂ) * A' (atomFn η slot) center := by
  calc
    braket (A (coherentState center)) (atomFn η slot) =
        conj (braket (atomFn η slot) (A (coherentState center))) :=
      (conj_braket _ _).symm
    _ = conj (braket (A' (atomFn η slot)) (coherentState center)) := by
      rw [hA.adj (atomFn η slot) (coherentState center)
        (isLLL_atomFn hη slot) (isLLL_coherentState center)]
    _ = braket (coherentState center) (A' (atomFn η slot)) :=
      conj_braket _ _
    _ = (Real.sqrt (2 * Real.pi) : ℂ) * A' (atomFn η slot) center :=
      braket_coherentState_eval (hA.lll' _ (isLLL_atomFn hη slot)) center

include hη in
/-- Each slot coefficient of the coherent operator field is continuous. -/
private lemma continuous_cohOp_field_coefficient
    (hA : IsCohOp A A') (slot : Slot) :
    Continuous fun center => braket (A (coherentState center)) (atomFn η slot) := by
  have coefficientIdentity :
      (fun center => braket (A (coherentState center)) (atomFn η slot)) =
        (fun center =>
          (Real.sqrt (2 * Real.pi) : ℂ) * A' (atomFn η slot) center) := by
    funext center
    exact cohOp_field_coefficient hη hA center slot
  rw [coefficientIdentity]
  exact continuous_const.mul (hA.lll' _ (isLLL_atomFn hη slot)).continuous

include hη in
/-- `z ↦ c(A k_z)` is strongly measurable. -/
theorem stronglyMeasurable_field_cohOp (hA : IsCohOp A A') :
    StronglyMeasurable fun z => F.field η (A (coherentState z)) := by
  change StronglyMeasurable (fun center => ∑' slot : Slot,
    braket (A (coherentState center)) (atomFn η slot) • F.a slot)
  apply stronglyMeasurable_slot_sum
  · intro slot
    exact continuous_cohOp_field_coefficient hη hA slot
  · intro center
    exact F.summable_field hη (hA.lll _ (isLLL_coherentState center))

include hη in
/-- The coherent-state field is strongly measurable without an operator decay hypothesis. -/
private lemma stronglyMeasurable_field_coherentState :
    StronglyMeasurable fun center => F.field η (coherentState center) := by
  change StronglyMeasurable (fun center => ∑' slot : Slot,
    braket (coherentState center) (atomFn η slot) • F.a slot)
  apply stronglyMeasurable_slot_sum
  · intro slot
    have coefficientIdentity :
        (fun center => braket (coherentState center) (atomFn η slot)) =
          (fun center =>
            (Real.sqrt (2 * Real.pi) : ℂ) * atomFn η slot center) := by
      funext center
      exact braket_coherentState_eval (isLLL_atomFn hη slot) center
    rw [coefficientIdentity]
    exact continuous_const.mul (isLLL_atomFn hη slot).continuous
  · intro center
    exact F.summable_field hη (isLLL_coherentState center)

include hη in
/-- The field norm is the square root of the self-bracket. -/
private lemma norm_field_eq_sqrt {wave : ℂ → ℂ} (hwave : IsLLL wave) :
    ‖F.field η wave‖ = Real.sqrt (braket wave wave).re := by
  rw [← F.norm_field hη hwave, Real.sqrt_sq (norm_nonneg _)]

include hη in
/-- A normalized coherent state gives a field of norm one. -/
private lemma norm_field_coherentState (center : ℂ) :
    ‖F.field η (coherentState center)‖ = 1 := by
  rw [norm_field_eq_sqrt F hη (isLLL_coherentState center),
    braket_coherentState_self]
  norm_num

include hη in
/-- Concentration of order four gives an integrable decay bound for the field norm. -/
private lemma norm_field_cohOp_decay (hA : IsCohOp A A') :
    ∃ fieldConstant : ℝ, 0 < fieldConstant ∧ ∀ center : ℂ,
      ‖F.field η (A (coherentState center))‖ ≤
        fieldConstant * ((1 + ‖center‖) ^ 4)⁻¹ := by
  obtain ⟨normConstant, normConstant_pos, concentrationBound⟩ := memLp_of_conc
  obtain ⟨decayConstant, decayConstant_pos, decayBound⟩ := hA.decay 4
  refine ⟨normConstant * decayConstant,
    mul_pos normConstant_pos decayConstant_pos, ?_⟩
  intro center
  have imageLLL := hA.lll _ (isLLL_coherentState center)
  have normBound :=
    (concentrationBound center
      (decayConstant * ((1 + ‖center‖) ^ 4)⁻¹)
      (A (coherentState center))
      (by positivity) (decayBound center)
      imageLLL.continuous.aestronglyMeasurable).2
  rw [norm_field_eq_sqrt F hη imageLLL]
  simpa only [mul_assoc] using normBound

include hη in
/-- The integrand of the coherent form is integrable. -/
theorem integrable_cohOp (hA : IsCohOp A A') : Integrable fun z =>
    star (F.field η (A (coherentState z))) * F.field η (coherentState z) := by
  obtain ⟨fieldConstant, _, fieldBound⟩ := norm_field_cohOp_decay F hη hA
  have integrableBound : Integrable
      (fun center : ℂ => fieldConstant * ((1 + ‖center‖) ^ 4)⁻¹) := by
    simpa only [sub_zero] using
      (Abstract.integrable_decay (0 : ℂ)).const_mul fieldConstant
  refine integrableBound.mono'
    ((F.stronglyMeasurable_field_cohOp hη hA).star.mul
      (stronglyMeasurable_field_coherentState F hη)).aestronglyMeasurable ?_
  filter_upwards [] with center
  calc
    ‖star (F.field η (A (coherentState center))) *
        F.field η (coherentState center)‖ ≤
        ‖star (F.field η (A (coherentState center)))‖ *
          ‖F.field η (coherentState center)‖ := norm_mul_le _ _
    _ = ‖F.field η (A (coherentState center))‖ := by
      rw [norm_star, norm_field_coherentState F hη center, mul_one]
    _ ≤ fieldConstant * ((1 + ‖center‖) ^ 4)⁻¹ := fieldBound center

include hη in
/-- Every decay order at least four also bounds the norm of the coherent operator field. -/
private lemma norm_field_cohOp_decay_order (hA : IsCohOp A A')
    {order : ℕ} (horder : 4 ≤ order) :
    ∃ fieldConstant : ℝ, 0 < fieldConstant ∧ ∀ center : ℂ,
      ‖F.field η (A (coherentState center))‖ ≤
        fieldConstant * ((1 + ‖center‖) ^ order)⁻¹ := by
  obtain ⟨normConstant, normConstant_pos, concentrationBound⟩ := memLp_of_conc
  obtain ⟨decayConstant, decayConstant_pos, decayBound⟩ := hA.decay order
  refine ⟨normConstant * decayConstant,
    mul_pos normConstant_pos decayConstant_pos, ?_⟩
  intro center
  have imageLLL := hA.lll _ (isLLL_coherentState center)
  have concentration :
      Conc 4 (decayConstant * ((1 + ‖center‖) ^ order)⁻¹)
        center (A (coherentState center)) :=
    conc_lower_order horder (by positivity) (decayBound center)
  have normBound :=
    (concentrationBound center
      (decayConstant * ((1 + ‖center‖) ^ order)⁻¹)
      (A (coherentState center)) (by positivity) concentration
      imageLLL.continuous.aestronglyMeasurable).2
  rw [norm_field_eq_sqrt F hη imageLLL]
  simpa only [mul_assoc] using normBound

include hη in
/-- Each orbital coefficient times the coherent creation field is integrable. -/
private lemma integrable_cohOp_orbital (hA : IsCohOp A A') (index : ℕ) :
    Integrable fun center : ℂ =>
      braket (coherentState center) (fockBargmann index) •
        star (F.field η (A (coherentState center))) := by
  have scalarContinuous :
      Continuous fun center => braket (coherentState center) (fockBargmann index) := by
    have scalarIdentity :
        (fun center => braket (coherentState center) (fockBargmann index)) =
          (fun center =>
            (Real.sqrt (2 * Real.pi) : ℂ) * fockBargmann index center) := by
      funext center
      exact braket_coherentState_eval (isLLL_fockBargmann index) center
    rw [scalarIdentity]
    exact continuous_const.mul (isLLL_fockBargmann index).continuous
  obtain ⟨fieldConstant, _, fieldBound⟩ := norm_field_cohOp_decay F hη hA
  have integrableBound : Integrable
      (fun center : ℂ => fieldConstant * ((1 + ‖center‖) ^ 4)⁻¹) := by
    simpa only [sub_zero] using
      (Abstract.integrable_decay (0 : ℂ)).const_mul fieldConstant
  have measurableIntegrand := scalarContinuous.stronglyMeasurable.smul
    (F.stronglyMeasurable_field_cohOp hη hA).star
  refine integrableBound.mono' measurableIntegrand.aestronglyMeasurable ?_
  filter_upwards [] with center
  rw [norm_smul, norm_star, norm_braket_coherent_fock]
  exact (mul_le_mul_of_nonneg_right
    (norm_coherentCoeff_le_one center index) (norm_nonneg _)).trans
      (by simpa only [one_mul] using fieldBound center)

include hη in
/-- Finite sums of orbital integrand norms have a common integrable radial majorant. -/
private lemma cohOp_orbital_integral_norm_bound (hA : IsCohOp A A') :
    ∃ envelopeConstant : ℝ, 0 < envelopeConstant ∧
      ∀ (center : ℂ) (indices : Finset ℕ),
        ∑ index ∈ indices,
          ‖braket (coherentState center) (fockBargmann index) •
            star (F.field η (A (coherentState center)))‖ ≤
          envelopeConstant * ((1 + ‖center‖) ^ 4)⁻¹ := by
  obtain ⟨coefficientConstant, coefficientConstant_pos, coefficientBound⟩ :=
    sum_norm_coherentCoeff_le
  obtain ⟨fieldConstant, fieldConstant_pos, fieldBound⟩ :=
    norm_field_cohOp_decay_order F hη hA (order := 6) (by norm_num)
  refine ⟨coefficientConstant * fieldConstant,
    mul_pos coefficientConstant_pos fieldConstant_pos, ?_⟩
  intro center indices
  have radius_ne : 1 + ‖center‖ ≠ 0 := by positivity
  have radialCancel :
      (1 + ‖center‖) ^ 2 * ((1 + ‖center‖) ^ 6)⁻¹ =
        ((1 + ‖center‖) ^ 4)⁻¹ := by
    field_simp [radius_ne] <;> ring
  have sumIdentity :
      (∑ index ∈ indices,
        ‖braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center)))‖) =
        (∑ index ∈ indices, ‖coherentCoeff center index‖) *
          ‖F.field η (A (coherentState center))‖ := by
    simp only [norm_smul, norm_star, norm_braket_coherent_fock, Finset.sum_mul]
  rw [sumIdentity]
  calc
    _ ≤ (coefficientConstant * (1 + ‖center‖) ^ 2) *
        (fieldConstant * ((1 + ‖center‖) ^ 6)⁻¹) :=
      mul_le_mul (coefficientBound center indices) (fieldBound center)
        (norm_nonneg _) (by positivity)
    _ = (coefficientConstant * fieldConstant) *
        ((1 + ‖center‖) ^ 2 * ((1 + ‖center‖) ^ 6)⁻¹) := by ring
    _ = _ := by rw [radialCancel]

include hη in
/-- The integral norms needed to exchange the orbital sum and integral are summable. -/
private lemma summable_cohOp_orbital_integral_norm (hA : IsCohOp A A') :
    Summable fun index : ℕ =>
      ∫ center : ℂ,
        ‖braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center)))‖ := by
  obtain ⟨envelopeConstant, _, envelopeBound⟩ :=
    cohOp_orbital_integral_norm_bound F hη hA
  have integrableBound : Integrable
      (fun center : ℂ => envelopeConstant * ((1 + ‖center‖) ^ 4)⁻¹) := by
    simpa only [sub_zero] using
      (Abstract.integrable_decay (0 : ℂ)).const_mul envelopeConstant
  apply summable_of_sum_le
    (fun index => integral_nonneg fun center => norm_nonneg _)
  intro indices
  calc
    _ = ∫ center : ℂ, ∑ index ∈ indices,
        ‖braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center)))‖ :=
      (integral_finsetSum indices fun index _ =>
        (integrable_cohOp_orbital F hη hA index).norm).symm
    _ ≤ ∫ center : ℂ, envelopeConstant * ((1 + ‖center‖) ^ 4)⁻¹ :=
      integral_mono
        (integrable_finsetSum indices fun index _ =>
          (integrable_cohOp_orbital F hη hA index).norm)
        integrableBound (fun center => envelopeBound center indices)

include hη in
/-- The scalar integral for each slot is its operator-image coefficient times `2π`. -/
private lemma cohOp_slot_orbital_integral (hA : IsCohOp A A')
    (index : ℕ) (slot : Slot) :
    (∫ center : ℂ,
      braket (coherentState center) (fockBargmann index) *
        braket (atomFn η slot) (A (coherentState center))) =
      ((2 * Real.pi : ℝ) : ℂ) *
        braket (atomFn η slot) (A (fockBargmann index)) := by
  have adjointImageLLL := hA.lll' _ (isLLL_atomFn hη slot)
  have integrandIdentity :
      (fun center : ℂ =>
        braket (coherentState center) (fockBargmann index) *
          braket (atomFn η slot) (A (coherentState center))) =
      (fun center : ℂ =>
        ((2 * Real.pi : ℝ) : ℂ) *
          (conj (A' (atomFn η slot) center) * fockBargmann index center)) := by
    funext center
    rw [hA.adj (atomFn η slot) (coherentState center)
      (isLLL_atomFn hη slot) (isLLL_coherentState center)]
    exact coherent_braket_product adjointImageLLL center index
  rw [integrandIdentity, integral_const_mul]
  change ((2 * Real.pi : ℝ) : ℂ) *
      braket (A' (atomFn η slot)) (fockBargmann index) =
    ((2 * Real.pi : ℝ) : ℂ) *
      braket (atomFn η slot) (A (fockBargmann index))
  rw [hA.adj (atomFn η slot) (fockBargmann index)
    (isLLL_atomFn hη slot) (isLLL_fockBargmann index)]

include hη in
/-- Every finite slot section has norm at most the norm of the full field. -/
private lemma norm_field_partial_sum_le {wave : ℂ → ℂ}
    (hwave : IsLLL wave) (slots : Finset Slot) :
    ‖∑ slot ∈ slots, braket wave (atomFn η slot) • F.a slot‖ ≤
      ‖F.field η wave‖ := by
  letI : Nontrivial 𝔅 := F.nontrivial_alg
  have totalSquare :
      ‖F.field η wave‖ ^ 2 =
        ∑' slot : Slot, ‖braket wave (atomFn η slot)‖ ^ 2 :=
    F.isCAR.norm_smear (summable_frame hη hwave)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [F.isCAR.norm_finite, totalSquare]
  exact (summable_frame hη hwave).sum_le_tsum slots (fun _ _ => by positivity)

include hη in
/-- The scalar coefficient of each slot in the orbital integral is integrable. -/
private lemma integrable_cohOp_slot_orbital (hA : IsCohOp A A')
    (index : ℕ) (slot : Slot) :
    Integrable fun center : ℂ =>
      braket (coherentState center) (fockBargmann index) *
        braket (atomFn η slot) (A (coherentState center)) := by
  have adjointImageLLL := hA.lll' _ (isLLL_atomFn hη slot)
  have integrandIdentity :
      (fun center : ℂ =>
        braket (coherentState center) (fockBargmann index) *
          braket (atomFn η slot) (A (coherentState center))) =
      (fun center : ℂ =>
        ((2 * Real.pi : ℝ) : ℂ) *
          (conj (A' (atomFn η slot) center) * fockBargmann index center)) := by
    funext center
    rw [hA.adj (atomFn η slot) (coherentState center)
      (isLLL_atomFn hη slot) (isLLL_coherentState center)]
    exact coherent_braket_product adjointImageLLL center index
  rw [integrandIdentity]
  exact (integrable_conj_mul adjointImageLLL.2
    (isLLL_fockBargmann index).2).const_mul _

include hη in
/-- Each finite slot approximation to the orbital integrand is integrable. -/
private lemma integrable_cohOp_finite_slot (hA : IsCohOp A A')
    (index : ℕ) (slots : Finset Slot) :
    Integrable fun center : ℂ =>
      braket (coherentState center) (fockBargmann index) •
        star (∑ slot ∈ slots,
          braket (A (coherentState center)) (atomFn η slot) • F.a slot) := by
  have integrableSum := integrable_finsetSum slots fun slot _ =>
    (integrable_cohOp_slot_orbital hη hA index slot).smul_const
      (star (F.a slot))
  simpa only [star_sum, star_smul, Complex.star_def, conj_braket,
    Finset.smul_sum, smul_smul] using integrableSum

include hη in
/-- Integration of a finite slot section gives the corresponding operator-image section. -/
private lemma cohOp_finite_slot_integral (hA : IsCohOp A A')
    (index : ℕ) (slots : Finset Slot) :
    (∫ center : ℂ,
      braket (coherentState center) (fockBargmann index) •
        star (∑ slot ∈ slots,
          braket (A (coherentState center)) (atomFn η slot) • F.a slot)) =
      ((2 * Real.pi : ℝ) : ℂ) •
        star (∑ slot ∈ slots,
          braket (A (fockBargmann index)) (atomFn η slot) • F.a slot) := by
  simp only [star_sum, star_smul, Complex.star_def, conj_braket,
    Finset.smul_sum, smul_smul]
  rw [integral_finsetSum slots (fun slot _ =>
    (integrable_cohOp_slot_orbital hη hA index slot).smul_const
      (star (F.a slot)))]
  simp only [integral_smul_const, cohOp_slot_orbital_integral hη hA index]

include hη in
/-- Finite slot orbital integrands are bounded by the norm of the full coherent field. -/
private lemma norm_cohOp_finite_slot_integrand_le (hA : IsCohOp A A')
    (center : ℂ) (index : ℕ) (slots : Finset Slot) :
    ‖braket (coherentState center) (fockBargmann index) •
        star (∑ slot ∈ slots,
          braket (A (coherentState center)) (atomFn η slot) • F.a slot)‖ ≤
      ‖F.field η (A (coherentState center))‖ := by
  rw [norm_smul, norm_star, norm_braket_coherent_fock]
  have partialBound := norm_field_partial_sum_le F hη
    (hA.lll _ (isLLL_coherentState center)) slots
  exact (mul_le_mul_of_nonneg_right
    (norm_coherentCoeff_le_one center index) (norm_nonneg _)).trans
      (by simpa only [one_mul] using partialBound)

include hη in
/-- Dominated convergence passes the finite slot resolution through the integral. -/
private lemma cohOp_orbital_integral_tendsto (hA : IsCohOp A A') (index : ℕ) :
    Tendsto (fun slots : Finset Slot =>
      ∫ center : ℂ,
        braket (coherentState center) (fockBargmann index) •
          star (∑ slot ∈ slots,
            braket (A (coherentState center)) (atomFn η slot) • F.a slot))
      atTop
      (𝓝 (∫ center : ℂ,
        braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center))))) := by
  obtain ⟨fieldConstant, _, fieldBound⟩ := norm_field_cohOp_decay F hη hA
  have integrableBound : Integrable
      (fun center : ℂ => fieldConstant * ((1 + ‖center‖) ^ 4)⁻¹) := by
    simpa only [sub_zero] using
      (Abstract.integrable_decay (0 : ℂ)).const_mul fieldConstant
  apply tendsto_integral_filter_of_dominated_convergence
    (fun center : ℂ => fieldConstant * ((1 + ‖center‖) ^ 4)⁻¹)
  all_goals first
  | exact integrableBound
  | exact Filter.Eventually.of_forall (fun slots =>
      (integrable_cohOp_finite_slot F hη hA index slots).aestronglyMeasurable)
  | exact Filter.Eventually.of_forall (fun slots =>
      Filter.Eventually.of_forall (fun center =>
        (norm_cohOp_finite_slot_integrand_le F hη hA center index slots).trans
          (fieldBound center)))
  | exact Filter.Eventually.of_forall (fun center =>
      tendsto_const_nhds.smul (Filter.Tendsto.star
        (F.summable_field hη (hA.lll _ (isLLL_coherentState center))).hasSum))

include hη in
/-- The coherent resolution reproduces the creation field of one operator image. -/
private lemma cohOp_orbital_integral (hA : IsCohOp A A') (index : ℕ) :
    star (F.field η (A (fockBargmann index))) =
      (((2 * Real.pi)⁻¹ : ℝ) • ∫ center : ℂ,
        braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center)))) := by
  have integralLimit := cohOp_orbital_integral_tendsto F hη hA index
  simp_rw [cohOp_finite_slot_integral F hη hA index] at integralLimit
  have fieldLimit := Filter.Tendsto.star
    (F.summable_field hη (hA.lll _ (isLLL_fockBargmann index))).hasSum
  have scaledFieldLimit :=
    fieldLimit.const_smul (((2 * Real.pi : ℝ) : ℂ))
  have integralIdentity := tendsto_nhds_unique integralLimit scaledFieldLimit
  have scalarCancel :
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,
      inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      Complex.ofReal_one]
  rw [integralIdentity, ← Complex.coe_smul, smul_smul, scalarCancel, one_smul]
  rfl

include hη in
/-- Each normalized orbital gives an annihilation field of norm one. -/
private lemma norm_field_fockBargmann (index : ℕ) :
    ‖F.field η (fockBargmann index)‖ = 1 := by
  rw [norm_field_eq_sqrt F hη (isLLL_fockBargmann index),
    braket_fockBargmann]
  norm_num

include hη in
/-- Multiplication by an orbital field preserves the summable integral-norm bound. -/
private lemma summable_cohOp_orbital_mul_integral_norm (hA : IsCohOp A A') :
    Summable fun index : ℕ =>
      ∫ center : ℂ,
        ‖(braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center)))) *
            F.field η (fockBargmann index)‖ := by
  refine Summable.of_nonneg_of_le
    (fun index => integral_nonneg fun center => norm_nonneg _)
    (fun index => ?_)
    (summable_cohOp_orbital_integral_norm F hη hA)
  apply integral_mono
    ((integrable_cohOp_orbital F hη hA index).mul_const
      (F.field η (fockBargmann index))).norm
    (integrable_cohOp_orbital F hη hA index).norm
  intro center
  calc
    _ ≤ ‖braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center)))‖ *
        ‖F.field η (fockBargmann index)‖ := norm_mul_le _ _
    _ = _ := by
      rw [norm_field_fockBargmann F hη index, mul_one]

include hη in
/-- The orbital expansion of the coherent field remains convergent after left multiplication. -/
private lemma hasSum_cohOp_orbital_integrand (center : ℂ) :
    HasSum (fun index : ℕ =>
      (braket (coherentState center) (fockBargmann index) •
        star (F.field η (A (coherentState center)))) *
          F.field η (fockBargmann index))
      (star (F.field η (A (coherentState center))) *
        F.field η (coherentState center)) := by
  simpa only [conj_braket, mul_smul_comm, smul_mul_assoc] using
    (F.hasSum_field_coeff hη (isLLL_coherentState center)).mul_left
      (star (F.field η (A (coherentState center))))

include hη in
/-- The single-orbital coherent resolution can be multiplied by its annihilation field. -/
private lemma cohOp_orbital_integral_mul (hA : IsCohOp A A') (index : ℕ) :
    star (F.field η (A (fockBargmann index))) * F.field η (fockBargmann index) =
      (((2 * Real.pi)⁻¹ : ℝ) • ∫ center : ℂ,
        (braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center)))) *
            F.field η (fockBargmann index)) := by
  rw [cohOp_orbital_integral F hη hA index, smul_mul_assoc]
  congr 1
  let rightMultiplier : 𝔅 →L[ℂ] 𝔅 :=
    ContinuousLinearMap.mulLeftRight ℂ 𝔅 1 (F.field η (fockBargmann index))
  have integralIdentity :=
    rightMultiplier.integral_comp_comm (integrable_cohOp_orbital F hη hA index)
  simpa [rightMultiplier, ContinuousLinearMap.mulLeftRight] using integralIdentity.symm

include hη in
/-- **The coherent form of the second quantization.** -/
theorem hasSum_secondQuant (hA : IsCohOp A A') :
    HasSum (fun j : ℕ => star (F.field η (A (fockBargmann j))) * F.field η (fockBargmann j))
      (((2 * Real.pi)⁻¹ : ℝ) • ∫ z, star (F.field η (A (coherentState z))) *
        F.field η (coherentState z)) := by
  have integralSum := hasSum_integral_of_summable_integral_norm
    (fun index => (integrable_cohOp_orbital F hη hA index).mul_const
      (F.field η (fockBargmann index)))
    (summable_cohOp_orbital_mul_integral_norm F hη hA)
  have integrandIdentity :
      (fun center : ℂ => ∑' index : ℕ,
        (braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center)))) *
            F.field η (fockBargmann index)) =
        (fun center => star (F.field η (A (coherentState center))) *
          F.field η (coherentState center)) := by
    funext center
    exact (hasSum_cohOp_orbital_integrand F hη center).tsum_eq
  rw [integrandIdentity] at integralSum
  have scaledSum := integralSum.const_smul (((2 * Real.pi)⁻¹ : ℝ))
  have termIdentity :
      (fun index : ℕ =>
        star (F.field η (A (fockBargmann index))) *
          F.field η (fockBargmann index)) =
        (fun index : ℕ => (((2 * Real.pi)⁻¹ : ℝ) • ∫ center : ℂ,
          (braket (coherentState center) (fockBargmann index) •
            star (F.field η (A (coherentState center)))) *
              F.field η (fockBargmann index))) := by
    funext index
    exact cohOp_orbital_integral_mul F hη hA index
  rw [termIdentity]
  exact scaledSum

/-- The rows are absolutely summable, so `A` is trace class. -/
theorem rowSummable_cohOp (hη : IsCutoff η) (F : SlotFermions 𝔅) (hA : IsCohOp A A') :
    RowSummable A := by
  have integralSummable := summable_cohOp_orbital_integral_norm F hη hA
  unfold RowSummable
  refine Summable.of_nonneg_of_le
    (fun index => Real.sqrt_nonneg _)
    (fun index => ?_)
    (integralSummable.mul_left ((2 * Real.pi)⁻¹))
  calc
    Real.sqrt (braket (A (fockBargmann index)) (A (fockBargmann index))).re =
        ‖star (F.field η (A (fockBargmann index)))‖ := by
      rw [norm_star, norm_field_eq_sqrt F hη
        (hA.lll _ (isLLL_fockBargmann index))]
    _ = ‖(((2 * Real.pi)⁻¹ : ℝ) • ∫ center : ℂ,
        braket (coherentState center) (fockBargmann index) •
          star (F.field η (A (coherentState center))))‖ :=
      congrArg norm (cohOp_orbital_integral F hη hA index)
    _ = (2 * Real.pi)⁻¹ *
        ‖∫ center : ℂ,
          braket (coherentState center) (fockBargmann index) •
            star (F.field η (A (coherentState center)))‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm _) (by positivity)

end SlotFermions

end LaughlinFQHE.Plane
