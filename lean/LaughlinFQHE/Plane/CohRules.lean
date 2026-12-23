/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CohQuant
public import LaughlinFQHE.Plane.InvarianceCore

/-!
# Rules for the second quantization

Commutators with fields, products of operators, commutators of two second quantizations, locality,
continuity in the operator and the expectation in a state with density matrix `Π/3`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- `A` is a bounded operator on `H_LLL` with adjoint `A'` and norm at most `M`. -/
structure IsLLLOp (A A' : (ℂ → ℂ) → ℂ → ℂ) (M : ℝ) : Prop where
  lll : ∀ u, IsLLL u → IsLLL (A u)
  lll' : ∀ u, IsLLL u → IsLLL (A' u)
  adj : ∀ u v, IsLLL u → IsLLL v → braket u (A v) = braket (A' u) v
  nonneg : 0 ≤ M
  bound : ∀ u, IsLLL u → (braket (A u) (A u)).re ≤ M ^ 2 * (braket u u).re
  bound' : ∀ u, IsLLL u → (braket (A' u) (A' u)).re ≤ M ^ 2 * (braket u u).re

lemma IsLLLOp.symm {A A' : (ℂ → ℂ) → ℂ → ℂ} {M : ℝ} (h : IsLLLOp A A' M) : IsLLLOp A' A M where
  lll := h.lll'
  lll' := h.lll
  adj u v hu hv := by rw [← conj_braket, ← h.adj v u hv hu, conj_braket]
  nonneg := h.nonneg
  bound := h.bound'
  bound' := h.bound

/-- Functions of `H_LLL` are determined by their inner products. -/
lemma eq_of_braket {u v : ℂ → ℂ} (hu : IsLLL u) (hv : IsLLL v)
    (h : ∀ w, IsLLL w → braket u w = braket v w) : u = v := by
  funext z
  refine (hasSum_fock hu z).unique ((hasSum_fock hv z).congr_fun fun j => ?_)
  rw [← conj_braket u, ← conj_braket v, h _ (isLLL_fockBargmann j)]

lemma IsLLLOp.sub_sum {A A' : (ℂ → ℂ) → ℂ → ℂ} {M : ℝ} (h : IsLLLOp A A' M) {ψ : ℂ → ℂ}
    (hψ : IsLLL ψ) {χ : ℕ → ℂ → ℂ} (hχ : ∀ j, IsLLL (χ j)) (s : Finset ℕ) (b : ℕ → ℂ) :
    A (fun z => ψ z - ∑ j ∈ s, b j * χ j z) = fun z => A ψ z - ∑ j ∈ s, b j * A (χ j) z := by
  have hl := isLLL_sub_sum hψ hχ s b
  refine eq_of_braket (h.lll _ hl) (isLLL_sub_sum (h.lll _ hψ) (fun j => h.lll _ (hχ j)) s b)
    fun w hw => ?_
  rw [← h.symm.adj _ _ hl hw, braket_sub_sum hψ (h.lll' _ hw) hχ,
    braket_sub_sum (h.lll _ hψ) hw fun j => h.lll _ (hχ j), h.symm.adj _ _ hψ hw]
  simp only [h.symm.adj _ _ (hχ _) hw]

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {A A' B B' : (ℂ → ℂ) → ℂ → ℂ} {M N : ℝ}

include hη

lemma norm_field_op_le (h : IsLLLOp A A' M) {u : ℂ → ℂ} (hu : IsLLL u) :
    ‖F.field η (A u)‖ ≤ M * ‖F.field η u‖ := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg h.nonneg (norm_nonneg _)) |>.2
  rw [mul_pow, F.norm_field hη (h.lll _ hu), F.norm_field hη hu]
  exact h.bound u hu

/-- The expansion of `c(A ψ)` in the fields `c(A ϕ_j)`. -/
lemma hasSum_field_op (h : IsLLLOp A A' M) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    HasSum (fun j : ℕ => conj (braket (fockBargmann j) ψ) • F.field η (A (fockBargmann j)))
      (F.field η (A ψ)) := by
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (F.hasSum_field_coeff hη hψ)).const_mul M
  rw [mul_zero] at h1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun s => ?_) h1)
  have h2 := F.norm_field_op_le hη h
    (isLLL_sub_sum hψ isLLL_fockBargmann s fun j => braket (fockBargmann j) ψ)
  rw [h.sub_sum hψ isLLL_fockBargmann, F.field_sub_sum hη (h.lll _ hψ)
    (fun j => h.lll _ (isLLL_fockBargmann j)), F.field_sub_sum hη hψ isLLL_fockBargmann] at h2
  rw [norm_sub_rev, norm_sub_rev _ (F.field η ψ)]
  exact h2

/-- `[c(u), c*(a) c(b)] = ⟨u, a⟩ c(b)`. -/
lemma field_comm_row {u a b : ℂ → ℂ} (hu : IsLLL u) (ha : IsLLL a) (hb : IsLLL b) :
    F.field η u * (star (F.field η a) * F.field η b) -
      star (F.field η a) * F.field η b * F.field η u = braket u a • F.field η b := by
  have h1 := F.field_car hη hu ha
  have h2 := F.field_anti hη hb hu
  have h3 : F.field η b * F.field η u = -(F.field η u * F.field η b) := eq_neg_of_add_eq_zero_left h2
  rw [mul_assoc (star _), h3, mul_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, ← add_mul, h1,
    smul_mul_assoc, one_mul]

/-- `[c*(a) c(b), c*(u)] = ⟨b, u⟩ c*(a)`. -/
lemma row_comm_star {u a b : ℂ → ℂ} (hu : IsLLL u) (ha : IsLLL a) (hb : IsLLL b) :
    star (F.field η a) * F.field η b * star (F.field η u) -
      star (F.field η u) * (star (F.field η a) * F.field η b) =
        braket b u • star (F.field η a) := by
  have h1 := F.field_car hη hb hu
  have h2 := congrArg star (F.field_anti hη ha hu)
  rw [star_add, star_mul, star_mul, star_zero] at h2
  have h3 : star (F.field η u) * star (F.field η a) = -(star (F.field η a) * star (F.field η u)) :=
    eq_neg_of_add_eq_zero_left h2
  rw [← mul_assoc (star (F.field η u)), h3, neg_mul, sub_neg_eq_add, mul_assoc, mul_assoc, ← mul_add,
    h1, mul_smul_comm, mul_one]

lemma hasSum_rows (hA : IsCohOp A A') : HasSum (fun j : ℕ =>
    star (F.field η (A (fockBargmann j))) * F.field η (fockBargmann j)) (F.secondQuant η A) :=
  (F.hasSum_secondQuant hη hA).summable.hasSum

lemma secondQuant_eq (hA : IsCohOp A A') : F.secondQuant η A = ((2 * Real.pi)⁻¹ : ℝ) •
    ∫ z, star (F.field η (A (coherentState z))) * F.field η (coherentState z) :=
  (F.hasSum_secondQuant hη hA).tsum_eq

/-- `[c(u), dΓ(A)] = c(A* u)`. -/
theorem field_comm_secondQuant (hA : IsCohOp A A') {u : ℂ → ℂ} (hu : IsLLL u) :
    F.field η u * F.secondQuant η A - F.secondQuant η A * F.field η u = F.field η (A' u) := by
  have h1 := F.hasSum_rows hη hA
  refine ((h1.mul_left (F.field η u)).sub (h1.mul_right (F.field η u))).unique
    ((F.hasSum_field_coeff hη (hA.lll' _ hu)).congr_fun fun j => ?_)
  rw [F.field_comm_row hη hu (hA.lll _ (isLLL_fockBargmann j)) (isLLL_fockBargmann j), conj_braket,
    hA.adj _ _ hu (isLLL_fockBargmann j)]

/-- `[dΓ(A), c*(u)] = c*(A u)`. -/
theorem secondQuant_comm_star (hA : IsCohOp A A') (h : IsLLLOp A A' M) {u : ℂ → ℂ} (hu : IsLLL u) :
    F.secondQuant η A * star (F.field η u) - star (F.field η u) * F.secondQuant η A =
      star (F.field η (A u)) := by
  have h1 := F.hasSum_rows hη hA
  refine ((h1.mul_right (star (F.field η u))).sub (h1.mul_left (star (F.field η u)))).unique
    ((F.hasSum_field_op hη h hu).star.congr_fun fun j => ?_)
  rw [F.row_comm_star hη hu (hA.lll _ (isLLL_fockBargmann j)) (isLLL_fockBargmann j), star_smul,
    Complex.star_def, Complex.conj_conj]

/-- `c*(A u) = (1/2π) ∫ ⟨k_z, u⟩ c*(A k_z) d²z`. -/
theorem star_field_eq_integral (hA : IsCohOp A A') (h : IsLLLOp A A' M) {u : ℂ → ℂ}
    (hu : IsLLL u) : star (F.field η (A u)) = ((2 * Real.pi)⁻¹ : ℝ) •
      ∫ z, braket (coherentState z) u • star (F.field η (A (coherentState z))) := by
  have h1 := (Abstract.commL (star (F.field η u))).integral_comp_comm (F.integrable_cohOp hη hA)
  rw [← F.secondQuant_comm_star hη hA h hu, F.secondQuant_eq hη hA, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, ← Abstract.commL_apply, ← h1]
  refine congrArg _ (integral_congr_ae (.of_forall fun z => ?_))
  exact F.row_comm_star hη hu (hA.lll _ (isLLL_coherentState z)) (isLLL_coherentState z)

/-- The remainder of the expansion of a field is not larger than the field. -/
lemma norm_field_sub_partial_le {v : ℂ → ℂ} (hv : IsLLL v) (s : Finset ℕ) :
    ‖F.field η v - ∑ j ∈ s, conj (braket (fockBargmann j) v) • F.field η (fockBargmann j)‖ ≤
      ‖F.field η v‖ := by
  have hl := isLLL_sub_sum hv isLLL_fockBargmann s fun j => braket (fockBargmann j) v
  have hc : ∀ k, braket (fockBargmann k)
      (fun z => v z - ∑ j ∈ s, braket (fockBargmann j) v * fockBargmann j z) =
        if k ∈ s then 0 else braket (fockBargmann k) v := fun k => by
    rw [← conj_braket, braket_sub_sum hv (isLLL_fockBargmann k) isLLL_fockBargmann, map_sub,
      conj_braket, map_sum]
    have h1 : ∀ j ∈ s, conj (conj (braket (fockBargmann j) v) *
        braket (fockBargmann j) (fockBargmann k)) =
          if j = k then braket (fockBargmann k) v else 0 := fun j _ => by
      rw [braket_fockBargmann]
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    by_cases hk : k ∈ s <;> simp [hk]
  rw [← F.field_sub_sum hη hv isLLL_fockBargmann]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [F.norm_field hη hl, F.norm_field hη hv]
  refine hasSum_le (fun k => ?_) (Complex.hasSum_re (hasSum_braket hl hl))
    (Complex.hasSum_re (hasSum_braket hv hv))
  rw [hc]
  by_cases hk : k ∈ s
  · simp only [hk, if_true, map_zero, zero_mul, Complex.zero_re]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · simp [hk]

lemma norm_field_coherentState_le (z : ℂ) : ‖F.field η (coherentState z)‖ ≤ 1 := by
  refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
  rw [F.norm_field hη (isLLL_coherentState z), coherentState_eq_magTrans,
    braket_magTrans (isLLL_fockBargmann 0) (isLLL_fockBargmann 0), braket_fockBargmann]
  simp

omit hη in
/-- `⟨k_z, u⟩ = √(2π) u(z)` on `H_LLL`. -/
lemma _root_.LaughlinFQHE.Plane.braket_coherentState {u : ℂ → ℂ} (hu : IsLLL u) (z : ℂ) :
    braket (coherentState z) u = (Real.sqrt (2 * Real.pi) : ℝ) * u z := by
  have h1 := bergProj_eq_braket u z
  rw [bergProj_self hu] at h1
  have h2 : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [h1, mul_inv_cancel_left₀ h2]

omit [CStarAlgebra 𝔅] hη in
lemma _root_.LaughlinFQHE.Plane.continuous_braket_coherentState {u : ℂ → ℂ} (hu : IsLLL u) :
    Continuous fun z => braket (coherentState z) u := by
  simp only [braket_coherentState hu]
  exact continuous_const.mul hu.continuous

/-- `z ↦ c(A k_z)` is strongly measurable for every bounded operator `A`. -/
lemma stronglyMeasurable_field_op (h : IsLLLOp A A' M) :
    StronglyMeasurable fun z => F.field η (A (coherentState z)) := by
  refine stronglyMeasurable_of_tendsto (u := atTop) (f := fun (n : ℕ) z => ∑ j ∈ Finset.range n,
    braket (coherentState z) (fockBargmann j) • F.field η (A (fockBargmann j))) (fun n => ?_)
    (tendsto_pi_nhds.mpr fun z => ?_)
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_braket_coherentState (isLLL_fockBargmann j)).smul
        continuous_const).stronglyMeasurable
  · have h1 := (F.hasSum_field_op hη h (isLLL_coherentState z)).tendsto_sum_nat
    simpa only [conj_braket] using h1

/-- The norm of the smeared fields decays in `z`. -/
lemma exists_norm_field_le (hB : IsCohOp B B') : ∃ C : ℝ, 0 < C ∧ ∀ z,
    ‖F.field η (B (coherentState z))‖ ≤ C * ((1 + ‖z‖) ^ 4)⁻¹ := by
  obtain ⟨c, hc, h1⟩ := F.locBd_field_conc hη 0
  obtain ⟨C, hC, h2⟩ := hB.decay 8
  refine ⟨c * C, by positivity, fun z => ?_⟩
  refine (h1 z _ _ (by positivity) (h2 z)).norm_le.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by norm_num))

omit [CStarAlgebra 𝔅] hη in
lemma _root_.LaughlinFQHE.Plane.integrable_decay_zero (C : ℝ) :
    Integrable fun z : ℂ => C * ((1 + ‖z‖) ^ 4)⁻¹ := by
  simpa using (Abstract.integrable_decay 0).const_mul C

/-- The products of the smeared fields in the coherent form are integrable. -/
lemma integrable_sandwich (hB : IsCohOp B B') (h : IsLLLOp A A' M) : Integrable fun z =>
    star (F.field η (B (coherentState z))) * F.field η (A (coherentState z)) := by
  obtain ⟨C, hC, h1⟩ := F.exists_norm_field_le hη hB
  refine (integrable_decay_zero (C * M)).mono' ((F.stronglyMeasurable_field_cohOp hη hB).star.mul
    (F.stronglyMeasurable_field_op hη h)).aestronglyMeasurable (.of_forall fun z => ?_)
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star, mul_right_comm]
  refine mul_le_mul (h1 z) ?_ (norm_nonneg _) (by positivity)
  refine (F.norm_field_op_le hη h (isLLL_coherentState z)).trans ?_
  exact mul_le_of_le_one_right h.nonneg (F.norm_field_coherentState_le hη z)

lemma norm_braket_coherentState_le {u : ℂ → ℂ} (hu : IsLLL u) (z : ℂ) :
    ‖braket (coherentState z) u‖ ≤ 2 * ‖F.field η u‖ := by
  have := F.nontrivial_alg
  have h1 := congrArg norm (F.field_car hη (isLLL_coherentState z) hu)
  rw [norm_smul, CStarRing.norm_one, mul_one] at h1
  rw [← h1]
  refine (norm_add_le _ _).trans ?_
  have h2 := F.norm_field_coherentState_le hη z
  have h3 := norm_mul_le (F.field η (coherentState z)) (star (F.field η u))
  have h4 := norm_mul_le (star (F.field η u)) (F.field η (coherentState z))
  rw [norm_star] at h3 h4
  have h5 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (F.field η u))
  have h6 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (F.field η u))
  linarith

lemma integrable_braket_smul (hB : IsCohOp B B') {u : ℂ → ℂ} (hu : IsLLL u) : Integrable fun z =>
    braket (coherentState z) u • star (F.field η (B (coherentState z))) := by
  obtain ⟨C, hC, h1⟩ := F.exists_norm_field_le hη hB
  refine (integrable_decay_zero (2 * ‖F.field η u‖ * C)).mono'
    ((continuous_braket_coherentState hu).stronglyMeasurable.smul
      (F.stronglyMeasurable_field_cohOp hη hB).star).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [norm_smul, norm_star, mul_assoc]
  exact mul_le_mul (F.norm_braket_coherentState_le hη hu z) (h1 z) (norm_nonneg _) (by positivity)

/-- **Products.** `dΓ(B A) = (1/2π) ∫ c*(B k_z) c(A* k_z) d²z`. -/
theorem hasSum_sandwich (hB : IsCohOp B B') (hB' : IsLLLOp B B' N) (h : IsLLLOp A A' M) :
    HasSum (fun j : ℕ => star (F.field η (B (A (fockBargmann j)))) * F.field η (fockBargmann j))
      (((2 * Real.pi)⁻¹ : ℝ) • ∫ z, star (F.field η (B (coherentState z))) *
        F.field η (A' (coherentState z))) := by
  obtain ⟨C, hC, h1⟩ := F.exists_norm_field_le hη hB
  have hk := isLLL_coherentState
  have hint : ∀ j, Integrable fun z => braket (coherentState z) (A (fockBargmann j)) •
      star (F.field η (B (coherentState z))) * F.field η (fockBargmann j) := fun j =>
    (F.integrable_braket_smul hη hB (h.lll _ (isLLL_fockBargmann j))).mul_const _
  have h2 : ∀ s : Finset ℕ, ∑ j ∈ s, star (F.field η (B (A (fockBargmann j)))) *
      F.field η (fockBargmann j) = ((2 * Real.pi)⁻¹ : ℝ) • ∫ z,
        star (F.field η (B (coherentState z))) * ∑ j ∈ s,
          conj (braket (fockBargmann j) (A' (coherentState z))) • F.field η (fockBargmann j) :=
    fun s => by
      have h3 : ∀ z, star (F.field η (B (coherentState z))) * ∑ j ∈ s,
          conj (braket (fockBargmann j) (A' (coherentState z))) • F.field η (fockBargmann j) =
          ∑ j ∈ s, braket (coherentState z) (A (fockBargmann j)) •
            star (F.field η (B (coherentState z))) * F.field η (fockBargmann j) := fun z => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [conj_braket, h.adj _ _ (hk z) (isLLL_fockBargmann j), mul_smul_comm, smul_mul_assoc]
      simp only [h3]
      rw [integral_finsetSum _ fun j _ => hint j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h4 := ((ContinuousLinearMap.mul ℂ 𝔅).flip (F.field η (fockBargmann j))).integral_comp_comm
        (F.integrable_braket_smul hη hB (h.lll _ (isLLL_fockBargmann j)))
      rw [F.star_field_eq_integral hη hB hB' (h.lll _ (isLLL_fockBargmann j)), smul_mul_assoc]
      exact congrArg _ h4.symm
  refine Tendsto.congr (fun s => (h2 s).symm) (Tendsto.const_smul ?_ _)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => C * (2 * M) * ((1 + ‖z‖) ^ 4)⁻¹) (.of_forall fun s => ?_)
    (.of_forall fun s => .of_forall fun z => ?_) (integrable_decay_zero _)
    (.of_forall fun z => ?_)
  · refine ((F.stronglyMeasurable_field_cohOp hη hB).star.mul
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_)).aestronglyMeasurable
    have h4 : ∀ z, conj (braket (fockBargmann j) (A' (coherentState z))) =
        braket (coherentState z) (A (fockBargmann j)) := fun z => by
      rw [conj_braket, h.adj _ _ (hk z) (isLLL_fockBargmann j)]
    simp only [h4]
    exact (continuous_braket_coherentState
      (h.lll _ (isLLL_fockBargmann j))).stronglyMeasurable.smul_const _
  · refine (norm_mul_le _ _).trans ?_
    rw [norm_star, mul_right_comm]
    refine mul_le_mul (h1 z) ?_ (norm_nonneg _) (by positivity)
    have h5 := F.norm_field_sub_partial_le hη (h.lll' _ (hk z)) s
    have h6 : ‖F.field η (A' (coherentState z))‖ ≤ M :=
      (F.norm_field_op_le hη h.symm (hk z)).trans
        (mul_le_of_le_one_right h.nonneg (F.norm_field_coherentState_le hη z))
    have h7 := norm_sub_norm_le (∑ j ∈ s,
      conj (braket (fockBargmann j) (A' (coherentState z))) • F.field η (fockBargmann j))
      (F.field η (A' (coherentState z)))
    rw [norm_sub_rev] at h7
    linarith
  · exact (F.hasSum_field_coeff hη (h.lll' _ (hk z))).const_mul _

/-- **The commutator of two second quantizations** for symmetric operators. -/
theorem secondQuant_comm (hA : IsCohOp A A) (hA' : IsLLLOp A A M) (hB : IsCohOp B B)
    (hB' : IsLLLOp B B N) (hAB : IsCohOp (fun u => A (B u)) fun u => B (A u)) :
    F.secondQuant η A * F.secondQuant η B - F.secondQuant η B * F.secondQuant η A =
      F.secondQuant η fun u z => A (B u) z - B (A u) z := by
  have h1 := (Abstract.commL (F.secondQuant η A)).integral_comp_comm (F.integrable_cohOp hη hB)
  have h2 := F.hasSum_secondQuant hη hAB
  have h3 := F.hasSum_sandwich hη hB hB' hA'
  have hk := isLLL_coherentState
  have h4 : F.secondQuant η A * F.secondQuant η B - F.secondQuant η B * F.secondQuant η A =
      ((2 * Real.pi)⁻¹ : ℝ) • (∫ z, star (F.field η (A (B (coherentState z)))) *
        F.field η (coherentState z)) - ((2 * Real.pi)⁻¹ : ℝ) •
          ∫ z, star (F.field η (B (coherentState z))) * F.field η (A (coherentState z)) := by
    rw [F.secondQuant_eq hη hB, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub,
      ← integral_sub (F.integrable_cohOp hη hAB) (F.integrable_sandwich hη hB hA'), ← neg_sub,
      ← Abstract.commL_apply, ← h1, ← integral_neg]
    refine congrArg _ (integral_congr_ae (.of_forall fun z => ?_))
    change -(star (F.field η (B (coherentState z))) * F.field η (coherentState z) *
      F.secondQuant η A - F.secondQuant η A * (star (F.field η (B (coherentState z))) *
        F.field η (coherentState z))) = _
    have h5 := F.field_comm_secondQuant hη hA (hk z)
    have h6 := F.secondQuant_comm_star hη hA hA' (hB.lll _ (hk z))
    beta_reduce
    rw [← h5, ← h6]
    noncomm_ring
  rw [h4]
  refine ((h2.sub h3).congr_fun fun j => ?_).tsum_eq.symm
  have h5 := F.field_sub_sum hη (hAB.lll _ (isLLL_fockBargmann j)) (χ := fun _ => B (A (fockBargmann j)))
    (fun _ => hB.lll _ (hA.lll _ (isLLL_fockBargmann j))) {0} fun _ => 1
  simp only [Finset.sum_singleton, one_mul, map_one, one_smul] at h5
  rw [h5, star_sub, sub_mul]

/-! ## Locality, continuity, expectation -/

/-- `dΓ(A)` is rapidly local at the origin. -/
theorem locBd_secondQuant (hA : IsCohOp A A') (D : ℕ) :
    ∃ C, (F.roof hη).LocBd 0 D C (F.secondQuant η A) := by
  obtain ⟨c, hc, h1⟩ := F.locBd_field_conc hη D
  obtain ⟨C, hC, h2⟩ := hA.decay (2 * D + 12)
  obtain ⟨C₀, hC₀, h3⟩ := conc_magTrans 0 (D + 8)
  set K : ℝ := 3 * (c * C * (c * C₀)) with hK
  have hK0 : 0 < K := by positivity
  have h4 : ∀ z, (F.roof hη).LocBd 0 D (K * ((1 + ‖z‖) ^ 4)⁻¹)
      (star (F.field η (A (coherentState z))) * F.field η (coherentState z)) := fun z => by
    have hz : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have h5 : Conc (D + 8) (C * ((1 + ‖z‖) ^ (2 * D + 12))⁻¹) z (A (coherentState z)) := fun w =>
      (h2 z w).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by linarith [norm_nonneg (w - z)]) (by omega))) (by positivity))
    have h6 := (h1 z _ _ (by positivity) h5).star.mul (h1 z C₀ (coherentState z) hC₀ (by
      rw [coherentState_eq_magTrans]; exact h3 z))
    refine (h6.recenter 0).mono le_rfl ?_
    rw [sub_zero, hK]
    have h7 : ((1 + ‖z‖) ^ (2 * D + 12))⁻¹ * (1 + ‖z‖) ^ D ≤ ((1 + ‖z‖) ^ 4)⁻¹ := by
      rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hz (by omega)
    calc 3 * (c * (C * ((1 + ‖z‖) ^ (2 * D + 12))⁻¹) * (c * C₀)) * (1 + ‖z‖) ^ D
        = 3 * (c * C * (c * C₀)) * (((1 + ‖z‖) ^ (2 * D + 12))⁻¹ * (1 + ‖z‖) ^ D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  have hd := Abstract.decayInt_nonneg
  have h5 := Abstract.LatticeSystem.LocBd.integral_family (Λ := F.roof hη) (p := 0) (D := D)
    (F.integrable_cohOp hη hA) (integrable_decay_zero K) (fun z => (h4 z).norm_le)
    (fun z r hr => (h4 z).far_le r hr) (M := K * (Abstract.decayInt + 1)) (by positivity) (by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hK0.le
      have h6 := Abstract.integral_decay 0
      simp only [sub_zero] at h6
      rw [h6]
      linarith)
  rw [F.secondQuant_eq hη hA, ← Complex.coe_smul]
  exact ⟨_, h5.smul _⟩

theorem secondQuant_mem (hA : IsCohOp A A') : F.secondQuant η A ∈ F.lllAlgebra η := by
  refine (isClosed_lllAlgebra F η).mem_of_tendsto (F.hasSum_rows hη hA) (.of_forall fun s => ?_)
  exact sum_mem fun j _ => mul_mem (star_mem (F.field_mem (hA.lll _ (isLLL_fockBargmann j))))
    (F.field_mem (isLLL_fockBargmann j))

theorem secondQuant_neutral (hA : IsCohOp A A') : F.IsNeutral (F.secondQuant η A) := fun θ => by
  have h1 := F.hasSum_rows hη hA
  have h2 := h1.mapL (F.gaugeCLM θ)
  refine (h2.unique (h1.congr_fun fun j => ?_))
  rw [F.gaugeCLM_apply, map_mul, map_star, F.gauge_field hη (hA.lll _ (isLLL_fockBargmann j)),
    F.gauge_field hη (isLLL_fockBargmann j), star_smul, smul_mul_smul_comm, Complex.star_def,
    phase_mul, one_smul]

/-- `dΓ(A_n) → dΓ(A)` in norm if `A_n k_z → A k_z` for every `z` with a common decay. -/
theorem tendsto_secondQuant {A' : ℕ → (ℂ → ℂ) → ℂ → ℂ} {Aₙ : ℕ → (ℂ → ℂ) → ℂ → ℂ}
    (hAn : ∀ n, IsCohOp (Aₙ n) (A' n)) (hB : IsCohOp B B') {C : ℝ} (hC : 0 < C)
    (hbd : ∀ n z, Conc 12 (C * ((1 + ‖z‖) ^ 4)⁻¹) z (Aₙ n (coherentState z)))
    (hlim : ∀ z, Tendsto (fun n => F.field η (Aₙ n (coherentState z))) atTop
      (𝓝 (F.field η (B (coherentState z))))) :
    Tendsto (fun n => F.secondQuant η (Aₙ n)) atTop (𝓝 (F.secondQuant η B)) := by
  obtain ⟨c, hc, h1⟩ := F.locBd_field_conc hη 4
  simp only [F.secondQuant_eq hη (hAn _), F.secondQuant_eq hη hB]
  refine Tendsto.const_smul ?_ _
  refine tendsto_integral_of_dominated_convergence (fun z => c * C * ((1 + ‖z‖) ^ 4)⁻¹)
    (fun n => (F.integrable_cohOp hη (hAn n)).aestronglyMeasurable) (integrable_decay_zero _)
    (fun n => .of_forall fun z => ?_) (.of_forall fun z => ((hlim z).star.mul_const _))
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  refine (mul_le_of_le_one_right (norm_nonneg _) (F.norm_field_coherentState_le hη z)).trans ?_
  rw [mul_assoc]
  exact (h1 z _ _ (by positivity) (hbd n z)).norm_le

/-- The expectation of `dΓ(A)` in a state with one-particle density matrix `Π/3`. -/
theorem secondQuant_expectation (hA : IsCohOp A A') {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hω : ∀ f g : ℂ → ℂ, IsLLL f → IsLLL g → ∀ X : F.lllAlgebra η,
      (X : 𝔅) = star (F.field η f) * F.field η g → ω X = 1 / 3 * braket g f) :
    ω ⟨F.secondQuant η A, F.secondQuant_mem hη hA⟩ = 1 / 3 * (((2 * Real.pi)⁻¹ : ℝ) *
      ∫ z, braket (coherentState z) (A (coherentState z))) := by
  obtain ⟨ω', hω', -⟩ := exists_extension_norm_eq (𝕜 := ℂ)
    (Subalgebra.toSubmodule (F.lllAlgebra η).toSubalgebra) ω
  have h1 := hω' ⟨F.secondQuant η A, F.secondQuant_mem hη hA⟩
  refine h1.symm.trans ?_
  change ω' (F.secondQuant η A) = _
  rw [F.secondQuant_eq hη hA, ← Complex.coe_smul, map_smul, smul_eq_mul,
    ← ω'.integral_comp_comm (F.integrable_cohOp hη hA)]
  have h2 : ∀ z, ω' (star (F.field η (A (coherentState z))) * F.field η (coherentState z)) =
      1 / 3 * braket (coherentState z) (A (coherentState z)) := fun z => by
    have hz := isLLL_coherentState z
    have h4 : star (F.field η (A (coherentState z))) * F.field η (coherentState z) ∈
        F.lllAlgebra η := mul_mem (star_mem (F.field_mem (hA.lll _ hz))) (F.field_mem hz)
    exact (hω' ⟨_, h4⟩).trans (hω _ _ (hA.lll _ hz) hz ⟨_, h4⟩ rfl)
  simp only [h2]
  rw [integral_const_mul]
  ring

end SlotFermions

end LaughlinFQHE.Plane
