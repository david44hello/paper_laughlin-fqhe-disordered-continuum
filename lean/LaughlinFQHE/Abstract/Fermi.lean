/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Smeared fermion operators

For modes `a_x` with the canonical anticommutation relations in a C*-algebra and square-summable
coefficients `u`, the sum `a(u) = ∑ u_x a_x` converges in norm, `‖a(u)‖² = ∑ |u_x|²`, and the
relations hold for the `a(u)`.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators ComplexConjugate

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι : Type*} [DecidableEq ι]

/-- The canonical anticommutation relations of a family of modes. -/
structure IsCAR (a : ι → 𝔅) : Prop where
  anti : ∀ x y, a x * a y + a y * a x = 0
  car : ∀ x y, a x * star (a y) + star (a y) * a x = if x = y then 1 else 0

variable {a : ι → 𝔅}

namespace IsCAR

lemma finite_anti (h : IsCAR a) (s t : Finset ι) (u v : ι → ℂ) :
    (∑ x ∈ s, u x • a x) * (∑ y ∈ t, v y • a y) + (∑ y ∈ t, v y • a y) * (∑ x ∈ s, u x • a x)
      = 0 := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := t), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v y), ← smul_add, h.anti, smul_zero]

lemma finite_car (h : IsCAR a) (s : Finset ι) (u v : ι → ℂ) :
    (∑ x ∈ s, u x • a x) * star (∑ y ∈ s, v y • a y) +
      star (∑ y ∈ s, v y • a y) * (∑ x ∈ s, u x • a x) = (∑ x ∈ s, u x * conj (v x)) • (1 : 𝔅) := by
  simp only [star_sum, star_smul]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := s) (t := s) (f := fun y x =>
    star (v y) • star (a y) * u x • a x), ← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ y ∈ s, u x • a x * star (v y) • star (a y) + star (v y) • star (a y) * u x • a x =
      if x = y then (u x * star (v x)) • (1 : 𝔅) else 0 := fun y _ => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (star (v y)), ← smul_add, h.car]
    split_ifs with hxy
    · rw [hxy]
    · rw [smul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, if_pos hx, Complex.star_def]

/-- An element with `A² = 0` and `A A* + A* A = c` has `‖A‖² = c`. -/
lemma norm_sq_of_car {A : 𝔅} {c : ℝ} (hc : 0 ≤ c) (h1 : A * A = 0)
    (h2 : A * star A + star A * A = (c : ℂ) • (1 : 𝔅)) : ‖A‖ ^ 2 = c ∨ (1 : 𝔅) = 0 := by
  by_cases h10 : (1 : 𝔅) = 0
  · exact Or.inr h10
  left
  have h3 : star A * A * (star A * A) = (c : ℂ) • (star A * A) := by
    have h4 : A * star A = (c : ℂ) • (1 : 𝔅) - star A * A := by rw [← h2, add_sub_cancel_right]
    calc star A * A * (star A * A) = star A * (A * star A) * A := by simp only [mul_assoc]
      _ = (c : ℂ) • (star A * A) - star A * star A * (A * A) := by
          rw [h4, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc]
          simp only [mul_assoc]
      _ = _ := by rw [h1, mul_zero, sub_zero]
  have h5 : ‖star A * A‖ * ‖star A * A‖ = c * ‖star A * A‖ := by
    have h6 : star (star A * A) = star A * A := by rw [star_mul, star_star]
    have h7 := CStarRing.norm_star_mul_self (x := star A * A)
    rw [h6, h3, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at h7
    exact h7.symm
  rw [CStarRing.norm_star_mul_self] at h5
  rcases mul_eq_mul_right_iff.mp h5 with h8 | h8
  · rw [pow_two, h8]
  · have hA : A = 0 := by
      rcases mul_eq_zero.mp h8 with h9 | h9 <;> exact norm_eq_zero.mp h9
    rw [hA, zero_mul, star_zero, zero_mul, add_zero] at h2
    have h9 : (c : ℂ) = 0 := (smul_eq_zero.mp h2.symm).resolve_right h10
    rw [hA, norm_zero, Complex.ofReal_eq_zero.mp h9]
    norm_num

lemma norm_finite (h : IsCAR a) [Nontrivial 𝔅] (s : Finset ι) (u : ι → ℂ) :
    ‖∑ x ∈ s, u x • a x‖ ^ 2 = ∑ x ∈ s, ‖u x‖ ^ 2 := by
  have h1 : (∑ x ∈ s, u x • a x) * (∑ x ∈ s, u x • a x) = 0 := by
    have h2 := h.finite_anti s s u u
    rw [← two_smul ℂ] at h2
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h3 := h.finite_car s u u
  have h4 : ∑ x ∈ s, u x * conj (u x) = ((∑ x ∈ s, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
  rw [h4] at h3
  exact (norm_sq_of_car (Finset.sum_nonneg fun _ _ => by positivity) h1 h3).resolve_right one_ne_zero

lemma summable_smear (h : IsCAR a) [Nontrivial 𝔅] {u : ι → ℂ}
    (hu : Summable fun x => ‖u x‖ ^ 2) : Summable fun x => u x • a x := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hu) (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h1 := hs t ht
  rw [← h.norm_finite, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h1

lemma norm_smear (h : IsCAR a) [Nontrivial 𝔅] {u : ι → ℂ} (hu : Summable fun x => ‖u x‖ ^ 2) :
    ‖∑' x, u x • a x‖ ^ 2 = ∑' x, ‖u x‖ ^ 2 := by
  have h1 : Filter.Tendsto (fun s : Finset ι => ‖∑ x ∈ s, u x • a x‖ ^ 2) Filter.atTop
      (nhds (‖∑' x, u x • a x‖ ^ 2)) := ((h.summable_smear hu).hasSum.norm).pow 2
  simp only [h.norm_finite] at h1
  exact tendsto_nhds_unique h1 hu.hasSum

lemma smear_anti (h : IsCAR a) [Nontrivial 𝔅] {u v : ι → ℂ} (hu : Summable fun x => ‖u x‖ ^ 2)
    (hv : Summable fun x => ‖v x‖ ^ 2) :
    (∑' x, u x • a x) * (∑' x, v x • a x) + (∑' x, v x • a x) * (∑' x, u x • a x) = 0 := by
  have h1 := (h.summable_smear hu).hasSum
  have h2 := (h.summable_smear hv).hasSum
  have h3 : Filter.Tendsto (fun s : Finset ι => (∑ x ∈ s, u x • a x) * (∑ x ∈ s, v x • a x) +
      (∑ x ∈ s, v x • a x) * (∑ x ∈ s, u x • a x)) Filter.atTop
      (nhds ((∑' x, u x • a x) * (∑' x, v x • a x) + (∑' x, v x • a x) * (∑' x, u x • a x))) :=
    (Filter.Tendsto.mul h1 h2).add (Filter.Tendsto.mul h2 h1)
  simp only [h.finite_anti] at h3
  exact (tendsto_nhds_unique h3 tendsto_const_nhds)

lemma summable_mul_conj {u v : ι → ℂ} (hu : Summable fun x => ‖u x‖ ^ 2)
    (hv : Summable fun x => ‖v x‖ ^ 2) : Summable fun x => u x * conj (v x) := by
  refine Summable.of_norm_bounded (hu.add hv) fun x => ?_
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖u x‖ - ‖v x‖), sq_nonneg ‖u x‖, sq_nonneg ‖v x‖]

lemma smear_car (h : IsCAR a) [Nontrivial 𝔅] {u v : ι → ℂ} (hu : Summable fun x => ‖u x‖ ^ 2)
    (hv : Summable fun x => ‖v x‖ ^ 2) :
    (∑' x, u x • a x) * star (∑' x, v x • a x) + star (∑' x, v x • a x) * (∑' x, u x • a x) =
      (∑' x, u x * conj (v x)) • (1 : 𝔅) := by
  have h1 := (h.summable_smear hu).hasSum
  have h2 := (h.summable_smear hv).hasSum
  have h2' : Filter.Tendsto (fun s : Finset ι => star (∑ x ∈ s, v x • a x)) Filter.atTop
      (nhds (star (∑' x, v x • a x))) := Filter.Tendsto.star h2
  have h3 := (Filter.Tendsto.mul h1 h2').add (Filter.Tendsto.mul h2' h1)
  simp only [h.finite_car] at h3
  have h4 : Filter.Tendsto (fun s : Finset ι => ∑ x ∈ s, u x * conj (v x)) Filter.atTop
      (nhds (∑' x, u x * conj (v x))) := (summable_mul_conj hu hv).hasSum
  exact tendsto_nhds_unique h3 (Filter.Tendsto.smul_const h4 (1 : 𝔅))

end IsCAR

end LaughlinFQHE.Abstract
