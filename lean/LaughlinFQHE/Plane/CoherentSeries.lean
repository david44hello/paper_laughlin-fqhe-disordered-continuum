/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# The coherent series `∑_j v^j / √(j!) a_j` of a bounded sequence

Its derivative in `v`, and the convergence of weighted finite sections.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open Filter Topology

/-- The coefficient `v^j / √(j!)`. -/
noncomputable def expCoeff (v : ℂ) (j : ℕ) : ℂ := v ^ j / (Real.sqrt (j.factorial : ℝ) : ℂ)

/-- The derivative `j v^{j-1} / √(j!)` of the coefficient. -/
noncomputable def expSlope (v : ℂ) (j : ℕ) : ℂ :=
  (j : ℂ) * v ^ (j - 1) / (Real.sqrt (j.factorial : ℝ) : ℂ)

lemma sqrt_factorial_pos (j : ℕ) : 0 < Real.sqrt (j.factorial : ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast j.factorial_pos)

/-- `∑_j R^j / √(j!)` converges. -/
lemma summable_pow_div_sqrt (R : ℝ) : Summable fun j : ℕ => R ^ j / Real.sqrt (j.factorial : ℝ) := by
  refine .of_norm_bounded ((Real.summable_pow_div_factorial (2 * R ^ 2)).add
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) fun j => ?_
  set x := ‖R ^ j / Real.sqrt (j.factorial : ℝ)‖ with hx
  have h1 : x ^ 2 * 2 ^ j = (2 * R ^ 2) ^ j / (j.factorial : ℝ) := by
    rw [hx, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, ← pow_mul,
      ← pow_mul]
    ring
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [← h1, one_div, inv_pow]
  refine le_of_mul_le_mul_right ?_ h2
  rw [add_mul, inv_mul_cancel₀ h2.ne']
  nlinarith [sq_nonneg (x * 2 ^ j - 1), sq_nonneg (x * 2 ^ j)]

lemma norm_expCoeff_le {v : ℂ} {R : ℝ} (hv : ‖v‖ ≤ R) (hR : 1 ≤ R) (j : ℕ) :
    ‖expCoeff v j‖ ≤ (2 * R) ^ j / Real.sqrt (j.factorial : ℝ) := by
  rw [expCoeff, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sqrt_factorial_pos j).le]
  gcongr
  linarith

lemma norm_expSlope_le {v : ℂ} {R : ℝ} (hv : ‖v‖ ≤ R) (hR : 1 ≤ R) (j : ℕ) :
    ‖expSlope v j‖ ≤ (2 * R) ^ j / Real.sqrt (j.factorial : ℝ) := by
  rw [expSlope, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg (sqrt_factorial_pos j).le]
  gcongr
  rw [mul_pow]
  refine mul_le_mul (by exact_mod_cast j.lt_two_pow_self.le) ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg v) hv _).trans (pow_le_pow_right₀ hR (Nat.sub_le j 1))

lemma hasDerivAt_expCoeff (v : ℂ) (j : ℕ) : HasDerivAt (fun z => expCoeff z j) (expSlope v j) v :=
  (hasDerivAt_pow j v).div_const _

/-- `v · (j v^{j-1}) / √(j!) = j v^j / √(j!)`. -/
lemma mul_expSlope (v : ℂ) (j : ℕ) : v * expSlope v j = j * expCoeff v j := by
  rcases j with _ | j
  · simp [expSlope]
  · rw [expSlope, expCoeff, Nat.add_sub_cancel, pow_succ]
    ring

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : ℕ → E}

/-- The coherent series `∑_j v^j / √(j!) a_j`. -/
noncomputable def expSum (a : ℕ → E) (v : ℂ) : E := ∑' j, expCoeff v j • a j

/-- Its derivative in `v`. -/
noncomputable def expDer (a : ℕ → E) (v : ℂ) : E := ∑' j, expSlope v j • a j

variable (ha : ∀ j, ‖a j‖ ≤ 1)
include ha

lemma summable_norm_expCoeff (v : ℂ) : Summable fun j => ‖expCoeff v j • a j‖ := by
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (summable_pow_div_sqrt (2 * (‖v‖ + 1)))
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ha j)).trans
    (norm_expCoeff_le (by linarith) (by linarith [norm_nonneg v]) j)

lemma summable_norm_expSlope (v : ℂ) : Summable fun j => ‖expSlope v j • a j‖ := by
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (summable_pow_div_sqrt (2 * (‖v‖ + 1)))
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ha j)).trans
    (norm_expSlope_le (by linarith) (by linarith [norm_nonneg v]) j)

variable [CompleteSpace E]

lemma hasDerivAt_expSum (v : ℂ) : HasDerivAt (expSum a) (expDer a v) v := by
  have hv : v ∈ Metric.ball (0 : ℂ) (‖v‖ + 1) := by simp
  refine hasDerivAt_tsum_of_isPreconnected (summable_pow_div_sqrt (2 * (‖v‖ + 1)))
    Metric.isOpen_ball (convex_ball _ _).isPreconnected (g := fun j z => expCoeff z j • a j)
    (g' := fun j z => expSlope z j • a j) (fun j z _ => (hasDerivAt_expCoeff z j).smul_const (a j))
    (fun j z hz => ?_) hv (summable_norm_expCoeff ha v).of_norm hv
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ha j)).trans
    (norm_expSlope_le (by simpa using (mem_ball_zero_iff.mp hz).le)
      (by linarith [norm_nonneg v]) j)

end Series

/-- Finite sections with bounded weights that tend to one converge to the series. -/
lemma tendsto_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {b : ℕ → E} (hb : Summable fun k => ‖b k‖) {θ : ℕ → ℕ → ℝ}
    (h : ∀ q k, |θ q k| ≤ 2) (h1 : ∀ k, Tendsto (fun q => θ q k) atTop (𝓝 1)) :
    Tendsto (fun q => ∑ k : Fin (q + 1), (θ q k.val : ℂ) • b k.val) atTop (𝓝 (∑' k, b k)) := by
  have e : ∀ q, ∑ k : Fin (q + 1), (θ q k.val : ℂ) • b k.val =
      ∑' k, if k < q + 1 then (θ q k : ℂ) • b k else 0 := fun q => by
    rw [Fin.sum_univ_eq_sum_range (fun k => (θ q k : ℂ) • b k) (q + 1),
      tsum_eq_sum (s := Finset.range (q + 1)) fun k hk => ite_eq_right fun h =>
        hk (Finset.mem_range.mpr h)]
    exact Finset.sum_congr rfl fun k hk => (ite_eq_left (Finset.mem_range.mp hk)).symm
  simp only [e]
  refine tendsto_tsum_of_dominated_convergence (hb.mul_left 2) (fun k => ?_)
    (Eventually.of_forall fun q k => ?_)
  · have h2 : Tendsto (fun q => (θ q k : ℂ) • b k) atTop (𝓝 (b k)) := by
      simpa using ((Complex.continuous_ofReal.tendsto _).comp (h1 k)).smul_const (b k)
    refine h2.congr' (eventually_atTop.mpr ⟨k, fun q hq => ?_⟩)
    exact (ite_eq_left (Nat.lt_succ_of_le hq)).symm
  · split_ifs
    · rw [norm_smul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (h q k) (norm_nonneg _)
    · rw [norm_zero]
      positivity

end LaughlinFQHE.Plane
