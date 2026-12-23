/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-! # Global solutions of linear differential equations in a Banach algebra (Dyson series) -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped Nat Topology
open MeasureTheory Set

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The iterated integrals `A₀ = 1`, `A_{n+1}(s) = ∫₀ˢ K(r) A_n(r) dr` of the Dyson series. -/
noncomputable def dyson (K : ℝ → A) : ℕ → ℝ → A
  | 0 => fun _ => 1
  | n + 1 => fun s => ∫ r in (0 : ℝ)..s, K r * dyson K n r

/-- Every term of the Dyson series is continuous. -/
lemma continuous_dyson {K : ℝ → A} (hK : Continuous K) (n : ℕ) : Continuous (dyson K n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact intervalIntegral.continuous_primitive
      (fun a b => (hK.mul ih).intervalIntegrable a b) 0

/-- `A_{n+1}' = K A_n`. -/
lemma hasDerivAt_dyson_succ [CompleteSpace A] {K : ℝ → A} (hK : Continuous K) (n : ℕ) (s : ℝ) :
    HasDerivAt (dyson K (n + 1)) (K s * dyson K n s) s :=
  ((hK.mul (continuous_dyson hK n)).integral_hasStrictDerivAt 0 s).hasDerivAt

/-- `‖A_n(s)‖ ≤ ‖1‖ (M |s|)ⁿ / n!` if `‖K‖ ≤ M` on `[-R, R]`. -/
lemma norm_dyson_le {K : ℝ → A} (hK : Continuous K) {R M : ℝ}
    (hM : ∀ r, |r| ≤ R → ‖K r‖ ≤ M) (n : ℕ) :
    ∀ s, |s| ≤ R → ‖dyson K n s‖ ≤ ‖(1 : A)‖ * ((M * |s|) ^ n / n !) := by
  induction n with
  | zero => intro s _; simp [dyson]
  | succ n ih =>
    intro s hs
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs)
    have h1 : ∀ r ∈ uIoc 0 s, ‖K r * dyson K n r‖ ≤
        ‖(1 : A)‖ * (M ^ (n + 1) / n !) * |r - 0| ^ n := by
      intro r hr
      have hrs : |r| ≤ |s| := by
        rcases mem_uIoc.mp hr with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [abs_of_pos h2, abs_of_pos (h2.trans_le h3)]; exact h3
        · rw [abs_of_nonpos h3, abs_of_nonpos (h2.le.trans h3)]; linarith
      calc ‖K r * dyson K n r‖ ≤ ‖K r‖ * ‖dyson K n r‖ := norm_mul_le _ _
        _ ≤ M * (‖(1 : A)‖ * ((M * |r|) ^ n / n !)) :=
            mul_le_mul (hM r (hrs.trans hs)) (ih r (hrs.trans hs)) (norm_nonneg _) hM0
        _ = _ := by rw [sub_zero, mul_pow]; ring
    calc ‖dyson K (n + 1) s‖ ≤ ∫ r in uIoc 0 s, ‖K r * dyson K n r‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ r in uIoc 0 s, ‖(1 : A)‖ * (M ^ (n + 1) / n !) * |r - 0| ^ n := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_uIoc h1
          · exact ((hK.mul (continuous_dyson hK n)).norm).integrableOn_uIoc
          · exact Continuous.integrableOn_uIoc (by fun_prop)
      _ = ‖(1 : A)‖ * ((M * |s|) ^ (n + 1) / (n + 1)!) := by
          rw [integral_const_mul, integral_pow_abs_sub_uIoc, sub_zero, Nat.factorial_succ, mul_pow]
          push_cast
          field_simp

/-- The equation `U' = K U`, `U(0) = 1` with a continuous coefficient has a solution on the whole
line. -/
theorem exists_linearFlow [CompleteSpace A] {K : ℝ → A} (hK : Continuous K) :
    ∃ U : ℝ → A, U 0 = 1 ∧ ∀ s, HasDerivAt U (K s * U s) s := by
  refine ⟨fun s => 1 + ∑' n, dyson K (n + 1) s, by simp [dyson], fun s => ?_⟩
  obtain ⟨M, hM'⟩ := (isCompact_Icc (a := -(|s| + 1)) (b := |s| + 1)).exists_bound_of_continuousOn
    hK.continuousOn
  have hM : ∀ r, |r| ≤ |s| + 1 → ‖K r‖ ≤ M := fun r hr => hM' r (abs_le.mp hr)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s (by linarith))
  have hb : ∀ n, ∀ r, |r| ≤ |s| + 1 → ‖dyson K n r‖ ≤ ‖(1 : A)‖ * ((M * (|s| + 1)) ^ n / n !) := by
    intro n r hr
    refine (norm_dyson_le hK hM n r hr).trans ?_
    gcongr
  have hu : Summable fun n : ℕ => ‖(1 : A)‖ * ((M * (|s| + 1)) ^ n / n !) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have h2 : Summable fun n => dyson K n s :=
    Summable.of_norm_bounded hu fun n => hb n s (by linarith)
  have h1 := hasDerivAt_tsum_of_isPreconnected (hu.mul_left M) isOpen_Ioo
    (isPreconnected_Ioo (a := -(|s| + 1)) (b := |s| + 1))
    (fun n y _ => hasDerivAt_dyson_succ hK n y)
    (fun n y hy => (norm_mul_le _ _).trans (mul_le_mul (hM y (abs_lt.mpr hy).le)
      (hb n y (abs_lt.mpr hy).le) (norm_nonneg _) hM0))
    (y₀ := 0) (by constructor <;> linarith [abs_nonneg s])
    (by simp [dyson]) (abs_lt.mp (lt_add_one |s|))
  rw [h2.tsum_mul_left, h2.tsum_eq_zero_add] at h1
  exact h1.const_add 1

end LaughlinFQHE.Plane
