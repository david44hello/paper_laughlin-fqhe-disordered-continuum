/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import LaughlinFQHE.Core
public import LaughlinFQHE.GaussianFilter

/-!
# Planar Thermodynamic Limit, Uniform Bulk GNS Gap, Purity, and Clustering (Theorem 1.1)

Proves the Theorem 1.1 deductions from the explicit typed interface `SphericalPlanarLimitSystem`
(Propositions 3.3, 3.4, and 3.5), together with an abstract GNS purity criterion and an abstract
consistency witness:
- Full-sequence convergence of `ω_{N,0}` on rapidly local observables with `O(1/N)` rate,
  exact `ϕ_0` diagonal filling `1/3`, and perturbed full-sequence convergence
  `ω_{N,λ,φ_q} → ω₀ ∘ α_{λ,φ}`;
- Uniform neutral (`≥ 1/50`, clean `≥ 1/25`) and grand-canonical Fock (`≥ 3g/4`) GNS gaps;
- Abstract GNS purity criterion on a cyclic self-adjoint test family via the unconditional
  upper-half-plane Schwarz reflection and Liouville constancy lemma;
- Uniform super-polynomial bulk clustering via the unconditional Cauchy-Gaussian filter engine;
- Abstract consistency witness for `SphericalPlanarLimitSystem`.
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators
open MeasureTheory

/-! ## 1. Telescoping `O(1/N)` Cauchy Convergence and Limit State `ω₀` -/

private lemma sum_inv_sq_Ico_le (N M : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ico N M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 / (N : ℝ) := by
  by_cases hNM : M ≤ N
  · rw [Finset.Ico_eq_empty_of_le hNM, Finset.sum_empty]
    positivity
  · push Not at hNM
    have htele : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
        ∑ k ∈ Finset.Ico a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
      intro a b ha hab
      have hdom : ∀ k ∈ Finset.Ico a b,
          (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
        intro k hk
        simp only [Finset.mem_Ico] at hk
        have hk2 : 2 ≤ k := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
        rw [hcast] at hk1_pos ⊢
        rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne', one_mul, mul_one,
          show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring]
        exact div_le_div_of_nonneg_left zero_le_one (mul_pos hk1_pos hk_pos)
          (by nlinarith)
      have hsum_le := Finset.sum_le_sum hdom
      have hsum_exact :
          ∑ k ∈ Finset.Ico a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
            1 / ((a - 1 : ℕ) : ℝ) := by
        have hsub : ∀ m : ℕ, a ≤ m →
            ∑ k ∈ Finset.Ico a m, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
              if a = m then 0 else 1 / ((a - 1 : ℕ) : ℝ) - 1 / ((m - 1 : ℕ) : ℝ) := by
          intro m
          induction m with
          | zero => intro h; omega
          | succ m ih =>
            intro h
            by_cases hEq : a = m + 1
            · subst hEq; simp
            · have ham : a ≤ m := by omega
              rw [Finset.sum_Ico_succ_top ham, ih ham]
              simp only [hEq, ↓reduceIte]
              by_cases ham2 : a = m
              · subst ham2
                simp
              · simp only [ham2, ↓reduceIte]
                have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
                rw [hsub1]
                ring
        rw [hsub b hab]
        split_ifs
        · positivity
        · linarith [show (0 : ℝ) ≤ 1 / ((b - 1 : ℕ) : ℝ) by positivity]
      exact le_trans hsum_le hsum_exact
    by_cases hN1 : N = 1
    · subst hN1
      have hsplit : Finset.Ico 1 M = insert 1 (Finset.Ico 2 M) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htail := htele 2 M le_rfl (by omega)
      norm_num at htail ⊢
      linarith
    · have hN2 : 2 ≤ N := by omega
      have hle := htele N M hN2 hNM.le
      have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
      rw [hN_cast] at hle
      have hcmp : 1 / ((N : ℝ) - 1) ≤ 2 / (N : ℝ) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          linarith
        rw [div_le_div_iff₀ hN1_pos hN_pos]
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      exact le_trans hle hcmp

private lemma cauchy_rate_of_step_sq {f : ℕ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ N : ℕ, 1 ≤ N → ‖f (N + 1) - f N‖ ≤ K / ((N : ℝ) ^ 2)) :
    ∃ L : ℂ, Filter.Tendsto f Filter.atTop (nhds L) ∧
      ∀ N : ℕ, 1 ≤ N → ‖f N - L‖ ≤ 2 * K / (N : ℝ) := by
  have hdiff : ∀ N M : ℕ, 1 ≤ N → N ≤ M → ‖f M - f N‖ ≤ 2 * K / (N : ℝ) := by
    intro N M hN hNM
    have htele : f M - f N = ∑ k ∈ Finset.Ico N M, (f (k + 1) - f k) := by
      induction M with
      | zero =>
        have : N = 0 := Nat.le_zero.mp hNM
        subst this; simp
      | succ m ih =>
        by_cases hEq : N = m + 1
        · subst hEq; simp
        · have hNm : N ≤ m := by omega
          rw [Finset.sum_Ico_succ_top hNm, ← ih hNm]
          ring
    rw [htele]
    calc
      ‖∑ k ∈ Finset.Ico N M, (f (k + 1) - f k)‖
        ≤ ∑ k ∈ Finset.Ico N M, ‖f (k + 1) - f k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico N M, K / ((k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Ico] at hk
          exact hstep k (by omega)
      _ = K * ∑ k ∈ Finset.Ico N M, (1 : ℝ) / ((k : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ K * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le N M hN) hK
      _ = 2 * K / (N : ℝ) := by ring
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * K / ε)
    refine ⟨max 1 N₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    wlog hmn : n ≤ m generalizing m n
    · rw [norm_sub_rev]
      exact this n hn m hm (le_of_not_ge hmn)
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
    have hle := hdiff n m hn1 hmn
    have hN₀n : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right 1 N₀) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt : 2 * K / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 2 * K < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      nlinarith
    exact lt_of_le_of_lt hle hlt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, fun N hN => ?_⟩
  have htend : Filter.Tendsto (fun M => ‖f N - f M‖) Filter.atTop (nhds ‖f N - L‖) :=
    (tendsto_const_nhds.sub hL).norm
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  rw [norm_sub_rev]
  exact hdiff N M hN hM

private lemma tendsto_filling_third :
    Filter.Tendsto (fun N : ℕ => (((N : ℝ) / (3 * (N : ℝ) - 2)) : ℂ))
      Filter.atTop (nhds (1 / 3 : ℂ)) := by
  have hreal : Filter.Tendsto (fun N : ℕ => (N : ℝ) / (3 * (N : ℝ) - 2))
      Filter.atTop (nhds (1 / 3 : ℝ)) := by
    have hinv : Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hden : Filter.Tendsto (fun N : ℕ => (3 : ℝ) - 2 * (N : ℝ)⁻¹)
        Filter.atTop (nhds (3 - 2 * 0)) :=
      tendsto_const_nhds.sub (hinv.const_mul 2)
    have hquot : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (3 - 2 * (N : ℝ)⁻¹))
        Filter.atTop (nhds (1 / (3 - 2 * 0))) :=
      tendsto_const_nhds.div hden (by norm_num)
    simp only [mul_zero, sub_zero] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3N : 3 * (N : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    field_simp [hN0, h3N]
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  convert hC using 1
  · funext N
    simp [Function.comp_apply]
  · simp

/-! ## 2. Uniform Super-Polynomial Clustering Engine (Proposition 3.5) -/

private lemma log_le_div_eps_rpow {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hε]
  linarith

private lemma clustering_param_conds {Δ D d : ℝ} (hΔ : 0 < Δ) (hD : 0 < D)
    (hd_ge3 : 3 ≤ d) (hd_exp : Real.exp 1 ≤ d)
    (hd_b1 : (Δ / (2 * (D + 1))) ^ (1 / D) + 1 ≤ d)
    (hd_b2 : (Δ ^ 2 / (8 * (D + 1))) ^ (1 / (2 * D)) + 1 ≤ d) :
    let α : ℝ := Δ ^ 2 / (16 * (D + 1) * Real.log d)
    let b : ℝ := d ^ (-D)
    1 ≤ Real.log d ∧
    α ≤ Δ ^ 2 / (16 * (D + 1)) ∧
    2 * α * b ≤ Δ / 2 ∧
    α * b ^ 2 ≤ 1 / 2 := by
  intro α b
  have hd_pos : 0 < d := by linarith only [hd_ge3]
  have hD1 : D + 1 ≠ 0 := by linarith only [hD]
  have hlog_ge1 : 1 ≤ Real.log d := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log d := Real.log_le_log (Real.exp_pos 1) hd_exp
  have hα_le : α ≤ Δ ^ 2 / (16 * (D + 1)) := by
    simp only [α]
    refine div_le_div_of_nonneg_left (sq_nonneg Δ) (by linarith only [hD]) ?_
    nlinarith only [hD, hlog_ge1]
  have h2α : 2 * α ≤ Δ ^ 2 / (8 * (D + 1)) := by
    calc
      2 * α ≤ 2 * (Δ ^ 2 / (16 * (D + 1))) := by linarith only [hα_le]
      _ = Δ ^ 2 / (8 * (D + 1)) := by field_simp [hD1]; ring
  have hcond1 : 2 * α * b ≤ Δ / 2 := by
    have hpow_gt : Δ / (2 * (D + 1)) ≤ d ^ D := by
      have hbase_nn : 0 ≤ Δ / (2 * (D + 1)) := div_nonneg hΔ.le (by linarith only [hD])
      have hle := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
        (by linarith only [hd_b1] : (Δ / (2 * (D + 1))) ^ (1 / D) ≤ d) hD.le
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hD.ne', Real.rpow_one] at hle
      exact hle
    have h2αb : 2 * α * b ≤ (Δ ^ 2 / (8 * (D + 1))) * (d ^ D)⁻¹ := by
      rw [show b = (d ^ D)⁻¹ from Real.rpow_neg hd_pos.le D]
      exact mul_le_mul_of_nonneg_right h2α (inv_nonneg.mpr (Real.rpow_pos_of_pos hd_pos D).le)
    have hdiv : (Δ ^ 2 / (8 * (D + 1))) * (d ^ D)⁻¹ ≤ Δ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hd_pos D)]
      have heq : Δ ^ 2 / (8 * (D + 1)) = (Δ / 2) * (Δ / (4 * (D + 1))) := by
        field_simp [hD1]; ring
      rw [heq]
      have hhalf : Δ / (4 * (D + 1)) ≤ Δ / (2 * (D + 1)) :=
        div_le_div_of_nonneg_left hΔ.le (by linarith only [hD]) (by linarith only [hD])
      exact mul_le_mul_of_nonneg_left (le_trans hhalf hpow_gt) (by linarith only [hΔ])
    exact le_trans h2αb hdiv
  have hcond2 : α * b ^ 2 ≤ 1 / 2 := by
    have hpow_gt : Δ ^ 2 / (8 * (D + 1)) ≤ d ^ (2 * D) := by
      have hbase_nn : 0 ≤ Δ ^ 2 / (8 * (D + 1)) := div_nonneg (sq_nonneg Δ) (by linarith only [hD])
      have hle := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
        (by linarith only [hd_b2] : (Δ ^ 2 / (8 * (D + 1))) ^ (1 / (2 * D)) ≤ d)
        (by linarith only [hD] : 0 ≤ 2 * D)
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (by linarith only [hD]), Real.rpow_one] at hle
      exact hle
    have hb2 : b ^ 2 = (d ^ (2 * D))⁻¹ := by
      rw [show b = d ^ (-D) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
        show (-D) * (2 : ℕ) = -(2 * D) by push_cast; ring, Real.rpow_neg hd_pos.le]
    rw [hb2]
    calc
      α * (d ^ (2 * D))⁻¹ ≤ (Δ ^ 2 / (16 * (D + 1))) * (d ^ (2 * D))⁻¹ :=
        mul_le_mul_of_nonneg_right hα_le (inv_nonneg.mpr (Real.rpow_pos_of_pos hd_pos _).le)
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hd_pos _)]
          have heq : Δ ^ 2 / (16 * (D + 1)) = (1 / 2) * (Δ ^ 2 / (8 * (D + 1))) := by
            field_simp [hD1]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hpow_gt (by norm_num)
  exact ⟨hlog_ge1, hα_le, hcond1, hcond2⟩

private lemma clustering_poly_log_bounds {Δ D M_L d : ℝ} (hΔ : 0 < Δ) (hD : 0 < D)
    (hML_nn : 0 ≤ M_L) (hd_ge1 : 1 ≤ d) (hlog_ge1 : 1 ≤ Real.log d) :
    let ε₁ : ℝ := 1 / (2 * (M_L + 2))
    let K_S : ℝ := 1 + (4 * (D + 1) / Δ) / ε₁
    let K_L : ℝ := 2 * (Real.log (8 * (D + 1) / Δ + 2) + (D + 1) + 1) / (1 / 2 : ℝ)
    let S_cut : ℝ := 4 * (D + 1) * Real.log d / Δ
    let b : ℝ := d ^ (-D)
    (1 + S_cut) ^ M_L * (2 * Real.log (2 * S_cut / b + 2)) * d ^ (-(D + 1)) ≤
      (K_S ^ M_L * K_L) * d ^ (-D) := by
  intro ε₁ K_S K_L S_cut b
  have hd_pos : 0 < d := by linarith
  have hε₁_pos : 0 < ε₁ := by positivity
  have hKS_pos : 0 < K_S := by positivity
  have hScut_pos : 0 < S_cut := by positivity
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hd_pos (-D)
  have h1S_le : (1 + S_cut) ^ M_L ≤ K_S ^ M_L * d ^ (1 / 2 : ℝ) := by
    have hlog_bd : Real.log d ≤ d ^ ε₁ / ε₁ := log_le_div_eps_rpow hd_pos hε₁_pos
    have hd_ε₁ : 1 ≤ d ^ ε₁ := Real.one_le_rpow hd_ge1 hε₁_pos.le
    have h1S : 1 + S_cut ≤ K_S * d ^ ε₁ := by
      have hS_le : S_cut ≤ ((4 * (D + 1) / Δ) / ε₁) * d ^ ε₁ := by
        have : S_cut = (4 * (D + 1) / Δ) * Real.log d := by simp only [S_cut]; ring
        rw [this]
        calc
          (4 * (D + 1) / Δ) * Real.log d
            ≤ (4 * (D + 1) / Δ) * (d ^ ε₁ / ε₁) :=
              mul_le_mul_of_nonneg_left hlog_bd (by positivity)
          _ = ((4 * (D + 1) / Δ) / ε₁) * d ^ ε₁ := by ring
      simp only [K_S]
      nlinarith
    have hpow := Real.rpow_le_rpow (by positivity) h1S hML_nn
    rw [Real.mul_rpow hKS_pos.le (Real.rpow_pos_of_pos hd_pos ε₁).le,
      ← Real.rpow_mul hd_pos.le] at hpow
    have hexp_le : ε₁ * M_L ≤ 1 / 2 := by
      simp only [ε₁]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans hpow (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd_ge1 hexp_le) (Real.rpow_nonneg hKS_pos.le _))
  have hlog_inner_le : 2 * Real.log (2 * S_cut / b + 2) ≤ K_L * d ^ (1 / 2 : ℝ) := by
    have hlog_le_d : Real.log d ≤ d := by linarith [Real.log_le_sub_one_of_pos hd_pos]
    have harg_le : 2 * S_cut / b + 2 ≤ (8 * (D + 1) / Δ + 2) * d ^ (D + 1) := by
      have hb_inv : b⁻¹ = d ^ D := by
        rw [show b = (d ^ D)⁻¹ from Real.rpow_neg hd_pos.le D, inv_inv]
      have h2Sb : 2 * S_cut / b = (8 * (D + 1) / Δ) * Real.log d * d ^ D := by
        rw [div_eq_mul_inv, hb_inv]
        simp only [S_cut]
        ring
      have hdd : d * d ^ D = d ^ (D + 1) := by
        rw [Real.rpow_add hd_pos, Real.rpow_one, mul_comm]
      have h1_le_dD1 : 1 ≤ d ^ (D + 1) := Real.one_le_rpow hd_ge1 (by linarith)
      rw [h2Sb]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le_d (by positivity : 0 ≤ 8 * (D + 1) / Δ))
        (Real.rpow_pos_of_pos hd_pos D).le
      calc
        (8 * (D + 1) / Δ) * Real.log d * d ^ D + 2
          ≤ (8 * (D + 1) / Δ) * d * d ^ D + 2 * d ^ (D + 1) := by linarith
        _ = (8 * (D + 1) / Δ) * (d * d ^ D) + 2 * d ^ (D + 1) := by ring
        _ = (8 * (D + 1) / Δ + 2) * d ^ (D + 1) := by rw [hdd]; ring
    have hlog_le1 : Real.log (2 * S_cut / b + 2) ≤
        Real.log (8 * (D + 1) / Δ + 2) + (D + 1) * Real.log d := by
      have hle := Real.log_le_log (by positivity : 0 < 2 * S_cut / b + 2) harg_le
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hd_pos _).ne',
        Real.log_rpow hd_pos] at hle
      exact hle
    have hlog_half : Real.log d ≤ d ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      log_le_div_eps_rpow hd_pos (by norm_num)
    have h1_half : 1 ≤ d ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
      have : 1 ≤ d ^ (1 / 2 : ℝ) := Real.one_le_rpow hd_ge1 (by norm_num)
      linarith
    have hlogC_nn : 0 ≤ Real.log (8 * (D + 1) / Δ + 2) := by
      refine Real.log_nonneg ?_
      have hpos : 0 < 8 * (D + 1) / Δ := by positivity
      linarith only [hpos]
    have h1 : Real.log (8 * (D + 1) / Δ + 2) ≤
        Real.log (8 * (D + 1) / Δ + 2) * (d ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) := by
      calc
        Real.log (8 * (D + 1) / Δ + 2) = Real.log (8 * (D + 1) / Δ + 2) * 1 := (mul_one _).symm
        _ ≤ Real.log (8 * (D + 1) / Δ + 2) * (d ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_half hlogC_nn
    have h2 : (D + 1) * Real.log d ≤ (D + 1) * (d ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_half (by linarith)
    have h3 : 0 ≤ d ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by positivity
    have hsum_le : Real.log (8 * (D + 1) / Δ + 2) + (D + 1) * Real.log d ≤
        (Real.log (8 * (D + 1) / Δ + 2) + (D + 1) + 1) * (d ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) := by
      linarith only [h1, h2, h3]
    have hfin := mul_le_mul_of_nonneg_left (le_trans hlog_le1 hsum_le) (by norm_num : (0 : ℝ) ≤ 2)
    calc
      2 * Real.log (2 * S_cut / b + 2)
        ≤ 2 * ((Real.log (8 * (D + 1) / Δ + 2) + (D + 1) + 1) *
            (d ^ (1 / 2 : ℝ) / (1 / 2 : ℝ))) := hfin
      _ = K_L * d ^ (1 / 2 : ℝ) := by simp only [K_L]; ring
  have hlog2_nn : 0 ≤ 2 * Real.log (2 * S_cut / b + 2) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    have hpos : 0 < 2 * S_cut / b := by positivity
    linarith only [hpos]
  have hprod := mul_le_mul h1S_le hlog_inner_le hlog2_nn
    (mul_nonneg (Real.rpow_nonneg hKS_pos.le _) (Real.rpow_pos_of_pos hd_pos _).le)
  have hhalf_sq : d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) * d ^ (-(D + 1)) = d ^ (-D) := by
    rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
    congr 1
    ring
  calc
    (1 + S_cut) ^ M_L * (2 * Real.log (2 * S_cut / b + 2)) * d ^ (-(D + 1))
      ≤ (K_S ^ M_L * d ^ (1 / 2 : ℝ) * (K_L * d ^ (1 / 2 : ℝ))) * d ^ (-(D + 1)) :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_pos_of_pos hd_pos _).le
    _ = (K_S ^ M_L * K_L) * (d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) * d ^ (-(D + 1))) := by ring
    _ = (K_S ^ M_L * K_L) * d ^ (-D) := by rw [hhalf_sq]

private lemma thm1_clustering_bound (S : SphericalPlanarLimitSystem) (D : ℝ) (hD : 0 < D) :
    ∃ (C_D D' : ℝ), 0 < C_D ∧
      ∀ (s : ℝ) (φ : S.Disorder) (x y : ℝ × ℝ) (A B : S.Obs),
        |s| ≤ S.lamStar → S.isRloc A → S.isRloc B →
        ‖S.connCorr s φ A B‖ ≤
          C_D * S.rlocNorm x D' A * S.rlocNorm y D' B * (1 + dist2 x y) ^ (-D) := by
  obtain ⟨C_LR, M_L, L', hCLR_nn, hML_nn, hL0_le, hII⟩ := S.hTermIIBound D hD
  set Δ : ℝ := (3 / 4 : ℝ) * S.g
  have hΔ : 0 < Δ := by have := S.hg_pos; positivity
  set d₀ : ℝ := max 3 (max (Real.exp 1) (max ((Δ / (2 * (D + 1))) ^ (1 / D) + 1)
    ((Δ ^ 2 / (8 * (D + 1))) ^ (1 / (2 * D)) + 1)))
  have hd₀_ge3 : 3 ≤ d₀ := le_max_left _ _
  have hd₀_ge_exp1 : Real.exp 1 ≤ d₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd₀_b1 : (Δ / (2 * (D + 1))) ^ (1 / D) + 1 ≤ d₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hd₀_b2 : (Δ ^ 2 / (8 * (D + 1))) ^ (1 / (2 * D)) + 1 ≤ d₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  set ε₁ : ℝ := 1 / (2 * (M_L + 2))
  set K_S : ℝ := 1 + (4 * (D + 1) / Δ) / ε₁
  set K_L : ℝ := 2 * (Real.log (8 * (D + 1) / Δ + 2) + (D + 1) + 1) / (1 / 2 : ℝ)
  set C_big : ℝ :=
    S.C₀ + 1 / 2 + Δ ^ 2 / (8 * (D + 1)) + 1 +
    (1 / (2 * Real.pi)) * (C_LR * (K_S ^ M_L * K_L) + 2 * (1 / (D + 1)))
  set C_D : ℝ := max (2 * d₀ ^ D) (C_big + 1)
  have hCD_pos : 0 < C_D := lt_of_lt_of_le (by
    have hd0p : 0 < d₀ := by linarith
    positivity) (le_max_left _ _)
  refine ⟨C_D, L', hCD_pos, fun s φ x y A B hs hA hB => ?_⟩
  set d : ℝ := 1 + dist2 x y
  have hd_ge1 : 1 ≤ d := by
    have : 0 ≤ dist2 x y := Real.sqrt_nonneg _
    linarith
  have hd_pos : 0 < d := by linarith
  have hnormA_nn : 0 ≤ S.obsNorm A := S.hObsNorm_nonneg A
  have hnormB_nn : 0 ≤ S.obsNorm B := S.hObsNorm_nonneg B
  have hrlocA_ge : S.obsNorm A ≤ S.rlocNorm x L' A := S.hObsNorm_le_rloc x L' A
  have hrlocB_ge : S.obsNorm B ≤ S.rlocNorm y L' B := S.hObsNorm_le_rloc y L' B
  have hrlocA_nn : 0 ≤ S.rlocNorm x L' A := S.hRlocNorm_nonneg x L' A
  have hrlocB_nn : 0 ≤ S.rlocNorm y L' B := S.hRlocNorm_nonneg y L' B
  have hrlocB_L0 : S.rlocNorm y S.L₀ B ≤ S.rlocNorm y L' B := S.hRlocMono y S.L₀ L' B hL0_le
  have hprod_ge : S.obsNorm A * S.obsNorm B ≤ S.rlocNorm x L' A * S.rlocNorm y L' B :=
    mul_le_mul hrlocA_ge hrlocB_ge hnormB_nn hrlocA_nn
  set P : ℝ := S.rlocNorm x L' A * S.rlocNorm y L' B
  have hP_nn : 0 ≤ P := mul_nonneg hrlocA_nn hrlocB_nn
  by_cases hsmall : d < d₀
  · have hpow_le : d ^ D ≤ d₀ ^ D := Real.rpow_le_rpow hd_pos.le hsmall.le hD.le
    have hmul : 2 ≤ (2 * d₀ ^ D) * d ^ (-D) := by
      rw [Real.rpow_neg hd_pos.le, mul_assoc, ← div_eq_mul_inv]
      have h1 : 1 ≤ d₀ ^ D / d ^ D := by
        rw [one_le_div (Real.rpow_pos_of_pos hd_pos D)]
        exact hpow_le
      linarith only [h1]
    have hleCD : 2 * d₀ ^ D ≤ C_D := le_max_left _ _
    have hrest : 0 ≤ P * d ^ (-D) := mul_nonneg hP_nn (Real.rpow_pos_of_pos hd_pos _).le
    calc
      ‖S.connCorr s φ A B‖ ≤ 2 * S.obsNorm A * S.obsNorm B := S.hCorrBoundTriv s φ A B hs
      _ = 2 * (S.obsNorm A * S.obsNorm B) := by ring
      _ ≤ 2 * P := mul_le_mul_of_nonneg_left hprod_ge (by norm_num)
      _ ≤ ((2 * d₀ ^ D) * d ^ (-D)) * P := mul_le_mul_of_nonneg_right hmul hP_nn
      _ = (2 * d₀ ^ D) * (P * d ^ (-D)) := by ring
      _ ≤ C_D * (P * d ^ (-D)) := mul_le_mul_of_nonneg_right hleCD hrest
      _ = C_D * S.rlocNorm x L' A * S.rlocNorm y L' B * d ^ (-D) := by simp only [P]; ring
  · push Not at hsmall
    have hd_gt1 : 1 < d := by linarith only [hd₀_ge3, hsmall]
    obtain ⟨hlog_ge1, hα_le, hcond1, hcond2⟩ :=
      clustering_param_conds hΔ hD (le_trans hd₀_ge3 hsmall) (le_trans hd₀_ge_exp1 hsmall)
        (le_trans hd₀_b1 hsmall) (le_trans hd₀_b2 hsmall)
    set α : ℝ := Δ ^ 2 / (16 * (D + 1) * Real.log d)
    set S_cut : ℝ := 4 * (D + 1) * Real.log d / Δ
    set b : ℝ := d ^ (-D)
    have hlog_pos : 0 < Real.log d := by linarith only [hlog_ge1]
    have hα_pos : 0 < α := div_pos (sq_pos_of_pos hΔ) (mul_pos (by linarith only [hD]) hlog_pos)
    have hScut_pos : 0 < S_cut := div_pos (mul_pos (by linarith only [hD]) hlog_pos) hΔ
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hd_pos (-D)
    have hb_le1 : b ≤ 1 := by
      rw [show b = (d ^ D)⁻¹ from Real.rpow_neg hd_pos.le D]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd_ge1 hD.le)
    have hopt := sec3_gaussian_filter_and_clustering_engine.2.2.2.2.2 Δ D d hΔ hD hd_gt1
    have hopt1 : Real.exp (-(Δ ^ 2) / (16 * α)) = d ^ (-(D + 1)) := hopt.1
    have hopt2 : Real.exp (-(α * S_cut ^ 2)) = d ^ (-(D + 1)) := hopt.2
    have hpow_drop : d ^ (-(D + 1)) ≤ d ^ (-D) :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith only)
    have hheat := S.hCorrHeatApprox s φ y A B b hs hA hB hb_pos
    have hsplit := S.hCorrSplit s φ A B α b hs hA hB hα_pos hb_pos
    have hI := S.hTermIBound s φ A B α b hs hA hB hα_pos hb_pos
    have hIII := S.hTermIIIBound s φ A B α b hs hA hB hα_pos hb_pos hcond1 hcond2
    have hII_bd := hII s φ x y A B α S_cut b hs hA hB hα_pos hScut_pos hb_pos
    have hheat_le : S.C₀ * b * S.obsNorm A * S.rlocNorm y S.L₀ B ≤ S.C₀ * P * d ^ (-D) := by
      have hm1 : S.obsNorm A * S.rlocNorm y S.L₀ B ≤ P :=
        mul_le_mul hrlocA_ge hrlocB_L0 (S.hRlocNorm_nonneg y S.L₀ B) hrlocA_nn
      calc
        S.C₀ * b * S.obsNorm A * S.rlocNorm y S.L₀ B
          = S.C₀ * (S.obsNorm A * S.rlocNorm y S.L₀ B) * b := by ring
        _ ≤ S.C₀ * P * d ^ (-D) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 S.hC₀_nonneg) hb_pos.le
    have hI_le : ‖S.filterTermI s φ A B α b‖ ≤ (1 / 2) * P * d ^ (-D) := by
      have hexp4 : Real.exp (-(Δ ^ 2) / (4 * α)) ≤ Real.exp (-(Δ ^ 2) / (16 * α)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : Δ ^ 2 / (16 * α) ≤ Δ ^ 2 / (4 * α) :=
          div_le_div_of_nonneg_left (sq_nonneg Δ) (by linarith only [hα_pos])
            (by linarith only [hα_pos])
        rw [neg_div, neg_div]
        linarith only [h1]
      calc
        ‖S.filterTermI s φ A B α b‖
          ≤ S.obsNorm A * S.obsNorm B * ((1 / 2) * Real.exp (-(Δ ^ 2) / (4 * α))) := hI
        _ ≤ P * ((1 / 2) * d ^ (-D)) :=
            mul_le_mul hprod_ge (mul_le_mul_of_nonneg_left (le_trans hexp4 (hopt1 ▸ hpow_drop))
              (by norm_num)) (mul_nonneg (by norm_num) (Real.exp_pos _).le) hP_nn
        _ = (1 / 2) * P * d ^ (-D) := by ring
    have hIII_le : ‖S.filterTermIII s φ A B α b‖ ≤ (Δ ^ 2 / (8 * (D + 1)) + 1) * P * d ^ (-D) := by
      have hD1 : D + 1 ≠ 0 := by linarith only [hD]
      have h2α : 2 * α ≤ Δ ^ 2 / (8 * (D + 1)) := by
        calc
          2 * α ≤ 2 * (Δ ^ 2 / (16 * (D + 1))) := by linarith only [hα_le]
          _ = Δ ^ 2 / (8 * (D + 1)) := by field_simp [hD1]; ring
      have h2αb2 : 2 * α * b ^ 2 ≤ (Δ ^ 2 / (8 * (D + 1))) * d ^ (-D) := by
        have hb_sq : b ^ 2 ≤ b := by nlinarith only [hb_pos, hb_le1]
        calc
          2 * α * b ^ 2 ≤ (Δ ^ 2 / (8 * (D + 1))) * b ^ 2 :=
            mul_le_mul_of_nonneg_right h2α (sq_nonneg b)
          _ ≤ (Δ ^ 2 / (8 * (D + 1))) * d ^ (-D) :=
            mul_le_mul_of_nonneg_left hb_sq (div_nonneg (sq_nonneg Δ) (by linarith only [hD]))
      have hexp16 : Real.exp (-(Δ ^ 2) / (16 * α)) ≤ d ^ (-D) := hopt1 ▸ hpow_drop
      have hsum : 2 * α * b ^ 2 + Real.exp (-(Δ ^ 2) / (16 * α)) ≤
          (Δ ^ 2 / (8 * (D + 1)) + 1) * d ^ (-D) := by linarith only [h2αb2, hexp16]
      calc
        ‖S.filterTermIII s φ A B α b‖
          ≤ S.obsNorm A * S.obsNorm B * (2 * α * b ^ 2 + Real.exp (-(Δ ^ 2) / (16 * α))) := hIII
        _ ≤ P * ((Δ ^ 2 / (8 * (D + 1)) + 1) * d ^ (-D)) :=
            mul_le_mul hprod_ge hsum
              (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα_pos.le) (sq_nonneg b))
                (Real.exp_pos _).le) hP_nn
        _ = (Δ ^ 2 / (8 * (D + 1)) + 1) * P * d ^ (-D) := by ring
    have hII_le : ‖S.filterTermII s φ A B α b‖ ≤
        (1 / (2 * Real.pi)) * (C_LR * (K_S ^ M_L * K_L) + 2 * (1 / (D + 1))) * P * d ^ (-D) := by
      have hinner_bd := sec3_gaussian_filter_and_clustering_engine.2.2.2.1 S_cut b hScut_pos hb_pos
      have houter_bd := sec3_gaussian_filter_and_clustering_engine.2.2.2.2.1 S_cut α b hScut_pos hα_pos hb_pos
      have hpoly := clustering_poly_log_bounds hΔ hD hML_nn hd_ge1 hlog_ge1
      have hpart1 :
          C_LR * (1 + S_cut) ^ M_L * S.rlocNorm x L' A * S.rlocNorm y L' B * d ^ (-(D + 1)) *
            (∫ t in (-S_cut)..S_cut, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹) ≤
          (C_LR * (K_S ^ M_L * K_L)) * P * d ^ (-D) := by
        have hA1 : 0 ≤ C_LR * (1 + S_cut) ^ M_L * P * d ^ (-(D + 1)) :=
          mul_nonneg (mul_nonneg (mul_nonneg hCLR_nn
            (Real.rpow_nonneg (by linarith only [hScut_pos]) _)) hP_nn)
            (Real.rpow_pos_of_pos hd_pos _).le
        have hstep1 :
            C_LR * (1 + S_cut) ^ M_L * S.rlocNorm x L' A * S.rlocNorm y L' B * d ^ (-(D + 1)) *
              (∫ t in (-S_cut)..S_cut, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹) ≤
            C_LR * P * ((1 + S_cut) ^ M_L * (2 * Real.log (2 * S_cut / b + 2)) * d ^ (-(D + 1))) := by
          have hmul1 := mul_le_mul_of_nonneg_left hinner_bd hA1
          calc
            C_LR * (1 + S_cut) ^ M_L * S.rlocNorm x L' A * S.rlocNorm y L' B * d ^ (-(D + 1)) *
                (∫ t in (-S_cut)..S_cut, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹)
              = (C_LR * (1 + S_cut) ^ M_L * P * d ^ (-(D + 1))) *
                (∫ t in (-S_cut)..S_cut, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹) := by simp only [P]; ring
            _ ≤ (C_LR * (1 + S_cut) ^ M_L * P * d ^ (-(D + 1))) *
                (2 * Real.log (2 * S_cut / b + 2)) := hmul1
            _ = C_LR * P * ((1 + S_cut) ^ M_L * (2 * Real.log (2 * S_cut / b + 2)) *
                d ^ (-(D + 1))) := by ring
        calc
          C_LR * (1 + S_cut) ^ M_L * S.rlocNorm x L' A * S.rlocNorm y L' B * d ^ (-(D + 1)) *
              (∫ t in (-S_cut)..S_cut, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹)
            ≤ C_LR * P * ((1 + S_cut) ^ M_L * (2 * Real.log (2 * S_cut / b + 2)) *
              d ^ (-(D + 1))) := hstep1
          _ ≤ C_LR * P * ((K_S ^ M_L * K_L) * d ^ (-D)) :=
              mul_le_mul_of_nonneg_left hpoly (mul_nonneg hCLR_nn hP_nn)
          _ = (C_LR * (K_S ^ M_L * K_L)) * P * d ^ (-D) := by ring
      have houter_le : (α * S_cut ^ 2)⁻¹ * Real.exp (-(α * S_cut ^ 2)) ≤ (1 / (D + 1)) * d ^ (-D) := by
        have hD1 : D + 1 ≠ 0 := by linarith only [hD]
        have hαS2 : α * S_cut ^ 2 = (D + 1) * Real.log d := by
          simp only [α, S_cut]
          field_simp [hΔ.ne', hlog_pos.ne', hD1]
          ring
        have hinv : (α * S_cut ^ 2)⁻¹ ≤ 1 / (D + 1) := by
          rw [hαS2, one_div]
          have hD1p : 0 < D + 1 := by linarith only [hD]
          exact inv_anti₀ hD1p (by nlinarith only [hD1p, hlog_ge1])
        rw [hopt2]
        exact mul_le_mul hinv hpow_drop (Real.rpow_pos_of_pos hd_pos _).le
          (div_nonneg zero_le_one (by linarith only [hD]))
      have hpart2 :
          2 * S.obsNorm A * S.obsNorm B *
            (∫ t in {t : ℝ | S_cut < |t|}, Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2)) ≤
          2 * (1 / (D + 1)) * P * d ^ (-D) := by
        calc
          2 * S.obsNorm A * S.obsNorm B *
              (∫ t in {t : ℝ | S_cut < |t|}, Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2))
            = 2 * (S.obsNorm A * S.obsNorm B) *
              (∫ t in {t : ℝ | S_cut < |t|}, Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2)) := by
              ring
          _ ≤ 2 * P * ((1 / (D + 1)) * d ^ (-D)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hprod_ge (by norm_num))
                (le_trans houter_bd houter_le)
                (setIntegral_nonneg (measurableSet_lt measurable_const measurable_abs) fun _ _ =>
                  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
                (mul_nonneg (by norm_num) hP_nn)
          _ = 2 * (1 / (D + 1)) * P * d ^ (-D) := by ring
      have hcomb := add_le_add hpart1 hpart2
      calc
        ‖S.filterTermII s φ A B α b‖
          ≤ (1 / (2 * Real.pi)) *
              (C_LR * (1 + S_cut) ^ M_L * S.rlocNorm x L' A * S.rlocNorm y L' B * d ^ (-(D + 1)) *
                (∫ t in (-S_cut)..S_cut, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹) +
              2 * S.obsNorm A * S.obsNorm B *
                (∫ t in {t : ℝ | S_cut < |t|},
                  Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b ^ 2))) := hII_bd
        _ ≤ (1 / (2 * Real.pi)) *
              ((C_LR * (K_S ^ M_L * K_L)) * P * d ^ (-D) + 2 * (1 / (D + 1)) * P * d ^ (-D)) :=
            mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one (by linarith only [Real.pi_pos]))
        _ = (1 / (2 * Real.pi)) * (C_LR * (K_S ^ M_L * K_L) + 2 * (1 / (D + 1))) * P * d ^ (-D) := by
            ring
    have htri :
        ‖S.connCorr s φ A B‖ ≤
          ‖S.connCorr s φ A B - S.expFilterCorr s φ A B b‖ +
          ‖S.filterTermI s φ A B α b‖ +
          ‖S.filterTermII s φ A B α b‖ +
          ‖S.filterTermIII s φ A B α b‖ := by
      have h1 : S.connCorr s φ A B =
          (S.connCorr s φ A B - S.expFilterCorr s φ A B b) +
            (S.filterTermI s φ A B α b + S.filterTermII s φ A B α b + S.filterTermIII s φ A B α b) := by
        rw [← hsplit]; ring
      conv_lhs => rw [h1]
      have hA := norm_add_le (S.connCorr s φ A B - S.expFilterCorr s φ A B b)
        (S.filterTermI s φ A B α b + S.filterTermII s φ A B α b + S.filterTermIII s φ A B α b)
      have hB' := norm_add_le (S.filterTermI s φ A B α b + S.filterTermII s φ A B α b)
        (S.filterTermIII s φ A B α b)
      have hC := norm_add_le (S.filterTermI s φ A B α b) (S.filterTermII s φ A B α b)
      linarith only [hA, hB', hC]
    have hCbig_le : C_big ≤ C_D := le_trans (by linarith only) (le_max_right _ _)
    have hrest : 0 ≤ P * d ^ (-D) := mul_nonneg hP_nn hb_pos.le
    calc
      ‖S.connCorr s φ A B‖
        ≤ S.C₀ * P * d ^ (-D) + (1 / 2) * P * d ^ (-D) +
          (1 / (2 * Real.pi)) * (C_LR * (K_S ^ M_L * K_L) + 2 * (1 / (D + 1))) * P * d ^ (-D) +
          (Δ ^ 2 / (8 * (D + 1)) + 1) * P * d ^ (-D) := by
          linarith only [htri, hheat, hheat_le, hI_le, hII_le, hIII_le]
      _ = C_big * (P * d ^ (-D)) := by simp only [C_big]; ring
      _ ≤ C_D * (P * d ^ (-D)) := mul_le_mul_of_nonneg_right hCbig_le hrest
      _ = C_D * S.rlocNorm x L' A * S.rlocNorm y L' B * d ^ (-D) := by simp only [P]; ring

/-! ## 3. Main Theorem 1.1 Assembly, Abstract GNS Purity, and Non-Vacuity Witness -/

private lemma thm1_system_conclusions (S : SphericalPlanarLimitSystem) :
    ∃ ω₀ : S.Obs → ℂ,
      (∀ A, S.isRloc A →
        Filter.Tendsto (fun N => S.ω0Fin N A) Filter.atTop (nhds (ω₀ A)) ∧
        ∀ N : ℕ, 1 ≤ N →
          ‖S.ω0Fin N A - ω₀ A‖ ≤ 2 * S.Cstep * S.rlocNorm (0, 0) S.D₀ A / (N : ℝ)) ∧
      ω₀ S.numOp0 = (1 / 3 : ℂ) ∧
      (∀ (s : ℝ) (φ : S.Disorder) (A : S.Obs), |s| ≤ S.lamStar → S.isRloc A →
        Filter.Tendsto (fun N => S.ω0Fin N (S.αFin N s φ A))
          Filter.atTop (nhds (ω₀ (S.αInf s φ A)))) ∧
      (∀ (s : ℝ) (φ : S.Disorder) (A : S.Obs), |s| ≤ S.lamStar → S.isRloc A → S.isNeutral A →
        S.dirichletNeut s φ A ≥ (1 / 50 : ℝ) * S.varNorm s φ A) ∧
      (∀ (φ : S.Disorder) (A : S.Obs), S.isRloc A → S.isNeutral A →
        S.dirichletNeut 0 φ A ≥ (1 / 25 : ℝ) * S.varNorm 0 φ A) ∧
      (∀ (s : ℝ) (φ : S.Disorder) (A : S.Obs), |s| ≤ S.lamStar → S.isRloc A →
        S.dirichletGC s φ A ≥ ((3 / 4 : ℝ) * S.g) * S.varNorm s φ A) ∧
      (∀ D : ℝ, 0 < D →
        ∃ (C_D D' : ℝ), 0 < C_D ∧
          ∀ (s : ℝ) (φ : S.Disorder) (x y : ℝ × ℝ) (A B : S.Obs),
            |s| ≤ S.lamStar → S.isRloc A → S.isRloc B →
            ‖S.connCorr s φ A B‖ ≤
              C_D * S.rlocNorm x D' A * S.rlocNorm y D' B * (1 + dist2 x y) ^ (-D)) := by
  have hex : ∀ A : S.Obs, ∃ L : ℂ,
      S.isRloc A →
        Filter.Tendsto (fun N => S.ω0Fin N A) Filter.atTop (nhds L) ∧
        ∀ N : ℕ, 1 ≤ N →
          ‖S.ω0Fin N A - L‖ ≤ 2 * S.Cstep * S.rlocNorm (0, 0) S.D₀ A / (N : ℝ) := by
    intro A
    by_cases hA : S.isRloc A
    · obtain ⟨L, hL, hrate⟩ := cauchy_rate_of_step_sq (f := fun N => S.ω0Fin N A)
        (mul_nonneg S.hCstep_nonneg (S.hRlocNorm_nonneg (0, 0) S.D₀ A))
        (fun N hN => S.hStepCauchy N A hN hA)
      refine ⟨L, fun _ => ⟨hL, fun N hN => ?_⟩⟩
      simpa [mul_assoc] using hrate N hN
    · exact ⟨0, fun h => absurd h hA⟩
  choose ω₀ hω₀ using hex
  refine ⟨ω₀, hω₀, ?_, ?_, ?_, ?_, ?_, thm1_clustering_bound S⟩
  · -- `ω₀ S.numOp0 = 1 / 3`
    have hlim1 := (hω₀ S.numOp0 S.hNumOp0_rloc).1
    have hlim2 : Filter.Tendsto (fun N => S.ω0Fin N S.numOp0) Filter.atTop (nhds (1 / 3 : ℂ)) := by
      refine tendsto_filling_third.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop S.NStar] with N hN
      exact (S.hFillFin N hN).symm
    exact tendsto_nhds_unique hlim1 hlim2
  · -- Perturbed full-sequence convergence
    intro s φ A hs hA
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim_α := S.hAlphaConv s φ A hs
    have hlim_0 := (tendsto_iff_norm_sub_tendsto_zero.mp (hω₀ (S.αInf s φ A) (S.hAlpha_rloc s φ A hs hA)).1)
    have hsum := hlim_α.add hlim_0
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hsum
    calc
      ‖S.ω0Fin N (S.αFin N s φ A) - ω₀ (S.αInf s φ A)‖
        = ‖(S.ω0Fin N (S.αFin N s φ A) - S.ω0Fin N (S.αInf s φ A)) +
            (S.ω0Fin N (S.αInf s φ A) - ω₀ (S.αInf s φ A))‖ := by ring_nf
      _ ≤ ‖S.ω0Fin N (S.αFin N s φ A) - S.ω0Fin N (S.αInf s φ A)‖ +
            ‖S.ω0Fin N (S.αInf s φ A) - ω₀ (S.αInf s φ A)‖ := norm_add_le _ _
      _ = ‖S.ω0Fin N (S.obsSub (S.αFin N s φ A) (S.αInf s φ A))‖ +
            ‖S.ω0Fin N (S.αInf s φ A) - ω₀ (S.αInf s φ A)‖ := by rw [S.hω0Fin_sub]
      _ ≤ S.obsNorm (S.obsSub (S.αFin N s φ A) (S.αInf s φ A)) +
            ‖S.ω0Fin N (S.αInf s φ A) - ω₀ (S.αInf s φ A)‖ :=
          add_le_add (S.hω0Fin_bound N _) le_rfl
  · -- Neutral GNS gap `≥ 1/50`
    intro s φ A hs hA hN
    have hcoef : (1 / 50 : ℝ) ≤ (1 - S.C₁ * |s|) * (1 / 25 : ℝ) := by
      have h1 : S.C₁ * |s| ≤ 1 / 4 :=
        le_trans (mul_le_mul_of_nonneg_left hs S.hC₁_nonneg) S.hC₁Lam
      linarith
    exact le_of_tendsto_of_tendsto
      ((S.hVarConv s φ A hs hA).const_mul (1 / 50 : ℝ))
      (S.hDirNeutConv s φ A hs hA hN)
      (by
        filter_upwards [Filter.eventually_ge_atTop S.NStar] with N hNge
        exact le_trans (mul_le_mul_of_nonneg_right hcoef (S.hVarNonneg N s φ A))
          (S.hGapNeutFin N s φ A hNge hs hA hN))
  · -- Clean neutral GNS gap `≥ 1/25`
    intro φ A hA hN
    have h0 : |(0 : ℝ)| ≤ S.lamStar := by simp [S.hlamStar_pos.le]
    exact le_of_tendsto_of_tendsto
      ((S.hVarConv 0 φ A h0 hA).const_mul (1 / 25 : ℝ))
      (S.hDirNeutConv 0 φ A h0 hA hN)
      (by
        filter_upwards [Filter.eventually_ge_atTop S.NStar] with N hNge
        have hg := S.hGapNeutFin N 0 φ A hNge h0 hA hN
        simpa using hg)
  · -- Grand-canonical Fock GNS gap `≥ (3/4) * g`
    intro s φ A hs hA
    have hcoef : (3 / 4 : ℝ) * S.g ≤ (1 - S.C₁ * |s|) * S.g := by
      have h1 : S.C₁ * |s| ≤ 1 / 4 :=
        le_trans (mul_le_mul_of_nonneg_left hs S.hC₁_nonneg) S.hC₁Lam
      nlinarith [S.hg_pos]
    exact le_of_tendsto_of_tendsto
      ((S.hVarConv s φ A hs hA).const_mul ((3 / 4 : ℝ) * S.g))
      (S.hDirGCConv s φ A hs hA)
      (by
        filter_upwards [Filter.eventually_ge_atTop S.NStar] with N hNge
        exact le_trans (mul_le_mul_of_nonneg_right hcoef (S.hVarNonneg N s φ A))
          (S.hGapGCFin N s φ A hNge hs hA))

private lemma abstract_gns_purity
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (U : ℝ → H →L[ℂ] H) (T : H →L[ℂ] H) (Act : Set (H →L[ℂ] H))
    (hcyc : ∀ v : H, (∀ A ∈ Act, @inner ℂ H _ (A Ω) v = 0) → v = 0)
    (hcomm : ∀ A ∈ Act, A.comp T = T.comp A)
    (_hUΩ : ∀ t : ℝ, U t Ω = Ω)
    (hUadd : ∀ s t : ℝ, U (s + t) = (U s).comp (U t))
    (hU0 : U 0 = ContinuousLinearMap.id ℂ H)
    (hUunit : ∀ t : ℝ, ∀ u v : H, @inner ℂ H _ (U t u) (U t v) = @inner ℂ H _ u v)
    (hhol : ∀ A ∈ Act, ∃ F : ℂ → ℂ, ∃ M : ℝ,
      (∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M) ∧
      ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
      (∀ t : ℝ, (F (t : ℂ)).im = 0) ∧
      (∀ t : ℝ, F (t : ℂ) = @inner ℂ H _ (T Ω) (U t (A Ω))))
    (hker : ∀ v : H, (∀ t : ℝ, U t v = v) → ∃ c : ℂ, v = c • Ω) :
    ∃ c : ℂ, ∀ A ∈ Act, T (A Ω) = c • (A Ω) := by
  have hUinv : ∀ t : ℝ, ∀ v : H, U t (U (-t) v) = v := by
    intro t v
    have h1 : (U t).comp (U (-t)) = ContinuousLinearMap.id ℂ H := by
      rw [← hUadd t (-t), add_neg_cancel, hU0]
    exact congrArg (fun f : H →L[ℂ] H => f v) h1
  have hTΩ_inv : ∀ t : ℝ, U t (T Ω) = T Ω := by
    intro t
    have hsub_zero : U (-(-t)) (T Ω) - T Ω = 0 := by
      apply hcyc
      intro A hA
      obtain ⟨F, M, hB, hC, hD, hR, hFt⟩ := hhol A hA
      have hconst := sec3_gaussian_filter_and_clustering_engine.1 F M hB hC hD hR
      have hFeq : F ((-t : ℝ) : ℂ) = F 0 := hconst ((-t : ℝ) : ℂ) (by simp)
      have h0 : F (0 : ℂ) = @inner ℂ H _ (T Ω) (A Ω) := by
        have := hFt 0
        rw [hU0] at this
        simpa using this
      have ht' : @inner ℂ H _ (T Ω) (U (-t) (A Ω)) = @inner ℂ H _ (T Ω) (A Ω) := by
        rw [← hFt (-t), hFeq, h0]
      have horth : @inner ℂ H _ (U (-(-t)) (T Ω) - T Ω) (A Ω) = 0 := by
        rw [inner_sub_left, ← hUunit (-t) (U (-(-t)) (T Ω)) (A Ω)]
        have hcomp : U (-t) (U (-(-t)) (T Ω)) = T Ω := hUinv (-t) (T Ω)
        rw [hcomp, ht', sub_self]
      rw [← inner_conj_symm, horth, map_zero]
    rw [neg_neg] at hsub_zero
    exact sub_eq_zero.mp hsub_zero
  obtain ⟨c, hc⟩ := hker (T Ω) hTΩ_inv
  refine ⟨c, fun A hA => ?_⟩
  have hTA : T (A Ω) = A (T Ω) := by
    have := congrArg (fun f : H →L[ℂ] H => f Ω) (hcomm A hA)
    simpa [ContinuousLinearMap.comp_apply] using this.symm
  rw [hTA, hc, map_smul]

private noncomputable def nv_sphericalPlanarLimitSystem : SphericalPlanarLimitSystem where
  Obs := ℂ
  Disorder := Unit
  obsNorm := fun z => ‖z‖
  obsSub := fun a b => a - b
  isNeutral := fun _ => True
  isRloc := fun _ => True
  rlocNorm := fun _ _ z => ‖z‖
  numOp0 := 1
  lamStar := 1
  hlamStar_pos := zero_lt_one
  hlamStar_le := le_rfl
  μ₀ := 1
  hμ₀_pos := zero_lt_one
  g := 1
  hg_pos := zero_lt_one
  C₁ := 1 / 4
  hC₁_nonneg := by norm_num
  hC₁Lam := by norm_num
  D₀ := 1
  hD₀_pos := zero_lt_one
  Cstep := 2
  hCstep_nonneg := by norm_num
  NStar := 2
  hNStar_ge := le_rfl
  ω0Fin := fun N z => (((N : ℝ) / (3 * (N : ℝ) - 2)) : ℂ) * z
  αFin := fun _ _ _ z => z
  αInf := fun _ _ z => z
  hRlocNorm_nonneg := fun _ _ z => norm_nonneg z
  hObsNorm_nonneg := fun z => norm_nonneg z
  hObsNorm_le_rloc := fun _ _ _ => le_rfl
  hω0Fin_sub := fun N a b => by ring
  hω0Fin_bound := fun N z => by
    rw [norm_mul, show (((N : ℝ) : ℂ) / (3 * ((N : ℝ) : ℂ) - 2)) =
        Complex.ofReal ((N : ℝ) / (3 * (N : ℝ) - 2)) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    have hle1 : |(N : ℝ) / (3 * (N : ℝ) - 2)| ≤ 1 := by
      cases N with
      | zero => simp
      | succ m =>
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hpos : 0 < 3 * ((m + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le), div_le_one hpos]
        push_cast
        linarith
    exact le_trans (mul_le_mul_of_nonneg_right hle1 (norm_nonneg z)) (one_mul _).le
  hAlpha_rloc := fun _ _ _ _ _ => trivial
  hStepCauchy := fun N z hN _ => by
    have hdiff :
        ((((N + 1 : ℕ) : ℝ) / (3 * ((N + 1 : ℕ) : ℝ) - 2)) : ℂ) * z -
          (((N : ℝ) / (3 * (N : ℝ) - 2)) : ℂ) * z =
        Complex.ofReal (((N + 1 : ℕ) : ℝ) / (3 * ((N + 1 : ℕ) : ℝ) - 2) -
          (N : ℝ) / (3 * (N : ℝ) - 2)) * z := by
      push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hd1 : 0 < 3 * ((N + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
    have hd2 : 0 < 3 * (N : ℝ) - 2 := by linarith
    have halg :
        ((N + 1 : ℕ) : ℝ) / (3 * ((N + 1 : ℕ) : ℝ) - 2) - (N : ℝ) / (3 * (N : ℝ) - 2) =
        (-2) / ((3 * ((N + 1 : ℕ) : ℝ) - 2) * (3 * (N : ℝ) - 2)) := by
      rw [div_sub_div _ _ hd1.ne' hd2.ne']
      congr 1
      push_cast
      ring
    rw [halg, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (mul_pos hd1 hd2)]
    have hden : (N : ℝ) ^ 2 ≤ (3 * ((N + 1 : ℕ) : ℝ) - 2) * (3 * (N : ℝ) - 2) := by
      push_cast
      nlinarith
    have hle : 2 / ((3 * ((N + 1 : ℕ) : ℝ) - 2) * (3 * (N : ℝ) - 2)) ≤ 2 / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    calc
      2 / ((3 * ((N + 1 : ℕ) : ℝ) - 2) * (3 * (N : ℝ) - 2)) * ‖z‖
        ≤ (2 / (N : ℝ) ^ 2) * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
      _ = 2 * ‖z‖ / (N : ℝ) ^ 2 := by ring
  hFillFin := fun N _ => by simp
  hNumOp0_rloc := trivial
  hAlphaConv := fun _ _ z _ => by simp
  dirichletNeutFin := fun _ _ _ _ => 0
  dirichletNeut := fun _ _ _ => 0
  dirichletGCFin := fun _ _ _ _ => 0
  dirichletGC := fun _ _ _ => 0
  varNormFin := fun _ _ _ _ => 0
  varNorm := fun _ _ _ => 0
  hVarNonneg := fun _ _ _ _ => le_rfl
  hDirNeutConv := fun _ _ _ _ _ _ => tendsto_const_nhds
  hDirGCConv := fun _ _ _ _ _ => tendsto_const_nhds
  hVarConv := fun _ _ _ _ _ => tendsto_const_nhds
  hGapNeutFin := fun _ _ _ _ _ _ _ _ => by simp
  hGapGCFin := fun _ _ _ _ _ _ _ => by simp
  connCorr := fun _ _ _ _ => 0
  expFilterCorr := fun _ _ _ _ _ => 0
  filterTermI := fun _ _ _ _ _ _ => 0
  filterTermII := fun _ _ _ _ _ _ => 0
  filterTermIII := fun _ _ _ _ _ _ => 0
  C₀ := 0
  hC₀_nonneg := le_rfl
  L₀ := 0
  hRlocMono := fun _ _ _ _ _ => le_rfl
  hCorrBoundTriv := fun _ _ a b _ => by simp; positivity
  hCorrHeatApprox := fun _ _ _ _ _ _ _ _ _ _ => by simp
  hCorrSplit := fun _ _ _ _ _ _ _ _ _ _ _ => by simp
  hTermIBound := fun _ _ a b α _ _ _ _ _ _ => by simp; positivity
  hTermIIIBound := fun _ _ a b α b' _ _ _ _ _ _ _ => by simp; positivity
  hTermIIBound := fun _ _ => ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun _ _ _ _ a b α S b' _ _ _ _ _ _ => by
    simp only [norm_zero, zero_mul, zero_add]
    have h1 : 0 ≤ ∫ t in {t : ℝ | S < |t|}, Real.exp (-(α * t ^ 2)) / Real.sqrt (t ^ 2 + b' ^ 2) :=
      setIntegral_nonneg (measurableSet_lt measurable_const measurable_abs) fun _ _ => by positivity
    positivity⟩

/-- Theorem 1.1 (Propositions 3.3, 3.4, 3.5):
(1) Full-sequence convergence `ω_{N,0}(A) → ω₀(A)` on rapidly local observables with rate
`O(‖A‖_{0,D₀}/N)`, exact diagonal `ϕ_0` filling `1/3`, and perturbed full-sequence convergence
`ω_{N,λ,φ_q}(A) → ω₀(α_{λ,φ}(A))`;
(2) Uniform neutral GNS gap `≥ 1/50` (`≥ 1/25` at `λ = 0`) and grand-canonical Fock GNS gap
`≥ 3g/4 > 0`;
(3) Abstract GNS purity criterion on a cyclic self-adjoint test family via Schwarz reflection
and Liouville's theorem;
(4) Uniform super-polynomial bulk clustering;
(5) Concrete non-vacuity witness for `SphericalPlanarLimitSystem`. -/
theorem thm1_planar_limit_gap_purity_clustering :
    (∀ S : SphericalPlanarLimitSystem,
      ∃ ω₀ : S.Obs → ℂ,
        (∀ A, S.isRloc A →
          Filter.Tendsto (fun N => S.ω0Fin N A) Filter.atTop (nhds (ω₀ A)) ∧
          ∀ N : ℕ, 1 ≤ N →
            ‖S.ω0Fin N A - ω₀ A‖ ≤ 2 * S.Cstep * S.rlocNorm (0, 0) S.D₀ A / (N : ℝ)) ∧
        ω₀ S.numOp0 = (1 / 3 : ℂ) ∧
        (∀ (s : ℝ) (φ : S.Disorder) (A : S.Obs), |s| ≤ S.lamStar → S.isRloc A →
          Filter.Tendsto (fun N => S.ω0Fin N (S.αFin N s φ A))
            Filter.atTop (nhds (ω₀ (S.αInf s φ A)))) ∧
        (∀ (s : ℝ) (φ : S.Disorder) (A : S.Obs), |s| ≤ S.lamStar → S.isRloc A → S.isNeutral A →
          S.dirichletNeut s φ A ≥ (1 / 50 : ℝ) * S.varNorm s φ A) ∧
        (∀ (φ : S.Disorder) (A : S.Obs), S.isRloc A → S.isNeutral A →
          S.dirichletNeut 0 φ A ≥ (1 / 25 : ℝ) * S.varNorm 0 φ A) ∧
        (∀ (s : ℝ) (φ : S.Disorder) (A : S.Obs), |s| ≤ S.lamStar → S.isRloc A →
          S.dirichletGC s φ A ≥ ((3 / 4 : ℝ) * S.g) * S.varNorm s φ A) ∧
        (∀ D : ℝ, 0 < D →
          ∃ (C_D D' : ℝ), 0 < C_D ∧
            ∀ (s : ℝ) (φ : S.Disorder) (x y : ℝ × ℝ) (A B : S.Obs),
              |s| ≤ S.lamStar → S.isRloc A → S.isRloc B →
              ‖S.connCorr s φ A B‖ ≤
                C_D * S.rlocNorm x D' A * S.rlocNorm y D' B *
                  (1 + dist2 x y) ^ (-D))) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Ω : H) (U : ℝ → H →L[ℂ] H) (T : H →L[ℂ] H)
      (Act : Set (H →L[ℂ] H)),
      (∀ v : H, (∀ A ∈ Act, @inner ℂ H _ (A Ω) v = 0) → v = 0) →
      (∀ A ∈ Act, A.comp T = T.comp A) →
      (∀ t : ℝ, U t Ω = Ω) →
      (∀ s t : ℝ, U (s + t) = (U s).comp (U t)) →
      (U 0 = ContinuousLinearMap.id ℂ H) →
      (∀ t : ℝ, ∀ u v : H, @inner ℂ H _ (U t u) (U t v) = @inner ℂ H _ u v) →
      (∀ A ∈ Act, ∃ F : ℂ → ℂ, ∃ M : ℝ,
        (∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M) ∧
        ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧
        DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
        (∀ t : ℝ, (F (t : ℂ)).im = 0) ∧
        (∀ t : ℝ, F (t : ℂ) = @inner ℂ H _ (T Ω) (U t (A Ω)))) →
      (∀ v : H, (∀ t : ℝ, U t v = v) → ∃ c : ℂ, v = c • Ω) →
      ∃ c : ℂ, ∀ A ∈ Act, T (A Ω) = c • (A Ω)) ∧
    Nonempty SphericalPlanarLimitSystem :=
  ⟨thm1_system_conclusions, abstract_gns_purity, ⟨nv_sphericalPlanarLimitSystem⟩⟩

end LaughlinFQHE
