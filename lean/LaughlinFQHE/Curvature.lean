/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core

/-!
# Section 2.2 & Lemma 2.2: Spherical-to-Planar Curvature Bounds

Proves `sec2_spherical_curvature_bounds` unconditionally from Lean's standard axioms:
1. Lemma 2.2(1): Le Cam binomial-to-Poisson coherent-state bound `≤ ‖z‖² / √(2q)` (Eq. (2.11));
2. Lemma 2.2(2): Spherical-to-planar `V₁` pair-vector convergence `≤ 2 b² / q` (Eq. (2.12));
3. Lemma 2.2(3): `SU(2)`-to-magnetic-translation matrix-element limit (Eq. (2.13));
4. Lambert azimuthal area preservation derivative `(q / 2) sin θ` (Eq. (2.8)).
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators

/-! ## Part 1: Le Cam Binomial-to-Poisson Coherent-State Bound (Lemma 2.2(1)) -/

private noncomputable def discreteConv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f k * g (n - k)

private def bernoulliPMF (p : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 - p else if j = 1 then p else 0

private def binomPMF (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  if j ≤ n then (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) else 0

private lemma binomPMF_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binomPMF n p j := by
  unfold binomPMF
  split_ifs
  · have h1 : 0 ≤ 1 - p := by linarith
    positivity
  · exact le_refl 0

private lemma bernoulliPMF_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ bernoulliPMF p j := by
  unfold bernoulliPMF
  split_ifs <;> linarith

private lemma poissonWeight_nonneg {m : ℝ} (hm : 0 ≤ m) (j : ℕ) :
    0 ≤ poissonWeight m j := by
  unfold poissonWeight
  positivity

private lemma hasSum_poissonWeight (m : ℝ) : HasSum (poissonWeight m) 1 := by
  have hexp : HasSum (fun j : ℕ => m ^ j / (j.factorial : ℝ)) (Real.exp m) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp m
  have hmul := hexp.mul_right (Real.exp (-m))
  have h1 : Real.exp m * Real.exp (-m) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1] at hmul
  exact hmul

private lemma hasSum_bernoulliPMF (p : ℝ) : HasSum (bernoulliPMF p) 1 := by
  have hsupp : ∀ j ∉ Finset.range 2, bernoulliPMF p j = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [bernoulliPMF, h0, h1]
  have hsum : ∑ j ∈ Finset.range 2, bernoulliPMF p j = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [bernoulliPMF]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hsupp

private lemma hasSum_binomPMF (n : ℕ) (p : ℝ) : HasSum (binomPMF n p) 1 := by
  have hsupp : ∀ j ∉ Finset.range (n + 1), binomPMF n p j = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hgt : ¬ j ≤ n := by omega
    simp [binomPMF, hgt]
  have hsum : ∑ j ∈ Finset.range (n + 1), binomPMF n p j = 1 := by
    have h1 : ∑ j ∈ Finset.range (n + 1), binomPMF n p j =
        ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [binomPMF, hjle, ↓reduceIte]
      ring
    rw [h1, ← add_pow, add_sub_cancel, one_pow]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hsupp

private lemma binomPMF_succ_eq_conv (n : ℕ) (p : ℝ) (j : ℕ) :
    binomPMF (n + 1) p j = discreteConv (binomPMF n p) (bernoulliPMF p) j := by
  unfold discreteConv
  cases j with
  | zero =>
    simp [binomPMF, bernoulliPMF, pow_succ]
  | succ k =>
    have hsum : ∑ r ∈ Finset.range (k + 2), binomPMF n p r * bernoulliPMF p (k + 1 - r) =
        binomPMF n p k * p + binomPMF n p (k + 1) * (1 - p) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero : ∑ r ∈ Finset.range k, binomPMF n p r * bernoulliPMF p (k + 1 - r) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_range] at hr
        have h1 : k + 1 - r ≠ 0 := by omega
        have h2 : k + 1 - r ≠ 1 := by omega
        simp [bernoulliPMF, h1, h2]
      rw [hzero, zero_add]
      have hsub1 : k + 1 - k = 1 := by omega
      simp [bernoulliPMF, hsub1]
    rw [hsum]
    by_cases hk : k + 1 ≤ n
    · have hkn : k ≤ n := by omega
      have hkn1 : k + 1 ≤ n + 1 := by omega
      simp only [binomPMF, hk, hkn, hkn1, ↓reduceIte]
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have hpow1 : n + 1 - (k + 1) = n - k := by omega
      have hpow2 : n - k = (n - (k + 1)) + 1 := by omega
      have hks : k.succ = k + 1 := rfl
      rw [hpow1, hpow2, hks, pow_succ p k, pow_succ (1 - p) (n - (k + 1))]
      ring
    · by_cases hkeq : k = n
      · subst hkeq
        have hlt : ¬ k + 1 ≤ k := by omega
        simp only [binomPMF, le_refl, hlt, ↓reduceIte, Nat.choose_self, Nat.sub_self,
          pow_zero, Nat.cast_one, one_mul, mul_one, zero_mul, add_zero]
        rw [pow_succ]
      · have h1 : ¬ k + 1 ≤ n + 1 := by omega
        have h2 : ¬ k ≤ n := by omega
        simp [binomPMF, h1, h2, hk]

private lemma poissonWeight_add_eq_conv (a b : ℝ) (n : ℕ) :
    poissonWeight (a + b) n = discreteConv (poissonWeight a) (poissonWeight b) n := by
  unfold poissonWeight discreteConv
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [add_pow, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (Nat.choose n k : ℝ) / (n.factorial : ℝ) =
      1 / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have hnat : Nat.choose n k * k.factorial * (n - k).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hkle
    have hreal : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast hnat
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp [hfac_ne, hk_ne, hnk_ne]
    linarith
  have hexp : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    a ^ k * b ^ (n - k) * (Nat.choose n k : ℝ) / (n.factorial : ℝ) * Real.exp (-(a + b))
      = a ^ k * b ^ (n - k) * ((Nat.choose n k : ℝ) / (n.factorial : ℝ)) *
          (Real.exp (-a) * Real.exp (-b)) := by rw [hexp]; ring
    _ = a ^ k * b ^ (n - k) * (1 / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
          (Real.exp (-a) * Real.exp (-b)) := by rw [hchoose]
    _ = (a ^ k / (k.factorial : ℝ) * Real.exp (-a)) *
          (b ^ (n - k) / ((n - k).factorial : ℝ) * Real.exp (-b)) := by ring

private lemma sum_range_conv_le (a b : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (N : ℕ) :
    ∑ n ∈ Finset.range N, discreteConv a b n ≤
      (∑ k ∈ Finset.range N, a k) * (∑ m ∈ Finset.range N, b m) := by
  have h1 : ∑ n ∈ Finset.range N, discreteConv a b n =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, if k ≤ n then a k * b (n - k) else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    unfold discreteConv
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (fun k => k ≤ n) = Finset.range (n + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [h1, Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range N).filter (fun n => k ≤ n) = Finset.Ico k N := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (ha k)
  have hshift : ∑ n ∈ Finset.Ico k N, b (n - k) = ∑ m ∈ Finset.range (N - k), b m := by
    apply Finset.sum_nbij (fun n => n - k)
    · intro n hn
      simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
      dsimp only at heq
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range, Set.mem_image, Finset.mem_Ico] at hm ⊢
      exact ⟨m + k, ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hshift]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le N k)) (fun m _ _ => hb m)

private lemma tsum_conv_le (a b : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hsa : Summable a) (hsb : Summable b) :
    Summable (discreteConv a b) ∧ ∑' n, discreteConv a b n ≤ (∑' k, a k) * (∑' m, b m) := by
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, discreteConv a b n ≤ (∑' k, a k) * (∑' m, b m) := by
    intro N
    have h1 := sum_range_conv_le a b ha hb N
    have h2 : ∑ k ∈ Finset.range N, a k ≤ ∑' k, a k := hsa.sum_le_tsum _ (fun k _ => ha k)
    have h3 : ∑ m ∈ Finset.range N, b m ≤ ∑' m, b m := hsb.sum_le_tsum _ (fun m _ => hb m)
    exact le_trans h1 (mul_le_mul h2 h3 (Finset.sum_nonneg (fun m _ => hb m)) (tsum_nonneg ha))
  have hnonneg : ∀ n, 0 ≤ discreteConv a b n := fun n =>
    Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (hb (n - k)))
  have hsumm : Summable (discreteConv a b) := summable_of_sum_range_le hnonneg hbound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hbound⟩

private lemma tv_discreteConv_le {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hf₂ : ∀ k, 0 ≤ f₂ k) (hg₁ : ∀ k, 0 ≤ g₁ k)
    (hsf₁ : HasSum f₁ 1) (hsf₂ : HasSum f₂ 1) (hsg₁ : HasSum g₁ 1) (hsg₂ : HasSum g₂ 1) :
    Summable (fun n => |discreteConv f₁ f₂ n - discreteConv g₁ g₂ n|) ∧
    ∑' n, |discreteConv f₁ f₂ n - discreteConv g₁ g₂ n| ≤
      (∑' k, |f₁ k - g₁ k|) + (∑' k, |f₂ k - g₂ k|) := by
  have hd1 : Summable (fun k => |f₁ k - g₁ k|) := (hsf₁.summable.sub hsg₁.summable).abs
  have hd2 : Summable (fun k => |f₂ k - g₂ k|) := (hsf₂.summable.sub hsg₂.summable).abs
  have hc1 := tsum_conv_le (fun k => |f₁ k - g₁ k|) f₂ (fun _ => abs_nonneg _) hf₂ hd1 hsf₂.summable
  have hc2 := tsum_conv_le g₁ (fun k => |f₂ k - g₂ k|) hg₁ (fun _ => abs_nonneg _) hsg₁.summable hd2
  have hpt : ∀ n, |discreteConv f₁ f₂ n - discreteConv g₁ g₂ n| ≤
      discreteConv (fun k => |f₁ k - g₁ k|) f₂ n +
        discreteConv g₁ (fun k => |f₂ k - g₂ k|) n := by
    intro n
    have hsplit : discreteConv f₁ f₂ n - discreteConv g₁ g₂ n =
        (∑ k ∈ Finset.range (n + 1), (f₁ k - g₁ k) * f₂ (n - k)) +
        (∑ k ∈ Finset.range (n + 1), g₁ k * (f₂ (n - k) - g₂ (n - k))) := by
      unfold discreteConv
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hsplit]
    calc
      |(∑ k ∈ Finset.range (n + 1), (f₁ k - g₁ k) * f₂ (n - k)) +
          (∑ k ∈ Finset.range (n + 1), g₁ k * (f₂ (n - k) - g₂ (n - k)))|
        ≤ |∑ k ∈ Finset.range (n + 1), (f₁ k - g₁ k) * f₂ (n - k)| +
            |∑ k ∈ Finset.range (n + 1), g₁ k * (f₂ (n - k) - g₂ (n - k))| := abs_add_le _ _
      _ ≤ (∑ k ∈ Finset.range (n + 1), |(f₁ k - g₁ k) * f₂ (n - k)|) +
            (∑ k ∈ Finset.range (n + 1), |g₁ k * (f₂ (n - k) - g₂ (n - k))|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = discreteConv (fun k => |f₁ k - g₁ k|) f₂ n +
            discreteConv g₁ (fun k => |f₂ k - g₂ k|) n := by
          unfold discreteConv
          congr 1
          · apply Finset.sum_congr rfl; intro k _
            rw [abs_mul, abs_of_nonneg (hf₂ (n - k))]
          · apply Finset.sum_congr rfl; intro k _
            rw [abs_mul, abs_of_nonneg (hg₁ k)]
  have hsumm : Summable (fun n => |discreteConv f₁ f₂ n - discreteConv g₁ g₂ n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt (hc1.1.add hc2.1)
  refine ⟨hsumm, ?_⟩
  calc
    ∑' n, |discreteConv f₁ f₂ n - discreteConv g₁ g₂ n|
      ≤ ∑' n, (discreteConv (fun k => |f₁ k - g₁ k|) f₂ n +
          discreteConv g₁ (fun k => |f₂ k - g₂ k|) n) :=
        hsumm.tsum_le_tsum hpt (hc1.1.add hc2.1)
    _ = (∑' n, discreteConv (fun k => |f₁ k - g₁ k|) f₂ n) +
          (∑' n, discreteConv g₁ (fun k => |f₂ k - g₂ k|) n) :=
        hc1.1.tsum_add hc2.1
    _ ≤ (∑' k, |f₁ k - g₁ k|) * (∑' m, f₂ m) + (∑' k, g₁ k) * (∑' m, |f₂ m - g₂ m|) :=
        add_le_add hc1.2 hc2.2
    _ = (∑' k, |f₁ k - g₁ k|) + (∑' k, |f₂ k - g₂ k|) := by
        rw [hsf₂.tsum_eq, hsg₁.tsum_eq, mul_one, one_mul]

private lemma tv_bernoulli_poisson {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    ∑' j, |bernoulliPMF p j - poissonWeight p j| ≤ 2 * p ^ 2 := by
  have hsp : HasSum (poissonWeight p) 1 := hasSum_poissonWeight p
  have hsb : HasSum (bernoulliPMF p) 1 := hasSum_bernoulliPMF p
  have hsd : Summable (fun j => |bernoulliPMF p j - poissonWeight p j|) :=
    (hsb.summable.sub hsp.summable).abs
  rw [← hsd.sum_add_tsum_nat_add 2]
  have htail_eq : (∑' k, |bernoulliPMF p (k + 2) - poissonWeight p (k + 2)|) =
      ∑' k, poissonWeight p (k + 2) := by
    congr 1; ext k
    have h0 : k + 2 ≠ 0 := by omega
    have h1 : k + 2 ≠ 1 := by omega
    simp only [bernoulliPMF, h0, h1, ↓reduceIte, zero_sub, abs_neg]
    exact abs_of_nonneg (poissonWeight_nonneg hp0 (k + 2))
  have htail_val : (∑' k, poissonWeight p (k + 2)) = 1 - Real.exp (-p) - p * Real.exp (-p) := by
    have h2 := hsp.summable.sum_add_tsum_nat_add 2
    rw [hsp.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at h2
    have hp0_val : poissonWeight p 0 = Real.exp (-p) := by simp [poissonWeight]
    have hp1_val : poissonWeight p 1 = p * Real.exp (-p) := by simp [poissonWeight]
    rw [hp0_val, hp1_val] at h2
    linarith
  have hexp_ge : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hexp_le : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsum2 : ∑ j ∈ Finset.range 2, |bernoulliPMF p j - poissonWeight p j| =
      (Real.exp (-p) - (1 - p)) + p * (1 - Real.exp (-p)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [bernoulliPMF, poissonWeight, ↓reduceIte, Nat.one_ne_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_one, Nat.factorial_one]
    rw [abs_of_nonpos (by linarith : (1 - p) - Real.exp (-p) ≤ 0),
      abs_of_nonneg (by nlinarith : 0 ≤ p - p * Real.exp (-p))]
    ring
  rw [hsum2, htail_eq, htail_val]
  have hsimp : (Real.exp (-p) - (1 - p)) + p * (1 - Real.exp (-p)) +
      (1 - Real.exp (-p) - p * Real.exp (-p)) = 2 * p * (1 - Real.exp (-p)) := by ring
  rw [hsimp]
  nlinarith [hexp_ge, hp0]

private lemma tv_binom_poisson (q : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑' j, |binomPMF q p j - poissonWeight ((q : ℝ) * p) j| ≤ 2 * (q : ℝ) * p ^ 2 := by
  induction q with
  | zero =>
    have hzero : ∀ j, |binomPMF 0 p j - poissonWeight 0 j| = 0 := by
      intro j
      cases j with
      | zero => simp [binomPMF, poissonWeight]
      | succ k => simp [binomPMF, poissonWeight]
    simp [hzero]
  | succ n ih =>
    have hconv_eq : ∀ j, binomPMF (n + 1) p j - poissonWeight (((n + 1 : ℕ) : ℝ) * p) j =
        discreteConv (binomPMF n p) (bernoulliPMF p) j -
          discreteConv (poissonWeight ((n : ℝ) * p)) (poissonWeight p) j := by
      intro j
      rw [binomPMF_succ_eq_conv]
      have harg : (((n + 1 : ℕ) : ℝ) * p) = (n : ℝ) * p + p := by push_cast; ring
      rw [harg, poissonWeight_add_eq_conv]
    simp_rw [hconv_eq]
    have htv := tv_discreteConv_le
      (bernoulliPMF_nonneg hp0 hp1)
      (poissonWeight_nonneg (mul_nonneg (Nat.cast_nonneg n) hp0))
      (hasSum_binomPMF n p) (hasSum_bernoulliPMF p)
      (hasSum_poissonWeight ((n : ℝ) * p)) (hasSum_poissonWeight p)
    have hbase := tv_bernoulli_poisson hp0 hp1
    have hstep : 2 * (n : ℝ) * p ^ 2 + 2 * p ^ 2 = 2 * ((n + 1 : ℕ) : ℝ) * p ^ 2 := by
      push_cast; ring
    linarith [htv.2, ih, hbase, hstep]

private lemma coherent_state_curvature_bound (q : ℕ) (z : ℂ)
    (hq : 1 ≤ q) (hz : Complex.normSq z < 2 * (q : ℝ)) :
    Summable (fun j : ℕ =>
      (Real.sqrt (binomWeight q (Complex.normSq z / 2) j) -
        Real.sqrt (poissonWeight (Complex.normSq z / 2) j)) ^ 2) ∧
    Real.sqrt (∑' j : ℕ,
      (Real.sqrt (binomWeight q (Complex.normSq z / 2) j) -
        Real.sqrt (poissonWeight (Complex.normSq z / 2) j)) ^ 2) ≤
      ‖z‖ ^ 2 / Real.sqrt (2 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set m : ℝ := Complex.normSq z / 2
  set p : ℝ := m / (q : ℝ)
  have hm0 : 0 ≤ m := div_nonneg (Complex.normSq_nonneg z) (by norm_num)
  have hp0 : 0 ≤ p := div_nonneg hm0 (le_of_lt hq_pos)
  have hp1 : p ≤ 1 := by
    rw [div_le_one hq_pos]
    dsimp [m]; linarith
  have hqp : (q : ℝ) * p = m := mul_div_cancel₀ m (ne_of_gt hq_pos)
  have hbw_eq : ∀ j, binomWeight q m j = binomPMF q p j := fun _ => rfl
  have hsqrt_le : ∀ j,
      (Real.sqrt (binomWeight q m j) - Real.sqrt (poissonWeight m j)) ^ 2 ≤
        |binomPMF q p j - poissonWeight ((q : ℝ) * p) j| := by
    intro j
    rw [hbw_eq j, hqp]
    set u : ℝ := binomPMF q p j
    set v : ℝ := poissonWeight m j
    have hu : 0 ≤ u := binomPMF_nonneg q hp0 hp1 j
    have hv : 0 ≤ v := poissonWeight_nonneg hm0 j
    have h1 : |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt u + Real.sqrt v := by
      have hsu : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
      have hsv : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
      rw [abs_le]
      constructor <;> linarith
    have h2 : (Real.sqrt u - Real.sqrt v) ^ 2 =
        |Real.sqrt u - Real.sqrt v| * |Real.sqrt u - Real.sqrt v| := by
      rw [← sq, sq_abs]
    have h3 : |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) = |u - v| := by
      have hpos : 0 ≤ Real.sqrt u + Real.sqrt v := add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
      rw [← abs_of_nonneg hpos, ← abs_mul]
      congr 1
      have hsq : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) =
          Real.sqrt u ^ 2 - Real.sqrt v ^ 2 := by ring
      rw [hsq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    rw [h2, ← h3]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hsd : Summable (fun j => |binomPMF q p j - poissonWeight ((q : ℝ) * p) j|) :=
    ((hasSum_binomPMF q p).summable.sub (hasSum_poissonWeight ((q : ℝ) * p)).summable).abs
  have hsumm : Summable (fun j : ℕ =>
      (Real.sqrt (binomWeight q m j) - Real.sqrt (poissonWeight m j)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsqrt_le hsd
  refine ⟨hsumm, ?_⟩
  have htsum_le : (∑' j : ℕ, (Real.sqrt (binomWeight q m j) - Real.sqrt (poissonWeight m j)) ^ 2) ≤
      ‖z‖ ^ 4 / (2 * (q : ℝ)) := by
    calc
      (∑' j : ℕ, (Real.sqrt (binomWeight q m j) - Real.sqrt (poissonWeight m j)) ^ 2)
        ≤ ∑' j : ℕ, |binomPMF q p j - poissonWeight ((q : ℝ) * p) j| :=
          hsumm.tsum_le_tsum hsqrt_le hsd
      _ ≤ 2 * (q : ℝ) * p ^ 2 := tv_binom_poisson q hp0 hp1
      _ = ‖z‖ ^ 4 / (2 * (q : ℝ)) := by
          dsimp [p, m]
          rw [Complex.normSq_eq_norm_sq]
          field_simp [ne_of_gt hq_pos]
  calc
    Real.sqrt (∑' j : ℕ, (Real.sqrt (binomWeight q m j) - Real.sqrt (poissonWeight m j)) ^ 2)
      ≤ Real.sqrt (‖z‖ ^ 4 / (2 * (q : ℝ))) := Real.sqrt_le_sqrt htsum_le
    _ = ‖z‖ ^ 2 / Real.sqrt (2 * (q : ℝ)) := by
        rw [Real.sqrt_div (by positivity)]
        congr 1
        have hpow : ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
        rw [hpow, Real.sqrt_sq (by positivity)]

/-! ## Part 2: Spherical-to-Planar `V₁` Pair-Vector Convergence (Lemma 2.2(2)) -/

private lemma sum_centered_sq_choose (b : ℕ) :
    ∑ i ∈ Finset.range (b + 1), ((b : ℝ) - 2 * (i : ℝ)) ^ 2 * (Nat.choose b i : ℝ) =
      (b : ℝ) * (2 : ℝ) ^ b := by
  induction b with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ i ∈ Finset.range (n + 2), (((n + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) ^ 2 *
        (Nat.choose (n + 1) i : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          (((n : ℝ) - 2 * (j : ℝ) + 1) ^ 2 + ((n : ℝ) - 2 * (j : ℝ) - 1) ^ 2) *
            (Nat.choose n j : ℝ) := by
      have hS1 : ∑ j ∈ Finset.range (n + 1), ((n : ℝ) - 2 * (j : ℝ) + 1) ^ 2 * (Nat.choose n j : ℝ) =
          (((n + 1 : ℕ) : ℝ) - 2 * (0 : ℝ)) ^ 2 * (Nat.choose n 0 : ℝ) +
          ∑ j ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 *
            (Nat.choose n (j + 1) : ℝ) := by
        rw [Finset.sum_range_succ']
        have hhead : ((n : ℝ) - 2 * ((0 : ℕ) : ℝ) + 1) ^ 2 * (Nat.choose n 0 : ℝ) =
            (((n + 1 : ℕ) : ℝ) - 2 * (0 : ℝ)) ^ 2 * (Nat.choose n 0 : ℝ) := by
          push_cast; ring
        have htail : ∑ j ∈ Finset.range n, ((n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) + 1) ^ 2 *
              (Nat.choose n (j + 1) : ℝ) =
            ∑ j ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 *
              (Nat.choose n (j + 1) : ℝ) := by
          apply Finset.sum_congr rfl; intro j _; push_cast; ring
        rw [hhead, htail, add_comm]
      have hS2 : ∑ j ∈ Finset.range (n + 1), ((n : ℝ) - 2 * (j : ℝ) - 1) ^ 2 * (Nat.choose n j : ℝ) =
          (∑ j ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 *
            (Nat.choose n j : ℝ)) +
          (((n + 1 : ℕ) : ℝ) - 2 * ((n + 1 : ℕ) : ℝ)) ^ 2 * (Nat.choose n n : ℝ) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl; intro j _; push_cast; ring
        · push_cast; ring
      have hLHS : ∑ i ∈ Finset.range (n + 2), (((n + 1 : ℕ) : ℝ) - 2 * (i : ℝ)) ^ 2 *
          (Nat.choose (n + 1) i : ℝ) =
          (((n + 1 : ℕ) : ℝ) - 2 * (0 : ℝ)) ^ 2 * (Nat.choose n 0 : ℝ) +
          (∑ j ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 *
            ((Nat.choose n j : ℝ) + (Nat.choose n (j + 1) : ℝ))) +
          (((n + 1 : ℕ) : ℝ) - 2 * ((n + 1 : ℕ) : ℝ)) ^ 2 * (Nat.choose n n : ℝ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hch : ∀ j ∈ Finset.range n,
            (Nat.choose (n + 1) (j + 1) : ℝ) = (Nat.choose n j : ℝ) + (Nat.choose n (j + 1) : ℝ) := by
          intro j _; rw [Nat.choose_succ_succ, Nat.cast_add]
        simp only [Nat.choose_zero_right, Nat.choose_self]
        rw [Finset.sum_congr rfl (fun j hj => by rw [hch j hj])]
        push_cast
        ring
      rw [hLHS]
      have hadd : ∑ j ∈ Finset.range (n + 1),
          (((n : ℝ) - 2 * (j : ℝ) + 1) ^ 2 + ((n : ℝ) - 2 * (j : ℝ) - 1) ^ 2) *
            (Nat.choose n j : ℝ) =
          (∑ j ∈ Finset.range (n + 1), ((n : ℝ) - 2 * (j : ℝ) + 1) ^ 2 * (Nat.choose n j : ℝ)) +
          (∑ j ∈ Finset.range (n + 1), ((n : ℝ) - 2 * (j : ℝ) - 1) ^ 2 * (Nat.choose n j : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hadd, hS1, hS2]
      have hmid : ∑ j ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 *
          ((Nat.choose n j : ℝ) + (Nat.choose n (j + 1) : ℝ)) =
          (∑ j ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 *
            (Nat.choose n j : ℝ)) +
          (∑ j ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 *
            (Nat.choose n (j + 1) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hmid]; ring
    rw [hsplit]
    have hsimp : ∑ j ∈ Finset.range (n + 1),
        (((n : ℝ) - 2 * (j : ℝ) + 1) ^ 2 + ((n : ℝ) - 2 * (j : ℝ) - 1) ^ 2) *
          (Nat.choose n j : ℝ) =
        2 * (∑ j ∈ Finset.range (n + 1), ((n : ℝ) - 2 * (j : ℝ)) ^ 2 * (Nat.choose n j : ℝ)) +
        2 * (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsimp, ih]
    have hbin : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [hbin]
    push_cast
    rw [pow_succ]
    ring

private lemma sum_v1PairCoeff_sq (b : ℕ) (hb : 1 ≤ b) :
    ∑ i ∈ Finset.range ((b + 1) / 2), (v1PairCoeff b i (b - i)) ^ 2 = 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ i ∈ Finset.range ((b + 1) / 2),
      (v1PairCoeff b i (b - i)) ^ 2 =
        ((b : ℝ) - 2 * (i : ℝ)) ^ 2 * (Nat.choose b i : ℝ) / ((b : ℝ) * (2 : ℝ) ^ b) * 2 := by
    intro i hi
    have hile : i ≤ b := by have := Finset.mem_range.mp hi; omega
    unfold v1PairCoeff
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsub : ((b - i : ℕ) : ℝ) - (i : ℝ) = (b : ℝ) - 2 * (i : ℝ) := by
      rw [Nat.cast_sub hile]; ring
    rw [hsub]
    have hfac_b : (b.factorial : ℝ) = (b : ℝ) * ((b - 1).factorial : ℝ) := by
      cases b with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hch : (Nat.choose b i : ℝ) * (i.factorial : ℝ) * ((b - i).factorial : ℝ) =
        (b.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hile
    have h2pow : (2 : ℝ) ^ b = (2 : ℝ) ^ (b - 1) * 2 := by
      cases b with
      | zero => omega
      | succ m => simp [pow_succ]
    have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hbi_ne : ((b - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b - i))
    have h2_ne : (2 : ℝ) ^ (b - 1) ≠ 0 := by positivity
    rw [h2pow]
    field_simp [ne_of_gt hb_pos, hi_ne, hbi_ne, h2_ne]
    nlinarith [hfac_b, hch]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
  set f : ℕ → ℝ := fun i => ((b : ℝ) - 2 * (i : ℝ)) ^ 2 * (Nat.choose b i : ℝ)
  have hsym : ∀ i ≤ b, f (b - i) = f i := by
    intro i hile
    dsimp [f]
    rw [Nat.choose_symm hile, Nat.cast_sub hile]
    ring
  have hdouble : 2 * ∑ i ∈ Finset.range ((b + 1) / 2), f i = ∑ i ∈ Finset.range (b + 1), f i := by
    have hhalf_le : (b + 1) / 2 ≤ b + 1 := by omega
    have hsplit := (Finset.sum_range_add_sum_Ico f hhalf_le).symm
    rw [hsplit]
    have hIco_eq : ∑ i ∈ Finset.Ico ((b + 1) / 2) (b + 1), f i =
        ∑ i ∈ Finset.range ((b + 1) / 2), f i := by
      have hmid_zero : ∀ i ∈ Finset.Ico ((b + 1) / 2) (b + 1),
          i ∉ (Finset.range ((b + 1) / 2)).image (fun j => b - j) → f i = 0 := by
        intro i hi hnot
        rw [Finset.mem_Ico] at hi
        have hbi : 2 * i = b := by
          by_contra hne
          apply hnot
          rw [Finset.mem_image]
          refine ⟨b - i, Finset.mem_range.mpr (by omega), by omega⟩
        dsimp [f]
        have hcast : (b : ℝ) = 2 * (i : ℝ) := by exact_mod_cast hbi.symm
        rw [hcast]; ring
      have hsub : (Finset.range ((b + 1) / 2)).image (fun j => b - j) ⊆
          Finset.Ico ((b + 1) / 2) (b + 1) := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ico]
        omega
      rw [← Finset.sum_subset hsub hmid_zero]
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        exact hsym j (by have := Finset.mem_range.mp hj; omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        dsimp only at heq
        omega
    rw [hIco_eq]; ring
  have htot := sum_centered_sq_choose b
  have hden_ne : (b : ℝ) * (2 : ℝ) ^ b ≠ 0 := by positivity
  calc
    (∑ i ∈ Finset.range ((b + 1) / 2), f i) / ((b : ℝ) * (2 : ℝ) ^ b) * 2
      = (2 * ∑ i ∈ Finset.range ((b + 1) / 2), f i) / ((b : ℝ) * (2 : ℝ) ^ b) := by ring
    _ = (∑ i ∈ Finset.range (b + 1), f i) / ((b : ℝ) * (2 : ℝ) ^ b) := by rw [hdouble]
    _ = ((b : ℝ) * (2 : ℝ) ^ b) / ((b : ℝ) * (2 : ℝ) ^ b) := by rw [htot]
    _ = 1 := div_self hden_ne

private lemma log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -t ^ 2 ≤ Real.log (1 - t) + t ∧ Real.log (1 - t) + t ≤ 0 := by
  have hpos : 0 < 1 - t := by linarith
  constructor
  · have hmono : MonotoneOn (fun x : ℝ => Real.log (1 - x) + x + x ^ 2) (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · apply ContinuousOn.add
        · apply ContinuousOn.add
          · exact (continuousOn_const.sub continuousOn_id).log (fun x hx => by
              change 1 - x ≠ 0; linarith [hx.2])
          · exact continuousOn_id
        · exact continuousOn_pow 2
      · intro x hx
        rw [interior_Icc] at hx
        have hxpos : 0 < 1 - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - x)⁻¹) x := by
          have h0 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_id x).const_sub 1
          simpa [div_eq_mul_inv] using h0.log (ne_of_gt hxpos)
        exact ((hd1.add (hasDerivAt_id x)).add (hasDerivAt_pow 2 x)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxpos : 0 < 1 - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - x)⁻¹) x := by
          have h0 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_id x).const_sub 1
          simpa [div_eq_mul_inv] using h0.log (ne_of_gt hxpos)
        have hd : HasDerivAt (fun u : ℝ => Real.log (1 - u) + u + u ^ 2)
            (-(1 - x)⁻¹ + 1 + 2 * x ^ (2 - 1)) x :=
          (hd1.add (hasDerivAt_id x)).add (hasDerivAt_pow 2 x)
        rw [hd.deriv]
        have heq : -(1 - x)⁻¹ + 1 + 2 * x ^ (2 - 1) = x * (1 - 2 * x) / (1 - x) := by
          field_simp [ne_of_gt hxpos]; ring
        rw [heq]
        have h1 : 0 ≤ x := le_of_lt hx.1
        have h2 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
        positivity
    have h0 := hmono ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    simp only [sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    linarith
  · have hle := Real.log_le_sub_one_of_pos hpos
    linarith

private lemma abs_exp_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have hlo : -1 ≤ x := (abs_le.mp hx).1
  have hhi : x ≤ 1 := (abs_le.mp hx).2
  rw [abs_le]
  constructor
  · have h1 := Real.add_one_le_exp x
    have h2 : -2 * |x| ≤ x := by
      have := neg_abs_le x
      linarith [abs_nonneg x]
    linarith
  · by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0]
      have hconv : Real.exp x ≤ (1 - x) * Real.exp 0 + x * Real.exp 1 := by
        have h1 : x = (1 - x) * 0 + x * 1 := by ring
        conv_lhs => rw [h1]
        exact convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (by linarith) hx0 (by ring)
      simp only [Real.exp_zero, mul_one] at hconv
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    · push Not at hx0
      have hexp1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (le_of_lt hx0)
      linarith [abs_nonneg x]

private lemma v1PairRatioSq_sqrt_sub_one_le (q b i : ℕ)
    (hq : 8 ≤ q) (hb : 1 ≤ b) (hb3 : b ^ 3 ≤ q) (hi : i < (b + 1) / 2) :
    |Real.sqrt (v1PairRatioSq q b i (b - i)) - 1| ≤ 2 * (b : ℝ) ^ 2 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge8 : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hb3_r : (b : ℝ) ^ 3 ≤ (q : ℝ) := by exact_mod_cast hb3
  have hb1_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_le_q2 : (b : ℝ) ≤ (q : ℝ) / 2 := by
    by_cases hb2 : 2 ≤ b
    · have hb2r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
      have hb2_sq : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
      have h4b : 4 * (b : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith
      linarith
    · have hbeq : b = 1 := by omega
      subst hbeq; norm_num; linarith
  set j : ℕ := b - i
  have hij_lt : i < j := by omega
  have hij_sum : i + j = b := by omega
  have hfactor1 : ∀ r ∈ Finset.range i, 0 < 1 - (r : ℝ) / (q : ℝ) ∧ (r : ℝ) / (q : ℝ) ≤ 1 / 2 := by
    intro r hr
    have hri : (r : ℝ) ≤ (b : ℝ) := by
      have := Finset.mem_range.mp hr; exact_mod_cast (show r ≤ b by omega)
    have hle : (r : ℝ) / (q : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hq_pos]; linarith
    exact ⟨by linarith, hle⟩
  have hfactor2 : ∀ s ∈ Finset.range j, 0 < 1 - (s : ℝ) / (q : ℝ) ∧ (s : ℝ) / (q : ℝ) ≤ 1 / 2 := by
    intro s hs
    have hsj : (s : ℝ) ≤ (b : ℝ) := by
      have := Finset.mem_range.mp hs; exact_mod_cast (show s ≤ b by omega)
    have hle : (s : ℝ) / (q : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hq_pos]; linarith
    exact ⟨by linarith, hle⟩
  have hfactor3 : ∀ u ∈ Finset.Ico 1 b,
      0 < 1 - ((u : ℝ) + 1) / (2 * (q : ℝ)) ∧ ((u : ℝ) + 1) / (2 * (q : ℝ)) ≤ 1 / 2 := by
    intro u hu
    have hub : (u : ℝ) + 1 ≤ (b : ℝ) := by
      have := (Finset.mem_Ico.mp hu).2
      exact_mod_cast (show u + 1 ≤ b by omega)
    have hle : ((u : ℝ) + 1) / (2 * (q : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact ⟨by linarith, hle⟩
  have hP1_pos : 0 < ∏ r ∈ Finset.range i, (1 - (r : ℝ) / (q : ℝ)) :=
    Finset.prod_pos (fun r hr => (hfactor1 r hr).1)
  have hP2_pos : 0 < ∏ s ∈ Finset.range j, (1 - (s : ℝ) / (q : ℝ)) :=
    Finset.prod_pos (fun s hs => (hfactor2 s hs).1)
  have hP3_pos : 0 < ∏ u ∈ Finset.Ico 1 b, (1 - ((u : ℝ) + 1) / (2 * (q : ℝ))) :=
    Finset.prod_pos (fun u hu => (hfactor3 u hu).1)
  have hR_pos : 0 < v1PairRatioSq q b i j := div_pos (mul_pos hP1_pos hP2_pos) hP3_pos
  have hlog_eq : Real.log (v1PairRatioSq q b i j) =
      (∑ r ∈ Finset.range i, Real.log (1 - (r : ℝ) / (q : ℝ))) +
      (∑ s ∈ Finset.range j, Real.log (1 - (s : ℝ) / (q : ℝ))) -
      (∑ u ∈ Finset.Ico 1 b, Real.log (1 - ((u : ℝ) + 1) / (2 * (q : ℝ)))) := by
    unfold v1PairRatioSq
    rw [Real.log_div (ne_of_gt (mul_pos hP1_pos hP2_pos)) (ne_of_gt hP3_pos),
      Real.log_mul (ne_of_gt hP1_pos) (ne_of_gt hP2_pos),
      Real.log_prod (fun r hr => ne_of_gt (hfactor1 r hr).1),
      Real.log_prod (fun s hs => ne_of_gt (hfactor2 s hs).1),
      Real.log_prod (fun u hu => ne_of_gt (hfactor3 u hu).1)]
  have hlin_sum : ∀ n : ℕ, ∑ r ∈ Finset.range n, (r : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring
  have hlin_Ico : ∑ u ∈ Finset.Ico 1 b, ((u : ℝ) + 1) = ((b : ℝ) - 1) * ((b : ℝ) + 2) / 2 := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun u => ((u : ℝ) + 1)) hb
    rw [Finset.sum_range_one] at hsplit
    simp only [Nat.cast_zero, zero_add] at hsplit
    have h1 : ∑ u ∈ Finset.Ico 1 b, ((u : ℝ) + 1) = (∑ u ∈ Finset.range b, ((u : ℝ) + 1)) - 1 := by
      linarith
    rw [h1, Finset.sum_add_distrib, hlin_sum b, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    ring
  set L := (3 * (b : ℝ) - 2 - ((j : ℝ) - (i : ℝ)) ^ 2) / (4 * (q : ℝ))
  set R1 := ∑ r ∈ Finset.range i, (Real.log (1 - (r : ℝ) / (q : ℝ)) + (r : ℝ) / (q : ℝ))
  set R2 := ∑ s ∈ Finset.range j, (Real.log (1 - (s : ℝ) / (q : ℝ)) + (s : ℝ) / (q : ℝ))
  set R3 := ∑ u ∈ Finset.Ico 1 b,
    (Real.log (1 - ((u : ℝ) + 1) / (2 * (q : ℝ))) + ((u : ℝ) + 1) / (2 * (q : ℝ)))
  have hdecomp : Real.log (v1PairRatioSq q b i j) = L + R1 + R2 - R3 := by
    rw [hlog_eq]
    dsimp [L, R1, R2, R3]
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, hlin_sum, hlin_Ico]
    have hb_eq : (b : ℝ) = (i : ℝ) + (j : ℝ) := by exact_mod_cast hij_sum.symm
    rw [hb_eq]
    field_simp [ne_of_gt hq_pos]
    ring
  have hrem1 : |R1| ≤ (i : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    dsimp [R1]
    calc
      |∑ r ∈ Finset.range i, (Real.log (1 - (r : ℝ) / (q : ℝ)) + (r : ℝ) / (q : ℝ))|
        ≤ ∑ r ∈ Finset.range i, |Real.log (1 - (r : ℝ) / (q : ℝ)) + (r : ℝ) / (q : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range i, ((r : ℝ) / (q : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro r hr
          have hbnd := log_one_sub_bounds (by positivity) (hfactor1 r hr).2
          rw [abs_le]; exact ⟨hbnd.1, by linarith [hbnd.2, sq_nonneg ((r : ℝ) / (q : ℝ))]⟩
      _ ≤ ∑ _ ∈ Finset.range i, ((i : ℝ) / (q : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro r hr
          have hri : (r : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hr)
          exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hri (le_of_lt hq_pos)) 2
      _ = (i : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hrem2 : |R2| ≤ (j : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    dsimp [R2]
    calc
      |∑ s ∈ Finset.range j, (Real.log (1 - (s : ℝ) / (q : ℝ)) + (s : ℝ) / (q : ℝ))|
        ≤ ∑ s ∈ Finset.range j, |Real.log (1 - (s : ℝ) / (q : ℝ)) + (s : ℝ) / (q : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.range j, ((s : ℝ) / (q : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro s hs
          have hbnd := log_one_sub_bounds (by positivity) (hfactor2 s hs).2
          rw [abs_le]; exact ⟨hbnd.1, by linarith [hbnd.2, sq_nonneg ((s : ℝ) / (q : ℝ))]⟩
      _ ≤ ∑ _ ∈ Finset.range j, ((j : ℝ) / (q : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro s hs
          have hsj : (s : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hs)
          exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hsj (le_of_lt hq_pos)) 2
      _ = (j : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hrem3 : |R3| ≤ (b : ℝ) ^ 3 / (4 * (q : ℝ) ^ 2) := by
    dsimp [R3]
    calc
      |∑ u ∈ Finset.Ico 1 b,
          (Real.log (1 - ((u : ℝ) + 1) / (2 * (q : ℝ))) + ((u : ℝ) + 1) / (2 * (q : ℝ)))|
        ≤ ∑ u ∈ Finset.Ico 1 b,
            |Real.log (1 - ((u : ℝ) + 1) / (2 * (q : ℝ))) + ((u : ℝ) + 1) / (2 * (q : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Finset.Ico 1 b, (((u : ℝ) + 1) / (2 * (q : ℝ))) ^ 2 := by
          apply Finset.sum_le_sum; intro u hu
          have hbnd := log_one_sub_bounds (by positivity) (hfactor3 u hu).2
          rw [abs_le]
          exact ⟨hbnd.1, by linarith [hbnd.2, sq_nonneg (((u : ℝ) + 1) / (2 * (q : ℝ)))]⟩
      _ ≤ ∑ _ ∈ Finset.Ico 1 b, ((b : ℝ) / (2 * (q : ℝ))) ^ 2 := by
          apply Finset.sum_le_sum; intro u hu
          have hub : (u : ℝ) + 1 ≤ (b : ℝ) := by
            have := (Finset.mem_Ico.mp hu).2
            exact_mod_cast (show u + 1 ≤ b by omega)
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hub (by positivity)) 2
      _ ≤ (b : ℝ) ^ 3 / (4 * (q : ℝ) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hle : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b 1
          calc
            ((b - 1 : ℕ) : ℝ) * ((b : ℝ) / (2 * (q : ℝ))) ^ 2
              ≤ (b : ℝ) * ((b : ℝ) / (2 * (q : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ = (b : ℝ) ^ 3 / (4 * (q : ℝ) ^ 2) := by ring
  have hlead : |L| ≤ (b : ℝ) ^ 2 / (2 * (q : ℝ)) := by
    dsimp [L]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (q : ℝ))]
    have hnum : |3 * (b : ℝ) - 2 - ((j : ℝ) - (i : ℝ)) ^ 2| ≤ 2 * (b : ℝ) ^ 2 := by
      have hji : ((j : ℝ) - (i : ℝ)) ^ 2 ≤ (b : ℝ) ^ 2 := by
        have h1 : 0 ≤ (j : ℝ) - (i : ℝ) := by
          have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_lt hij_lt
          linarith
        have h2 : (j : ℝ) - (i : ℝ) ≤ (b : ℝ) := by
          have : (i : ℝ) + (j : ℝ) = (b : ℝ) := by exact_mod_cast hij_sum
          linarith [Nat.cast_nonneg (α := ℝ) i]
        nlinarith
      have h3b : 3 * (b : ℝ) - 2 ≤ 2 * (b : ℝ) ^ 2 := by nlinarith
      have h3b0 : 0 ≤ 3 * (b : ℝ) - 2 := by linarith
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((j : ℝ) - (i : ℝ))]
    calc
      |3 * (b : ℝ) - 2 - ((j : ℝ) - (i : ℝ)) ^ 2| / (4 * (q : ℝ))
        ≤ (2 * (b : ℝ) ^ 2) / (4 * (q : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (b : ℝ) ^ 2 / (2 * (q : ℝ)) := by ring
  have hcubic : (i : ℝ) ^ 3 + (j : ℝ) ^ 3 ≤ (b : ℝ) ^ 3 := by
    have hsum : (i : ℝ) + (j : ℝ) = (b : ℝ) := by exact_mod_cast hij_sum
    have hdiff : (b : ℝ) ^ 3 - ((i : ℝ) ^ 3 + (j : ℝ) ^ 3) =
        3 * (i : ℝ) * (j : ℝ) * ((i : ℝ) + (j : ℝ)) := by rw [← hsum]; ring
    have hnn : 0 ≤ 3 * (i : ℝ) * (j : ℝ) * ((i : ℝ) + (j : ℝ)) := by positivity
    linarith
  have hlog_abs : |Real.log (v1PairRatioSq q b i j)| ≤ 2 * (b : ℝ) ^ 2 / (q : ℝ) := by
    have htri : |L + R1 + R2 - R3| ≤ |L| + |R1| + |R2| + |R3| := by
      have h1 := abs_sub (L + R1 + R2) R3
      have h2 := abs_add_le (L + R1) R2
      have h3 := abs_add_le L R1
      linarith
    have hrem_tot : |R1| + |R2| + |R3| ≤ (5 / 4 : ℝ) * ((b : ℝ) ^ 3 / (q : ℝ) ^ 2) := by
      have h1 : (i : ℝ) ^ 3 / (q : ℝ) ^ 2 + (j : ℝ) ^ 3 / (q : ℝ) ^ 2 =
          ((i : ℝ) ^ 3 + (j : ℝ) ^ 3) / (q : ℝ) ^ 2 := by ring
      have h2 : ((i : ℝ) ^ 3 + (j : ℝ) ^ 3) / (q : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 / (q : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hcubic (by positivity)
      have h3 : (b : ℝ) ^ 3 / (4 * (q : ℝ) ^ 2) = (1 / 4 : ℝ) * ((b : ℝ) ^ 3 / (q : ℝ) ^ 2) := by
        ring
      linarith [hrem1, hrem2, hrem3]
    have hb3_q2 : (b : ℝ) ^ 3 / (q : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 / (q : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hq_pos]
      have hbq : (b : ℝ) ≤ (q : ℝ) := by linarith
      have h1 : (b : ℝ) ^ 3 * (q : ℝ) = ((b : ℝ) ^ 2 * (q : ℝ)) * (b : ℝ) := by ring
      have h2 : (b : ℝ) ^ 2 * (q : ℝ) ^ 2 = ((b : ℝ) ^ 2 * (q : ℝ)) * (q : ℝ) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hbq (by positivity)
    have hnn_b2q : 0 ≤ (b : ℝ) ^ 2 / (q : ℝ) := by positivity
    have hlead' : |L| ≤ (1 / 2 : ℝ) * ((b : ℝ) ^ 2 / (q : ℝ)) := by
      have : (b : ℝ) ^ 2 / (2 * (q : ℝ)) = (1 / 2 : ℝ) * ((b : ℝ) ^ 2 / (q : ℝ)) := by ring
      linarith [hlead]
    have h2b2q : 2 * (b : ℝ) ^ 2 / (q : ℝ) = 2 * ((b : ℝ) ^ 2 / (q : ℝ)) := by ring
    rw [hdecomp, h2b2q]
    linarith [htri, hlead', hrem_tot, hb3_q2, hnn_b2q]
  have hhalf_log : |Real.log (v1PairRatioSq q b i j) / 2| ≤ (b : ℝ) ^ 2 / (q : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * (b : ℝ) ^ 2 / (q : ℝ) / 2 = (b : ℝ) ^ 2 / (q : ℝ) := by ring
    linarith
  have hle1 : (b : ℝ) ^ 2 / (q : ℝ) ≤ 1 := by
    rw [div_le_one hq_pos]
    nlinarith [sq_nonneg (b : ℝ), hb1_r, hb3_r]
  have hsqrt_exp : Real.sqrt (v1PairRatioSq q b i j) =
      Real.exp (Real.log (v1PairRatioSq q b i j) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hR_pos]
    congr 1; ring
  rw [hsqrt_exp]
  have hexp_bd := abs_exp_sub_one_le_two_mul (le_trans hhalf_log hle1)
  have hmul2 : 2 * ((b : ℝ) ^ 2 / (q : ℝ)) = 2 * (b : ℝ) ^ 2 / (q : ℝ) := by ring
  linarith

private lemma pair_vector_curvature_bound (q b : ℕ) (hq : 8 ≤ q) (hb : 1 ≤ b) (hb3 : b ^ 3 ≤ q) :
    Real.sqrt (∑ i ∈ Finset.range ((b + 1) / 2),
      (v1SphPairCoeff q b i (b - i) - v1PairCoeff b i (b - i)) ^ 2) ≤
      2 * (b : ℝ) ^ 2 / (q : ℝ) := by
  have hsum_le : ∑ i ∈ Finset.range ((b + 1) / 2),
      (v1SphPairCoeff q b i (b - i) - v1PairCoeff b i (b - i)) ^ 2 ≤
      (2 * (b : ℝ) ^ 2 / (q : ℝ)) ^ 2 := by
    calc
      ∑ i ∈ Finset.range ((b + 1) / 2),
          (v1SphPairCoeff q b i (b - i) - v1PairCoeff b i (b - i)) ^ 2
        = ∑ i ∈ Finset.range ((b + 1) / 2),
            (v1PairCoeff b i (b - i)) ^ 2 *
              (Real.sqrt (v1PairRatioSq q b i (b - i)) - 1) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _
          unfold v1SphPairCoeff; ring
      _ ≤ ∑ i ∈ Finset.range ((b + 1) / 2),
            (v1PairCoeff b i (b - i)) ^ 2 * (2 * (b : ℝ) ^ 2 / (q : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro i hi
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (v1PairRatioSq_sqrt_sub_one_le q b i hq hb hb3 (Finset.mem_range.mp hi)) 2
      _ = (∑ i ∈ Finset.range ((b + 1) / 2), (v1PairCoeff b i (b - i)) ^ 2) *
            (2 * (b : ℝ) ^ 2 / (q : ℝ)) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (2 * (b : ℝ) ^ 2 / (q : ℝ)) ^ 2 := by rw [sum_v1PairCoeff_sq b hb, one_mul]
  calc
    Real.sqrt (∑ i ∈ Finset.range ((b + 1) / 2),
        (v1SphPairCoeff q b i (b - i) - v1PairCoeff b i (b - i)) ^ 2)
      ≤ Real.sqrt ((2 * (b : ℝ) ^ 2 / (q : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = 2 * (b : ℝ) ^ 2 / (q : ℝ) := Real.sqrt_sq (by positivity)

/-! ## Part 3: `SU(2)`-to-Magnetic-Translation Matrix-Element Convergence (Lemma 2.2(3)) -/

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ m : ℕ, Real.sqrt (x ^ m) = (Real.sqrt x) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx m), sqrt_pow_nonneg hx m]

private lemma tendsto_choose_div_pow (m s : ℕ) :
    Filter.Tendsto (fun q : ℕ => (Nat.choose (q - s) m : ℝ) / (q : ℝ) ^ m)
      Filter.atTop (nhds ((m.factorial : ℝ)⁻¹)) := by
  have hprod : Filter.Tendsto
      (fun q : ℕ => (∏ t ∈ Finset.range m, (1 - ((s + t : ℕ) : ℝ) / (q : ℝ))) / (m.factorial : ℝ))
      Filter.atTop (nhds ((m.factorial : ℝ)⁻¹)) := by
    have hterm : ∀ t ∈ Finset.range m,
        Filter.Tendsto (fun q : ℕ => 1 - ((s + t : ℕ) : ℝ) / (q : ℝ)) Filter.atTop (nhds 1) := by
      intro t _
      have h0 : Filter.Tendsto (fun q : ℕ => ((s + t : ℕ) : ℝ) / (q : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    have h1 : Filter.Tendsto
        (fun q : ℕ => ∏ t ∈ Finset.range m, (1 - ((s + t : ℕ) : ℝ) / (q : ℝ)))
        Filter.atTop (nhds (∏ _t ∈ Finset.range m, (1 : ℝ))) :=
      tendsto_finsetProd _ hterm
    simp only [Finset.prod_const_one] at h1
    simpa [one_div] using h1.div_const (m.factorial : ℝ)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (s + m + 1)] with q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hdesc : (Nat.choose (q - s) m : ℝ) * (m.factorial : ℝ) =
      ∏ t ∈ Finset.range m, ((q : ℝ) - ((s + t : ℕ) : ℝ)) := by
    have hnat : (q - s).descFactorial m = m.factorial * Nat.choose (q - s) m :=
      Nat.descFactorial_eq_factorial_mul_choose (q - s) m
    have hreal : ((q - s).descFactorial m : ℝ) =
        (m.factorial : ℝ) * (Nat.choose (q - s) m : ℝ) := by exact_mod_cast hnat
    rw [mul_comm, ← hreal, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hle : s + t ≤ q := by omega
    have hsub : q - s - t = q - (s + t) := by omega
    rw [hsub, Nat.cast_sub hle]
  have hprod_eq : ∏ t ∈ Finset.range m, (1 - ((s + t : ℕ) : ℝ) / (q : ℝ)) =
      (∏ t ∈ Finset.range m, ((q : ℝ) - ((s + t : ℕ) : ℝ))) / (q : ℝ) ^ m := by
    have h1 : ∀ t ∈ Finset.range m,
        1 - ((s + t : ℕ) : ℝ) / (q : ℝ) = ((q : ℝ) - ((s + t : ℕ) : ℝ)) / (q : ℝ) := by
      intro t _; field_simp [hq_ne]
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod_eq, ← hdesc]
  field_simp [hq_ne, hfac_ne]

private lemma tendsto_sqrt_one_sub_pow (c : ℝ) (hc : 0 ≤ c) (d : ℤ) :
    Filter.Tendsto
      (fun q : ℕ => (Real.sqrt (1 - c / (q : ℝ))) ^ (Int.toNat (q + d)))
      Filter.atTop (nhds (Real.exp (-c / 2))) := by
  have hlog_lim : Filter.Tendsto
      (fun q : ℕ => (((Int.toNat ((q : ℤ) + d) : ℕ) : ℝ) / 2) * Real.log (1 - c / (q : ℝ)))
      Filter.atTop (nhds (-c / 2)) := by
    by_cases hc0 : c = 0
    · subst hc0
      simp only [zero_div, sub_zero, Real.log_one, mul_zero, neg_zero]
      exact tendsto_const_nhds
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hderiv : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
        have h0 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id 0).const_add 1
        simpa using h0.log (by norm_num)
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      have hzero : Filter.Tendsto (fun q : ℕ => -(c / (q : ℝ))) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hdiv : Filter.Tendsto (fun q : ℕ => c / (q : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using hdiv.neg
        · filter_upwards [Filter.eventually_ge_atTop 1] with q hq
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero]
          exact div_ne_zero (ne_of_gt hc_pos) (Nat.cast_ne_zero.mpr (by omega))
      have hlog_ratio : Filter.Tendsto
          (fun q : ℕ => (-(c / (q : ℝ)))⁻¹ * Real.log (1 - c / (q : ℝ)))
          Filter.atTop (nhds 1) := by
        have hcomp := hslope.comp hzero
        refine hcomp.congr (fun q => ?_)
        simp only [Function.comp_apply, smul_eq_mul, zero_add, add_zero, Real.log_one,
          sub_eq_add_neg, neg_zero]
      have hlin_ratio : Filter.Tendsto
          (fun q : ℕ => (((Int.toNat ((q : ℤ) + d) : ℕ) : ℝ) / (q : ℝ)))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun q : ℕ => (1 : ℝ) + (d : ℝ) / (q : ℝ)) Filter.atTop (nhds 1) := by
          have h0 : Filter.Tendsto (fun q : ℕ => (d : ℝ) / (q : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.add h0
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Int.natAbs d + 1)] with q hq
        have hqd : 0 ≤ (q : ℤ) + d := by omega
        have hcast : ((Int.toNat ((q : ℤ) + d) : ℕ) : ℝ) = (q : ℝ) + (d : ℝ) := by
          have hz : ((Int.toNat ((q : ℤ) + d) : ℕ) : ℤ) = (q : ℤ) + d := Int.toNat_of_nonneg hqd
          exact_mod_cast hz
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hcast]
        field_simp [hq_ne]
      have hmul := (hlin_ratio.mul hlog_ratio).const_mul (-c / 2)
      simp only [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Int.natAbs d + 1)] with q hq
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hq_ne, ne_of_gt hc_pos]
  have hexp := (Real.continuous_exp.tendsto (-c / 2)).comp hlog_lim
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * c) + Int.natAbs d + 1)] with q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1c : 0 < 1 - c / (q : ℝ) := by
    have h2c : 2 * c ≤ (q : ℝ) := by
      have hceil : 2 * c ≤ (Nat.ceil (2 * c) : ℝ) := Nat.le_ceil _
      have hqge : (Nat.ceil (2 * c) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 * c) ≤ q by omega)
      linarith
    rw [sub_pos, div_lt_one hq_pos]
    linarith
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1c),
    Real.rpow_def_of_pos h1c]
  congr 1
  ring

private lemma su2_matrix_elem_tendsto (a : ℂ) (j k : ℕ) :
    Filter.Tendsto (fun q : ℕ => su2MatrixElem q j k a)
      Filter.atTop (nhds (magTransMatrixElem j k a)) := by
  unfold su2MatrixElem magTransMatrixElem
  rw [Finset.mul_sum]
  apply tendsto_finsetSum
  intro r hr
  have hrle : r ≤ min j k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrj : r ≤ j := le_trans hrle (min_le_left j k)
  have hrk : r ≤ k := le_trans hrle (min_le_right j k)
  have hcomb_lim : Filter.Tendsto
      (fun q : ℕ =>
        (Real.sqrt (Nat.choose q j : ℝ) * (Nat.choose (q - j) (k - r) : ℝ) /
          Real.sqrt (Nat.choose q k : ℝ)) /
        (Real.sqrt (q : ℝ)) ^ ((j - r) + (k - r)))
      Filter.atTop
      (nhds (Real.sqrt ((k.factorial : ℝ) / (j.factorial : ℝ)) / ((k - r).factorial : ℝ))) := by
    have h1 : Filter.Tendsto (fun q : ℕ => Real.sqrt ((Nat.choose q j : ℝ) / (q : ℝ) ^ j))
        Filter.atTop (nhds (Real.sqrt ((j.factorial : ℝ)⁻¹))) :=
      (Real.continuous_sqrt.tendsto _).comp (by simpa using tendsto_choose_div_pow j 0)
    have h2 : Filter.Tendsto (fun q : ℕ => (Nat.choose (q - j) (k - r) : ℝ) / (q : ℝ) ^ (k - r))
        Filter.atTop (nhds (((k - r).factorial : ℝ)⁻¹)) :=
      tendsto_choose_div_pow (k - r) j
    have h3 : Filter.Tendsto (fun q : ℕ => Real.sqrt ((Nat.choose q k : ℝ) / (q : ℝ) ^ k))
        Filter.atTop (nhds (Real.sqrt ((k.factorial : ℝ)⁻¹))) :=
      (Real.continuous_sqrt.tendsto _).comp (by simpa using tendsto_choose_div_pow k 0)
    have h3ne : Real.sqrt ((k.factorial : ℝ)⁻¹) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))))
    have hquot := (h1.mul h2).div h3 h3ne
    have hlim_eq : Real.sqrt ((j.factorial : ℝ)⁻¹) * ((k - r).factorial : ℝ)⁻¹ /
        Real.sqrt ((k.factorial : ℝ)⁻¹) =
        Real.sqrt ((k.factorial : ℝ) / (j.factorial : ℝ)) / ((k - r).factorial : ℝ) := by
      have hjpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have hkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_div (le_of_lt hkpos)]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hjpos), ne_of_gt (Real.sqrt_pos.mpr hkpos)]
    rw [hlim_eq] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (j + k + 1)] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
    dsimp only [Pi.div_apply, Pi.mul_apply]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _),
      sqrt_pow_nonneg (le_of_lt hq_pos) j, sqrt_pow_nonneg (le_of_lt hq_pos) k]
    have hq_kr : (q : ℝ) ^ (k - r) = (Real.sqrt (q : ℝ)) ^ (2 * (k - r)) := by
      rw [pow_mul, Real.sq_sqrt (le_of_lt hq_pos)]
    rw [hq_kr]
    have hexp : j + 2 * (k - r) = k + ((j - r) + (k - r)) := by omega
    have hpow_rel : (Real.sqrt (q : ℝ)) ^ j * (Real.sqrt (q : ℝ)) ^ (2 * (k - r)) =
        (Real.sqrt (q : ℝ)) ^ k * (Real.sqrt (q : ℝ)) ^ ((j - r) + (k - r)) := by
      rw [← pow_add, ← pow_add, hexp]
    have hne_j : (Real.sqrt (q : ℝ)) ^ j ≠ 0 := pow_ne_zero _ (ne_of_gt hsq_pos)
    have hne_k : (Real.sqrt (q : ℝ)) ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt hsq_pos)
    have hne_2 : (Real.sqrt (q : ℝ)) ^ (2 * (k - r)) ≠ 0 := pow_ne_zero _ (ne_of_gt hsq_pos)
    have hne_s : (Real.sqrt (q : ℝ)) ^ ((j - r) + (k - r)) ≠ 0 := pow_ne_zero _ (ne_of_gt hsq_pos)
    have hck_ne : Real.sqrt (Nat.choose q k : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))
    have hpow_rel' : (Real.sqrt (q : ℝ)) ^ j * (Real.sqrt (q : ℝ)) ^ ((k - r) * 2) =
        (Real.sqrt (q : ℝ)) ^ k * (Real.sqrt (q : ℝ)) ^ (j - r) * (Real.sqrt (q : ℝ)) ^ (k - r) := by
      rw [mul_comm (k - r) 2, hpow_rel, pow_add, mul_assoc]
    field_simp [hne_j, hne_k, hne_2, hne_s, hck_ne]
    linear_combination -(Real.sqrt (Nat.choose q j : ℝ) * (Nat.choose (q - j) (k - r) : ℝ)) * hpow_rel'
  have hexp_lim : Filter.Tendsto
      (fun q : ℕ =>
        (Real.sqrt (1 - Complex.normSq a / (2 * (q : ℝ)))) ^ (q + 2 * r - j - k))
      Filter.atTop (nhds (Real.exp (-(Complex.normSq a / 4)))) := by
    have h0 := tendsto_sqrt_one_sub_pow (Complex.normSq a / 2)
      (div_nonneg (Complex.normSq_nonneg a) (by norm_num)) ((2 * r : ℤ) - j - k)
    have hneg : -(Complex.normSq a / 2) / 2 = -(Complex.normSq a / 4) := by ring
    rw [hneg] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (j + k + 1)] with q hq
    have hdiv : Complex.normSq a / 2 / (q : ℝ) = Complex.normSq a / (2 * (q : ℝ)) := by ring
    have hexp_nat : Int.toNat ((q : ℤ) + ((2 * r : ℤ) - j - k)) = q + 2 * r - j - k := by omega
    rw [hdiv, hexp_nat]
  have hreal_prod := hcomb_lim.mul hexp_lim
  have hcomplex_prod : Filter.Tendsto
      (fun q : ℕ =>
        (((Real.sqrt (Nat.choose q j : ℝ) * (Nat.choose (q - j) (k - r) : ℝ) /
            Real.sqrt (Nat.choose q k : ℝ)) /
          (Real.sqrt (q : ℝ)) ^ ((j - r) + (k - r)) *
          (Real.sqrt (1 - Complex.normSq a / (2 * (q : ℝ)))) ^ (q + 2 * r - j - k) : ℝ) : ℂ))
      Filter.atTop
      (nhds (((Real.sqrt ((k.factorial : ℝ) / (j.factorial : ℝ)) / ((k - r).factorial : ℝ) *
          Real.exp (-(Complex.normSq a / 4)) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto _).comp hreal_prod
  set Cconst : ℂ := (Nat.choose j r : ℂ) * (-a / (Real.sqrt 2 : ℂ)) ^ (j - r) *
      (starRingEnd ℂ a / (Real.sqrt 2 : ℂ)) ^ (k - r)
  have hfinal := hcomplex_prod.const_mul Cconst
  have htarget : Cconst *
      (((Real.sqrt ((k.factorial : ℝ) / (j.factorial : ℝ)) / ((k - r).factorial : ℝ) *
          Real.exp (-(Complex.normSq a / 4)) : ℝ) : ℂ)) =
      Complex.exp (-((Complex.normSq a : ℝ) / 4 : ℂ)) *
        ((Nat.choose j r : ℂ) *
          ((-a / (Real.sqrt 2 : ℂ)) ^ (j - r) *
            (starRingEnd ℂ a / (Real.sqrt 2 : ℂ)) ^ (k - r) / ((k - r).factorial : ℂ)) *
          (Real.sqrt ((k.factorial : ℝ) / (j.factorial : ℝ)) : ℂ)) := by
    dsimp [Cconst]
    push_cast
    ring
  rw [htarget] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (j + k + 1)] with q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hsqq_ne : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hsqrt_mul : (Real.sqrt (2 * (q : ℝ)) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt (q : ℝ) : ℂ) := by
    rw [Real.sqrt_mul (by norm_num), Complex.ofReal_mul]
  rw [hsqrt_mul]
  dsimp [Cconst]
  push_cast
  rw [div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow, pow_add]
  field_simp [hsq2_ne, hsqq_ne]

/-! ## Part 4: Lambert Azimuthal Area Preservation (Eq. (2.8)) -/

private lemma lambert_area_deriv (q : ℕ) (θ : ℝ) :
    HasDerivAt (fun t => (q : ℝ) * (Real.sin (t / 2)) ^ 2) ((q : ℝ) / 2 * Real.sin θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    h1.sin
  have h3 := (h2.pow 2).const_mul (q : ℝ)
  convert h3 using 1
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have h2t : 2 * (θ / 2) = θ := by ring
    rwa [h2t] at h
  rw [hsin]
  ring

/-! ## Headline Theorem -/

/-- Exact spherical-to-planar curvature bounds: Lemma 2.2(1) coherent-state bound (Eq. (2.11)),
Lemma 2.2(2) pair-vector convergence (Eq. (2.12)), Lemma 2.2(3) `SU(2)`-to-magnetic-translation
matrix-element convergence (Eq. (2.13)), and Lambert azimuthal area preservation (Eq. (2.8)). -/
theorem sec2_spherical_curvature_bounds :
    (∀ (q : ℕ) (z : ℂ), 1 ≤ q → Complex.normSq z < 2 * (q : ℝ) →
      Summable (fun j : ℕ =>
        (Real.sqrt (binomWeight q (Complex.normSq z / 2) j) -
          Real.sqrt (poissonWeight (Complex.normSq z / 2) j)) ^ 2) ∧
      Real.sqrt (∑' j : ℕ,
        (Real.sqrt (binomWeight q (Complex.normSq z / 2) j) -
          Real.sqrt (poissonWeight (Complex.normSq z / 2) j)) ^ 2) ≤
        ‖z‖ ^ 2 / Real.sqrt (2 * (q : ℝ))) ∧
    (∀ (q b : ℕ), 8 ≤ q → 1 ≤ b → b ^ 3 ≤ q →
      Real.sqrt (∑ i ∈ Finset.range ((b + 1) / 2),
        (v1SphPairCoeff q b i (b - i) - v1PairCoeff b i (b - i)) ^ 2) ≤
        2 * (b : ℝ) ^ 2 / (q : ℝ)) ∧
    (∀ (a : ℂ) (j k : ℕ),
      Filter.Tendsto (fun q : ℕ => su2MatrixElem q j k a)
        Filter.atTop (nhds (magTransMatrixElem j k a))) ∧
    (∀ (q : ℕ) (θ : ℝ),
      HasDerivAt (fun t => (q : ℝ) * (Real.sin (t / 2)) ^ 2) ((q : ℝ) / 2 * Real.sin θ) θ) :=
  ⟨coherent_state_curvature_bound, pair_vector_curvature_bound, su2_matrix_elem_tendsto,
    lambert_area_deriv⟩

end LaughlinFQHE
