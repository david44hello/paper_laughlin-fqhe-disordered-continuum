/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.QuasiholeIntegrals

/-!
# Exact Fractional Quasihole Charge `-e/3` and Local Screening (Theorem 1.3, Section 5)

Proves `thm3_quasihole_screening_and_fractional_charge` as deductions from the abstract
`QuasiholeSystem` interface and the unconditional integral bounds of
`sec5_gamma_cutoff_and_charge_integrals` (plus a concrete `Nonempty` consistency witness):
1. Inductive `O(R^{-2})` local screening for clean and disordered `k`-quasihole states on both
   slot-supported and rapidly local neutral observables (Proposition 5.3);
2. `O(R^{-1/2})` clean excess charge, explicit `O(R^{-1})` disorder invariance, exact quantized
   integrated excess charge `ΔQ^{(k)}(λ, φ) = -k/3` (`-1/3` for `k = 1`), and finite-sphere
   `k = 3` arithmetic consistency check (Propositions 5.4--5.5, Remark 1.5);
3. Concrete non-vacuity witness for `QuasiholeSystem`.
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators

/-! ## Helper Lemmas: Geometric Series, Telescoping & Dyadic Shell Sums -/

private lemma hasSum_geom_inv16 : HasSum (fun ν : ℕ => ((1 / 16 : ℝ) ^ ν)) (16 / 15) := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1)
  convert h using 1
  norm_num

private lemma hasSum_norm_bound {f : ℕ → ℂ} {s : ℂ} {g : ℕ → ℝ} {M : ℝ}
    (hf : HasSum f s) (hg : HasSum g M) (hle : ∀ ν, ‖f ν‖ ≤ g ν) :
    ‖s‖ ≤ M := by
  have hfn : Summable (fun ν => ‖f ν‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg.summable
  calc
    ‖s‖ = ‖∑' ν, f ν‖ := by rw [hf.tsum_eq]
    _ ≤ ∑' ν, ‖f ν‖ := norm_tsum_le_tsum_norm hfn
    _ ≤ ∑' ν, g ν := hfn.tsum_le_tsum hle hg.summable
    _ = M := hg.tsum_eq

private lemma sum_Icc_telescope (f : ℕ → ℂ) (k : ℕ) :
    f k - f 0 = ∑ r ∈ Finset.Icc 1 k, (f r - f (r - 1)) := by
  induction k with
  | zero => simp
  | succ m ihm =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ← ihm]
    simp

private lemma dyadic_shell_small_bound {r K R' : ℝ} {ν : ℕ}
    (hr : 2 ≤ r) (hK : 2 ≤ K) (_hR'_pos : 0 < R') :
    let t : ℝ := (2 : ℝ) ^ ν * K * r
    (1 + r) ^ 2 * t ^ (-12 : ℝ) * (1 + t) ^ 8 / R' ^ 2 ≤
      256 * (1 + r) ^ 8 / R' ^ 2 * (1 / 16 : ℝ) ^ ν := by
  intro t
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hKr : 1 ≤ K * r := by nlinarith
  have ht_ge_2ν : (2 : ℝ) ^ ν ≤ t := by
    dsimp [t]
    have h2pos : 0 ≤ (2 : ℝ) ^ ν := by positivity
    nlinarith
  have ht_ge1 : 1 ≤ t := le_trans h2ge1 ht_ge_2ν
  have ht_pos : 0 < t := by linarith
  have h1t : (1 + t) ^ 8 ≤ 256 * t ^ 8 := by
    have h : 1 + t ≤ 2 * t := by linarith
    calc
      (1 + t) ^ 8 ≤ (2 * t) ^ 8 := pow_le_pow_left₀ (by linarith) h 8
      _ = 256 * t ^ 8 := by ring
  have hr28 : (1 + r) ^ 2 ≤ (1 + r) ^ 8 := by
    have h1r : 1 ≤ 1 + r := by linarith
    calc
      (1 + r) ^ 2 = (1 + r) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 + r) ^ 2 * (1 + r) ^ 6 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ h1r) (sq_nonneg _)
      _ = (1 + r) ^ 8 := by ring
  have ht_pow : t ^ (-12 : ℝ) * t ^ 8 = (t ^ 4)⁻¹ := by
    have h1 : (-12 : ℝ) = ((-12 : ℤ) : ℝ) := by norm_num
    rw [h1, Real.rpow_intCast, zpow_neg]
    norm_cast
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    field_simp [ht_ne]
  have ht4_inv : (t ^ 4)⁻¹ ≤ (1 / 16 : ℝ) ^ ν := by
    have h1 : ((2 : ℝ) ^ ν) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by positivity) ht_ge_2ν 4
    have h2 : ((2 : ℝ) ^ ν) ^ 4 = (16 : ℝ) ^ ν := by
      rw [← pow_mul, mul_comm ν 4, pow_mul]; norm_num
    rw [h2] at h1
    have hinv : (t ^ 4)⁻¹ ≤ ((16 : ℝ) ^ ν)⁻¹ := inv_anti₀ (by positivity) h1
    simpa [one_div, inv_pow] using hinv
  have hnum : (1 + r) ^ 2 * t ^ (-12 : ℝ) * (1 + t) ^ 8 ≤
      256 * (1 + r) ^ 8 * (1 / 16 : ℝ) ^ ν := by
    have ht12_nn : 0 ≤ t ^ (-12 : ℝ) := Real.rpow_nonneg (le_of_lt ht_pos) _
    calc
      (1 + r) ^ 2 * t ^ (-12 : ℝ) * (1 + t) ^ 8
        ≤ (1 + r) ^ 2 * t ^ (-12 : ℝ) * (256 * t ^ 8) :=
          mul_le_mul_of_nonneg_left h1t (mul_nonneg (sq_nonneg _) ht12_nn)
      _ = 256 * (1 + r) ^ 2 * (t ^ (-12 : ℝ) * t ^ 8) := by ring
      _ = 256 * (1 + r) ^ 2 * (t ^ 4)⁻¹ := by rw [ht_pow]
      _ ≤ 256 * (1 + r) ^ 8 * (1 / 16 : ℝ) ^ ν := by
          apply mul_le_mul (by linarith) ht4_inv (by positivity) (by positivity)
  have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg R')
  simpa [mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using hdiv

private lemma dyadic_shell_large_bound {r K R' : ℝ} {ν : ℕ}
    (hr : 2 ≤ r) (hK : 2 ≤ K) (hR'_pos : 0 < R') (hgt : R' < 4 * ((2 : ℝ) ^ ν * K * r)) :
    let t : ℝ := (2 : ℝ) ^ ν * K * r
    (1 + r) ^ 2 * t ^ (-12 : ℝ) ≤ 16 * (1 + r) ^ 8 / R' ^ 2 * (1 / 16 : ℝ) ^ ν := by
  intro t
  have hKr : 1 ≤ K * r := by nlinarith
  have ht_ge_2ν : (2 : ℝ) ^ ν ≤ t := by
    dsimp [t]
    have hm := mul_le_mul_of_nonneg_left hKr (show (0 : ℝ) ≤ (2 : ℝ) ^ ν by positivity)
    linarith [show (2 : ℝ) ^ ν * (K * r) = (2 : ℝ) ^ ν * K * r by ring]
  have ht_ge1 : 1 ≤ t := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) ht_ge_2ν
  have ht_pos : 0 < t := by linarith
  have ht12_eq : t ^ (-12 : ℝ) = (t ^ 2)⁻¹ * (t ^ 10)⁻¹ := by
    have h1 : (-12 : ℝ) = ((-12 : ℤ) : ℝ) := by norm_num
    rw [h1, Real.rpow_intCast, zpow_neg]
    norm_cast
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    field_simp [ht_ne]
  have ht2_inv : (t ^ 2)⁻¹ ≤ 16 / R' ^ 2 := by
    have h1 : R' ^ 2 ≤ 16 * t ^ 2 := by
      have : R' ≤ 4 * t := le_of_lt hgt
      nlinarith
    rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos ht_pos 2) (pow_pos hR'_pos 2)]
    linarith
  have ht10_inv : (t ^ 10)⁻¹ ≤ (1 / 16 : ℝ) ^ ν := by
    have h4le10 : t ^ 4 ≤ t ^ 10 := pow_le_pow_right₀ ht_ge1 (by norm_num)
    have h24 : (16 : ℝ) ^ ν ≤ t ^ 4 := by
      have h1 : ((2 : ℝ) ^ ν) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by positivity) ht_ge_2ν 4
      have h2 : ((2 : ℝ) ^ ν) ^ 4 = (16 : ℝ) ^ ν := by
        rw [← pow_mul, mul_comm ν 4, pow_mul]; norm_num
      rwa [h2] at h1
    have hinv : (t ^ 10)⁻¹ ≤ ((16 : ℝ) ^ ν)⁻¹ := inv_anti₀ (by positivity) (le_trans h24 h4le10)
    simpa [one_div, inv_pow] using hinv
  have hr28 : (1 + r) ^ 2 ≤ (1 + r) ^ 8 := by
    have h1r : 1 ≤ 1 + r := by linarith
    calc
      (1 + r) ^ 2 = (1 + r) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 + r) ^ 2 * (1 + r) ^ 6 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ h1r) (sq_nonneg _)
      _ = (1 + r) ^ 8 := by ring
  rw [ht12_eq]
  calc
    (1 + r) ^ 2 * ((t ^ 2)⁻¹ * (t ^ 10)⁻¹)
      ≤ (1 + r) ^ 8 * ((16 / R' ^ 2) * (1 / 16 : ℝ) ^ ν) := by
        apply mul_le_mul hr28 (mul_le_mul ht2_inv ht10_inv (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = 16 * (1 + r) ^ 8 / R' ^ 2 * (1 / 16 : ℝ) ^ ν := by ring

/-- Shared dyadic core-and-shell `HasSum` bound used by Proposition 5.3 (both clean induction
steps and disordered spectral-flow transport). -/
private lemma dyadic_core_shell_sum_bound
    (Q : QuasiholeSystem) {M K r R' R α : ℝ} {x' : ℝ × ℝ} {A_ref : Q.SlotObs}
    {B : ℕ → Q.SlotObs} {f : Q.SlotObs → ℂ} {s : ℂ}
    (hM_nn : 0 ≤ M) (hK_ge : 2 ≤ K) (hr : 2 ≤ r)
    (hR'_pos : 0 < R') (hR_pos : 0 < R) (hR'_inv : 1 / R' ^ 2 ≤ α / R ^ 2) (hα_nn : 0 ≤ α)
    (h4Kr : 4 * (K * r) ≤ R') (hA_nn : 0 ≤ Q.slotNorm A_ref)
    (hB_neut : ∀ ν, Q.isNeutralSlot (B ν))
    (hB_supp : ∀ ν, Q.suppInBall x' ((2 : ℝ) ^ ν * K * r) (B ν))
    (hB0_norm : Q.slotNorm (B 0) ≤ Q.C_core * Q.slotNorm A_ref)
    (hBν_norm : ∀ ν, 1 ≤ ν →
      Q.slotNorm (B ν) ≤ Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 2 * ((2 : ℝ) ^ ν * K * r) ^ (-12 : ℝ))
    (hsmall : ∀ (C : Q.SlotObs) (t : ℝ), Q.isNeutralSlot C → Q.suppInBall x' t C →
      2 ≤ t → 4 * t ≤ R' → ‖f C‖ ≤ M * Q.slotNorm C * (1 + t) ^ 8 / R' ^ 2)
    (htriv : ∀ C, ‖f C‖ ≤ 2 * Q.slotNorm C)
    (hsum : HasSum (fun ν => f (B ν)) s) :
    ‖s‖ ≤ (α * M * Q.C_core * K ^ 8 +
        2 * (α * 256 * M * Q.C_shell + α * 2 * 16 * Q.C_shell)) *
      Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 := by
  have hK_nn : 0 ≤ K := by linarith
  have h1r_nn : 0 ≤ 1 + r := by linarith
  have hCcore_nn : 0 ≤ Q.C_core := Q.hC_core_nonneg
  have hCshell_nn : 0 ≤ Q.C_shell := Q.hC_shell_nonneg
  set M_core : ℝ := α * M * Q.C_core * K ^ 8
  set M_sh0 : ℝ := α * 256 * M * Q.C_shell + α * 2 * 16 * Q.C_shell
  let g : ℕ → ℝ := fun ν =>
    if ν = 0 then M_core * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2
    else M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν
  have hg_sum : HasSum g
      (M_core * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 +
        M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (16 / 15 - 1)) := by
    have htail : HasSum (fun ν : ℕ =>
        if ν = 0 then (0 : ℝ) else M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν)
        (M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (16 / 15 - 1)) := by
      have hfull := hasSum_geom_inv16.mul_left (M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2)
      have h0 : HasSum (fun ν : ℕ =>
          if ν = 0 then M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 else 0)
          (M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2) := hasSum_ite_eq 0 _
      have hsub := hfull.sub h0
      have hval : M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (16 / 15) -
          M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 =
          M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (16 / 15 - 1) := by ring
      rw [hval] at hsub
      refine hsub.congr_fun (fun ν => ?_)
      by_cases hν0 : ν = 0
      · subst hν0; simp
      · simp [hν0]
    have hhead : HasSum (fun ν : ℕ =>
        if ν = 0 then M_core * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 else 0)
        (M_core * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2) := hasSum_ite_eq 0 _
    refine (hhead.add htail).congr_fun (fun ν => ?_)
    dsimp [g]
    by_cases hν0 : ν = 0 <;> simp [hν0]
  have hle : ∀ ν, ‖f (B ν)‖ ≤ g ν := by
    intro ν
    by_cases hν0 : ν = 0
    · subst hν0
      simp only [g, ↓reduceIte]
      have hsupp0 : Q.suppInBall x' (K * r) (B 0) := by simpa using hB_supp 0
      have htr := hsmall (B 0) (K * r) (hB_neut 0) hsupp0 (by nlinarith) h4Kr
      have h1t : (1 + K * r) ^ 8 ≤ K ^ 8 * (1 + r) ^ 8 := by
        have h : 1 + K * r ≤ K * (1 + r) := by nlinarith
        calc (1 + K * r) ^ 8 ≤ (K * (1 + r)) ^ 8 := pow_le_pow_left₀ (by positivity) h 8
        _ = K ^ 8 * (1 + r) ^ 8 := mul_pow _ _ _
      have hB0_nn : 0 ≤ Q.slotNorm (B 0) := Q.hSlotNorm_nonneg _
      calc
        ‖f (B 0)‖ ≤ M * Q.slotNorm (B 0) * (1 + K * r) ^ 8 / R' ^ 2 := htr
        _ = (M * Q.slotNorm (B 0) * (1 + K * r) ^ 8) * (1 / R' ^ 2) := by ring
        _ ≤ (M * (Q.C_core * Q.slotNorm A_ref) * (K ^ 8 * (1 + r) ^ 8)) * (α / R ^ 2) := by
            apply mul_le_mul _ hR'_inv (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hB0_norm hM_nn) h1t
              (by positivity) (mul_nonneg hM_nn (mul_nonneg hCcore_nn hA_nn))
        _ = M_core * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 := by dsimp [M_core]; ring
    · have hν1 : 1 ≤ ν := Nat.pos_of_ne_zero hν0
      simp only [g, hν0, ↓reduceIte]
      set t : ℝ := (2 : ℝ) ^ ν * K * r
      have ht_ge2 : 2 ≤ t := by
        dsimp [t]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
        have hKr : 2 ≤ K * r := by nlinarith
        have hm := mul_le_mul h2 hKr (by norm_num) (by positivity)
        linarith [show (2 : ℝ) ^ ν * (K * r) = (2 : ℝ) ^ ν * K * r by ring]
      have hBn := hBν_norm ν hν1
      have hM_sh_split : M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν =
          α * 256 * M * Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν +
          α * 2 * 16 * Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
        dsimp [M_sh0]; ring
      rw [hM_sh_split]
      by_cases h4t : 4 * t ≤ R'
      · have htr := hsmall (B ν) t (hB_neut ν) (hB_supp ν) ht_ge2 h4t
        have hdy := dyadic_shell_small_bound (ν := ν) hr hK_ge hR'_pos
        have hR'_mul : 256 * (1 + r) ^ 8 / R' ^ 2 * (1 / 16 : ℝ) ^ ν ≤
            α * 256 * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
          have h1 : 256 * (1 + r) ^ 8 / R' ^ 2 * (1 / 16 : ℝ) ^ ν =
              (256 * (1 + r) ^ 8 * (1 / 16 : ℝ) ^ ν) * (1 / R' ^ 2) := by ring
          have h2 : α * 256 * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν =
              (256 * (1 + r) ^ 8 * (1 / 16 : ℝ) ^ ν) * (α / R ^ 2) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hR'_inv (by positivity)
        have hpart : ‖f (B ν)‖ ≤
            α * 256 * M * Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
          calc
            ‖f (B ν)‖ ≤ M * Q.slotNorm (B ν) * (1 + t) ^ 8 / R' ^ 2 := htr
            _ ≤ M * (Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 2 * t ^ (-12 : ℝ)) * (1 + t) ^ 8 / R' ^ 2 := by
                apply div_le_div_of_nonneg_right _ (sq_nonneg R')
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBn hM_nn) (by positivity)
            _ = (M * Q.C_shell * Q.slotNorm A_ref) * ((1 + r) ^ 2 * t ^ (-12 : ℝ) * (1 + t) ^ 8 / R' ^ 2) := by ring
            _ ≤ (M * Q.C_shell * Q.slotNorm A_ref) * (α * 256 * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν) :=
                mul_le_mul_of_nonneg_left (le_trans hdy hR'_mul) (mul_nonneg (mul_nonneg hM_nn hCshell_nn) hA_nn)
            _ = α * 256 * M * Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν := by ring
        have hnn : 0 ≤ α * 2 * 16 * Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
          positivity
        linarith
      · push Not at h4t
        have hdy := dyadic_shell_large_bound hr hK_ge hR'_pos h4t
        have hR'_mul : 16 * (1 + r) ^ 8 / R' ^ 2 * (1 / 16 : ℝ) ^ ν ≤
            α * 16 * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
          have h1 : 16 * (1 + r) ^ 8 / R' ^ 2 * (1 / 16 : ℝ) ^ ν =
              (16 * (1 + r) ^ 8 * (1 / 16 : ℝ) ^ ν) * (1 / R' ^ 2) := by ring
          have h2 : α * 16 * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν =
              (16 * (1 + r) ^ 8 * (1 / 16 : ℝ) ^ ν) * (α / R ^ 2) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hR'_inv (by positivity)
        have hpart : ‖f (B ν)‖ ≤
            α * 2 * 16 * Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
          calc
            ‖f (B ν)‖ ≤ 2 * Q.slotNorm (B ν) := htriv (B ν)
            _ ≤ 2 * (Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 2 * t ^ (-12 : ℝ)) :=
                mul_le_mul_of_nonneg_left hBn (by norm_num)
            _ = (2 * Q.C_shell * Q.slotNorm A_ref) * ((1 + r) ^ 2 * t ^ (-12 : ℝ)) := by ring
            _ ≤ (2 * Q.C_shell * Q.slotNorm A_ref) * (α * 16 * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν) :=
                mul_le_mul_of_nonneg_left (le_trans hdy hR'_mul) (by positivity)
            _ = α * 2 * 16 * Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν := by ring
        have hnn : 0 ≤ α * 256 * M * Q.C_shell * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
          positivity
        linarith
  have hbd := hasSum_norm_bound hsum hg_sum hle
  have hM_sh_nn : 0 ≤ M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 := by
    dsimp [M_sh0]; positivity
  have htail_le : M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * (16 / 15 - 1) ≤
      2 * M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (by norm_num : (16 / 15 - 1 : ℝ) ≤ 2) hM_sh_nn
    linarith [show M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 * 2 =
      2 * M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 by ring]
  have hcomb : (M_core + 2 * M_sh0) * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 =
      M_core * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 +
      2 * M_sh0 * Q.slotNorm A_ref * (1 + r) ^ 8 / R ^ 2 := by ring
  linarith

/-! ## Part 1: Inductive `O(R^{-2})` Local Screening (Proposition 5.3) -/

private lemma clean_slot_screening (Q : QuasiholeSystem) :
    ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧
      ∀ A x r, Q.isNeutralSlot A → Q.suppInBall x r A →
        2 ≤ r → 4 * r ≤ dist2 x (0, 0) →
        ‖Q.ωClean k (Q.cPhys A) - Q.ωClean 0 (Q.cPhys A)‖ ≤
          Ck * Q.slotNorm A * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2 := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, by norm_num, fun A x r _ _ hr hR => ?_⟩
    rw [sub_self, norm_zero]
    have hnn := Q.hSlotNorm_nonneg A
    have h1r : 0 ≤ 1 + r := by linarith
    positivity
  | succ m ih =>
    obtain ⟨Cm, hCm_pos, hCm⟩ := ih
    set M_triv : ℝ := 2 * (8 * Q.C₀) ^ 2
    set M_pin : ℝ := 4 * Q.C_pin * Q.C_core * Q.C₀ ^ 8 +
      2 * (4 * 256 * Q.C_pin * Q.C_shell + 4 * 2 * 16 * Q.C_shell)
    set M_ind : ℝ := 4 * Cm * Q.C_core * Q.C₀ ^ 8 +
      2 * (4 * 256 * Cm * Q.C_shell + 4 * 2 * 16 * Q.C_shell)
    set Cnext : ℝ := max M_triv (Q.C_sh + M_pin + M_ind) + 1
    have hCnext_pos : 0 < Cnext := by
      have h1 : 0 ≤ M_triv := by dsimp [M_triv]; positivity
      have h2 : M_triv ≤ max M_triv (Q.C_sh + M_pin + M_ind) := le_max_left _ _
      dsimp [Cnext]; linarith
    refine ⟨Cnext, hCnext_pos, fun A x r hA hsupp hr hR => ?_⟩
    set R : ℝ := dist2 x (0, 0)
    have hR_pos : 0 < R := by linarith
    have hA_nn : 0 ≤ Q.slotNorm A := Q.hSlotNorm_nonneg A
    have h1r_ge1 : 1 ≤ 1 + r := by linarith
    have hr2_le : r ^ 2 ≤ (1 + r) ^ 8 := by
      have h2 : r ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h3 : (1 + r) ^ 2 ≤ (1 + r) ^ 8 := by
        calc (1 + r) ^ 2 = (1 + r) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (1 + r) ^ 2 * (1 + r) ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1r_ge1) (sq_nonneg _)
        _ = (1 + r) ^ 8 := by ring
      exact le_trans h2 h3
    by_cases hsmall : R < 8 * Q.C₀ * r
    · have htriv : ‖Q.ωClean (m + 1) (Q.cPhys A) - Q.ωClean 0 (Q.cPhys A)‖ ≤ 2 * Q.slotNorm A := by
        calc
          _ ≤ ‖Q.ωClean (m + 1) (Q.cPhys A)‖ + ‖Q.ωClean 0 (Q.cPhys A)‖ := norm_sub_le _ _
          _ ≤ Q.obsNorm (Q.cPhys A) + Q.obsNorm (Q.cPhys A) :=
              add_le_add (Q.hωClean_bound _ _) (Q.hωClean_bound _ _)
          _ ≤ Q.slotNorm A + Q.slotNorm A := add_le_add (Q.hCPhys_bound A) (Q.hCPhys_bound A)
          _ = 2 * Q.slotNorm A := by ring
      have hR2_le : R ^ 2 ≤ (8 * Q.C₀) ^ 2 * (1 + r) ^ 8 := by
        have h1 : R ^ 2 ≤ (8 * Q.C₀ * r) ^ 2 := pow_le_pow_left₀ (le_of_lt hR_pos) (le_of_lt hsmall) 2
        rw [mul_pow] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left hr2_le (sq_nonneg _))
      have hle_M : 2 * Q.slotNorm A ≤ M_triv * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 := by
        rw [le_div_iff₀ (pow_pos hR_pos 2)]
        dsimp [M_triv]
        calc
          2 * Q.slotNorm A * R ^ 2 ≤ 2 * Q.slotNorm A * ((8 * Q.C₀) ^ 2 * (1 + r) ^ 8) :=
            mul_le_mul_of_nonneg_left hR2_le (by linarith)
          _ = 2 * (8 * Q.C₀) ^ 2 * Q.slotNorm A * (1 + r) ^ 8 := by ring
      have hM_le_C : M_triv ≤ Cnext := by
        dsimp [Cnext]; linarith [le_max_left M_triv (Q.C_sh + M_pin + M_ind)]
      have hfin : M_triv * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 ≤
          Cnext * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le_C hA_nn) (by positivity))
          (sq_nonneg R)
      exact le_trans (le_trans htriv hle_M) hfin
    · push Not at hsmall
      obtain ⟨x', B, hx'_dist, hB_neut, hB_supp, hB0_norm, hBν_norm, hB_sums⟩ :=
        Q.hShiftDecomp A x r hA hsupp hr hsmall
      set R' : ℝ := dist2 x' (0, 0)
      have hR'_pos : 0 < R' := by linarith
      have hR'_inv : 1 / R' ^ 2 ≤ 4 / R ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hR'_pos 2) (pow_pos hR_pos 2)]
        nlinarith [hx'_dist, hR_pos]
      have h4Kr : 4 * (Q.C₀ * r) ≤ R' := by linarith
      have hsplit : Q.ωClean (m + 1) (Q.cPhys A) - Q.ωClean 0 (Q.cPhys A) =
          (Q.ωClean m (Q.βPin (Q.shiftComp (Q.cPhys A))) -
            Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A)))) +
          (Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A))) -
            Q.ωClean m (Q.magShift x (Q.cPhys A))) +
          (Q.ωClean m (Q.magShift x (Q.cPhys A)) -
            Q.ωClean 0 (Q.magShift x (Q.cPhys A))) := by
        rw [Q.hPinStep m (Q.cPhys A), Q.hω0_magInv x (Q.cPhys A)]
        ring
      have hP1 : ‖Q.ωClean m (Q.βPin (Q.shiftComp (Q.cPhys A))) -
            Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A)))‖ ≤
          Q.C_sh * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 := by
        have h := Q.hShiftToMag m A x r hA hsupp hr hR
        have h48 : (1 + r) ^ 4 ≤ (1 + r) ^ 8 := by
          calc (1 + r) ^ 4 = (1 + r) ^ 4 * 1 := (mul_one _).symm
          _ ≤ (1 + r) ^ 4 * (1 + r) ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1r_ge1) (by positivity)
          _ = (1 + r) ^ 8 := by ring
        refine le_trans h (div_le_div_of_nonneg_right ?_ (sq_nonneg R))
        exact mul_le_mul_of_nonneg_left h48 (mul_nonneg Q.hC_sh_nonneg hA_nn)
      have htriv_pin : ∀ C, ‖Q.ωClean m (Q.βPin (Q.cPhys C)) - Q.ωClean m (Q.cPhys C)‖ ≤ 2 * Q.slotNorm C := by
        intro C
        calc
          _ ≤ ‖Q.ωClean m (Q.βPin (Q.cPhys C))‖ + ‖Q.ωClean m (Q.cPhys C)‖ := norm_sub_le _ _
          _ ≤ Q.obsNorm (Q.βPin (Q.cPhys C)) + Q.obsNorm (Q.cPhys C) :=
              add_le_add (Q.hωClean_bound _ _) (Q.hωClean_bound _ _)
          _ ≤ Q.obsNorm (Q.cPhys C) + Q.obsNorm (Q.cPhys C) :=
              add_le_add (Q.hBetaPin_bound _) (le_refl _)
          _ ≤ Q.slotNorm C + Q.slotNorm C := add_le_add (Q.hCPhys_bound _) (Q.hCPhys_bound _)
          _ = 2 * Q.slotNorm C := by ring
      have htriv_ind : ∀ C, ‖Q.ωClean m (Q.cPhys C) - Q.ωClean 0 (Q.cPhys C)‖ ≤ 2 * Q.slotNorm C := by
        intro C
        calc
          _ ≤ ‖Q.ωClean m (Q.cPhys C)‖ + ‖Q.ωClean 0 (Q.cPhys C)‖ := norm_sub_le _ _
          _ ≤ Q.obsNorm (Q.cPhys C) + Q.obsNorm (Q.cPhys C) :=
              add_le_add (Q.hωClean_bound _ _) (Q.hωClean_bound _ _)
          _ ≤ Q.slotNorm C + Q.slotNorm C := add_le_add (Q.hCPhys_bound _) (Q.hCPhys_bound _)
          _ = 2 * Q.slotNorm C := by ring
      have hP2 := dyadic_core_shell_sum_bound Q Q.hC_pin_nonneg Q.hC₀_ge hr hR'_pos hR_pos
        hR'_inv (by norm_num) h4Kr hA_nn hB_neut hB_supp hB0_norm hBν_norm
        (fun C t hC hs ht h4t => Q.hPinTransport m C x' t hC hs ht h4t) htriv_pin (hB_sums m).1
      have hP3 := dyadic_core_shell_sum_bound Q (le_of_lt hCm_pos) Q.hC₀_ge hr hR'_pos hR_pos
        hR'_inv (by norm_num) h4Kr hA_nn hB_neut hB_supp hB0_norm hBν_norm
        (fun C t hC hs ht h4t => hCm C x' t hC hs ht h4t) htriv_ind (hB_sums m).2
      rw [hsplit]
      have htri : ‖(Q.ωClean m (Q.βPin (Q.shiftComp (Q.cPhys A))) -
            Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A)))) +
          (Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A))) -
            Q.ωClean m (Q.magShift x (Q.cPhys A))) +
          (Q.ωClean m (Q.magShift x (Q.cPhys A)) -
            Q.ωClean 0 (Q.magShift x (Q.cPhys A)))‖ ≤
          ‖Q.ωClean m (Q.βPin (Q.shiftComp (Q.cPhys A))) -
            Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A)))‖ +
          ‖Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A))) -
            Q.ωClean m (Q.magShift x (Q.cPhys A))‖ +
          ‖Q.ωClean m (Q.magShift x (Q.cPhys A)) -
            Q.ωClean 0 (Q.magShift x (Q.cPhys A))‖ := by
        have ha := norm_add_le
          ((Q.ωClean m (Q.βPin (Q.shiftComp (Q.cPhys A))) -
            Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A)))) +
            (Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A))) -
              Q.ωClean m (Q.magShift x (Q.cPhys A))))
          (Q.ωClean m (Q.magShift x (Q.cPhys A)) - Q.ωClean 0 (Q.magShift x (Q.cPhys A)))
        have hb := norm_add_le
          (Q.ωClean m (Q.βPin (Q.shiftComp (Q.cPhys A))) -
            Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A))))
          (Q.ωClean m (Q.βPin (Q.magShift x (Q.cPhys A))) - Q.ωClean m (Q.magShift x (Q.cPhys A)))
        linarith
      have hsum_le : Q.C_sh + M_pin + M_ind ≤ Cnext := by
        dsimp [Cnext]; linarith [le_max_right M_triv (Q.C_sh + M_pin + M_ind)]
      have hfin : (Q.C_sh + M_pin + M_ind) * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 ≤
          Cnext * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le hA_nn) (by positivity))
          (sq_nonneg R)
      have hcomb : (Q.C_sh + M_pin + M_ind) * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 =
          Q.C_sh * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 +
          M_pin * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 +
          M_ind * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 := by ring
      exact le_trans htri (le_trans (add_le_add (add_le_add hP1 hP2) hP3) (by rw [← hcomb]; exact hfin))

private lemma disordered_slot_screening (Q : QuasiholeSystem) (k : ℕ)
    {Ck : ℝ} (hCk_pos : 0 < Ck)
    (hCk : ∀ A x r, Q.isNeutralSlot A → Q.suppInBall x r A →
      2 ≤ r → 4 * r ≤ dist2 x (0, 0) →
      ‖Q.ωClean k (Q.cPhys A) - Q.ωClean 0 (Q.cPhys A)‖ ≤
        Ck * Q.slotNorm A * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2) :
    ∃ Ck' : ℝ, 0 < Ck' ∧
      ∀ A x r s φ, Q.isNeutralSlot A → Q.suppInBall x r A →
        2 ≤ r → 4 * r ≤ dist2 x (0, 0) → |s| ≤ Q.lamStar →
        ‖Q.ωDis k s φ (Q.cPhys A) - Q.ωDis 0 s φ (Q.cPhys A)‖ ≤
          Ck' * Q.slotNorm A * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2 := by
  set M_triv : ℝ := 2 * (4 * Q.C₁_rad) ^ 2
  set M_main : ℝ := 1 * Ck * Q.C_core * Q.C₁_rad ^ 8 +
    2 * (1 * 256 * Ck * Q.C_shell + 1 * 2 * 16 * Q.C_shell)
  set Ck' : ℝ := max M_triv M_main + 1
  have hCk'_pos : 0 < Ck' := by
    have h1 : 0 ≤ M_triv := by dsimp [M_triv]; positivity
    dsimp [Ck']; linarith [le_max_left M_triv M_main]
  refine ⟨Ck', hCk'_pos, fun A x r s φ hA hsupp hr hR hs => ?_⟩
  set R : ℝ := dist2 x (0, 0)
  have hR_pos : 0 < R := by linarith
  have hA_nn : 0 ≤ Q.slotNorm A := Q.hSlotNorm_nonneg A
  have h1r_ge1 : 1 ≤ 1 + r := by linarith
  have hr2_le : r ^ 2 ≤ (1 + r) ^ 8 := by
    have h1 : r ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (1 + r) ^ 2 ≤ (1 + r) ^ 8 := by
      calc (1 + r) ^ 2 = (1 + r) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 + r) ^ 2 * (1 + r) ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1r_ge1) (sq_nonneg _)
      _ = (1 + r) ^ 8 := by ring
    exact le_trans h1 h2
  by_cases hsmall : R < 4 * Q.C₁_rad * r
  · have htriv : ‖Q.ωDis k s φ (Q.cPhys A) - Q.ωDis 0 s φ (Q.cPhys A)‖ ≤ 2 * Q.slotNorm A := by
      unfold QuasiholeSystem.ωDis
      calc
        _ ≤ ‖Q.ωClean k (Q.αInf s φ (Q.cPhys A))‖ + ‖Q.ωClean 0 (Q.αInf s φ (Q.cPhys A))‖ :=
            norm_sub_le _ _
        _ ≤ Q.obsNorm (Q.αInf s φ (Q.cPhys A)) + Q.obsNorm (Q.αInf s φ (Q.cPhys A)) :=
            add_le_add (Q.hωClean_bound _ _) (Q.hωClean_bound _ _)
        _ ≤ Q.obsNorm (Q.cPhys A) + Q.obsNorm (Q.cPhys A) :=
            add_le_add (Q.hAlpha_bound s φ _ hs) (Q.hAlpha_bound s φ _ hs)
        _ ≤ Q.slotNorm A + Q.slotNorm A := add_le_add (Q.hCPhys_bound A) (Q.hCPhys_bound A)
        _ = 2 * Q.slotNorm A := by ring
    have hR2_le : R ^ 2 ≤ (4 * Q.C₁_rad) ^ 2 * (1 + r) ^ 8 := by
      have h1 : R ^ 2 ≤ (4 * Q.C₁_rad * r) ^ 2 := pow_le_pow_left₀ (le_of_lt hR_pos) (le_of_lt hsmall) 2
      rw [mul_pow] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hr2_le (sq_nonneg _))
    have hle_M : 2 * Q.slotNorm A ≤ M_triv * Q.slotNorm A * (1 + r) ^ 8 / R ^ 2 := by
      rw [le_div_iff₀ (pow_pos hR_pos 2)]
      dsimp [M_triv]
      calc
        2 * Q.slotNorm A * R ^ 2 ≤ 2 * Q.slotNorm A * ((4 * Q.C₁_rad) ^ 2 * (1 + r) ^ 8) :=
          mul_le_mul_of_nonneg_left hR2_le (by linarith)
        _ = 2 * (4 * Q.C₁_rad) ^ 2 * Q.slotNorm A * (1 + r) ^ 8 := by ring
    have hM_le : M_triv ≤ Ck' := by dsimp [Ck']; linarith [le_max_left M_triv M_main]
    exact le_trans (le_trans htriv hle_M) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hA_nn) (by positivity)) (sq_nonneg R))
  · push Not at hsmall
    obtain ⟨B, hB_neut, hB_supp, hB0_norm, hBν_norm, hB_sum⟩ :=
      Q.hAlphaDecomp s φ A x r hs hA hsupp hr hsmall
    have htriv_c : ∀ C, ‖Q.ωClean k (Q.cPhys C) - Q.ωClean 0 (Q.cPhys C)‖ ≤ 2 * Q.slotNorm C := by
      intro C
      calc
        _ ≤ ‖Q.ωClean k (Q.cPhys C)‖ + ‖Q.ωClean 0 (Q.cPhys C)‖ := norm_sub_le _ _
        _ ≤ Q.obsNorm (Q.cPhys C) + Q.obsNorm (Q.cPhys C) :=
            add_le_add (Q.hωClean_bound _ _) (Q.hωClean_bound _ _)
        _ ≤ Q.slotNorm C + Q.slotNorm C := add_le_add (Q.hCPhys_bound _) (Q.hCPhys_bound _)
        _ = 2 * Q.slotNorm C := by ring
    have hbd := dyadic_core_shell_sum_bound Q (le_of_lt hCk_pos) Q.hC₁_rad_ge hr hR_pos hR_pos
      (le_refl _) zero_le_one (by linarith) hA_nn hB_neut hB_supp hB0_norm hBν_norm
      (fun C t hC hs' ht h4t => hCk C x t hC hs' ht h4t) htriv_c (hB_sum k)
    have hM_le : M_main ≤ Ck' := by dsimp [Ck']; linarith [le_max_right M_triv M_main]
    unfold QuasiholeSystem.ωDis
    exact le_trans hbd (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hA_nn) (by positivity)) (sq_nonneg R))

private lemma rloc_screening_from_slot (Q : QuasiholeSystem) {M : ℝ} (hM_pos : 0 < M)
    (f : Q.Obs → ℂ)
    (hslot : ∀ A x r, Q.isNeutralSlot A → Q.suppInBall x r A →
      2 ≤ r → 4 * r ≤ dist2 x (0, 0) →
      ‖f (Q.cPhys A)‖ ≤ M * Q.slotNorm A * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2)
    (htriv : ∀ A, ‖f (Q.cPhys A)‖ ≤ 2 * Q.slotNorm A)
    (O : Q.Obs) (x : ℝ × ℝ) (hR : 8 ≤ dist2 x (0, 0))
    (hdecomp : ∃ B : ℕ → Q.SlotObs,
      (∀ ν, Q.isNeutralSlot (B ν)) ∧
      (∀ ν, Q.suppInBall x ((2 : ℝ) ^ (ν + 1)) (B ν)) ∧
      (∀ ν, Q.slotNorm (B ν) ≤ Q.C_rloc * Q.rlocNorm12 x O * (2 : ℝ) ^ (-(12 * (ν : ℝ)))) ∧
      HasSum (fun ν => f (Q.cPhys (B ν))) (f O)) :
    ‖f O‖ ≤ (2 * ((65536 * M + 128) * Q.C_rloc) + 1) * Q.rlocNorm12 x O / (dist2 x (0, 0)) ^ 2 := by
  set C0 : ℝ := (65536 * M + 128) * Q.C_rloc
  set M' : ℝ := 2 * C0 + 1
  obtain ⟨B, hB_neut, hB_supp, hB_norm, hB_sum⟩ := hdecomp
  set R : ℝ := dist2 x (0, 0)
  have hR_pos : 0 < R := by linarith
  have hO_nn : 0 ≤ Q.rlocNorm12 x O := Q.hRloc12_nonneg x O
  have hsum_g : HasSum (fun ν : ℕ => C0 * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν)
      (C0 * Q.rlocNorm12 x O / R ^ 2 * (16 / 15)) :=
    hasSum_geom_inv16.mul_left _
  have hle : ∀ ν : ℕ, ‖f (Q.cPhys (B ν))‖ ≤ C0 * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
    intro ν
    set t : ℝ := (2 : ℝ) ^ (ν + 1)
    have ht_ge2 : 2 ≤ t := by
      dsimp [t]; rw [pow_succ]; have : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num); linarith
    have hpow12 : (2 : ℝ) ^ (-(12 * (ν : ℝ))) = ((2 : ℝ) ^ (12 * ν))⁻¹ := by
      have h1 : -(12 * (ν : ℝ)) = ((-(12 * ν : ℕ) : ℤ) : ℝ) := by push_cast; ring
      rw [h1, Real.rpow_intCast, zpow_neg]
      norm_cast
    have hpow4 : ((2 : ℝ) ^ (4 * ν))⁻¹ = (1 / 16 : ℝ) ^ ν := by
      rw [pow_mul, one_div, inv_pow]; norm_num
    by_cases h4t : 4 * t ≤ R
    · have hs := hslot (B ν) x t (hB_neut ν) (hB_supp ν) ht_ge2 h4t
      have h1t8 : (1 + t) ^ 8 ≤ 65536 * (2 : ℝ) ^ (8 * ν) := by
        have h1 : 1 + t ≤ 2 * t := by linarith
        have h2 : (2 * t) ^ 8 = 65536 * (2 : ℝ) ^ (8 * ν) := by
          dsimp [t]
          calc
            (2 * (2 : ℝ) ^ (ν + 1)) ^ 8 = (2 : ℝ) ^ 8 * ((2 : ℝ) ^ ν * 2) ^ 8 := by
              rw [mul_pow, pow_succ (2 : ℝ) ν]
            _ = (2 : ℝ) ^ 8 * ((2 : ℝ) ^ (8 * ν) * (2 : ℝ) ^ 8) := by
              rw [mul_pow, ← pow_mul, mul_comm ν 8]
            _ = 65536 * (2 : ℝ) ^ (8 * ν) := by ring
        rw [← h2]; exact pow_le_pow_left₀ (by linarith) h1 8
      have hcomb : (2 : ℝ) ^ (-(12 * (ν : ℝ))) * (65536 * (2 : ℝ) ^ (8 * ν)) =
          65536 * (1 / 16 : ℝ) ^ ν := by
        rw [hpow12, ← hpow4]
        have h12 : (2 : ℝ) ^ (12 * ν) = (2 : ℝ) ^ (8 * ν) * (2 : ℝ) ^ (4 * ν) := by
          rw [← pow_add]; congr 1; omega
        rw [h12]
        have hne1 : (2 : ℝ) ^ (8 * ν) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ (4 * ν) ≠ 0 := by positivity
        field_simp [hne1, hne2]
      calc
        ‖f (Q.cPhys (B ν))‖ ≤ M * Q.slotNorm (B ν) * (1 + t) ^ 8 / R ^ 2 := hs
        _ ≤ M * (Q.C_rloc * Q.rlocNorm12 x O * (2 : ℝ) ^ (-(12 * (ν : ℝ)))) *
              (65536 * (2 : ℝ) ^ (8 * ν)) / R ^ 2 := by
            apply div_le_div_of_nonneg_right _ (sq_nonneg R)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hB_norm ν) (le_of_lt hM_pos))
              h1t8 (by positivity) (mul_nonneg (le_of_lt hM_pos)
                (mul_nonneg (mul_nonneg Q.hC_rloc_nonneg hO_nn) (Real.rpow_nonneg (by norm_num) _)))
        _ = (65536 * M * Q.C_rloc) * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
            have heq : M * (Q.C_rloc * Q.rlocNorm12 x O * (2 : ℝ) ^ (-(12 * (ν : ℝ)))) *
                (65536 * (2 : ℝ) ^ (8 * ν)) =
                M * Q.C_rloc * Q.rlocNorm12 x O *
                  ((2 : ℝ) ^ (-(12 * (ν : ℝ))) * (65536 * (2 : ℝ) ^ (8 * ν))) := by ring
            rw [heq, hcomb]; ring
        _ ≤ C0 * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
            dsimp [C0]
            have hnn : 0 ≤ 128 * Q.C_rloc * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
              have := Q.hC_rloc_nonneg; positivity
            linarith [show (65536 * M + 128) * Q.C_rloc * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν =
              65536 * M * Q.C_rloc * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν +
              128 * Q.C_rloc * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν by ring]
    · push Not at h4t
      have ht_R : R ^ 2 ≤ 64 * (2 : ℝ) ^ (2 * ν) := by
        have h1 : R ≤ 8 * (2 : ℝ) ^ ν := by dsimp [t] at h4t; rw [pow_succ] at h4t; linarith
        have h2 := pow_le_pow_left₀ (le_of_lt hR_pos) h1 2
        rw [mul_pow, ← pow_mul, mul_comm ν 2] at h2
        linarith [show (8 : ℝ) ^ 2 = 64 by norm_num]
      have hpow_bd : (2 : ℝ) ^ (-(12 * (ν : ℝ))) ≤ (64 / R ^ 2) * (1 / 16 : ℝ) ^ ν := by
        rw [hpow12, ← hpow4]
        have h12 : (2 : ℝ) ^ (12 * ν) = (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (6 * ν) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hge : (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (4 * ν) ≤ (2 : ℝ) ^ (12 * ν) := by
          rw [h12]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * ν) := one_le_pow₀ (by norm_num)
          have hm := mul_le_mul_of_nonneg_left h1
            (show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (4 * ν) by positivity)
          linarith
        have hinv1 : ((2 : ℝ) ^ (12 * ν))⁻¹ ≤ ((2 : ℝ) ^ (2 * ν))⁻¹ * ((2 : ℝ) ^ (4 * ν))⁻¹ := by
          rw [← mul_inv]
          exact inv_anti₀ (by positivity) hge
        have hinv2 : ((2 : ℝ) ^ (2 * ν))⁻¹ ≤ 64 / R ^ 2 := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (pow_pos hR_pos 2)]
          linarith
        exact le_trans hinv1 (mul_le_mul_of_nonneg_right hinv2 (by positivity))
      calc
        ‖f (Q.cPhys (B ν))‖ ≤ 2 * Q.slotNorm (B ν) := htriv (B ν)
        _ ≤ 2 * (Q.C_rloc * Q.rlocNorm12 x O * (2 : ℝ) ^ (-(12 * (ν : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hB_norm ν) (by norm_num)
        _ ≤ 2 * (Q.C_rloc * Q.rlocNorm12 x O * ((64 / R ^ 2) * (1 / 16 : ℝ) ^ ν)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hpow_bd (mul_nonneg Q.hC_rloc_nonneg hO_nn)
        _ = 128 * Q.C_rloc * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν := by ring
        _ ≤ C0 * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
            dsimp [C0]
            have hnn : 0 ≤ 65536 * M * Q.C_rloc * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν := by
              have := Q.hC_rloc_nonneg; positivity
            linarith [show (65536 * M + 128) * Q.C_rloc * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν =
              65536 * M * Q.C_rloc * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν +
              128 * Q.C_rloc * Q.rlocNorm12 x O / R ^ 2 * (1 / 16 : ℝ) ^ ν by ring]
  have hbd := hasSum_norm_bound hB_sum hsum_g hle
  have hC0_nn : 0 ≤ C0 * Q.rlocNorm12 x O / R ^ 2 := by
    have h0 : 0 ≤ C0 := mul_nonneg (by positivity) Q.hC_rloc_nonneg
    positivity
  have hstep1 : C0 * Q.rlocNorm12 x O / R ^ 2 * (16 / 15) ≤ 2 * C0 * Q.rlocNorm12 x O / R ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (by norm_num : (16 / 15 : ℝ) ≤ 2) hC0_nn
    linarith [show C0 * Q.rlocNorm12 x O / R ^ 2 * 2 = 2 * C0 * Q.rlocNorm12 x O / R ^ 2 by ring]
  have hstep2 : 2 * C0 * Q.rlocNorm12 x O / R ^ 2 ≤ M' * Q.rlocNorm12 x O / R ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg R)
    dsimp [M']; linarith
  exact le_trans hbd (le_trans hstep1 hstep2)

/-! ## Part 2: Concrete Non-Vacuity Witness for `QuasiholeSystem` -/

private noncomputable def quasiholeWitness : QuasiholeSystem where
  SlotObs := Unit
  Obs := Option (ℕ × ℝ)
  Disorder := Unit
  lamStar := 1 / 2
  hlamStar_pos := by norm_num
  hlamStar_le := by norm_num
  slotNorm := fun _ => 0
  obsNorm := fun o => match o with | none => 0 | some (_, R) => max 0 R
  isNeutralSlot := fun _ => True
  isNeutralObs := fun o => o = none
  suppInBall := fun _ _ _ => True
  cPhys := fun _ => none
  rlocNorm12 := fun _ _ => 0
  ωClean := fun m o => match o with
    | none => 0
    | some (j, R) =>
      if 4 * (((m + j : ℕ) : ℝ)) ≤ R then -((((m + j : ℕ) : ℝ) / 3 : ℝ) : ℂ) else 0
  αInf := fun _ _ o => o
  βPin := fun o => o
  shiftComp := fun o => match o with
    | none => none
    | some (j, R) => some (j + 1, R)
  magShift := fun _ o => o
  numDisk := fun R => some (0, R)
  numSmooth := fun R => some (0, R)
  hSlotNorm_nonneg := fun _ => le_refl 0
  hRloc12_nonneg := fun _ _ => le_refl 0
  hCPhys_bound := fun _ => le_refl 0
  hAlpha_bound := fun _ _ _ _ => le_refl _
  hBetaPin_bound := fun _ => le_refl _
  hωClean_bound := by
    intro m o
    cases o with
    | none => simp
    | some p =>
      rcases p with ⟨j, R⟩
      dsimp only
      split_ifs with h
      · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h1 : (((m + j : ℕ) : ℝ) / 3) ≤ R := by linarith
        exact le_trans h1 (le_max_right 0 R)
      · simp
  hω0_magInv := fun _ _ => rfl
  hPinStep := by
    intro m o
    cases o with
    | none => rfl
    | some p =>
      rcases p with ⟨j, R⟩
      have heq : m + 1 + j = m + (j + 1) := by omega
      simp [heq]
  C_pin := 0
  hC_pin_nonneg := le_refl 0
  hPinTransport := by intro _ _ _ _ _ _ _ _; simp
  C_sh := 0
  hC_sh_nonneg := le_refl 0
  hShiftToMag := by intro _ _ _ _ _ _ _ _; simp
  C₀ := 2
  hC₀_ge := le_refl 2
  C_core := 0
  hC_core_nonneg := le_refl 0
  C_shell := 0
  hC_shell_nonneg := le_refl 0
  hShiftDecomp := by
    intro _ x _ _ _ _ _
    refine ⟨x, fun _ => (), by linarith [Real.sqrt_nonneg ((x.1 - 0) ^ 2 + (x.2 - 0) ^ 2)],
      fun _ => trivial, fun _ => trivial, by simp, fun _ _ => by simp,
      fun _ => ⟨by simp, by simp⟩⟩
  C₁_rad := 2
  hC₁_rad_ge := le_refl 2
  hAlphaDecomp := by
    intro _ _ _ _ _ _ _ _ _ _
    refine ⟨fun _ => (), fun _ => trivial, fun _ => trivial, by simp, fun _ _ => by simp,
      fun _ => by simp⟩
  C_rloc := 0
  hC_rloc_nonneg := le_refl 0
  hRlocDecomp := by
    intro O _ hO _
    subst hO
    refine ⟨fun _ => (), fun _ => trivial, fun _ => trivial, fun _ => by simp,
      fun _ => by simp, fun _ _ _ _ => by simp⟩
  C_ann := 0
  hC_ann_nonneg := le_refl 0
  hAnnulus := by intro _ _ _ _ _ _; simp
  termI := fun _ _ => 0
  termII := fun _ _ => -(1 / 3 : ℂ)
  C_I := 0
  hC_I_nonneg := le_refl 0
  C_II := fun _ => 0
  hC_II_nonneg := fun _ => le_refl 0
  hSmoothStep := by
    intro r R hr hR
    have h1 : 4 * (r : ℝ) ≤ R := by linarith
    have h2 : 4 * ((r - 1 : ℕ) : ℝ) ≤ R := by
      have hle : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      linarith
    dsimp only
    simp only [add_zero, h1, h2, ↓reduceIte, zero_add]
    have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr, Nat.cast_one]
    rw [hsub]
    push_cast
    ring
  hTermIBound := by intro _ _ _ _; exact ⟨0, by simp⟩
  hTermIIBound := by intro _ _ _ _; simp
  C_dis := 0
  hC_dis_nonneg := le_refl 0
  C_in := 0
  hC_in_nonneg := le_refl 0
  hDisorderDiff := by intro _ _ _ _ _ _ _ _ _; simp

/-! ## Headline Theorem -/

/-- Theorem 1.3 (Propositions 5.3, 5.4, 5.5 and Remark 1.5):
(1) Quantitative `O(R^{-2})` local screening for clean and disordered `k`-quasihole states
on slot-supported and rapidly local neutral observables;
(2) Exact `O(R^{-1/2})` clean excess charge, `O(R^{-1})` disorder invariance, exact integrated
excess charge `ΔQ^{(k)}(λ, φ) = -k/3` (`-1/3` for `k = 1`), and finite-sphere `k = 3`
consistency check;
(3) Concrete non-vacuity witness for `QuasiholeSystem`. -/
theorem thm3_quasihole_screening_and_fractional_charge :
    (∀ (Q : QuasiholeSystem) (k : ℕ), 1 ≤ k →
      (∃ Ck Ck' Ck'' Ck''' : ℝ, 0 < Ck ∧ 0 < Ck' ∧ 0 < Ck'' ∧ 0 < Ck''' ∧
        (∀ A x r, Q.isNeutralSlot A → Q.suppInBall x r A → Q.slotNorm A ≤ 1 →
          2 ≤ r → 4 * r ≤ dist2 x (0, 0) →
          ‖Q.ωClean k (Q.cPhys A) - Q.ωClean 0 (Q.cPhys A)‖ ≤
            Ck * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2 ∧
          ∀ s φ, |s| ≤ Q.lamStar →
            ‖Q.ωDis k s φ (Q.cPhys A) - Q.ωDis 0 s φ (Q.cPhys A)‖ ≤
              Ck' * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2) ∧
        (∀ O x, Q.isNeutralObs O → 8 ≤ dist2 x (0, 0) →
          ‖Q.ωClean k O - Q.ωClean 0 O‖ ≤ Ck'' * Q.rlocNorm12 x O / (dist2 x (0, 0)) ^ 2 ∧
          ∀ s φ, |s| ≤ Q.lamStar →
            ‖Q.ωDis k s φ O - Q.ωDis 0 s φ O‖ ≤
              Ck''' * Q.rlocNorm12 x O / (dist2 x (0, 0)) ^ 2)) ∧
      (∃ Cq Cq' Cdis : ℝ, 0 < Cq ∧ 0 < Cq' ∧ 0 < Cdis ∧
        (∀ R : ℝ, 4 * ((k : ℝ) + 1) ≤ R →
          ‖Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R) + ((k : ℝ) / 3 : ℂ)‖ ≤
            Cq / R ^ (1 / 2 : ℝ)) ∧
        (∀ s φ, |s| ≤ Q.lamStar →
          (∀ R : ℝ, 2 ≤ R →
            ‖(Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R)) -
              (Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R))‖ ≤
              Cdis / R) ∧
          (∀ R : ℝ, 4 * ((k : ℝ) + 1) ≤ R →
            ‖Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R) + ((k : ℝ) / 3 : ℂ)‖ ≤
              Cq' / R ^ (1 / 2 : ℝ)) ∧
          Filter.Tendsto
            (fun R : ℝ => Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R))
            Filter.atTop (nhds (-((k : ℝ) / 3 : ℂ)))))) ∧
    (∀ (Q : QuasiholeSystem) (s : ℝ) (φ : Q.Disorder), |s| ≤ Q.lamStar →
      Filter.Tendsto
        (fun R : ℝ => Q.ωDis 1 s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R))
        Filter.atTop (nhds (-(1 / 3 : ℂ)))) ∧
    (∀ N : ℕ, 2 ≤ N → 3 * (N - 1) + 3 = 3 * N ∧ ((N : ℤ) - ((N + 1 : ℕ) : ℤ) = -1)) ∧
    Nonempty QuasiholeSystem := by
  have hmain : ∀ (Q : QuasiholeSystem) (k : ℕ), 1 ≤ k →
      (∃ Ck Ck' Ck'' Ck''' : ℝ, 0 < Ck ∧ 0 < Ck' ∧ 0 < Ck'' ∧ 0 < Ck''' ∧
        (∀ A x r, Q.isNeutralSlot A → Q.suppInBall x r A → Q.slotNorm A ≤ 1 →
          2 ≤ r → 4 * r ≤ dist2 x (0, 0) →
          ‖Q.ωClean k (Q.cPhys A) - Q.ωClean 0 (Q.cPhys A)‖ ≤
            Ck * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2 ∧
          ∀ s φ, |s| ≤ Q.lamStar →
            ‖Q.ωDis k s φ (Q.cPhys A) - Q.ωDis 0 s φ (Q.cPhys A)‖ ≤
              Ck' * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2) ∧
        (∀ O x, Q.isNeutralObs O → 8 ≤ dist2 x (0, 0) →
          ‖Q.ωClean k O - Q.ωClean 0 O‖ ≤ Ck'' * Q.rlocNorm12 x O / (dist2 x (0, 0)) ^ 2 ∧
          ∀ s φ, |s| ≤ Q.lamStar →
            ‖Q.ωDis k s φ O - Q.ωDis 0 s φ O‖ ≤
              Ck''' * Q.rlocNorm12 x O / (dist2 x (0, 0)) ^ 2)) ∧
      (∃ Cq Cq' Cdis : ℝ, 0 < Cq ∧ 0 < Cq' ∧ 0 < Cdis ∧
        (∀ R : ℝ, 4 * ((k : ℝ) + 1) ≤ R →
          ‖Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R) + ((k : ℝ) / 3 : ℂ)‖ ≤
            Cq / R ^ (1 / 2 : ℝ)) ∧
        (∀ s φ, |s| ≤ Q.lamStar →
          (∀ R : ℝ, 2 ≤ R →
            ‖(Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R)) -
              (Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R))‖ ≤
              Cdis / R) ∧
          (∀ R : ℝ, 4 * ((k : ℝ) + 1) ≤ R →
            ‖Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R) + ((k : ℝ) / 3 : ℂ)‖ ≤
              Cq' / R ^ (1 / 2 : ℝ)) ∧
          Filter.Tendsto
            (fun R : ℝ => Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R))
            Filter.atTop (nhds (-((k : ℝ) / 3 : ℂ))))) := by
    intro Q k hk
    obtain ⟨Ck, hCk_pos, hCk_full⟩ := clean_slot_screening Q k
    obtain ⟨Ck', hCk'_pos, hCk'_full⟩ := disordered_slot_screening Q k hCk_pos hCk_full
    have hCk_unit : ∀ A x r, Q.isNeutralSlot A → Q.suppInBall x r A → Q.slotNorm A ≤ 1 →
        2 ≤ r → 4 * r ≤ dist2 x (0, 0) →
        ‖Q.ωClean k (Q.cPhys A) - Q.ωClean 0 (Q.cPhys A)‖ ≤
          Ck * (1 + r) ^ 8 / (dist2 x (0, 0)) ^ 2 := by
      intro A x r hA hsupp hA1 hr hR
      have h := hCk_full A x r hA hsupp hr hR
      refine le_trans h (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      have h1 : Ck * Q.slotNorm A ≤ Ck := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have htriv_clean : ∀ A, ‖Q.ωClean k (Q.cPhys A) - Q.ωClean 0 (Q.cPhys A)‖ ≤ 2 * Q.slotNorm A := by
      intro A
      calc
        _ ≤ ‖Q.ωClean k (Q.cPhys A)‖ + ‖Q.ωClean 0 (Q.cPhys A)‖ := norm_sub_le _ _
        _ ≤ Q.obsNorm (Q.cPhys A) + Q.obsNorm (Q.cPhys A) :=
            add_le_add (Q.hωClean_bound _ _) (Q.hωClean_bound _ _)
        _ ≤ Q.slotNorm A + Q.slotNorm A := add_le_add (Q.hCPhys_bound A) (Q.hCPhys_bound A)
        _ = 2 * Q.slotNorm A := by ring
    set Ck'' : ℝ := 2 * ((65536 * Ck + 128) * Q.C_rloc) + 1
    have hCk''_pos : 0 < Ck'' := by
      have h0 : 0 ≤ (65536 * Ck + 128) * Q.C_rloc := mul_nonneg (by positivity) Q.hC_rloc_nonneg
      dsimp [Ck'']; linarith
    set Ck''' : ℝ := 2 * ((65536 * Ck' + 128) * Q.C_rloc) + 1
    have hCk'''_pos : 0 < Ck''' := by
      have h0 : 0 ≤ (65536 * Ck' + 128) * Q.C_rloc := mul_nonneg (by positivity) Q.hC_rloc_nonneg
      dsimp [Ck''']; linarith
    constructor
    · refine ⟨Ck, Ck', Ck'', Ck''', hCk_pos, hCk'_pos, hCk''_pos, hCk'''_pos, ?_, ?_⟩
      · intro A x r hA hsupp hA1 hr hR
        refine ⟨hCk_unit A x r hA hsupp hA1 hr hR, fun s φ hs => ?_⟩
        have h := hCk'_full A x r s φ hA hsupp hr hR hs
        refine le_trans h (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
        have h1 : Ck' * Q.slotNorm A ≤ Ck' := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      · intro O x hO hR
        obtain ⟨B, hB_neut, hB_supp, hB_norm, hB_clean, hB_dis⟩ := Q.hRlocDecomp O x hO hR
        refine ⟨rloc_screening_from_slot Q hCk_pos
            (fun O' => Q.ωClean k O' - Q.ωClean 0 O') hCk_full htriv_clean O x hR
            ⟨B, hB_neut, hB_supp, hB_norm, hB_clean k⟩, fun s φ hs => ?_⟩
        have htriv_dis : ∀ A, ‖Q.ωDis k s φ (Q.cPhys A) - Q.ωDis 0 s φ (Q.cPhys A)‖ ≤ 2 * Q.slotNorm A := by
          intro A
          unfold QuasiholeSystem.ωDis
          calc
            _ ≤ ‖Q.ωClean k (Q.αInf s φ (Q.cPhys A))‖ + ‖Q.ωClean 0 (Q.αInf s φ (Q.cPhys A))‖ :=
                norm_sub_le _ _
            _ ≤ Q.obsNorm (Q.αInf s φ (Q.cPhys A)) + Q.obsNorm (Q.αInf s φ (Q.cPhys A)) :=
                add_le_add (Q.hωClean_bound _ _) (Q.hωClean_bound _ _)
            _ ≤ Q.obsNorm (Q.cPhys A) + Q.obsNorm (Q.cPhys A) :=
                add_le_add (Q.hAlpha_bound s φ _ hs) (Q.hAlpha_bound s φ _ hs)
            _ ≤ Q.slotNorm A + Q.slotNorm A := add_le_add (Q.hCPhys_bound A) (Q.hCPhys_bound A)
            _ = 2 * Q.slotNorm A := by ring
        exact rloc_screening_from_slot Q hCk'_pos
          (fun O' => Q.ωDis k s φ O' - Q.ωDis 0 s φ O')
          (fun A y t hA hs' ht hRt => hCk'_full A y t s φ hA hs' ht hRt hs)
          htriv_dis O x hR ⟨B, hB_neut, hB_supp, hB_norm, hB_dis k s φ hs⟩
    · have hrad_int := sec5_gamma_cutoff_and_charge_integrals.2.2.1
      have hpol_int := sec5_gamma_cutoff_and_charge_integrals.2.2.2
      set S_II : ℝ := ∑ r ∈ Finset.Icc 1 k, Q.C_II r
      have hS_II_nn : 0 ≤ S_II := Finset.sum_nonneg (fun r _ => Q.hC_II_nonneg r)
      set Cq : ℝ := Q.C_ann * Ck + 12 * (k : ℝ) * Q.C_I + S_II + 1
      set Cdis : ℝ := Q.C_dis * Ck * (8 * Real.pi / 11) + Q.C_in + 1
      set Cq' : ℝ := Cq + Cdis
      have hCq_pos : 0 < Cq := by
        have h1 : 0 ≤ Q.C_ann * Ck := mul_nonneg Q.hC_ann_nonneg (le_of_lt hCk_pos)
        have h2 : 0 ≤ 12 * (k : ℝ) * Q.C_I := mul_nonneg (by positivity) Q.hC_I_nonneg
        dsimp [Cq]; linarith
      have hCdis_pos : 0 < Cdis := by
        have h1 : 0 ≤ Q.C_dis * Ck * (8 * Real.pi / 11) :=
          mul_nonneg (mul_nonneg Q.hC_dis_nonneg (le_of_lt hCk_pos)) (by positivity)
        have h2 : 0 ≤ Q.C_in := Q.hC_in_nonneg
        dsimp [Cdis]; linarith
      have hCq'_pos : 0 < Cq' := by dsimp [Cq']; linarith
      have hclean_q : ∀ R : ℝ, 4 * ((k : ℝ) + 1) ≤ R →
          ‖Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R) + ((k : ℝ) / 3 : ℂ)‖ ≤
            Cq / R ^ (1 / 2 : ℝ) := by
        intro R hR
        have hR_ge8 : 8 ≤ R := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hR_pos : 0 < R := by linarith
        have hR12_pos : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
        have hR12_le_R32 : R ^ (1 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hR12_le_R2 : R ^ (1 / 2 : ℝ) ≤ R ^ 2 := by
          have h1 : R ^ (1 / 2 : ℝ) ≤ R ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          simpa using h1
        have hann := Q.hAnnulus k Ck (le_of_lt hCk_pos) hCk_unit R hR
        have htele : Q.ωClean k (Q.numSmooth R) - Q.ωClean 0 (Q.numSmooth R) + ((k : ℝ) / 3 : ℂ) =
            ∑ r ∈ Finset.Icc 1 k, (Q.termI r R + (Q.termII r R + (1 / 3 : ℂ))) := by
          have h1 := sum_Icc_telescope (fun m => Q.ωClean m (Q.numSmooth R)) k
          have hstep : ∑ r ∈ Finset.Icc 1 k, (Q.ωClean r (Q.numSmooth R) - Q.ωClean (r - 1) (Q.numSmooth R)) =
              ∑ r ∈ Finset.Icc 1 k, (Q.termI r R + Q.termII r R) := by
            apply Finset.sum_congr rfl
            intro r hr
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
            have hrR : 4 * ((r : ℝ) + 1) ≤ R := by
              have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
              linarith
            exact Q.hSmoothStep r R hr1 hrR
          have hconst : ∑ _r ∈ Finset.Icc 1 k, (1 / 3 : ℂ) = ((k : ℝ) / 3 : ℂ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            push_cast
            ring
          rw [h1, hstep, ← hconst, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro r _; ring
        have hsmooth_bd : ‖Q.ωClean k (Q.numSmooth R) - Q.ωClean 0 (Q.numSmooth R) + ((k : ℝ) / 3 : ℂ)‖ ≤
            (12 * (k : ℝ) * Q.C_I + S_II) / R ^ (1 / 2 : ℝ) := by
          rw [htele]
          calc
            ‖∑ r ∈ Finset.Icc 1 k, (Q.termI r R + (Q.termII r R + (1 / 3 : ℂ)))‖
              ≤ ∑ r ∈ Finset.Icc 1 k, ‖Q.termI r R + (Q.termII r R + (1 / 3 : ℂ))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ r ∈ Finset.Icc 1 k, ((12 * Q.C_I + Q.C_II r) / R ^ (1 / 2 : ℝ)) := by
                apply Finset.sum_le_sum
                intro r hr
                have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
                have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
                have hrR : 4 * ((r : ℝ) + 1) ≤ R := by
                  have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
                  linarith
                obtain ⟨q, hq⟩ := Q.hTermIBound r R hr1 hrR
                have hI : ‖Q.termI r R‖ ≤ 12 * Q.C_I / R ^ (1 / 2 : ℝ) := by
                  have h1 := le_trans hq (mul_le_mul_of_nonneg_left (hrad_int R q (by linarith)) Q.hC_I_nonneg)
                  have h2 : 12 / R ^ (3 / 2 : ℝ) ≤ 12 / R ^ (1 / 2 : ℝ) :=
                    div_le_div_of_nonneg_left (by norm_num) hR12_pos hR12_le_R32
                  have h3 := le_trans h1 (mul_le_mul_of_nonneg_left h2 Q.hC_I_nonneg)
                  linarith [show Q.C_I * (12 / R ^ (1 / 2 : ℝ)) = 12 * Q.C_I / R ^ (1 / 2 : ℝ) by ring]
                have hII : ‖Q.termII r R + (1 / 3 : ℂ)‖ ≤ Q.C_II r / R ^ (1 / 2 : ℝ) := by
                  have h1 := Q.hTermIIBound r R hr1 hrR
                  exact le_trans h1 (div_le_div_of_nonneg_left (Q.hC_II_nonneg r) hR12_pos hR12_le_R2)
                have htri := norm_add_le (Q.termI r R) (Q.termII r R + (1 / 3 : ℂ))
                linarith [show 12 * Q.C_I / R ^ (1 / 2 : ℝ) + Q.C_II r / R ^ (1 / 2 : ℝ) =
                  (12 * Q.C_I + Q.C_II r) / R ^ (1 / 2 : ℝ) by ring]
            _ = (12 * (k : ℝ) * Q.C_I + S_II) / R ^ (1 / 2 : ℝ) := by
                rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
                  Nat.add_sub_cancel, nsmul_eq_mul]
                dsimp [S_II]; ring
        have hsplit : Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R) + ((k : ℝ) / 3 : ℂ) =
            ((Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R)) -
              (Q.ωClean k (Q.numSmooth R) - Q.ωClean 0 (Q.numSmooth R))) +
            (Q.ωClean k (Q.numSmooth R) - Q.ωClean 0 (Q.numSmooth R) + ((k : ℝ) / 3 : ℂ)) := by ring
        rw [hsplit]
        have htri := norm_add_le
          ((Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R)) -
            (Q.ωClean k (Q.numSmooth R) - Q.ωClean 0 (Q.numSmooth R)))
          (Q.ωClean k (Q.numSmooth R) - Q.ωClean 0 (Q.numSmooth R) + ((k : ℝ) / 3 : ℂ))
        have h1_nn : 0 ≤ 1 / R ^ (1 / 2 : ℝ) := by positivity
        linarith [show Cq / R ^ (1 / 2 : ℝ) =
          Q.C_ann * Ck / R ^ (1 / 2 : ℝ) + (12 * (k : ℝ) * Q.C_I + S_II) / R ^ (1 / 2 : ℝ) +
            1 / R ^ (1 / 2 : ℝ) by dsimp [Cq]; ring]
      refine ⟨Cq, Cq', Cdis, hCq_pos, hCq'_pos, hCdis_pos, hclean_q, fun s φ hs => ?_⟩
      have hdis_bd : ∀ R : ℝ, 2 ≤ R →
          ‖(Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R)) -
            (Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R))‖ ≤ Cdis / R := by
        intro R hR
        have hR_pos : 0 < R := by linarith
        have h1 := Q.hDisorderDiff k Ck (le_of_lt hCk_pos) hCk_unit s φ R hs hR
        have hpol := hpol_int R hR
        have hR_le_R10 : R ≤ R ^ 10 := by
          have h1' : R ^ 1 ≤ R ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
          simpa using h1'
        have h10 : Q.C_in / R ^ 10 ≤ Q.C_in / R :=
          div_le_div_of_nonneg_left Q.hC_in_nonneg hR_pos hR_le_R10
        have hmul := mul_le_mul_of_nonneg_left hpol (mul_nonneg Q.hC_dis_nonneg (le_of_lt hCk_pos))
        have hnn : 0 ≤ 1 / R := by positivity
        unfold QuasiholeSystem.ωDis
        linarith [show Cdis / R = Q.C_dis * Ck * (8 * Real.pi / (11 * R)) + Q.C_in / R + 1 / R by
          dsimp [Cdis]; ring]
      have hdis_q : ∀ R : ℝ, 4 * ((k : ℝ) + 1) ≤ R →
          ‖Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R) + ((k : ℝ) / 3 : ℂ)‖ ≤
            Cq' / R ^ (1 / 2 : ℝ) := by
        intro R hR
        have hR_ge2 : 2 ≤ R := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hR_pos : 0 < R := by linarith
        have hR12_pos : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
        have hR12_le_R : R ^ (1 / 2 : ℝ) ≤ R := by
          have h1 : R ^ (1 / 2 : ℝ) ≤ R ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          simpa using h1
        have hsplit : Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R) + ((k : ℝ) / 3 : ℂ) =
            ((Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R)) -
              (Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R))) +
            (Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R) + ((k : ℝ) / 3 : ℂ)) := by ring
        rw [hsplit]
        have htri := norm_add_le
          ((Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R)) -
            (Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R)))
          (Q.ωClean k (Q.numDisk R) - Q.ωClean 0 (Q.numDisk R) + ((k : ℝ) / 3 : ℂ))
        have hd1 := hdis_bd R hR_ge2
        have hd2 := div_le_div_of_nonneg_left (le_of_lt hCdis_pos) hR12_pos hR12_le_R
        have hc1 := hclean_q R hR
        linarith [show Cq' / R ^ (1 / 2 : ℝ) = Cq / R ^ (1 / 2 : ℝ) + Cdis / R ^ (1 / 2 : ℝ) by
          dsimp [Cq']; ring]
      have htend : Filter.Tendsto
          (fun R : ℝ => Q.ωDis k s φ (Q.numDisk R) - Q.ωDis 0 s φ (Q.numDisk R))
          Filter.atTop (nhds (-((k : ℝ) / 3 : ℂ))) := by
        have hlim0 : Filter.Tendsto (fun R : ℝ => Cq' / R ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
        rw [Metric.tendsto_atTop] at hlim0 ⊢
        intro ε hε
        obtain ⟨M, hM⟩ := hlim0 ε hε
        refine ⟨max M (4 * ((k : ℝ) + 1)), fun R hR => ?_⟩
        have hRM : M ≤ R := le_trans (le_max_left _ _) hR
        have hRk : 4 * ((k : ℝ) + 1) ≤ R := le_trans (le_max_right _ _) hR
        have hR_pos : 0 < R := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hbd := hdis_q R hRk
        have hMb := hM R hRM
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hMb
        rw [dist_eq_norm, sub_neg_eq_add]
        exact lt_of_le_of_lt hbd hMb
      exact ⟨hdis_bd, hdis_q, htend⟩
  refine ⟨hmain, ?_, ?_, ⟨quasiholeWitness⟩⟩
  · intro Q s φ hs
    obtain ⟨_, _, _, _, _, _, _, hdis⟩ := (hmain Q 1 (le_refl 1)).2
    simpa using (hdis s φ hs).2.2
  · intro N hN
    refine ⟨by omega, ?_⟩
    push_cast; ring

end LaughlinFQHE
