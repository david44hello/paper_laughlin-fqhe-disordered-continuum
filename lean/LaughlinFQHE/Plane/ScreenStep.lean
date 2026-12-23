/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.LocalIntegral
public import LaughlinFQHE.Plane.CleanLimitRate
public import LaughlinFQHE.Plane.CompressionCompare
public import LaughlinFQHE.Plane.TranslationState
public import LaughlinFQHE.Plane.ShiftClose
public import LaughlinFQHE.Plane.TranslatedLocal
public import LaughlinFQHE.Defs.Model

/-!
# Screening: from `k` to `k + 1` quasiholes

`ω` is screened with respect to `ω₀` if the two states differ by at most `C K/|x|²` on the compression of every
neutral observable of the slots that is localized around `x ≠ 0` to the order eight with the constant `K`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology ENNReal
open MeasureTheory Filter Abstract

/-- Finds the dyadic level `n` with `2^(n+2) ≤ R < 2^(n+3)` for every `R ≥ 16`. -/
private lemma exists_dyadic_level {R : ℝ} (hR : 16 ≤ R) :
    ∃ n : ℕ, (2 : ℝ) ^ (n + 2) ≤ R ∧ R < (2 : ℝ) ^ (n + 3) := by
  classical
  have hex : ∃ k : ℕ, R < (2 : ℝ) ^ k := by
    refine ⟨⌊R⌋₊ + 1, (Nat.lt_floor_add_one R).trans ?_⟩
    have h : ⌊R⌋₊ + 1 < 2 ^ (⌊R⌋₊ + 1) := Nat.lt_two_pow_self
    exact_mod_cast h
  let k := Nat.find hex
  have hk : R < (2 : ℝ) ^ k := Nat.find_spec hex
  have hk5 : 5 ≤ k := by
    by_contra hlt
    have hle : k ≤ 4 := by omega
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    norm_num at hpow
    linarith
  refine ⟨k - 3, ?_, ?_⟩
  · have hsub : k - 3 + 2 = k - 1 := by omega
    rw [hsub]
    have hnot : ¬ R < (2 : ℝ) ^ (k - 1) := Nat.find_min hex (by omega)
    linarith
  · have hsub : k - 3 + 3 = k := by omega
    rw [hsub]
    exact hk

/-- Closed form for the finite geometric sum of powers of `1 / 2`. -/
private lemma sum_geom_half_eq (k : ℕ) :
    ∑ ν ∈ Finset.range k, (1 / 2 : ℝ) ^ ν = 2 - 2 * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Every finite geometric sum of powers of `1 / 2` is at most `2`. -/
private lemma sum_geom_half_le (k : ℕ) :
    ∑ ν ∈ Finset.range k, (1 / 2 : ℝ) ^ ν ≤ 2 := by
  rw [sum_geom_half_eq]
  have h : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  linarith

/-- Every finite sum of `(1 + 2^ν)^{-p}` for `p ≥ 1` is at most `2`. -/
private lemma sum_inv_one_add_two_pow_pow_le (k p : ℕ) (hp : 1 ≤ p) :
    ∑ ν ∈ Finset.range k, ((1 + (2 : ℝ) ^ ν) ^ p)⁻¹ ≤ 2 := by
  refine (Finset.sum_le_sum fun ν _ => ?_).trans (sum_geom_half_le k)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hle : (2 : ℝ) ^ ν ≤ (1 + (2 : ℝ) ^ ν) ^ p := by
    calc (2 : ℝ) ^ ν = ((2 : ℝ) ^ ν) ^ 1 := (pow_one _).symm
      _ ≤ ((2 : ℝ) ^ ν) ^ p := pow_le_pow_right₀ h2 hp
      _ ≤ (1 + (2 : ℝ) ^ ν) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
  have hinv : ((1 + (2 : ℝ) ^ ν) ^ p)⁻¹ ≤ ((2 : ℝ) ^ ν)⁻¹ := inv_anti₀ (by positivity) hle
  simpa [one_div, inv_pow] using hinv

/-- Converts the top dyadic tail `(1 + 2^n)^{-8}` into a `64 / R^2` bound when `R < 2^(n+3)`. -/
private lemma inv_one_add_two_pow_eight_le_sq {R : ℝ} {n : ℕ} (hR : 0 < R)
    (hRhi : R < (2 : ℝ) ^ (n + 3)) :
    ((1 + (2 : ℝ) ^ n) ^ 8)⁻¹ ≤ 64 / R ^ 2 := by
  have h1 : R ≤ 8 * (1 + (2 : ℝ) ^ n) := by
    have hpow : (2 : ℝ) ^ (n + 3) = 8 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num; ring
    linarith
  have h2 : R ^ 2 ≤ 64 * (1 + (2 : ℝ) ^ n) ^ 8 := by
    have hsq : R ^ 2 ≤ (8 * (1 + (2 : ℝ) ^ n)) ^ 2 := pow_le_pow_left₀ hR.le h1 2
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hpow : (1 + (2 : ℝ) ^ n) ^ 2 ≤ (1 + (2 : ℝ) ^ n) ^ 8 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  rw [le_div_iff₀ (sq_pos_of_pos hR)]
  have hpos : (0 : ℝ) < (1 + (2 : ℝ) ^ n) ^ 8 := by positivity
  rw [inv_mul_le_iff₀ hpos]
  linarith

/-- Closed form for the finite sum of powers of `2`. -/
private lemma sum_two_pow_range (k : ℕ) :
    ∑ ν ∈ Finset.range k, (2 : ℝ) ^ ν = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Dyadic levels up to `1 + ϱ` have total weight `(1 + 2^ν)` at most `4 * (1 + ϱ)`. -/
private lemma sum_dyadic_small_le (n : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    ∑ ν ∈ (Finset.range (n + 1)).filter (fun ν => (2 : ℝ) ^ ν ≤ 1 + ϱ),
      (1 + (2 : ℝ) ^ ν) ≤ 4 * (1 + ϱ) := by
  set S := (Finset.range (n + 1)).filter (fun ν => (2 : ℝ) ^ ν ≤ 1 + ϱ)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]; linarith
  · let m := S.max' hS
    have hm_le : (2 : ℝ) ^ m ≤ 1 + ϱ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hsub : S ⊆ Finset.range (m + 1) := fun ν hν =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S ν hν))
    calc ∑ ν ∈ S, (1 + (2 : ℝ) ^ ν)
        ≤ ∑ ν ∈ S, 2 * (2 : ℝ) ^ ν := Finset.sum_le_sum fun ν _ => by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          linarith
      _ = 2 * ∑ ν ∈ S, (2 : ℝ) ^ ν := (Finset.mul_sum ..).symm
      _ ≤ 2 * ∑ ν ∈ Finset.range (m + 1), (2 : ℝ) ^ ν :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ = 2 * ((2 : ℝ) ^ (m + 1) - 1) := by rw [sum_two_pow_range]
      _ ≤ 4 * (1 + ϱ) := by rw [pow_succ]; linarith

/-- Dyadic levels strictly above `1 + ϱ` contribute at most `2 * (1 + ϱ)^{-8}`. -/
private lemma sum_dyadic_large_le (n : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    ∑ ν ∈ (Finset.range (n + 1)).filter (fun ν => ¬ (2 : ℝ) ^ ν ≤ 1 + ϱ),
      ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ ≤ 2 * ((1 + ϱ) ^ 8)⁻¹ := by
  set S := (Finset.range (n + 1)).filter (fun ν => ¬ (2 : ℝ) ^ ν ≤ 1 + ϱ)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]; positivity
  · let m := S.min' hS
    have hm_gt : 1 + ϱ < (2 : ℝ) ^ m := by
      have h := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      linarith
    have hterm : ∀ ν ∈ S, ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ ≤
        ((1 + ϱ) ^ 8)⁻¹ * (1 / 2 : ℝ) ^ (ν - m) := by
      intro ν hν
      have hle : m ≤ ν := Finset.min'_le S ν hν
      have h2 : (2 : ℝ) ^ ν = (2 : ℝ) ^ m * (2 : ℝ) ^ (ν - m) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hpow1 : (1 + ϱ) ^ 8 ≤ ((2 : ℝ) ^ m) ^ 8 :=
        pow_le_pow_left₀ (by linarith) hm_gt.le 8
      have hpow2 : (2 : ℝ) ^ (ν - m) ≤ ((2 : ℝ) ^ (ν - m)) ^ 8 := by
        calc (2 : ℝ) ^ (ν - m) = ((2 : ℝ) ^ (ν - m)) ^ 1 := (pow_one _).symm
          _ ≤ ((2 : ℝ) ^ (ν - m)) ^ 8 :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num)
      have hprod : (1 + ϱ) ^ 8 * (2 : ℝ) ^ (ν - m) ≤ (1 + (2 : ℝ) ^ ν) ^ 8 := by
        calc (1 + ϱ) ^ 8 * (2 : ℝ) ^ (ν - m)
            ≤ ((2 : ℝ) ^ m) ^ 8 * ((2 : ℝ) ^ (ν - m)) ^ 8 :=
              mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ ν) ^ 8 := by rw [← mul_pow, ← h2]
          _ ≤ (1 + (2 : ℝ) ^ ν) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      calc ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹
          ≤ ((1 + ϱ) ^ 8 * (2 : ℝ) ^ (ν - m))⁻¹ := inv_anti₀ (by positivity) hprod
        _ = ((1 + ϱ) ^ 8)⁻¹ * (1 / 2 : ℝ) ^ (ν - m) := by
            rw [mul_inv_rev, mul_comm, one_div, inv_pow]
    have hinj : Set.InjOn (fun ν => ν - m) (S : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : m ≤ a := Finset.min'_le S a ha
      have hb' : m ≤ b := Finset.min'_le S b hb
      omega
    have hsub : S.image (fun ν => ν - m) ⊆ Finset.range (n + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨ν, hν, rfl⟩
      have hlt : ν < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hν).1
      exact Finset.mem_range.mpr (by omega)
    calc ∑ ν ∈ S, ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹
        ≤ ∑ ν ∈ S, ((1 + ϱ) ^ 8)⁻¹ * (1 / 2 : ℝ) ^ (ν - m) := Finset.sum_le_sum hterm
      _ = ((1 + ϱ) ^ 8)⁻¹ * ∑ ν ∈ S, (1 / 2 : ℝ) ^ (ν - m) := (Finset.mul_sum ..).symm
      _ = ((1 + ϱ) ^ 8)⁻¹ * ∑ k ∈ S.image (fun ν => ν - m), (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_image hinj]
      _ ≤ ((1 + ϱ) ^ 8)⁻¹ * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
      _ ≤ ((1 + ϱ) ^ 8)⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left (sum_geom_half_le (n + 1)) (by positivity)
      _ = 2 * ((1 + ϱ) ^ 8)⁻¹ := by ring

/-- Every slot in `B_r(x)` with `16 ≤ ‖x‖` and `4 r ≤ ‖x‖` has shell number at least `4`. -/
private lemma four_le_num_of_near_ball {x : ℂ} {y : Slot} {r : ℝ}
    (hR : 16 ≤ ‖x‖) (h4r : 4 * r ≤ ‖x‖) (hy : ‖y.center - x‖ ≤ r) : 4 ≤ y.num := by
  have hyc : 12 ≤ ‖y.center‖ := by
    have htri : ‖x‖ ≤ ‖y.center - x‖ + ‖y.center‖ := by
      calc ‖x‖ = ‖-(y.center - x) + y.center‖ := by ring_nf
        _ ≤ ‖-(y.center - x)‖ + ‖y.center‖ := norm_add_le _ _
        _ = ‖y.center - x‖ + ‖y.center‖ := by rw [norm_neg]
    linarith
  have hnorm : ‖y.center‖ = Real.sqrt (2 * ((y.num : ℝ) ^ 2 - 1)) := by
    rw [Slot.center_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    simp
  by_contra hlt
  have hle3 : (y.num : ℝ) ≤ 3 := by exact_mod_cast (by omega : y.num ≤ 3)
  have hsq : 2 * ((y.num : ℝ) ^ 2 - 1) ≤ 16 := by nlinarith
  have hsqrt : Real.sqrt (2 * ((y.num : ℝ) ^ 2 - 1)) ≤ 4 := by
    calc Real.sqrt (2 * ((y.num : ℝ) ^ 2 - 1)) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hsq
      _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- The window of a slot far from the origin vanishes at the zeroth orbital. -/
private lemma window_zero_of_near_ball {η : ℝ → ℝ} (hη : IsCutoff η) {x : ℂ} {y : Slot} {r : ℝ}
    (hR : 16 ≤ ‖x‖) (h4r : 4 * r ≤ ‖x‖) (hy : ‖y.center - x‖ ≤ r) : window η y.num 0 = 0 := by
  have hnum : (4 : ℝ) ≤ (y.num : ℝ) := by
    exact_mod_cast four_le_num_of_near_ball hR h4r hy
  refine window_eq_zero hη ?_
  have h1 : Real.sqrt (1 + ((0 : ℕ) : ℝ)) = 1 := by norm_num
  rw [h1, abs_of_nonpos (by linarith)]
  linarith

/-- Norm bounds on the translation vector `x / ‖x‖²` and phase `x / ‖x‖` when `16 ≤ ‖x‖`. -/
private lemma norm_trans_param {x : ℂ} (hR : 16 ≤ ‖x‖) :
    ‖x / ((‖x‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 ∧ ‖x / (‖x‖ : ℂ)‖ = 1 := by
  have hpos : 0 < ‖x‖ := by linarith
  constructor
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      div_le_one (sq_pos_of_pos hpos)]
    nlinarith
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

/-- A function vanishing outside a finite set has its infinite sum equal to the finite sum. -/
private lemma hasSum_of_supp_subset {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} {s₀ : Finset ℕ} (hf : ∀ b, b ∉ s₀ → f b = 0) :
    HasSum f (∑ b ∈ s₀, f b) := by
  refine tendsto_atTop_of_eventually_const (i₀ := s₀) fun s hs => ?_
  exact (Finset.sum_subset hs fun b _ hb => hf b hb).symm

/-- Multiplying a complex number by its conjugate yields its squared norm. -/
private lemma conj_mul_self_eq_norm_sq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have him : (conj z * z).im = 0 := by simp [Complex.mul_im]; ring
  have hre : 0 ≤ (conj z * z).re := by simp [Complex.mul_re]; nlinarith
  have h1 : conj z * z = ((conj z * z).re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have h2 : ‖conj z * z‖ = ‖z‖ ^ 2 := by rw [norm_mul, RCLike.norm_conj, sq]
  have h3 : ‖conj z * z‖ = (conj z * z).re :=
    (congrArg norm h1).trans (by rw [Complex.norm_real, Real.norm_of_nonneg hre])
  rw [h1, ← h3, h2]

/-- The real part of a finite sum of coerced real numbers equals their real sum. -/
private lemma re_sum_ofReal (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ s, (f j : ℂ)).re = ∑ j ∈ s, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Frame atom coefficients vanish at orbitals `j ≥ (y.num + 2)^2`. -/
private lemma atomCoeff_eq_zero_of_le {η : ℝ → ℝ} (hη : IsCutoff η) (y : Slot) {j : ℕ}
    (hj : (y.num + 2) ^ 2 ≤ j) : atomCoeff η y j = 0 := by
  have hconj : conj (atomCoeff η y j) = 0 := by
    rw [conj_atomCoeff, window_eq_zero_of_le hη hj]
    simp
  simpa using congrArg conj hconj

/-- Each frame atom is a finite linear combination of Fock-Bargmann orbitals. -/
private lemma atomFn_eq_sum {η : ℝ → ℝ} (hη : IsCutoff η) (y : Slot) (z : ℂ) :
    atomFn η y z = ∑ j ∈ Finset.range ((y.num + 2) ^ 2), atomCoeff η y j * fockBargmann j z := by
  rw [atomFn]
  refine (hasSum_of_supp_subset (s₀ := Finset.range ((y.num + 2) ^ 2)) ?_).tsum_eq
  intro j hj
  rw [atomCoeff_eq_zero_of_le hη y (not_lt.mp (by simpa [Finset.mem_range] using hj)), zero_mul]

/-- Every frame atom belongs to the lowest Landau level `H_LLL`. -/
private lemma isLLL_atomFn_aux {η : ℝ → ℝ} (hη : IsCutoff η) (y : Slot) : IsLLL (atomFn η y) := by
  have heq : atomFn η y = fun z =>
      ∑ j ∈ Finset.range ((y.num + 2) ^ 2), atomCoeff η y j * fockBargmann j z :=
    funext (atomFn_eq_sum hη y)
  rw [heq]
  exact isLLL_sum_fock _ _

/-- The Fock-Bargmann coefficients of a frame atom are `atomCoeff`. -/
private lemma braket_fock_atomFn {η : ℝ → ℝ} (hη : IsCutoff η) (y : Slot) (n : ℕ) :
    braket (fockBargmann n) (atomFn η y) = atomCoeff η y n := by
  refine coeff_eq_of_hasSum (isLLL_atomFn_aux hη y) (fun z => ?_) n
  rw [atomFn_eq_sum hη y z]
  refine hasSum_of_supp_subset (s₀ := Finset.range ((y.num + 2) ^ 2)) fun j hj => ?_
  rw [atomCoeff_eq_zero_of_le hη y (not_lt.mp (by simpa [Finset.mem_range] using hj)), zero_mul]

open scoped InnerProductSpace in
/-- The squared `L²` norm of a frame atom is the finite sum of squared norms of its coefficients. -/
private lemma braket_atomFn_self_re {η : ℝ → ℝ} (hη : IsCutoff η) (y : Slot) :
    (braket (atomFn η y) (atomFn η y)).re =
      ∑ j ∈ Finset.range ((y.num + 2) ^ 2), ‖atomCoeff η y j‖ ^ 2 := by
  set M := (y.num + 2) ^ 2
  have hlll := isLLL_atomFn_aux hη y
  have hL2 : hlll.2.toLp (atomFn η y) =
      ∑ j ∈ Finset.range M, atomCoeff η y j • (memLp_fockBargmann j).toLp (fockBargmann j) := by
    refine (hasSum_fock_L2 hlll).unique ?_
    have hs : HasSum (fun j => braket (fockBargmann j) (atomFn η y) •
        (memLp_fockBargmann j).toLp (fockBargmann j))
        (∑ j ∈ Finset.range M, braket (fockBargmann j) (atomFn η y) •
          (memLp_fockBargmann j).toLp (fockBargmann j)) := by
      refine hasSum_of_supp_subset (s₀ := Finset.range M) fun j hj => ?_
      rw [braket_fock_atomFn hη y j,
        atomCoeff_eq_zero_of_le hη y (not_lt.mp (by simpa [Finset.mem_range] using hj)), zero_smul]
    convert hs using 1
    exact Finset.sum_congr rfl fun j _ => by rw [braket_fock_atomFn hη y j]
  have hself : braket (atomFn η y) (atomFn η y) =
      ∑ j ∈ Finset.range M, ((‖atomCoeff η y j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_toLp_eq hlll.2 hlll.2, hL2, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    have hterm : ∀ j ∈ Finset.range M,
        ⟪atomCoeff η y i • (memLp_fockBargmann i).toLp (fockBargmann i),
          atomCoeff η y j • (memLp_fockBargmann j).toLp (fockBargmann j)⟫_ℂ =
        if i = j then ((‖atomCoeff η y i‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro j _
      rw [inner_smul_left, inner_smul_right, inner_toLp_eq, braket_fock_fock]
      by_cases hij : i = j
      · subst hij
        simp [conj_mul_self_eq_norm_sq]
      · simp [hij]
    rw [Finset.sum_congr rfl hterm]
    simp [hi]
  rw [hself, re_sum_ofReal]

/-- Parseval identities for an atom in `B_r(x)` in the shifted and translated bases. -/
private lemma hasSum_shift_atom {η : ℝ → ℝ} (hη : IsCutoff η) {x : ℂ} {y : Slot} {r : ℝ}
    (hR : 16 ≤ ‖x‖) (h4r : 4 * r ≤ ‖x‖) (hy : ‖y.center - x‖ ≤ r) :
    HasSum (fun j => ‖braket (fockBargmann (j + 1)) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re ∧
    HasSum (fun j => ‖braket (transOrbital x j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re := by
  have hlll := isLLL_atomFn_aux hη y
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨?_, (transOrbital_basis hx).2.2 (atomFn η y) hlll⟩
  have h0 : atomCoeff η y 0 = 0 := by
    have hconj : conj (atomCoeff η y 0) = 0 := by
      rw [conj_atomCoeff, window_zero_of_near_ball hη hR h4r hy]
      simp
    simpa using congrArg conj hconj
  have hMpos : 1 ≤ (y.num + 2) ^ 2 :=
    Nat.succ_le_of_lt (pow_pos (by omega : 0 < y.num + 2) 2)
  have hsum_eq : (braket (atomFn η y) (atomFn η y)).re =
      ∑ j ∈ Finset.range ((y.num + 2) ^ 2 - 1),
        ‖braket (fockBargmann (j + 1)) (atomFn η y)‖ ^ 2 := by
    rw [braket_atomFn_self_re hη y]
    have hM : (y.num + 2) ^ 2 = ((y.num + 2) ^ 2 - 1) + 1 := (Nat.sub_add_cancel hMpos).symm
    conv_lhs => rw [hM, Finset.sum_range_succ']
    simp [h0, braket_fock_atomFn hη y]
  rw [hsum_eq]
  refine hasSum_of_supp_subset (s₀ := Finset.range ((y.num + 2) ^ 2 - 1)) fun j hj => ?_
  rw [braket_fock_atomFn hη y (j + 1)]
  have hge : (y.num + 2) ^ 2 ≤ j + 1 := by
    have : (y.num + 2) ^ 2 - 1 ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj)
    omega
  rw [atomCoeff_eq_zero_of_le hη y hge]
  simp

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- Screening for all localized observables of the slots, in terms of their compressions to `A_LLL`. -/
def IsNearScreened (C : ℝ) (ω ω₀ : F.lllAlgebra η →L[ℂ] ℂ) : Prop :=
  ∀ (x : ℂ) (K : ℝ) (A : 𝔅) (O : F.lllAlgebra η), x ≠ 0 → A ∈ F.allSlots → F.IsNeutral A →
    (F.roof hη).LocBd x 8 K A → F.IsCompression η (StarAlgHom.id ℂ _) A O →
      ‖ω O - ω₀ O‖ ≤ C * K / ‖x‖ ^ 2

/-- A *-automorphism of `A_LLL` preserves the norm. -/
private lemma starAlgEquiv_norm (β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η)
    (X : F.lllAlgebra η) : ‖β X‖ = ‖X‖ := by
  rw [← dist_zero_right, ← map_zero β, (StarAlgEquiv.isometry β).dist_eq, dist_zero_right]

include hη in
/-- Constructs the field endomorphism associated with the translated orbitals `transOrbital x`. -/
private lemma isFieldHom_transOrbital {x : ℂ} (hx : x ≠ 0) :
    ∃ σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η, F.IsFieldHom η (transOrbital x) σ₂ :=
  F.exists_fieldHom hη (transOrbital_basis hx).1 (transOrbital_basis hx).2.1

/-- The identity on `A_LLL` is the field endomorphism of the Fock-Bargmann basis. -/
private lemma isFieldHom_id :
    F.IsFieldHom η fockBargmann (StarAlgHom.id ℂ (F.lllAlgebra η)) where
  lll j := by simpa using isLLL_sum_fock {j} (fun _ => 1)
  map _ _ hA := hA

/-- Every state on `A_LLL` has operator norm at most `1`. -/
private lemma state_norm_apply_le {ω : F.lllAlgebra η →L[ℂ] ℂ} (hω : IsState ω)
    (X : F.lllAlgebra η) : ‖ω X‖ ≤ ‖X‖ :=
  norm_map_le_of_nonneg hω.one hω.nonneg X

/-- A localization bound implies `0 ≤ K` and `‖A‖ ≤ K`. -/
private lemma locBd_norm_le {x : ℂ} {D : ℕ} {K : ℝ} {A : 𝔅}
    (hA : (F.roof hη).LocBd x D K A) : 0 ≤ K ∧ ‖A‖ ≤ K :=
  ⟨hA.pos.le, hA.norm_le⟩

/-- Monotonicity of localization from order `8` down to order `4`. -/
private lemma locBd_mono_four {x : ℂ} {K : ℝ} {A : 𝔅}
    (hA : (F.roof hη).LocBd x 8 K A) : (F.roof hη).LocBd x 4 K A :=
  hA.mono (by norm_num) le_rfl

/-- The compression of zero is zero. -/
private lemma isCompression_zero {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} :
    F.IsCompression η σ 0 0 := by
  intro X Y
  change F.vac (star (X : 𝔅) * 0 * Y) = F.vac (star (σ X : 𝔅) * 0 * σ Y)
  simp

/-- Compressions are compatible with addition. -/
private lemma isCompression_add {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {A₁ A₂ : 𝔅} {O₁ O₂ : F.lllAlgebra η}
    (h₁ : F.IsCompression η σ A₁ O₁) (h₂ : F.IsCompression η σ A₂ O₂) :
    F.IsCompression η σ (A₁ + A₂) (O₁ + O₂) := by
  intro X Y
  change F.vac (star (X : 𝔅) * ((O₁ : 𝔅) + (O₂ : 𝔅)) * Y) =
    F.vac (star (σ X : 𝔅) * (A₁ + A₂) * σ Y)
  rw [mul_add, add_mul, map_add, mul_add, add_mul, map_add, h₁ X Y, h₂ X Y]

/-- Compressions are compatible with subtraction. -/
private lemma isCompression_sub {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {A₁ A₂ : 𝔅} {O₁ O₂ : F.lllAlgebra η}
    (h₁ : F.IsCompression η σ A₁ O₁) (h₂ : F.IsCompression η σ A₂ O₂) :
    F.IsCompression η σ (A₁ - A₂) (O₁ - O₂) := by
  intro X Y
  change F.vac (star (X : 𝔅) * ((O₁ : 𝔅) - (O₂ : 𝔅)) * Y) =
    F.vac (star (σ X : 𝔅) * (A₁ - A₂) * σ Y)
  rw [mul_sub, sub_mul, map_sub, mul_sub, sub_mul, map_sub, h₁ X Y, h₂ X Y]

/-- Compressions are compatible with finite sums. -/
private lemma isCompression_sum {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {ι : Type*} (s : Finset ι) {A : ι → 𝔅} {O : ι → F.lllAlgebra η}
    (h : ∀ i ∈ s, F.IsCompression η σ (A i) (O i)) :
    F.IsCompression η σ (∑ i ∈ s, A i) (∑ i ∈ s, O i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using F.isCompression_zero (η := η) (σ := σ)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact F.isCompression_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A neutral observable is approximated by neutral slot observables as well as by all slot observables. -/
private lemma exists_neutral_near {x : ℂ} {r : ℝ} {A B : 𝔅} (hN : F.IsNeutral A) (hB : B ∈ F.slotAlgebra x r) :
    ∃ B₀ ∈ F.slotAlgebra x r, F.IsNeutral B₀ ∧ ‖A - B₀‖ ≤ ‖A - B‖ := by
  obtain ⟨hc, B₀, h1, h2, h3⟩ := F.exists_average hB
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨B₀, h1, h2, ?_⟩
  have h4 : ∫ θ in (0 : ℝ)..(2 * Real.pi), F.gauge θ (A - B) = ((2 * Real.pi : ℝ) : ℂ) • (A - B₀) := by
    have h5 : (fun θ : ℝ => F.gauge θ (A - B)) = fun θ => A - F.gauge θ B := funext fun θ => by
      rw [map_sub, hN θ]
    rw [h5, intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), h3,
      intervalIntegral.integral_const, sub_zero, smul_sub]
    simp only [Complex.coe_smul]
  have h5 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), F.gauge θ (A - B)‖ ≤ ‖A - B‖ * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => (StarAlgEquiv.norm_map (F.gauge θ) (A - B)).le
  rw [h4, norm_smul, Complex.norm_real, Real.norm_eq_abs, sub_zero, abs_of_pos hpi, mul_comm] at h5
  exact le_of_mul_le_mul_right h5 hpi

/-- Neutral slot observables of the balls `B_{2^ν}(x)` that approximate a localized neutral observable. -/
private lemma exists_level {x : ℂ} {K : ℝ} {A : 𝔅} (hN : F.IsNeutral A) (hLoc : (F.roof hη).LocBd x 8 K A)
    (ν : ℕ) : ∃ B ∈ F.slotAlgebra x ((2 : ℝ) ^ ν), F.IsNeutral B ∧
      ‖A - B‖ ≤ 2 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ := by
  have hK := hLoc.pos
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hφ : Sphere.IsDisorder fun _ => (0 : ℝ) := ⟨measurable_const, fun z => by simp⟩
  have h1 : ⨅ B : F.slotAlgebra x ((2 : ℝ) ^ ν), ‖A - B.1‖ₑ <
      ENNReal.ofReal (2 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹) := by
    rw [F.iInf_slotAlgebra η hη h0 hφ]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      ((hLoc.far_le ((2 : ℝ) ^ ν) (by positivity)).trans_lt ?_)
    have h2 : 0 < K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ := by positivity
    linarith
  obtain ⟨B, hB⟩ := iInf_lt_iff.mp h1
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hB
  obtain ⟨B₀, h2, h3, h4⟩ := F.exists_neutral_near hN B.2
  exact ⟨B₀, h2, h3, h4.trans hB.le⟩

/-- Dyadic neutral decomposition of a localized observable into finite-ball pieces. -/
private lemma exists_dyadic_pieces {x : ℂ} {K : ℝ} {A : 𝔅} (hA : A ∈ F.allSlots)
    (hN : F.IsNeutral A) (hLoc : (F.roof hη).LocBd x 8 K A) (hK : 0 < K) (n : ℕ) :
    ∃ (B : ℕ → Finset Slot) (P : ℕ → 𝔅),
      (∀ ν ≤ n, ∀ y ∈ B ν, ‖y.center - x‖ ≤ (2 : ℝ) ^ ν) ∧
      (∀ ν ≤ n, P ν ∈ StarAlgebra.adjoin ℂ {a : 𝔅 | ∃ y ∈ B ν, a = F.a y}) ∧
      (∀ ν ≤ n, P ν ∈ F.slotAlgebra x ((2 : ℝ) ^ ν)) ∧
      (∀ ν ≤ n, P ν ∈ F.allSlots) ∧
      (∀ ν ≤ n, F.IsNeutral (P ν)) ∧
      (∀ ν ≤ n, ‖P ν‖ ≤ 1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹) ∧
      (∑ ν ∈ Finset.range (n + 1), P ν) ∈ F.allSlots ∧
      F.IsNeutral (∑ ν ∈ Finset.range (n + 1), P ν) ∧
      ‖A - ∑ ν ∈ Finset.range (n + 1), P ν‖ ≤ 2 * K * ((1 + (2 : ℝ) ^ n) ^ 8)⁻¹ := by
  choose D hD hDn hDle using F.exists_level hη hN hLoc
  set P : ℕ → 𝔅 := fun ν => if ν = 0 then D 0 else D ν - D (ν - 1) with hP
  have hsum : ∀ m, ∑ ν ∈ Finset.range (m + 1), P ν = D m := fun m => by
    induction m with
    | zero => simp [hP]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp [hP]
  have hPm : ∀ ν, P ν ∈ F.slotAlgebra x ((2 : ℝ) ^ ν) := fun ν => by
    rcases Nat.eq_zero_or_pos ν with rfl | hν
    · simp only [hP, if_true]
      exact hD 0
    · simp only [hP, hν.ne', if_false]
      exact sub_mem (hD ν) (F.slotAlgebra_mono x (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ν 1)) (hD (ν - 1)))
  have hPn : ∀ ν, F.IsNeutral (P ν) := fun ν θ => by
    rcases Nat.eq_zero_or_pos ν with rfl | hν
    · simp only [hP, if_true]
      exact hDn 0 θ
    · simp only [hP, hν.ne', if_false]
      rw [map_sub, hDn ν θ, hDn (ν - 1) θ]
  refine ⟨fun ν => (F.roof hη).sites x ((2 : ℝ) ^ ν), P, fun ν _ y hy => LatticeSystem.mem_sites.mp hy,
    fun ν _ => ?_, fun ν _ => hPm ν, fun ν _ => F.slotAlgebra_le_allSlots x _ (hPm ν), fun ν _ => hPn ν,
    fun ν _ => ?_, ?_, ?_, ?_⟩
  · refine StarAlgebra.adjoin_mono ?_ (hPm ν)
    rintro a ⟨y, hy, rfl⟩
    exact ⟨y, LatticeSystem.mem_sites.mpr hy, rfl⟩
  · have hw : 0 < ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ := by positivity
    rcases Nat.eq_zero_or_pos ν with rfl | hν
    · simp only [hP, if_true]
      have h1 : ‖D 0‖ ≤ ‖A‖ + ‖A - D 0‖ := by
        have h2 := norm_sub_le A (A - D 0)
        rwa [sub_sub_cancel] at h2
      have h3 := hDle 0
      have h4 := hLoc.norm_le
      have h5 : ((1 + (2 : ℝ) ^ 0) ^ 8)⁻¹ = 1 / 256 := by norm_num
      rw [h5] at h3 ⊢
      linarith
    · simp only [hP, hν.ne', if_false]
      have h1 : ‖D ν - D (ν - 1)‖ ≤ ‖A - D ν‖ + ‖A - D (ν - 1)‖ := by
        have h2 := norm_sub_le (A - D (ν - 1)) (A - D ν)
        have h3 : A - D (ν - 1) - (A - D ν) = D ν - D (ν - 1) := by abel
        rw [h3] at h2
        linarith
      have h4 : ((1 + (2 : ℝ) ^ (ν - 1)) ^ 8)⁻¹ ≤ 256 * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ := by
        have h5 : 1 + (2 : ℝ) ^ ν ≤ 2 * (1 + (2 : ℝ) ^ (ν - 1)) := by
          have h6 : (2 : ℝ) ^ ν = 2 * (2 : ℝ) ^ (ν - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hν]
          linarith
        have h7 := pow_le_pow_left₀ (by positivity) h5 8
        rw [mul_pow] at h7
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        norm_num at h7
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * K)
      have h6 : 0 < K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ := by positivity
      linarith [hDle ν, hDle (ν - 1)]
  · rw [hsum]
    exact F.slotAlgebra_le_allSlots x _ (hD n)
  · rw [hsum]
    exact hDn n
  · rw [hsum]
    exact hDle n

/-- Sums translated localized pieces into a single neutral observable localized to order `8`. -/
private lemma locBd_sum_translated {x : ℂ} {C_tr K : ℝ} (hC_tr : 0 < C_tr) (hK : 0 < K)
    (n : ℕ) {P' : ℕ → 𝔅}
    (hmem : ∀ ν ≤ n, P' ν ∈ F.allSlots)
    (hneut : ∀ ν ≤ n, F.IsNeutral (P' ν))
    (hnorm : ∀ ν ≤ n, ‖P' ν‖ ≤ 1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹)
    (hloc : ∀ ν ≤ n, (F.roof hη).LocBd x 9
      (C_tr * (1 + (2 : ℝ) ^ ν) ^ 9 * (1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹)) (P' ν)) :
    (∑ ν ∈ Finset.range (n + 1), P' ν) ∈ F.allSlots ∧
    F.IsNeutral (∑ ν ∈ Finset.range (n + 1), P' ν) ∧
    (F.roof hη).LocBd x 8 ((4096 * C_tr + 2048) * K) (∑ ν ∈ Finset.range (n + 1), P' ν) := by
  have hle : ∀ ν ∈ Finset.range (n + 1), ν ≤ n := fun ν hν => Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
  have hfar : ∀ r : ℝ, 0 ≤ r → (F.roof hη).far x r (∑ ν ∈ Finset.range (n + 1), P' ν) ≤
      (4096 * C_tr + 2048) * K * ((1 + r) ^ 8)⁻¹ := fun r hr => by
    have h1 : (F.roof hη).far x r (∑ ν ∈ Finset.range (n + 1), P' ν) ≤
        ∑ ν ∈ Finset.range (n + 1), (F.roof hη).far x r (P' ν) := by
      simp only [LatticeSystem.far_eq_norm]
      rw [map_sum]
      exact norm_sum_le _ _
    refine h1.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun ν => (2 : ℝ) ^ ν ≤ 1 + r)]
    have h2 : ∑ ν ∈ (Finset.range (n + 1)).filter (fun ν => (2 : ℝ) ^ ν ≤ 1 + r), (F.roof hη).far x r (P' ν) ≤
        1024 * K * C_tr * ((1 + r) ^ 9)⁻¹ *
          ∑ ν ∈ (Finset.range (n + 1)).filter (fun ν => (2 : ℝ) ^ ν ≤ 1 + r), (1 + (2 : ℝ) ^ ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ν hν => ?_
      refine ((hloc ν (hle ν (Finset.mem_filter.mp hν).1)).far_le r hr).trans (le_of_eq ?_)
      have h3 : 1 + (2 : ℝ) ^ ν ≠ 0 := by positivity
      field_simp
    have h4 : ∑ ν ∈ (Finset.range (n + 1)).filter (fun ν => ¬ (2 : ℝ) ^ ν ≤ 1 + r), (F.roof hη).far x r (P' ν) ≤
        1024 * K * ∑ ν ∈ (Finset.range (n + 1)).filter (fun ν => ¬ (2 : ℝ) ^ ν ≤ 1 + r),
          ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ν hν => ?_
      have h5 := (F.roof hη).far_le_of_mem (p := x) (r := r) (A := P' ν) (B := 0) (zero_mem _)
      rw [sub_zero] at h5
      exact h5.trans (hnorm ν (hle ν (Finset.mem_filter.mp hν).1))
    have h5 := mul_le_mul_of_nonneg_left (sum_dyadic_small_le n hr)
      (by positivity : 0 ≤ 1024 * K * C_tr * ((1 + r) ^ 9)⁻¹)
    have h6 := mul_le_mul_of_nonneg_left (sum_dyadic_large_le n hr) (by positivity : 0 ≤ 1024 * K)
    have h7 : 1024 * K * C_tr * ((1 + r) ^ 9)⁻¹ * (4 * (1 + r)) = 4096 * C_tr * K * ((1 + r) ^ 8)⁻¹ := by
      have h8 : 1 + r ≠ 0 := by positivity
      field_simp
      ring
    calc _ ≤ 4096 * C_tr * K * ((1 + r) ^ 8)⁻¹ + 1024 * K * (2 * ((1 + r) ^ 8)⁻¹) :=
          add_le_add (h2.trans (h5.trans h7.le)) (h4.trans h6)
      _ = _ := by ring
  refine ⟨sum_mem fun ν hν => hmem ν (hle ν hν), fun θ => ?_, by positivity, ?_, hfar⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun ν hν => hneut ν (hle ν hν) θ
  · have h1 := (norm_sum_le (Finset.range (n + 1)) P').trans
      (Finset.sum_le_sum fun ν hν => hnorm ν (hle ν hν))
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_one_add_two_pow_pow_le (n + 1) 8 (by norm_num))
      (by positivity : 0 ≤ 1024 * K)
    have h3 : 0 < C_tr * K := by positivity
    linarith

include hη in
/-- Every field endomorphism of `A_LLL` is norm-nondecreasing. -/
private lemma norm_le_fieldHom {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (X : F.lllAlgebra η) : ‖X‖ ≤ ‖σ X‖ := by
  have hcomp : F.IsCompression η σ (σ X : 𝔅) X := by
    intro Y Z
    have h1 : star (σ Y : 𝔅) * (σ X : 𝔅) * (σ Z : 𝔅) = (σ (star Y * X * Z) : 𝔅) := by
      rw [map_mul, map_mul, map_star]
      rfl
    rw [h1, IsFieldHom.vac_map F hη hσ]
    rfl
  simpa using IsCompression.norm_le F hη hσ hcomp

include hη in
/-- If `σ₂` is surjective, then `σ₂` maps the `σ₂`-compression of `A` to its identity compression. -/
private lemma map_compression_eq_of_surjective {g : ℕ → ℂ → ℂ}
    {σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ₂ : F.IsFieldHom η g σ₂) (hsurj : Function.Surjective σ₂)
    {A : 𝔅} {O₀ O₂ : F.lllAlgebra η}
    (hO₀ : F.IsCompression η (StarAlgHom.id ℂ _) A O₀)
    (hO₂ : F.IsCompression η σ₂ A O₂) : σ₂ O₂ = O₀ := by
  refine IsCompression.unique F hη ?_ hO₀
  intro X' Y'
  obtain ⟨X, rfl⟩ := hsurj X'
  obtain ⟨Y, rfl⟩ := hsurj Y'
  have h1 : star (σ₂ X : 𝔅) * (σ₂ O₂ : 𝔅) * (σ₂ Y : 𝔅) = (σ₂ (star X * O₂ * Y) : 𝔅) := by
    rw [map_mul, map_mul, map_star]
    rfl
  rw [h1, IsFieldHom.vac_map F hη hσ₂]
  exact hO₂ X Y

include hη in
/-- A translation-invariant state agrees on compressions along `transOrbital x` and the identity. -/
private lemma clean_state_comp_transOrbital {ω₀ : F.lllAlgebra η →L[ℂ] ℂ}
    (hω₀ : IsState ω₀) (htransl : ∀ a : ℂ, F.IsInvariant η ω₀ (magTrans a))
    {x : ℂ} (hx : x ≠ 0) {σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ₂ : F.IsFieldHom η (transOrbital x) σ₂) {A : 𝔅} (hA : A ∈ F.allSlots)
    (hN : F.IsNeutral A) {O₀ O₂ : F.lllAlgebra η}
    (hO₀ : F.IsCompression η (StarAlgHom.id ℂ _) A O₀)
    (hO₂ : F.IsCompression η σ₂ A O₂) : ω₀ O₂ = ω₀ O₀ :=
  F.state_compression_translation hη htransl hx hσ₂ hA hN hO₀ hO₂

/-- Bounds the summed shift-vs-translation atom error over a dyadic ball of slots. -/
private lemma shift_diff_sum_le {C_shift : ℝ} (hC_shift : 0 ≤ C_shift)
    (hshift : ∀ (x : ℂ) (y : Slot) (r : ℝ), 8 ≤ ‖x‖ → 2 ≤ r → 4 * r ≤ ‖x‖ → ‖y.center - x‖ ≤ r →
      Real.sqrt (∑' j, ‖braket (fockBargmann (j + 1)) (atomFn η y) -
        braket (transOrbital x j) (atomFn η y)‖ ^ 2) ≤ C_shift * (1 + r) ^ 2 / ‖x‖ ^ 2)
    {x : ℂ} {ν : ℕ} {B : Finset Slot} (hR : 16 ≤ ‖x‖) (h4r : 4 * (2 : ℝ) ^ ν ≤ ‖x‖)
    (hB : ∀ y ∈ B, ‖y.center - x‖ ≤ (2 : ℝ) ^ ν) :
    ∑ y ∈ B, Real.sqrt (∑' j, ‖braket (fockBargmann (j + 1)) (atomFn η y) -
      braket (transOrbital x j) (atomFn η y)‖ ^ 2) ≤
      (F.roofModel hη).density * (1 + (2 : ℝ) ^ ν) ^ 2 *
        (4 * C_shift * (1 + (2 : ℝ) ^ ν) ^ 2 / ‖x‖ ^ 2) := by
  set r := max (2 : ℝ) ((2 : ℝ) ^ ν)
  have h4rmax : 4 * r ≤ ‖x‖ := by
    have : r ≤ ‖x‖ / 4 := max_le (by linarith) (by linarith)
    linarith
  have hr_le : 1 + r ≤ 2 * (1 + (2 : ℝ) ^ ν) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have : r ≤ 2 * (2 : ℝ) ^ ν := max_le (by linarith) (by linarith)
    linarith
  have hterm : ∀ y ∈ B, Real.sqrt (∑' j, ‖braket (fockBargmann (j + 1)) (atomFn η y) -
      braket (transOrbital x j) (atomFn η y)‖ ^ 2) ≤
      4 * C_shift * (1 + (2 : ℝ) ^ ν) ^ 2 / ‖x‖ ^ 2 := by
    intro y hy
    have h1 := hshift x y r (by linarith) (le_max_left _ _) h4rmax ((hB y hy).trans (le_max_right _ _))
    have hsq : (1 + r) ^ 2 ≤ 4 * (1 + (2 : ℝ) ^ ν) ^ 2 := by
      have : (1 + r) ^ 2 ≤ (2 * (1 + (2 : ℝ) ^ ν)) ^ 2 :=
        pow_le_pow_left₀ (by have := le_max_left (2 : ℝ) ((2 : ℝ) ^ ν); linarith) hr_le 2
      linarith
    refine h1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  have hcard : (B.card : ℝ) ≤ (F.roofModel hη).density * (1 + (2 : ℝ) ^ ν) ^ 2 :=
    (F.roofModel hη).card_le x ((2 : ℝ) ^ ν) (by positivity) B hB
  calc ∑ y ∈ B, Real.sqrt (∑' j, ‖braket (fockBargmann (j + 1)) (atomFn η y) -
          braket (transOrbital x j) (atomFn η y)‖ ^ 2)
      ≤ ∑ _y ∈ B, (4 * C_shift * (1 + (2 : ℝ) ^ ν) ^ 2 / ‖x‖ ^ 2) := Finset.sum_le_sum hterm
    _ = (B.card : ℝ) * (4 * C_shift * (1 + (2 : ℝ) ^ ν) ^ 2 / ‖x‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (F.roofModel hη).density * (1 + (2 : ℝ) ^ ν) ^ 2 *
          (4 * C_shift * (1 + (2 : ℝ) ^ ν) ^ 2 / ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Sums the dyadic compression comparison bounds into a single `O(K / R^2)` estimate. -/
private lemma shift_error_sum_bound {C_shift K R : ℝ} (hC_shift : 0 ≤ C_shift)
    (hK : 0 ≤ K) (hR : 0 < R) {n : ℕ} {f : ℕ → ℝ}
    (hf : ∀ ν ∈ Finset.range (n + 1),
      f ν ≤ 2 * Real.pi * ((F.roofModel hη).density * (1 + (2 : ℝ) ^ ν) ^ 2 *
        (4 * C_shift * (1 + (2 : ℝ) ^ ν) ^ 2 / R ^ 2)) *
        (1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹)) :
    ∑ ν ∈ Finset.range (n + 1), f ν ≤
      16384 * Real.pi * (F.roofModel hη).density * C_shift * K / R ^ 2 := by
  have hdens : 0 ≤ (F.roofModel hη).density := (F.roofModel hη).density_nonneg
  have hterm : ∀ ν ∈ Finset.range (n + 1),
      f ν ≤ (8192 * Real.pi * (F.roofModel hη).density * C_shift * K / R ^ 2) *
        ((1 + (2 : ℝ) ^ ν) ^ 4)⁻¹ := by
    intro ν hν
    have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ ν := by positivity
    refine (hf ν hν).trans_eq ?_
    field_simp [hpos.ne', hR.ne']
    ring
  calc ∑ ν ∈ Finset.range (n + 1), f ν
      ≤ ∑ ν ∈ Finset.range (n + 1),
          (8192 * Real.pi * (F.roofModel hη).density * C_shift * K / R ^ 2) *
            ((1 + (2 : ℝ) ^ ν) ^ 4)⁻¹ := Finset.sum_le_sum hterm
    _ = (8192 * Real.pi * (F.roofModel hη).density * C_shift * K / R ^ 2) *
          ∑ ν ∈ Finset.range (n + 1), ((1 + (2 : ℝ) ^ ν) ^ 4)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ (8192 * Real.pi * (F.roofModel hη).density * C_shift * K / R ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left
          (sum_inv_one_add_two_pow_pow_le (n + 1) 4 (by norm_num)) (by positivity)
    _ = 16384 * Real.pi * (F.roofModel hη).density * C_shift * K / R ^ 2 := by ring

/-- Compares the summed shift and translation compressions over all dyadic pieces. -/
private lemma dyadic_shift_bound {σ σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ)
    {x : ℂ} (hσ₂ : F.IsFieldHom η (transOrbital x) σ₂)
    {C_shift K : ℝ} (hC_shift : 0 ≤ C_shift) (hK : 0 < K)
    (hshift : ∀ (x : ℂ) (y : Slot) (r : ℝ), 8 ≤ ‖x‖ → 2 ≤ r → 4 * r ≤ ‖x‖ → ‖y.center - x‖ ≤ r →
      Real.sqrt (∑' j, ‖braket (fockBargmann (j + 1)) (atomFn η y) -
        braket (transOrbital x j) (atomFn η y)‖ ^ 2) ≤ C_shift * (1 + r) ^ 2 / ‖x‖ ^ 2)
    {n : ℕ} (hR : 16 ≤ ‖x‖) (hRlo : (2 : ℝ) ^ (n + 2) ≤ ‖x‖)
    {B : ℕ → Finset Slot} {P : ℕ → 𝔅} {E_P E₂_P : ℕ → F.lllAlgebra η}
    (hB : ∀ ν ≤ n, ∀ y ∈ B ν, ‖y.center - x‖ ≤ (2 : ℝ) ^ ν)
    (hPadj : ∀ ν ≤ n, P ν ∈ StarAlgebra.adjoin ℂ {a : 𝔅 | ∃ y ∈ B ν, a = F.a y})
    (hPnorm : ∀ ν ≤ n, ‖P ν‖ ≤ 1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹)
    (hEP : ∀ ν ≤ n, F.IsCompression η σ (P ν) (E_P ν))
    (hE2P : ∀ ν ≤ n, F.IsCompression η σ₂ (P ν) (E₂_P ν)) :
    ‖∑ ν ∈ Finset.range (n + 1), E_P ν - ∑ ν ∈ Finset.range (n + 1), E₂_P ν‖ ≤
      16384 * Real.pi * (F.roofModel hη).density * C_shift * K / ‖x‖ ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans
    (F.shift_error_sum_bound hη hC_shift hK.le (by linarith) fun ν hνr => ?_)
  have hν : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hνr)
  have h4r : 4 * (2 : ℝ) ^ ν ≤ ‖x‖ := by
    have hpow : (2 : ℝ) ^ ν ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hν
    have hpow4 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num; ring
    linarith
  have hcomp := F.compression_sub_le hη hσ hσ₂
    (fun y hy => (hasSum_shift_atom hη hR h4r (hB ν hν y hy)).1)
    (fun y hy => (hasSum_shift_atom hη hR h4r (hB ν hν y hy)).2)
    (hPadj ν hν) (hEP ν hν) (hE2P ν hν)
  have hsum := F.shift_diff_sum_le hη hC_shift hshift hR h4r (hB ν hν)
  have hdens : 0 ≤ (F.roofModel hη).density := (F.roofModel hη).density_nonneg
  refine hcomp.trans (mul_le_mul ?_ (hPnorm ν hν) (norm_nonneg _) (by positivity))
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Translates each dyadic piece via `exists_translated` and sums into one localized observable. -/
private lemma dyadic_translated_exists {x : ℂ} {σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ₂ : F.IsFieldHom η (transOrbital x) σ₂) {C_tr K : ℝ} (hC_tr : 0 < C_tr) (hK : 0 < K)
    (htrans : ∀ (a u : ℂ) (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η), ‖a‖ ≤ 1 → ‖u‖ = 1 →
      F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ →
      ∀ (x : ℂ) (r K : ℝ) (A : 𝔅), 1 ≤ r → A ∈ F.slotAlgebra x r → F.IsNeutral A → 0 < K → ‖A‖ ≤ K →
        ∃ A' ∈ F.allSlots, F.IsNeutral A' ∧ ‖A'‖ ≤ K ∧ (F.roof hη).LocBd x 9 (C_tr * (1 + r) ^ 9 * K) A' ∧
          ∀ X Y : F.lllAlgebra η, F.vac (star (X : 𝔅) * A' * Y) = F.vac (star (σ X : 𝔅) * A * σ Y))
    {n : ℕ} (hR : 16 ≤ ‖x‖) {P : ℕ → 𝔅} {E₂_P : ℕ → F.lllAlgebra η}
    (hPslot : ∀ ν ≤ n, P ν ∈ F.slotAlgebra x ((2 : ℝ) ^ ν))
    (hPneut : ∀ ν ≤ n, F.IsNeutral (P ν))
    (hPnorm : ∀ ν ≤ n, ‖P ν‖ ≤ 1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹)
    (hE2P : ∀ ν ≤ n, F.IsCompression η σ₂ (P ν) (E₂_P ν)) :
    ∃ A' ∈ F.allSlots, F.IsNeutral A' ∧
      (F.roof hη).LocBd x 8 ((4096 * C_tr + 2048) * K) A' ∧
      F.IsCompression η (StarAlgHom.id ℂ _) A' (∑ ν ∈ Finset.range (n + 1), E₂_P ν) := by
  classical
  have hpiece : ∀ ν ≤ n, ∃ A' ∈ F.allSlots, F.IsNeutral A' ∧
      ‖A'‖ ≤ 1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ ∧
      (F.roof hη).LocBd x 9
        (C_tr * (1 + (2 : ℝ) ^ ν) ^ 9 * (1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹)) A' ∧
      F.IsCompression η (StarAlgHom.id ℂ _) A' (E₂_P ν) := by
    intro ν hν
    obtain ⟨A', hmem, hneut, hnorm, hloc, hvac⟩ :=
      htrans (x / ((‖x‖ ^ 2 : ℝ) : ℂ)) (x / (‖x‖ : ℂ)) σ₂
        (norm_trans_param hR).1 (norm_trans_param hR).2 hσ₂
        x ((2 : ℝ) ^ ν) (1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹) (P ν)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (hPslot ν hν) (hPneut ν hν)
        (by positivity) (hPnorm ν hν)
    exact ⟨A', hmem, hneut, hnorm, hloc, fun X Y => (hE2P ν hν X Y).trans (hvac X Y).symm⟩
  let P' : ℕ → 𝔅 := fun ν => if hν : ν ≤ n then (hpiece ν hν).choose else 0
  have hP'_spec : ∀ ν (hν : ν ≤ n), P' ν ∈ F.allSlots ∧ F.IsNeutral (P' ν) ∧
      ‖P' ν‖ ≤ 1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹ ∧
      (F.roof hη).LocBd x 9
        (C_tr * (1 + (2 : ℝ) ^ ν) ^ 9 * (1024 * K * ((1 + (2 : ℝ) ^ ν) ^ 8)⁻¹)) (P' ν) ∧
      F.IsCompression η (StarAlgHom.id ℂ _) (P' ν) (E₂_P ν) := by
    intro ν hν
    simpa [P', hν] using (hpiece ν hν).choose_spec
  obtain ⟨hmem, hneut, hloc⟩ := F.locBd_sum_translated hη hC_tr hK n
    (fun ν hν => (hP'_spec ν hν).1) (fun ν hν => (hP'_spec ν hν).2.1)
    (fun ν hν => (hP'_spec ν hν).2.2.1) (fun ν hν => (hP'_spec ν hν).2.2.2.1)
  refine ⟨∑ ν ∈ Finset.range (n + 1), P' ν, hmem, hneut, hloc,
    F.isCompression_sum (Finset.range (n + 1)) fun ν hνr =>
      (hP'_spec ν (Nat.lt_succ_iff.mp (Finset.mem_range.mp hνr))).2.2.2.2⟩

include hη in
/-- Combines the five telescoping error estimates in the screening step chain. -/
private lemma chain_error_bound {ω₀ ω ω' : F.lllAlgebra η →L[ℂ] ℂ}
    (hω₀ : IsState ω₀) (hω : IsState ω)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ)
    {α : 𝔅 → 𝔅} {β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} {Cn C C₂ C_loc K : ℝ}
    (hCn : 0 ≤ Cn) (hC_loc : 0 < C_loc) (hK : 0 < K)
    {x : ℂ} (hx : x ≠ 0) {A A_n A' : 𝔅} {O O_n E_A E_n E₂_n : F.lllAlgebra η}
    (hnear : ‖α A' - A'‖ ≤ Cn / (1 + ‖x‖ ^ 2) * (C_loc * K))
    (hαβ : F.IsCompression η (StarAlgHom.id ℂ _) (α A') (β E₂_n))
    (hrec : ω' O = ω (β E_A))
    (hscreen : ‖ω E₂_n - ω₀ E₂_n‖ ≤ C * (C_loc * K) / ‖x‖ ^ 2)
    (htransl_eq : ω₀ E₂_n = ω₀ O_n)
    (hO : F.IsCompression η (StarAlgHom.id ℂ _) A O)
    (hOn : F.IsCompression η (StarAlgHom.id ℂ _) A_n O_n)
    (hEA : F.IsCompression η σ A E_A) (hEn : F.IsCompression η σ A_n E_n)
    (hCA' : F.IsCompression η (StarAlgHom.id ℂ _) A' E₂_n)
    (hAdiff : ‖A - A_n‖ ≤ 128 * K / ‖x‖ ^ 2)
    (hEdiff : ‖E_n - E₂_n‖ ≤ C₂ * K / ‖x‖ ^ 2) :
    ‖ω' O - ω₀ O‖ ≤ (256 + C₂ + Cn * C_loc + max C 0 * C_loc) * K / ‖x‖ ^ 2 := by
  have hRpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ‖ω (β E_A) - ω (β E_n)‖ ≤ 128 * K / ‖x‖ ^ 2 := by
    rw [← map_sub ω, ← map_sub β]
    calc ‖ω (β (E_A - E_n))‖ ≤ ‖β (E_A - E_n)‖ := F.state_norm_apply_le hω _
      _ = ‖E_A - E_n‖ := F.starAlgEquiv_norm β _
      _ ≤ ‖A - A_n‖ := IsCompression.norm_le F hη hσ (F.isCompression_sub hEA hEn)
      _ ≤ 128 * K / ‖x‖ ^ 2 := hAdiff
  have h2 : ‖ω (β E_n) - ω (β E₂_n)‖ ≤ C₂ * K / ‖x‖ ^ 2 := by
    rw [← map_sub ω, ← map_sub β]
    calc ‖ω (β (E_n - E₂_n))‖ ≤ ‖β (E_n - E₂_n)‖ := F.state_norm_apply_le hω _
      _ = ‖E_n - E₂_n‖ := F.starAlgEquiv_norm β _
      _ ≤ C₂ * K / ‖x‖ ^ 2 := hEdiff
  have h3 : ‖ω (β E₂_n) - ω E₂_n‖ ≤ Cn * C_loc * K / ‖x‖ ^ 2 := by
    rw [← map_sub ω]
    have hfrac : Cn / (1 + ‖x‖ ^ 2) ≤ Cn / ‖x‖ ^ 2 :=
      div_le_div_of_nonneg_left hCn (sq_pos_of_pos hRpos) (by linarith)
    calc ‖ω (β E₂_n - E₂_n)‖ ≤ ‖β E₂_n - E₂_n‖ := F.state_norm_apply_le hω _
      _ ≤ ‖α A' - A'‖ :=
          IsCompression.norm_le F hη F.isFieldHom_id (F.isCompression_sub hαβ hCA')
      _ ≤ Cn / (1 + ‖x‖ ^ 2) * (C_loc * K) := hnear
      _ ≤ Cn / ‖x‖ ^ 2 * (C_loc * K) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = Cn * C_loc * K / ‖x‖ ^ 2 := by ring
  have h4 : ‖ω E₂_n - ω₀ E₂_n‖ ≤ max C 0 * C_loc * K / ‖x‖ ^ 2 := by
    refine hscreen.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hC : C ≤ max C 0 := le_max_left C 0
    have hCK : 0 ≤ C_loc * K := by positivity
    nlinarith
  have h5 : ‖ω₀ O_n - ω₀ O‖ ≤ 128 * K / ‖x‖ ^ 2 := by
    rw [← map_sub ω₀]
    calc ‖ω₀ (O_n - O)‖ ≤ ‖O_n - O‖ := F.state_norm_apply_le hω₀ _
      _ ≤ ‖A_n - A‖ :=
          IsCompression.norm_le F hη F.isFieldHom_id (F.isCompression_sub hOn hO)
      _ = ‖A - A_n‖ := norm_sub_rev A_n A
      _ ≤ 128 * K / ‖x‖ ^ 2 := hAdiff
  have hsplit : ω' O - ω₀ O = (ω (β E_A) - ω (β E_n)) + (ω (β E_n) - ω (β E₂_n)) +
      (ω (β E₂_n) - ω E₂_n) + (ω E₂_n - ω₀ E₂_n) + (ω₀ O_n - ω₀ O) := by
    rw [hrec, htransl_eq]; ring
  rw [hsplit]
  have htri : ‖(ω (β E_A) - ω (β E_n)) + (ω (β E_n) - ω (β E₂_n)) +
      (ω (β E₂_n) - ω E₂_n) + (ω E₂_n - ω₀ E₂_n) + (ω₀ O_n - ω₀ O)‖ ≤
      ‖ω (β E_A) - ω (β E_n)‖ + ‖ω (β E_n) - ω (β E₂_n)‖ +
      ‖ω (β E₂_n) - ω E₂_n‖ + ‖ω E₂_n - ω₀ E₂_n‖ + ‖ω₀ O_n - ω₀ O‖ := by
    have t1 := norm_add_le
      ((ω (β E_A) - ω (β E_n)) + (ω (β E_n) - ω (β E₂_n)) +
        (ω (β E₂_n) - ω E₂_n) + (ω E₂_n - ω₀ E₂_n)) (ω₀ O_n - ω₀ O)
    have t2 := norm_add_le
      ((ω (β E_A) - ω (β E_n)) + (ω (β E_n) - ω (β E₂_n)) + (ω (β E₂_n) - ω E₂_n))
      (ω E₂_n - ω₀ E₂_n)
    have t3 := norm_add_le
      ((ω (β E_A) - ω (β E_n)) + (ω (β E_n) - ω (β E₂_n))) (ω (β E₂_n) - ω E₂_n)
    have t4 := norm_add_le (ω (β E_A) - ω (β E_n)) (ω (β E_n) - ω (β E₂_n))
    linarith
  have hsum : 128 * K / ‖x‖ ^ 2 + C₂ * K / ‖x‖ ^ 2 + Cn * C_loc * K / ‖x‖ ^ 2 +
      max C 0 * C_loc * K / ‖x‖ ^ 2 + 128 * K / ‖x‖ ^ 2 =
      (256 + C₂ + Cn * C_loc + max C 0 * C_loc) * K / ‖x‖ ^ 2 := by ring
  linarith

/-- Proves the screening bound in the large-radius regime `16 ≤ ‖x‖` with `0 < K`. -/
private lemma isNearScreened_step_large {ω₀ ω ω' : F.lllAlgebra η →L[ℂ] ℂ}
    (hω₀ : IsState ω₀) (hω : IsState ω)
    (htransl : ∀ a : ℂ, F.IsInvariant η ω₀ (magTrans a))
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ)
    {α : 𝔅 → 𝔅} {β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} {Cn C C_shift C_tr : ℝ}
    (hCn : 0 ≤ Cn) (hC_shift : 0 ≤ C_shift) (hC_tr : 0 < C_tr)
    (hshift : ∀ (x : ℂ) (y : Slot) (r : ℝ), 8 ≤ ‖x‖ → 2 ≤ r → 4 * r ≤ ‖x‖ → ‖y.center - x‖ ≤ r →
      Real.sqrt (∑' j, ‖braket (fockBargmann (j + 1)) (atomFn η y) -
        braket (transOrbital x j) (atomFn η y)‖ ^ 2) ≤ C_shift * (1 + r) ^ 2 / ‖x‖ ^ 2)
    (htrans : ∀ (a u : ℂ) (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η), ‖a‖ ≤ 1 → ‖u‖ = 1 →
      F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ →
      ∀ (x : ℂ) (r K : ℝ) (A : 𝔅), 1 ≤ r → A ∈ F.slotAlgebra x r → F.IsNeutral A → 0 < K → ‖A‖ ≤ K →
        ∃ A' ∈ F.allSlots, F.IsNeutral A' ∧ ‖A'‖ ≤ K ∧ (F.roof hη).LocBd x 9 (C_tr * (1 + r) ^ 9 * K) A' ∧
          ∀ X Y : F.lllAlgebra η, F.vac (star (X : 𝔅) * A' * Y) = F.vac (star (σ X : 𝔅) * A * σ Y))
    (hnear : ∀ (x : ℂ) (K : ℝ) (A : 𝔅), (F.roof hη).LocBd x 4 K A → ‖α A - A‖ ≤ Cn / (1 + ‖x‖ ^ 2) * K)
    (hαβ : ∀ A ∈ F.allSlots, ∀ O : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O →
      F.IsCompression η (StarAlgHom.id ℂ _) (α A) (β O))
    (hrec : ∀ A ∈ F.allSlots, ∀ O₀ O₁ : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O₀ →
      F.IsCompression η σ A O₁ → ω' O₀ = ω (β O₁))
    (h : F.IsNearScreened hη C ω ω₀)
    {x : ℂ} {K : ℝ} {A : 𝔅} {O : F.lllAlgebra η} (hR : 16 ≤ ‖x‖) (hK : 0 < K)
    (hA : A ∈ F.allSlots) (hN : F.IsNeutral A) (hLoc : (F.roof hη).LocBd x 8 K A)
    (hO : F.IsCompression η (StarAlgHom.id ℂ _) A O) :
    ‖ω' O - ω₀ O‖ ≤
      (256 + 16384 * Real.pi * (F.roofModel hη).density * C_shift +
        Cn * (4096 * C_tr + 2048) + max C 0 * (4096 * C_tr + 2048)) * K / ‖x‖ ^ 2 := by
  classical
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨n, hRlo, hRhi⟩ := exists_dyadic_level hR
  obtain ⟨B, P, hB, hPadj, hPslot, hPall, hPneut, hPnorm, hAn_mem, hAn_neut, hAn_diff⟩ :=
    F.exists_dyadic_pieces hη hA hN hLoc hK n
  obtain ⟨σ₂, hσ₂⟩ := F.isFieldHom_transOrbital hη hx
  let E_P : ℕ → F.lllAlgebra η := fun ν =>
    if hν : ν ≤ n then (F.exists_compression hη hσ (hPall ν hν)).choose else 0
  let E₂_P : ℕ → F.lllAlgebra η := fun ν =>
    if hν : ν ≤ n then (F.exists_compression hη hσ₂ (hPall ν hν)).choose else 0
  have hEP : ∀ ν ≤ n, F.IsCompression η σ (P ν) (E_P ν) := fun ν hν => by
    simpa [E_P, hν] using (F.exists_compression hη hσ (hPall ν hν)).choose_spec
  have hE2P : ∀ ν ≤ n, F.IsCompression η σ₂ (P ν) (E₂_P ν) := fun ν hν => by
    simpa [E₂_P, hν] using (F.exists_compression hη hσ₂ (hPall ν hν)).choose_spec
  let A_n := ∑ ν ∈ Finset.range (n + 1), P ν
  let E_n := ∑ ν ∈ Finset.range (n + 1), E_P ν
  let E₂_n := ∑ ν ∈ Finset.range (n + 1), E₂_P ν
  have hEn : F.IsCompression η σ A_n E_n :=
    F.isCompression_sum (Finset.range (n + 1)) fun ν hνr =>
      hEP ν (Nat.lt_succ_iff.mp (Finset.mem_range.mp hνr))
  have hE2n : F.IsCompression η σ₂ A_n E₂_n :=
    F.isCompression_sum (Finset.range (n + 1)) fun ν hνr =>
      hE2P ν (Nat.lt_succ_iff.mp (Finset.mem_range.mp hνr))
  have hEdiff := F.dyadic_shift_bound hη hσ hσ₂ hC_shift hK hshift hR hRlo hB hPadj hPnorm hEP hE2P
  obtain ⟨A', hA'_mem, hA'_neut, hA'_loc, hCA'⟩ :=
    F.dyadic_translated_exists hη hσ₂ hC_tr hK htrans hR hPslot hPneut hPnorm hE2P
  obtain ⟨E_A, hEA⟩ := F.exists_compression hη hσ hA
  obtain ⟨O_n, hOn⟩ := F.exists_compression hη F.isFieldHom_id hAn_mem
  have hAdiff : ‖A - A_n‖ ≤ 128 * K / ‖x‖ ^ 2 := by
    have htail := inv_one_add_two_pow_eight_le_sq (by linarith : 0 < ‖x‖) hRhi
    calc ‖A - A_n‖ ≤ 2 * K * ((1 + (2 : ℝ) ^ n) ^ 8)⁻¹ := hAn_diff
      _ ≤ 2 * K * (64 / ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 128 * K / ‖x‖ ^ 2 := by ring
  exact F.chain_error_bound hη hω₀ hω hσ hCn (by positivity) hK hx
    (hnear x _ A' (F.locBd_mono_four hη hA'_loc)) (hαβ A' hA'_mem E₂_n hCA')
    (hrec A hA O E_A hO hEA) (h x _ A' E₂_n hx hA'_mem hA'_neut hA'_loc hCA')
    (F.clean_state_comp_transOrbital hη hω₀ htransl hx hσ₂ hAn_mem hAn_neut hOn hE2n)
    hO hOn hEA hEn hCA' hAdiff hEdiff

include hη in
/-- Proves the screening bound when `K = 0` or `‖x‖ < 16`. -/
private lemma isNearScreened_step_small {ω₀ ω' : F.lllAlgebra η →L[ℂ] ℂ}
    (hω₀ : IsState ω₀) (hω' : IsState ω') {C' : ℝ} (hC' : 512 ≤ C')
    {x : ℂ} {K : ℝ} {A : 𝔅} {O : F.lllAlgebra η} (hx : x ≠ 0)
    (hK0 : 0 ≤ K) (hAnorm : ‖A‖ ≤ K) (hO : F.IsCompression η (StarAlgHom.id ℂ _) A O)
    (hcase : K = 0 ∨ ‖x‖ < 16) :
    ‖ω' O - ω₀ O‖ ≤ C' * K / ‖x‖ ^ 2 := by
  have hO_le : ‖O‖ ≤ K := (IsCompression.norm_le F hη F.isFieldHom_id hO).trans hAnorm
  rcases hcase with rfl | hRlt
  · have hO0 : O = 0 := norm_le_zero_iff.mp hO_le
    simp [hO0]
  · have h1 : ‖ω' O - ω₀ O‖ ≤ 2 * K := by
      calc ‖ω' O - ω₀ O‖ ≤ ‖ω' O‖ + ‖ω₀ O‖ := norm_sub_le _ _
        _ ≤ ‖O‖ + ‖O‖ := add_le_add (F.state_norm_apply_le hω' O) (F.state_norm_apply_le hω₀ O)
        _ ≤ 2 * K := by linarith
    have hsq : ‖x‖ ^ 2 ≤ 256 := by nlinarith [norm_nonneg x]
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [le_div_iff₀ hpos]
    nlinarith

/-- **Screening with one more quasihole.** `ω'(O₀) = ω(β(O₁))` for the compressions `O₀`, `O₁` of an observable along
the identity and along the shift, where `β` comes from a map `α` of slot observables that moves observables
around `x` by `O(1/|x|²)`. -/
theorem isNearScreened_step {ω₀ ω ω' : F.lllAlgebra η →L[ℂ] ℂ} (hω₀ : IsState ω₀) (hω : IsState ω)
    (hω' : IsState ω') (htransl : ∀ a : ℂ, F.IsInvariant η ω₀ (magTrans a))
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ)
    {α : 𝔅 → 𝔅} {β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} {Cn : ℝ} (hCn : 0 ≤ Cn)
    (hnear : ∀ (x : ℂ) (K : ℝ) (A : 𝔅), (F.roof hη).LocBd x 4 K A → ‖α A - A‖ ≤ Cn / (1 + ‖x‖ ^ 2) * K)
    (hαβ : ∀ A ∈ F.allSlots, ∀ O : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O →
      F.IsCompression η (StarAlgHom.id ℂ _) (α A) (β O))
    (hrec : ∀ A ∈ F.allSlots, ∀ O₀ O₁ : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O₀ →
      F.IsCompression η σ A O₁ → ω' O₀ = ω (β O₁))
    {C : ℝ} (h : F.IsNearScreened hη C ω ω₀) : ∃ C' : ℝ, F.IsNearScreened hη C' ω' ω₀ := by
  obtain ⟨C_shift, hC_shift, hshift⟩ := shift_translation_close hη
  obtain ⟨C_tr, hC_tr, htrans⟩ := F.exists_translated hη 9
  let C_large := 256 + 16384 * Real.pi * (F.roofModel hη).density * C_shift +
    Cn * (4096 * C_tr + 2048) + max C 0 * (4096 * C_tr + 2048)
  refine ⟨max 512 C_large, fun x K A O hx hA hN hLoc hO => ?_⟩
  obtain ⟨hK0, hAnorm⟩ := F.locBd_norm_le hη hLoc
  by_cases hK : K = 0
  · exact F.isNearScreened_step_small hη hω₀ hω' (le_max_left _ _) hx hK0 hAnorm hO (Or.inl hK)
  · have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hK)
    by_cases hR : 16 ≤ ‖x‖
    · refine (F.isNearScreened_step_large hη hω₀ hω htransl hσ hCn hC_shift hC_tr
        hshift htrans hnear hαβ hrec h hR hKpos hA hN hLoc hO).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hK0) (sq_nonneg _)
    · exact F.isNearScreened_step_small hη hω₀ hω' (le_max_left _ _) hx hK0 hAnorm hO
        (Or.inr (lt_of_not_ge hR))

end SlotFermions

end LaughlinFQHE.Plane
