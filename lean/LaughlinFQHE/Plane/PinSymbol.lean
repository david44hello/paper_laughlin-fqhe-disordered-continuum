/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.SymbolWindow
public import LaughlinFQHE.Sphere.PinDefs

/-! # The weights of the pinning path are symbols -/

@[expose] public section

namespace LaughlinFQHE.Plane

open Sphere

/-- An `r`-step stencil at `j` is active for window `k` when some stencil point lies within
distance two of `k` in the square-root coordinate. -/
private def ActiveStencil (k r j : ℕ) : Prop :=
  ∃ shift : ℕ, shift ≤ r ∧ |Real.sqrt (1 + ((j + shift : ℕ) : ℝ)) - (k : ℝ)| ≤ 2

/-- A sequence satisfies a stencil bound when all sub-stencil forward differences obey `B r l / k ^ l`. -/
private def HasStencilBound (k : ℕ) (B : ℕ → ℕ → ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ r j l m : ℕ, ActiveStencil k r j → l + m ≤ r →
    |(fwdDiff 1)^[l] g (j + m)| ≤ B r l / (k : ℝ) ^ l

/-- Iterated unit forward differences distribute over pointwise addition. -/
private lemma fwdDiff_iter_add (r : ℕ) (f g : ℕ → ℝ) (j : ℕ) :
    (fwdDiff 1)^[r] (fun n => f n + g n) j = (fwdDiff 1)^[r] f j + (fwdDiff 1)^[r] g j := by
  induction r generalizing f g with
  | zero => simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    have hstep : fwdDiff 1 (fun n => f n + g n) = fun n => fwdDiff 1 f n + fwdDiff 1 g n := by
      ext n
      dsimp [fwdDiff]
      ring
    rw [hstep, ih]

/-- Iterated unit forward differences commute with division by a constant. -/
private lemma fwdDiff_iter_div_const (r : ℕ) (f : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    (fwdDiff 1)^[r] (fun n => f n / c) j = (fwdDiff 1)^[r] f j / c := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    have hstep : fwdDiff 1 (fun n => f n / c) = fun n => fwdDiff 1 f n / c := by
      ext n
      dsimp [fwdDiff]
      ring
    rw [hstep, ih]

/-- Iterated unit forward differences commute with shifting the natural index by one. -/
private lemma fwdDiff_iter_shift (r : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    (fwdDiff 1)^[r] (fun n => f (n + 1)) j = (fwdDiff 1)^[r] f (j + 1) := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    have hstep : fwdDiff 1 (fun n => f (n + 1)) = fun n => fwdDiff 1 f (n + 1) := by
      ext n
      rfl
    rw [hstep, ih]

/-- An iterated unit forward difference vanishes when all samples in its stencil vanish. -/
private lemma fwdDiff_iter_eq_zero_on_stencil {f : ℕ → ℝ} (r j : ℕ)
    (hzero : ∀ shift : ℕ, shift ≤ r → f (j + shift) = 0) :
    (fwdDiff 1)^[r] f j = 0 := by
  induction r generalizing j with
  | zero => simpa using hzero 0 (le_refl 0)
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    dsimp [fwdDiff]
    have h1 : (fwdDiff 1)^[r] f (j + 1) = 0 := ih (j + 1) fun shift hshift => by
      have hidx : j + 1 + shift = j + (shift + 1) := by omega
      rw [hidx]
      exact hzero (shift + 1) (by omega)
    have h0 : (fwdDiff 1)^[r] f j = 0 := ih j fun shift hshift =>
      hzero shift (by omega)
    rw [h1, h0, sub_self]

/-- Recursive Leibniz combination of difference bounds for a pointwise product. -/
private noncomputable def mulBound (A B : ℕ → ℝ) : ℕ → ℝ
  | 0 => A 0 * B 0
  | r + 1 => mulBound A (fun l => B (l + 1)) r + mulBound (fun i => A (i + 1)) B r

/-- The recursive product bound is nonnegative when both input bound sequences are nonnegative. -/
private lemma mulBound_nonneg {A B : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ l, 0 ≤ B l) :
    ∀ r : ℕ, 0 ≤ mulBound A B r := by
  intro r
  induction r generalizing A B with
  | zero => exact mul_nonneg (hA 0) (hB 0)
  | succ r ih =>
    exact add_nonneg (ih hA (fun l => hB (l + 1))) (ih (fun i => hA (i + 1)) hB)

/-- Scaling the left bound sequence pulls out of the recursive product bound. -/
private lemma mulBound_scale_left (c : ℝ) (A B : ℕ → ℝ) (r : ℕ) :
    mulBound (fun i => A i * c) B r = mulBound A B r * c := by
  induction r generalizing A B with
  | zero => dsimp [mulBound]; ring
  | succ r ih =>
    dsimp [mulBound]
    rw [ih A (fun l => B (l + 1)), ih (fun i => A (i + 1)) B]
    ring

/-- Scaling the right bound sequence pulls out of the recursive product bound. -/
private lemma mulBound_scale_right (c : ℝ) (A B : ℕ → ℝ) (r : ℕ) :
    mulBound A (fun l => B l * c) r = mulBound A B r * c := by
  induction r generalizing A B with
  | zero => dsimp [mulBound]; ring
  | succ r ih =>
    dsimp [mulBound]
    rw [ih A (fun l => B (l + 1)), ih (fun i => A (i + 1)) B]
    ring

/-- Inverse powers of the scale factor combine homogeneously in the recursive product bound. -/
private lemma mulBound_div_pow (A B : ℕ → ℝ) {scale : ℝ} (hscale : scale ≠ 0) (r : ℕ) :
    mulBound (fun i => A i / scale ^ i) (fun l => B l / scale ^ l) r =
      mulBound A B r / scale ^ r := by
  induction r generalizing A B with
  | zero => simp [mulBound]
  | succ r ih =>
    dsimp [mulBound]
    have hB : (fun l => B (l + 1) / scale ^ (l + 1)) =
        fun l => (B (l + 1) / scale) / scale ^ l := by
      ext l
      rw [pow_succ]
      have hpow : scale ^ l ≠ 0 := pow_ne_zero l hscale
      field_simp <;> ring
    have hA : (fun i => A (i + 1) / scale ^ (i + 1)) =
        fun i => (A (i + 1) / scale) / scale ^ i := by
      ext i
      rw [pow_succ]
      have hpow : scale ^ i ≠ 0 := pow_ne_zero i hscale
      field_simp <;> ring
    rw [hB, hA, ih A (fun l => B (l + 1) / scale), ih (fun i => A (i + 1) / scale) B]
    have hsr : mulBound A (fun l => B (l + 1) / scale) r =
        mulBound A (fun l => B (l + 1)) r * scale⁻¹ := by
      simpa only [div_eq_mul_inv] using mulBound_scale_right scale⁻¹ A (fun l => B (l + 1)) r
    have hsl : mulBound (fun i => A (i + 1) / scale) B r =
        mulBound (fun i => A (i + 1)) B r * scale⁻¹ := by
      simpa only [div_eq_mul_inv] using mulBound_scale_left scale⁻¹ (fun i => A (i + 1)) B r
    rw [hsr, hsl, pow_succ]
    have hpow : scale ^ r ≠ 0 := pow_ne_zero r hscale
    field_simp <;> ring

/-- Iterated forward differences of a product are controlled by the recursive product bound. -/
private lemma fwdDiff_mul_bound :
    ∀ (r : ℕ) (f g : ℕ → ℝ) (A B : ℕ → ℝ) (j : ℕ),
      (∀ i m, i + m ≤ r → |(fwdDiff 1)^[i] f (j + m)| ≤ A i) →
      (∀ l m, l + m ≤ r → |(fwdDiff 1)^[l] g (j + m)| ≤ B l) →
      |(fwdDiff 1)^[r] (fun n => f n * g n) j| ≤ mulBound A B r := by
  intro r
  induction r with
  | zero =>
    intro f g A B j hf hg
    simp only [Function.iterate_zero_apply, mulBound, abs_mul]
    have hf0 : |f j| ≤ A 0 := by simpa using hf 0 0 (le_refl 0)
    have hg0 : |g j| ≤ B 0 := by simpa using hg 0 0 (le_refl 0)
    exact mul_le_mul hf0 hg0 (abs_nonneg _) (le_trans (abs_nonneg _) hf0)
  | succ r ih =>
    intro f g A B j hf hg
    rw [Function.iterate_succ_apply]
    have hprod : fwdDiff 1 (fun n => f n * g n) =
        fun n => f n * fwdDiff 1 g n + fwdDiff 1 f n * g (n + 1) := by
      ext n; dsimp [fwdDiff]; ring
    rw [hprod, fwdDiff_iter_add]
    have hterm1 : |(fwdDiff 1)^[r] (fun n => f n * fwdDiff 1 g n) j| ≤
        mulBound A (fun l => B (l + 1)) r := by
      apply ih f (fwdDiff 1 g) A (fun l => B (l + 1)) j
      · intro i m him; exact hf i m (by omega)
      · intro l m hlm; rw [← Function.iterate_succ_apply]; exact hg (l + 1) m (by omega)
    have hterm2 : |(fwdDiff 1)^[r] (fun n => fwdDiff 1 f n * g (n + 1)) j| ≤
        mulBound (fun i => A (i + 1)) B r := by
      apply ih (fwdDiff 1 f) (fun n => g (n + 1)) (fun i => A (i + 1)) B j
      · intro i m him; rw [← Function.iterate_succ_apply]; exact hf (i + 1) m (by omega)
      · intro l m hlm
        rw [fwdDiff_iter_shift, show j + m + 1 = j + (m + 1) by omega]
        exact hg l (m + 1) (by omega)
    exact le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)

/-- Sampling a real function at `1 + j` intertwines natural and real unit forward differences. -/
private lemma fwdDiff_iter_nat_sample (f : ℝ → ℝ) (r j : ℕ) :
    (fwdDiff 1)^[r] (fun n : ℕ => f (1 + (n : ℝ))) j =
      (fwdDiff (1 : ℝ))^[r] f (1 + (j : ℝ)) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp [fwdDiff]
    rw [ih (j + 1), ih j]
    have harg : 1 + ((j + 1 : ℕ) : ℝ) = 1 + (j : ℝ) + 1 := by push_cast; ring
    rw [harg]

/-- The mean value theorem bounds a unit forward difference by a derivative bound on `[a, a + 1]`. -/
private lemma fwdDiff_one_abs_le_of_hasDerivAt {f f' : ℝ → ℝ} {start bound : ℝ}
    (hderiv : ∀ t ∈ Set.Icc start (start + 1), HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Icc start (start + 1), |f' t| ≤ bound) :
    |fwdDiff (1 : ℝ) f start| ≤ bound := by
  have hcont : ContinuousOn f (Set.Icc start (start + 1)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hopen : ∀ t ∈ Set.Ioo start (start + 1), HasDerivAt f (f' t) t :=
    fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith) hcont hopen
  have heq : fwdDiff (1 : ℝ) f start = f' c := by
    dsimp [fwdDiff]
    have hden : start + 1 - start = (1 : ℝ) := by ring
    rw [hslope, hden, div_one]
  rw [heq]
  exact hbound c ⟨hc.1.le, hc.2.le⟩

/-- Differentiating an iterated unit forward difference differentiates each point of its stencil. -/
private lemma fwdDiff_iter_one_hasDerivAt (f f' : ℝ → ℝ) (start : ℝ) :
    ∀ r : ℕ, (∀ shift : ℕ, shift ≤ r →
      HasDerivAt f (f' (start + (shift : ℝ))) (start + (shift : ℝ))) →
    HasDerivAt ((fwdDiff (1 : ℝ))^[r] f) ((fwdDiff (1 : ℝ))^[r] f' start) start := by
  intro r
  induction r generalizing start with
  | zero =>
    intro h
    simpa using h 0 (le_refl 0)
  | succ r ih =>
    intro h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : HasDerivAt ((fwdDiff (1 : ℝ))^[r] f)
        ((fwdDiff (1 : ℝ))^[r] f' (start + 1)) (start + 1) := by
      apply ih (start + 1)
      intro shift hshift
      have harg : start + 1 + (shift : ℝ) = start + ((shift + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [harg]
      exact h (shift + 1) (by omega)
    have h1shift : HasDerivAt (fun x => (fwdDiff (1 : ℝ))^[r] f (x + 1))
        ((fwdDiff (1 : ℝ))^[r] f' (start + 1)) start := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at h1 ⊢
      exact h1.congr fun t => by rw [add_right_comm start 1 t]
    have h0 : HasDerivAt ((fwdDiff (1 : ℝ))^[r] f)
        ((fwdDiff (1 : ℝ))^[r] f' start) start :=
      ih start fun shift hshift => h shift (by omega)
    exact h1shift.sub h0

/-- A derivative tower on `[start, start + r]` bounds the `r`-th unit forward difference. -/
private lemma fwdDiff_one_abs_le_of_tower :
    ∀ (r : ℕ) (tower : ℕ → ℝ → ℝ) (start bound : ℝ),
      (∀ order < r, ∀ t ∈ Set.Icc start (start + (r : ℝ)),
        HasDerivAt (tower order) (tower (order + 1) t) t) →
      (∀ t ∈ Set.Icc start (start + (r : ℝ)), |tower r t| ≤ bound) →
      |(fwdDiff (1 : ℝ))^[r] (tower 0) start| ≤ bound := by
  intro r
  induction r with
  | zero =>
    intro tower start bound _ hbound
    simpa using hbound start ⟨le_rfl, by simp⟩
  | succ r ih =>
    intro tower start bound hderiv hbound
    rw [Function.iterate_succ_apply']
    apply fwdDiff_one_abs_le_of_hasDerivAt
      (f' := (fwdDiff (1 : ℝ))^[r] (tower 1))
    · intro t ht
      apply fwdDiff_iter_one_hasDerivAt (tower 0) (tower 1) t r
      intro shift hshift
      have hmem : t + (shift : ℝ) ∈ Set.Icc start (start + ((r + 1 : ℕ) : ℝ)) := by
        constructor
        · linarith [ht.1, (Nat.cast_nonneg shift : (0 : ℝ) ≤ shift)]
        · have hsr : (shift : ℝ) ≤ (r : ℝ) := by exact_mod_cast hshift
          push_cast; linarith [ht.2]
      exact hderiv 0 (Nat.zero_lt_succ r) (t + (shift : ℝ)) hmem
    · intro t ht
      apply ih (fun order => tower (order + 1)) t bound
      · intro order horder u hu
        have hmem : u ∈ Set.Icc start (start + ((r + 1 : ℕ) : ℝ)) := by
          constructor
          · linarith [ht.1, hu.1]
          · push_cast; linarith [ht.2, hu.2]
        exact hderiv (order + 1) (by omega) u hmem
      · intro u hu
        have hmem : u ∈ Set.Icc start (start + ((r + 1 : ℕ) : ℝ)) := by
          constructor
          · linarith [ht.1, hu.1]
          · push_cast; linarith [ht.2, hu.2]
        exact hbound u hmem

/-- When `l + m ≤ r`, the shifted `l`-step interval lies inside the `r`-step interval. -/
private lemma subinterval_mem_stencil {j r l m : ℕ} (hlm : l + m ≤ r) {t : ℝ}
    (ht : t ∈ Set.Icc (1 + ((j + m : ℕ) : ℝ)) (1 + ((j + m : ℕ) : ℝ) + (l : ℝ))) :
    t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ)) := by
  have hlm_r : ((l + m : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlm
  push_cast at ht hlm_r ⊢
  constructor <;> linarith [ht.1, ht.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Every point in an active stencil interval lies at scale `k²`. -/
private lemma region_scale_bounds {k r j : ℕ} (hk : 1 ≤ k) (hact : ActiveStencil k r j)
    {t : ℝ} (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    1 ≤ t ∧ t ≤ ((r : ℝ) + 9) * (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 / ((r : ℝ) + 8) ^ 2 ≤ t := by
  obtain ⟨shift, hshift, hwin⟩ := hact
  set u : ℝ := 1 + ((j + shift : ℕ) : ℝ)
  have ht_ge : 1 ≤ t := by linarith [ht.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hshift_r : (shift : ℝ) ≤ (r : ℝ) := by exact_mod_cast hshift
  have hu_le : u ≤ 1 + (j : ℝ) + (r : ℝ) := by dsimp [u]; push_cast; linarith
  have hu_ge_j : 1 + (j : ℝ) ≤ u := by
    dsimp [u]; push_cast; linarith [(Nat.cast_nonneg shift : (0 : ℝ) ≤ shift)]
  have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith [hu_ge_j, ht_ge])
  have hwin_lo : -2 ≤ Real.sqrt u - (k : ℝ) := (abs_le.mp hwin).1
  have hwin_hi : Real.sqrt u - (k : ℝ) ≤ 2 := (abs_le.mp hwin).2
  have ht_upper : t ≤ ((r : ℝ) + 9) * (k : ℝ) ^ 2 := by
    have hu_up : u ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith [Real.sqrt_nonneg u]
    have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith [ht.2, hu_ge_j]
  have ht_lower : (k : ℝ) ^ 2 / ((r : ℝ) + 8) ^ 2 ≤ t := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((r : ℝ) + 8) ^ 2)]
    by_cases hbig : (r : ℝ) + 8 ≤ (k : ℝ)
    · have hu_lo : ((k : ℝ) - 2) ^ 2 ≤ u := by nlinarith [Real.sqrt_nonneg u]
      have hrk : 8 * (r : ℝ) ≤ (r : ℝ) * (k : ℝ) := by nlinarith
      have ht_half : (k : ℝ) ^ 2 / 2 ≤ t := by nlinarith [ht.1, hu_le]
      have hr2 : (2 : ℝ) ≤ ((r : ℝ) + 8) ^ 2 := by nlinarith
      nlinarith
    · push_neg at hbig
      have hk_le_r8 : (k : ℝ) ^ 2 ≤ ((r : ℝ) + 8) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right ht_ge (sq_nonneg ((r : ℝ) + 8))
      linarith
  exact ⟨ht_ge, ht_upper, ht_lower⟩

/-- Every point in an active stencil interval satisfies `|√t - k| ≤ r + 2`. -/
private lemma region_sqrt_bound {k r j : ℕ} (hact : ActiveStencil k r j)
    {t : ℝ} (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    |Real.sqrt t - (k : ℝ)| ≤ (r : ℝ) + 2 := by
  obtain ⟨shift, hshift, hwin⟩ := hact
  set u : ℝ := 1 + ((j + shift : ℕ) : ℝ)
  have hu_ge : 1 ≤ u := by
    dsimp [u]; linarith [(Nat.cast_nonneg (j + shift) : (0 : ℝ) ≤ ((j + shift : ℕ) : ℝ))]
  have ht_ge : 1 ≤ t := by linarith [ht.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hshift_r : (shift : ℝ) ≤ (r : ℝ) := by exact_mod_cast hshift
  have hu_le : u ≤ 1 + (j : ℝ) + (r : ℝ) := by dsimp [u]; push_cast; linarith
  have hu_ge_j : 1 + (j : ℝ) ≤ u := by
    dsimp [u]; push_cast; linarith [(Nat.cast_nonneg shift : (0 : ℝ) ≤ shift)]
  have htu_abs : |t - u| ≤ (r : ℝ) :=
    abs_le.mpr ⟨by linarith [ht.1, hu_le], by linarith [ht.2, hu_ge_j]⟩
  have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith)
  have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
  have hst1 : 1 ≤ Real.sqrt t := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_ge
  have hsu1 : 1 ≤ Real.sqrt u := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu_ge
  have hprod : |Real.sqrt t - Real.sqrt u| * (Real.sqrt t + Real.sqrt u) = |t - u| := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt t + Real.sqrt u), ← abs_mul]
    congr 1
    nlinarith
  have hsu_t : |Real.sqrt t - Real.sqrt u| ≤ (r : ℝ) := by
    nlinarith [abs_nonneg (Real.sqrt t - Real.sqrt u)]
  have htri : |Real.sqrt t - (k : ℝ)| ≤ |Real.sqrt t - Real.sqrt u| + |Real.sqrt u - (k : ℝ)| :=
    abs_sub_le (Real.sqrt t) (Real.sqrt u) (k : ℝ)
  linarith

/-- The scale factor `L = 1 + |√ρ - k|` controls both ratios `ρ / k²` and `k² / ρ`. -/
private lemma rho_k_bounds {k : ℕ} {ρ : ℝ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) :
    1 ≤ 1 + |Real.sqrt ρ - (k : ℝ)| ∧
      Real.sqrt ρ ≤ (k : ℝ) * (1 + |Real.sqrt ρ - (k : ℝ)|) ∧
      (k : ℝ) ≤ Real.sqrt ρ * (1 + |Real.sqrt ρ - (k : ℝ)|) ∧
      ρ ≤ (k : ℝ) ^ 2 * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 ∧
      (k : ℝ) ^ 2 ≤ ρ * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 := by
  set L : ℝ := 1 + |Real.sqrt ρ - (k : ℝ)|
  have hL : 1 ≤ L := by dsimp [L]; linarith [abs_nonneg (Real.sqrt ρ - (k : ℝ))]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsr1 : 1 ≤ Real.sqrt ρ := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ρ := Real.sqrt_le_sqrt hρ
  have habs := abs_le.mp (le_refl |Real.sqrt ρ - (k : ℝ)|)
  have hsr_le : Real.sqrt ρ ≤ (k : ℝ) * L := by
    have : Real.sqrt ρ ≤ (k : ℝ) + (L - 1) := by dsimp [L]; linarith [habs.2]
    nlinarith
  have hk_le : (k : ℝ) ≤ Real.sqrt ρ * L := by
    have : (k : ℝ) ≤ Real.sqrt ρ + (L - 1) := by dsimp [L]; linarith [habs.1]
    nlinarith
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt (by linarith)
  refine ⟨hL, hsr_le, hk_le, ?_, ?_⟩
  · nlinarith [Real.sqrt_nonneg ρ]
  · nlinarith [Real.sqrt_nonneg ρ]

/-- On an active stencil interval, `t / ρ + (t / ρ)⁻¹` is bounded by `((r + 9) + (r + 8)²) L²`. -/
private lemma ratio_sum_bound {k r j : ℕ} {ρ t : ℝ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ)
    (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    t / ρ + (t / ρ)⁻¹ ≤
      (((r : ℝ) + 9) + ((r : ℝ) + 8) ^ 2) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 := by
  set L : ℝ := 1 + |Real.sqrt ρ - (k : ℝ)|
  have hscale := region_scale_bounds hk hact ht
  have hρ_b := rho_k_bounds hk hρ
  have ht_pos : 0 < t := by linarith [hscale.1]
  have hρ_pos : 0 < ρ := by linarith
  have h1 : t / ρ ≤ ((r : ℝ) + 9) * L ^ 2 := by
    rw [div_le_iff₀ hρ_pos]
    calc t ≤ ((r : ℝ) + 9) * (k : ℝ) ^ 2 := hscale.2.1
      _ ≤ ((r : ℝ) + 9) * (ρ * L ^ 2) :=
          mul_le_mul_of_nonneg_left hρ_b.2.2.2.2 (by positivity)
      _ = ((r : ℝ) + 9) * L ^ 2 * ρ := by ring
  have h2 : (t / ρ)⁻¹ ≤ ((r : ℝ) + 8) ^ 2 * L ^ 2 := by
    rw [inv_div, div_le_iff₀ ht_pos]
    have htk : (k : ℝ) ^ 2 ≤ t * ((r : ℝ) + 8) ^ 2 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < ((r : ℝ) + 8) ^ 2)).mp hscale.2.2
    calc ρ ≤ (k : ℝ) ^ 2 * L ^ 2 := hρ_b.2.2.2.1
      _ ≤ (t * ((r : ℝ) + 8) ^ 2) * L ^ 2 :=
          mul_le_mul_of_nonneg_right htk (sq_nonneg L)
      _ = ((r : ℝ) + 8) ^ 2 * L ^ 2 * t := by ring
  calc t / ρ + (t / ρ)⁻¹
      ≤ ((r : ℝ) + 9) * L ^ 2 + ((r : ℝ) + 8) ^ 2 * L ^ 2 := add_le_add h1 h2
    _ = (((r : ℝ) + 9) + ((r : ℝ) + 8) ^ 2) * L ^ 2 := by ring

/-- On an active stencil interval, `|t - ρ|` is bounded by `(r + 2) (r + 4) L² k`. -/
private lemma t_sub_rho_bound {k r j : ℕ} {ρ t : ℝ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ)
    (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    |t - ρ| ≤ ((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 * (k : ℝ) := by
  set L : ℝ := 1 + |Real.sqrt ρ - (k : ℝ)|
  have hscale := region_scale_bounds hk hact ht
  have hsqrt := region_sqrt_bound hact ht
  have hρ_b := rho_k_bounds hk hρ
  have hL : 1 ≤ L := hρ_b.1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hsr_diff : |Real.sqrt t - Real.sqrt ρ| ≤ ((r : ℝ) + 2) * L := by
    have htri : |Real.sqrt t - Real.sqrt ρ| ≤
        |Real.sqrt t - (k : ℝ)| + |(k : ℝ) - Real.sqrt ρ| :=
      abs_sub_le (Real.sqrt t) (k : ℝ) (Real.sqrt ρ)
    rw [abs_sub_comm (k : ℝ) (Real.sqrt ρ)] at htri
    have hLdef : |Real.sqrt ρ - (k : ℝ)| = L - 1 := by dsimp [L]; ring
    nlinarith
  have hsr_sum : Real.sqrt t + Real.sqrt ρ ≤ ((r : ℝ) + 4) * (k : ℝ) * L := by
    have hst_hi : Real.sqrt t ≤ (k : ℝ) + ((r : ℝ) + 2) := by linarith [(abs_le.mp hsqrt).2]
    have hst_k : Real.sqrt t ≤ ((r : ℝ) + 3) * (k : ℝ) := by nlinarith
    have hst_kL : ((r : ℝ) + 3) * (k : ℝ) ≤ ((r : ℝ) + 3) * (k : ℝ) * L := by
      have h := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 3) * (k : ℝ))
      linarith
    linarith [hρ_b.2.1]
  have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith [hscale.1])
  have hsq_ρ : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt (by linarith)
  have hprod : |t - ρ| = |Real.sqrt t - Real.sqrt ρ| * (Real.sqrt t + Real.sqrt ρ) := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg ρ)), ← abs_mul]
    congr 1
    nlinarith
  rw [hprod]
  have hmul := mul_le_mul hsr_diff hsr_sum
    (add_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg ρ)) (by positivity)
  calc |Real.sqrt t - Real.sqrt ρ| * (Real.sqrt t + Real.sqrt ρ)
      ≤ (((r : ℝ) + 2) * L) * (((r : ℝ) + 4) * (k : ℝ) * L) := hmul
    _ = ((r : ℝ) + 2) * ((r : ℝ) + 4) * L ^ 2 * (k : ℝ) := by ring

/-- Inverse powers of `t` on an active stencil are bounded by `((r + 8) / k) ^ (2 * l)`. -/
private lemma inv_pow_t_bound_sq {k r j : ℕ} {t : ℝ} (hk : 1 ≤ k) (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) (l : ℕ) :
    1 / t ^ l ≤ ((r : ℝ) + 8) ^ (2 * l) / (k : ℝ) ^ (2 * l) := by
  have hscale := region_scale_bounds hk hact ht
  have ht_pos : 0 < t := by linarith [hscale.1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr_pos : (0 : ℝ) < ((r : ℝ) + 8) ^ 2 := by positivity
  have hinv : 1 / t ≤ ((r : ℝ) + 8) ^ 2 / (k : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ ht_pos (by positivity)]
    have hmul : (k : ℝ) ^ 2 ≤ t * ((r : ℝ) + 8) ^ 2 := (div_le_iff₀ hr_pos).mp hscale.2.2
    simpa [one_mul, mul_comm] using hmul
  calc 1 / t ^ l = (1 / t) ^ l := (one_div_pow t l).symm
    _ ≤ (((r : ℝ) + 8) ^ 2 / (k : ℝ) ^ 2) ^ l := pow_le_pow_left₀ (by positivity) hinv l
    _ = ((r : ℝ) + 8) ^ (2 * l) / (k : ℝ) ^ (2 * l) := by
      rw [div_pow, ← pow_mul, ← pow_mul]

/-- Dropping half of the `k`-exponent gives `1 / t ^ l ≤ (r + 8) ^ (2 * l) / k ^ l`. -/
private lemma inv_pow_t_bound {k r j : ℕ} {t : ℝ} (hk : 1 ≤ k) (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) (l : ℕ) :
    1 / t ^ l ≤ ((r : ℝ) + 8) ^ (2 * l) / (k : ℝ) ^ l := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkpow : (k : ℝ) ^ l ≤ (k : ℝ) ^ (2 * l) := pow_le_pow_right₀ hk1 (by omega)
  have hsq := inv_pow_t_bound_sq hk hact ht l
  have hmono : ((r : ℝ) + 8) ^ (2 * l) / (k : ℝ) ^ (2 * l) ≤
      ((r : ℝ) + 8) ^ (2 * l) / (k : ℝ) ^ l := by gcongr
  exact le_trans hsq hmono

/-- For positive `x` and `|α| ≤ 1`, the power `x ^ α` is bounded by `x + x⁻¹`. -/
private lemma rpow_le_add_inv {x α : ℝ} (hx : 0 < x) (hα : |α| ≤ 1) :
    x ^ α ≤ x + x⁻¹ := by
  have hαb := abs_le.mp hα
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx
  by_cases hx1 : 1 ≤ x
  · calc x ^ α ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hαb.2
      _ = x := Real.rpow_one x
      _ ≤ x + x⁻¹ := by linarith
  · push_neg at hx1
    have h1inv : 1 ≤ x⁻¹ := by nlinarith [mul_inv_cancel₀ hx.ne']
    have heq : x ^ α = x⁻¹ ^ (-α) := by
      rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
    calc x ^ α = x⁻¹ ^ (-α) := heq
      _ ≤ x⁻¹ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1inv (by linarith [hαb.1])
      _ = x⁻¹ := Real.rpow_one x⁻¹
      _ ≤ x + x⁻¹ := by linarith

/-- For positive `x`, `|log x|` is bounded by `x + x⁻¹`. -/
private lemma abs_log_le_add_inv {x : ℝ} (hx : 0 < x) :
    |Real.log x| ≤ x + x⁻¹ := by
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have h2 : -Real.log x ≤ x⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos hinv_pos
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The first-order logarithm remainder satisfies `|log x - (x - 1)| ≤ (x - 1)² / x` for `x > 0`. -/
private lemma abs_log_sub_le_sq_div {x : ℝ} (hx : 0 < x) :
    |Real.log x - (x - 1)| ≤ (x - 1) ^ 2 / x := by
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have h2 : -Real.log x ≤ x⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  have hsum : (x - 1) + (x⁻¹ - 1) = (x - 1) ^ 2 / x := by
    have hxne : x ≠ 0 := hx.ne'
    field_simp <;> ring
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Falling-factorial coefficient `α (α - 1) ⋯ (α - l + 1)` for repeated differentiation of `t ^ α`. -/
private noncomputable def fallingCoeff (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => fallingCoeff α l * (α - (l : ℝ))

/-- When `|α| ≤ 1`, the `l`-th falling-factorial coefficient has magnitude at most `l!`. -/
private lemma abs_fallingCoeff_le {α : ℝ} (hα : |α| ≤ 1) :
    ∀ l : ℕ, |fallingCoeff α l| ≤ (l.factorial : ℝ) := by
  intro l
  induction l with
  | zero => simp [fallingCoeff]
  | succ l ih =>
    rw [fallingCoeff, abs_mul, Nat.factorial_succ, Nat.cast_mul, mul_comm ((l + 1 : ℕ) : ℝ)]
    have hstep : |α - (l : ℝ)| ≤ ((l + 1 : ℕ) : ℝ) := by
      have hαb := abs_le.mp hα
      push_cast
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) l],
        by linarith [Nat.cast_nonneg (α := ℝ) l]⟩
    exact mul_le_mul ih hstep (abs_nonneg _) (Nat.cast_nonneg _)

/-- Derivative tower for `t ↦ (t / ρ) ^ (-(s / 2))` on `t > 0`. -/
private noncomputable def pinMultTower (s ρ : ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  fallingCoeff (-(s / 2)) l * (ρ ^ (s / 2) * t ^ (-(s / 2) - (l : ℝ)))

/-- At order zero, `pinMultTower` agrees with `(t / ρ) ^ (-(s / 2))` on positive arguments. -/
private lemma pinMultTower_zero {s ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    pinMultTower s ρ 0 t = (t / ρ) ^ (-(s / 2)) := by
  dsimp [pinMultTower, fallingCoeff]
  rw [Nat.cast_zero, sub_zero, one_mul, Real.div_rpow ht.le hρ.le, Real.rpow_neg hρ.le,
    div_inv_eq_mul, mul_comm]

/-- Each level of `pinMultTower` differentiates to the next level on `t > 0`. -/
private lemma pinMultTower_hasDerivAt (s ρ : ℝ) (l : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (pinMultTower s ρ l) (pinMultTower s ρ (l + 1) t) t := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ (-(s / 2) - (l : ℝ)))
      ((-(s / 2) - (l : ℝ)) * t ^ (-(s / 2) - (l : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h := (hpow.const_mul (ρ ^ (s / 2))).const_mul (fallingCoeff (-(s / 2)) l)
  convert h using 1
  · ext y; rfl
  · dsimp [pinMultTower, fallingCoeff]
    have hexp : -(s / 2) - ((l + 1 : ℕ) : ℝ) = -(s / 2) - (l : ℝ) - 1 := by push_cast; ring
    rw [hexp]
    ring

/-- Constant sequence bounding derivatives of `pinMult` on active stencils. -/
private noncomputable def pinMultConst (r l : ℕ) : ℝ :=
  (l.factorial : ℝ) * (((r : ℝ) + 9) + ((r : ℝ) + 8) ^ 2) * ((r : ℝ) + 8) ^ (2 * l)

/-- Every constant in `pinMultConst` is nonnegative. -/
private lemma pinMultConst_nonneg (r l : ℕ) : 0 ≤ pinMultConst r l := by
  dsimp [pinMultConst]; positivity

/-- Pointwise derivative bound for `pinMultTower` on an active stencil interval. -/
private lemma abs_pinMultTower_le {k r j l : ℕ} {ρ s t : ℝ}
    (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hs : |s| ≤ 1) (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    |pinMultTower s ρ l t| ≤
      pinMultConst r l * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 / (k : ℝ) ^ l := by
  have ht1 : 1 ≤ t := (region_scale_bounds hk hact ht).1
  have ht_pos : 0 < t := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hα : |-(s / 2)| ≤ 1 := by
    rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrewrite : ρ ^ (s / 2) * t ^ (-(s / 2) - (l : ℝ)) =
      (t / ρ) ^ (-(s / 2)) * (1 / t ^ l) := by
    rw [Real.rpow_sub ht_pos, Real.rpow_natCast, Real.div_rpow ht_pos.le hρ_pos.le,
      Real.rpow_neg hρ_pos.le, div_inv_eq_mul]
    ring
  dsimp only [pinMultTower]
  rw [hrewrite, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (div_pos ht_pos hρ_pos).le _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t ^ l)]
  have h1 : |fallingCoeff (-(s / 2)) l| ≤ (l.factorial : ℝ) := abs_fallingCoeff_le hα l
  have h2 : (t / ρ) ^ (-(s / 2)) ≤ (((r : ℝ) + 9) + ((r : ℝ) + 8) ^ 2) *
      (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 :=
    le_trans (rpow_le_add_inv (div_pos ht_pos hρ_pos) hα) (ratio_sum_bound hk hρ hact ht)
  have h3 : 1 / t ^ l ≤ ((r : ℝ) + 8) ^ (2 * l) / (k : ℝ) ^ l :=
    inv_pow_t_bound hk hact ht l
  have h12 := mul_le_mul h1 h2 (Real.rpow_nonneg (div_pos ht_pos hρ_pos).le _) (Nat.cast_nonneg _)
  have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
  calc |fallingCoeff (-(s / 2)) l| * ((t / ρ) ^ (-(s / 2)) * (1 / t ^ l))
      = (|fallingCoeff (-(s / 2)) l| * (t / ρ) ^ (-(s / 2))) * (1 / t ^ l) := by ring
    _ ≤ ((l.factorial : ℝ) * ((((r : ℝ) + 9) + ((r : ℝ) + 8) ^ 2) *
          (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2)) * (((r : ℝ) + 8) ^ (2 * l) / (k : ℝ) ^ l) := h123
    _ = pinMultConst r l * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 / (k : ℝ) ^ l := by
      dsimp [pinMultConst]; ring

/-- The weight `pinMult s ρ` satisfies a stencil bound of degree two in `1 + |√ρ - k|`. -/
private lemma hasStencilBound_pinMult {k : ℕ} {ρ s : ℝ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hs : |s| ≤ 1) :
    HasStencilBound k
      (fun r l => pinMultConst r l * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2)
      (pinMult s ρ) := by
  intro r j l m hact hlm
  have hfun : pinMult s ρ = fun n : ℕ => pinMultTower s ρ 0 (1 + (n : ℝ)) := by
    ext n
    dsimp [pinMult]
    exact (pinMultTower_zero (by linarith) (by positivity)).symm
  rw [hfun, fwdDiff_iter_nat_sample]
  apply fwdDiff_one_abs_le_of_tower l (pinMultTower s ρ) (1 + ((j + m : ℕ) : ℝ))
  · intro order _ t ht
    have hmem := subinterval_mem_stencil hlm ht
    have ht_pos : 0 < t := by linarith [(region_scale_bounds hk hact hmem).1]
    exact pinMultTower_hasDerivAt s ρ order ht_pos
  · intro t ht
    exact abs_pinMultTower_le hk hρ hs hact (subinterval_mem_stencil hlm ht)

/-- Derivative tower for `t ↦ log (t / ρ)` on `t > 0`. -/
private noncomputable def logRatioTower (ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, t => Real.log (t / ρ)
  | m + 1, t => fallingCoeff (-1) m * t ^ ((-1 : ℝ) - (m : ℝ))

/-- Each level of `logRatioTower` differentiates to the next level on `t > 0`. -/
private lemma logRatioTower_hasDerivAt {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    ∀ l : ℕ, HasDerivAt (logRatioTower ρ l) (logRatioTower ρ (l + 1) t) t
  | 0 => by
    have h := ((hasDerivAt_id t).div_const ρ).log (div_pos ht hρ).ne'
    convert h using 1
    · ext y; rfl
    · dsimp [logRatioTower, fallingCoeff]
      rw [Nat.cast_zero, sub_zero, one_mul, Real.rpow_neg_one]
      have hρne : ρ ≠ 0 := hρ.ne'
      have htne : t ≠ 0 := ht.ne'
      field_simp <;> ring
  | m + 1 => by
    have hpow : HasDerivAt (fun x : ℝ => x ^ ((-1 : ℝ) - (m : ℝ)))
        (((-1 : ℝ) - (m : ℝ)) * t ^ (((-1 : ℝ) - (m : ℝ)) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have h := hpow.const_mul (fallingCoeff (-1) m)
    convert h using 1
    · ext y; rfl
    · dsimp [logRatioTower, fallingCoeff]
      have hexp : (-1 : ℝ) - ((m + 1 : ℕ) : ℝ) = (-1 : ℝ) - (m : ℝ) - 1 := by push_cast; ring
      rw [hexp]
      ring

/-- Constant sequence bounding derivatives of `log ((1 + j) / ρ)` on active stencils. -/
private noncomputable def logRatioConst (r : ℕ) : ℕ → ℝ
  | 0 => ((r : ℝ) + 9) + ((r : ℝ) + 8) ^ 2
  | m + 1 => (m.factorial : ℝ) * ((r : ℝ) + 8) ^ (2 * (m + 1))

/-- Every constant in `logRatioConst` is nonnegative. -/
private lemma logRatioConst_nonneg (r l : ℕ) : 0 ≤ logRatioConst r l := by
  cases l <;> dsimp [logRatioConst] <;> positivity

/-- Pointwise derivative bound for `logRatioTower` on an active stencil interval. -/
private lemma abs_logRatioTower_le {k r j l : ℕ} {ρ t : ℝ}
    (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    |logRatioTower ρ l t| ≤
      logRatioConst r l * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 / (k : ℝ) ^ l := by
  have ht1 : 1 ≤ t := (region_scale_bounds hk hact ht).1
  have ht_pos : 0 < t := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hL : 1 ≤ 1 + |Real.sqrt ρ - (k : ℝ)| := (rho_k_bounds hk hρ).1
  cases l with
  | zero =>
    simp only [logRatioTower, logRatioConst, pow_zero, div_one]
    exact le_trans (abs_log_le_add_inv (div_pos ht_pos hρ_pos)) (ratio_sum_bound hk hρ hact ht)
  | succ m =>
    dsimp only [logRatioTower, logRatioConst]
    have hexp : (-1 : ℝ) - (m : ℝ) = -(((m + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [hexp, Real.rpow_neg ht_pos.le, Real.rpow_natCast, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t ^ (m + 1))⁻¹)]
    have h1 : |fallingCoeff (-1) m| ≤ (m.factorial : ℝ) :=
      abs_fallingCoeff_le (by norm_num) m
    have h2 : (t ^ (m + 1))⁻¹ ≤ ((r : ℝ) + 8) ^ (2 * (m + 1)) / (k : ℝ) ^ (m + 1) := by
      simpa only [one_div] using inv_pow_t_bound hk hact ht (m + 1)
    have hL2 : (1 : ℝ) ≤ (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 := by nlinarith
    have h12 := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
    calc |fallingCoeff (-1) m| * (t ^ (m + 1))⁻¹
        ≤ (m.factorial : ℝ) * (((r : ℝ) + 8) ^ (2 * (m + 1)) / (k : ℝ) ^ (m + 1)) := h12
      _ = ((m.factorial : ℝ) * ((r : ℝ) + 8) ^ (2 * (m + 1))) / (k : ℝ) ^ (m + 1) * 1 := by ring
      _ ≤ ((m.factorial : ℝ) * ((r : ℝ) + 8) ^ (2 * (m + 1))) / (k : ℝ) ^ (m + 1) *
            (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = (m.factorial : ℝ) * ((r : ℝ) + 8) ^ (2 * (m + 1)) *
            (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 / (k : ℝ) ^ (m + 1) := by ring

/-- The weight `log ((1 + j) / ρ)` satisfies a stencil bound of degree two in `1 + |√ρ - k|`. -/
private lemma hasStencilBound_logRatio {k : ℕ} {ρ : ℝ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) :
    HasStencilBound k
      (fun r l => logRatioConst r l * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2)
      (fun j => Real.log ((1 + (j : ℝ)) / ρ)) := by
  intro r j l m hact hlm
  change |(fwdDiff 1)^[l] (fun n : ℕ => logRatioTower ρ 0 (1 + (n : ℝ))) (j + m)| ≤ _
  rw [fwdDiff_iter_nat_sample]
  apply fwdDiff_one_abs_le_of_tower l (logRatioTower ρ) (1 + ((j + m : ℕ) : ℝ))
  · intro order _ t ht
    have hmem := subinterval_mem_stencil hlm ht
    have ht_pos : 0 < t := by linarith [(region_scale_bounds hk hact hmem).1]
    exact logRatioTower_hasDerivAt (by linarith) ht_pos order
  · intro t ht
    exact abs_logRatioTower_le hk hρ hact (subinterval_mem_stencil hlm ht)

/-- Derivative tower for `t ↦ ρ * (1 / 2 * (log (t / ρ) - (t / ρ - 1)))` on `t > 0`. -/
private noncomputable def curvTower (ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, t => ρ * (1 / 2 * (Real.log (t / ρ) - (t / ρ - 1)))
  | 1, t => 1 / 2 * (ρ * t ^ (-1 : ℝ) - 1)
  | m + 2, t => (ρ / 2) * (fallingCoeff (-1) (m + 1) * t ^ ((-1 : ℝ) - ((m + 1 : ℕ) : ℝ)))

/-- Each level of `curvTower` differentiates to the next level on `t > 0`. -/
private lemma curvTower_hasDerivAt {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    ∀ l : ℕ, HasDerivAt (curvTower ρ l) (curvTower ρ (l + 1) t) t
  | 0 => by
    have hlog := ((hasDerivAt_id t).div_const ρ).log (div_pos ht hρ).ne'
    have hlin := ((hasDerivAt_id t).div_const ρ).sub_const (1 : ℝ)
    have h := ((hlog.sub hlin).const_mul (1 / 2 : ℝ)).const_mul ρ
    convert h using 1
    · ext y; rfl
    · dsimp [curvTower]
      rw [Real.rpow_neg_one]
      have hρne : ρ ≠ 0 := hρ.ne'
      have htne : t ≠ 0 := ht.ne'
      field_simp <;> ring
  | 1 => by
    have hpow : HasDerivAt (fun x : ℝ => x ^ (-1 : ℝ)) ((-1 : ℝ) * t ^ ((-1 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have h := ((hpow.const_mul ρ).sub_const (1 : ℝ)).const_mul (1 / 2 : ℝ)
    convert h using 1
    · ext y; rfl
    · dsimp [curvTower, fallingCoeff]
      have hexp : (-1 : ℝ) - ((1 : ℕ) : ℝ) = (-1 : ℝ) - 1 := by push_cast; ring
      rw [hexp, Nat.cast_zero]
      ring
  | m + 2 => by
    have hpow : HasDerivAt (fun x : ℝ => x ^ ((-1 : ℝ) - ((m + 1 : ℕ) : ℝ)))
        (((-1 : ℝ) - ((m + 1 : ℕ) : ℝ)) * t ^ (((-1 : ℝ) - ((m + 1 : ℕ) : ℝ)) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have h := (hpow.const_mul (fallingCoeff (-1) (m + 1))).const_mul (ρ / 2)
    convert h using 1
    · ext y; rfl
    · dsimp [curvTower, fallingCoeff]
      have hexp : (-1 : ℝ) - ((m + 2 : ℕ) : ℝ) = (-1 : ℝ) - ((m + 1 : ℕ) : ℝ) - 1 := by
        push_cast; ring
      rw [hexp]
      ring

/-- Constant sequence bounding derivatives of `ρ * pinCurv ρ` on active stencils. -/
private noncomputable def curvConst (r : ℕ) : ℕ → ℝ
  | 0 => (((r : ℝ) + 2) * ((r : ℝ) + 4) * ((r : ℝ) + 8)) ^ 2
  | 1 => ((r : ℝ) + 2) * ((r : ℝ) + 4) * ((r : ℝ) + 8) ^ 2
  | m + 2 => ((m + 1).factorial : ℝ) * ((r : ℝ) + 8) ^ (2 * (m + 2))

/-- Every constant in `curvConst` is nonnegative. -/
private lemma curvConst_nonneg (r l : ℕ) : 0 ≤ curvConst r l := by
  match l with
  | 0 => dsimp [curvConst]; positivity
  | 1 => dsimp [curvConst]; positivity
  | m + 2 => dsimp [curvConst]; positivity

/-- Order-zero pointwise bound for `curvTower` on an active stencil interval. -/
private lemma abs_curvTower_zero_le {k r j : ℕ} {ρ t : ℝ}
    (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    |curvTower ρ 0 t| ≤
      curvConst r 0 * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 / (k : ℝ) ^ 0 := by
  have hscale := region_scale_bounds hk hact ht
  have ht_pos : 0 < t := by linarith [hscale.1]
  have hρ_pos : 0 < ρ := by linarith
  have hdiff := t_sub_rho_bound hk hρ hact ht
  have hlog := abs_log_sub_le_sq_div (div_pos ht_pos hρ_pos)
  have halg : ρ * (1 / 2 * ((t / ρ - 1) ^ 2 / (t / ρ))) = (t - ρ) ^ 2 / (2 * t) := by
    have htne : t ≠ 0 := ht_pos.ne'
    have hρne : ρ ≠ 0 := hρ_pos.ne'
    field_simp <;> ring
  have habs_eq : |curvTower ρ 0 t| = ρ * (1 / 2 * |Real.log (t / ρ) - (t / ρ - 1)|) := by
    dsimp [curvTower]
    rw [abs_mul, abs_mul, abs_of_pos hρ_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hstep1 : |curvTower ρ 0 t| ≤ (t - ρ) ^ 2 / (2 * t) := by
    rw [habs_eq, ← halg]; gcongr
  have hsq : (t - ρ) ^ 2 ≤
      (((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2) ^ 2 * (k : ℝ) ^ 2 := by
    have hsq0 : (t - ρ) ^ 2 ≤
        (((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 * (k : ℝ)) ^ 2 := by
      rw [← sq_abs (t - ρ)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hsq_eq : (((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 * (k : ℝ)) ^ 2 =
        (((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2) ^ 2 * (k : ℝ) ^ 2 := by ring
    rwa [hsq_eq] at hsq0
  have htk : (k : ℝ) ^ 2 ≤ t * ((r : ℝ) + 8) ^ 2 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < ((r : ℝ) + 8) ^ 2)).mp hscale.2.2
  have htk2 : (k : ℝ) ^ 2 ≤ 2 * t * ((r : ℝ) + 8) ^ 2 := by nlinarith [ht_pos, sq_nonneg ((r : ℝ) + 8)]
  have hstep2 : (t - ρ) ^ 2 / (2 * t) ≤ curvConst r 0 * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)]; dsimp [curvConst]
    calc (t - ρ) ^ 2
        ≤ (((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2) ^ 2 * (k : ℝ) ^ 2 := hsq
      _ ≤ (((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2) ^ 2 *
            (2 * t * ((r : ℝ) + 8) ^ 2) := mul_le_mul_of_nonneg_left htk2 (sq_nonneg _)
      _ = (((r : ℝ) + 2) * ((r : ℝ) + 4) * ((r : ℝ) + 8)) ^ 2 *
            (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 * (2 * t) := by ring
  simpa using le_trans hstep1 hstep2

/-- Order-one pointwise bound for `curvTower` on an active stencil interval. -/
private lemma abs_curvTower_one_le {k r j : ℕ} {ρ t : ℝ}
    (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    |curvTower ρ 1 t| ≤
      curvConst r 1 * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 / (k : ℝ) ^ 1 := by
  have hscale := region_scale_bounds hk hact ht
  have ht_pos : 0 < t := by linarith [hscale.1]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hL : 1 ≤ 1 + |Real.sqrt ρ - (k : ℝ)| := (rho_k_bounds hk hρ).1
  have hdiff := t_sub_rho_bound hk hρ hact ht
  have hrewrite : |curvTower ρ 1 t| = |t - ρ| / (2 * t) := by
    have hval : curvTower ρ 1 t = (ρ - t) / (2 * t) := by
      dsimp [curvTower]
      rw [Real.rpow_neg_one]
      have htne : t ≠ 0 := ht_pos.ne'
      field_simp <;> ring
    rw [hval, abs_div, abs_sub_comm, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
  rw [hrewrite, pow_one, div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t) hk_pos]
  dsimp [curvConst]
  have htk : (k : ℝ) ^ 2 ≤ t * ((r : ℝ) + 8) ^ 2 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < ((r : ℝ) + 8) ^ 2)).mp hscale.2.2
  have htk2 : (k : ℝ) ^ 2 ≤ 2 * t * ((r : ℝ) + 8) ^ 2 := by
    nlinarith [ht_pos, sq_nonneg ((r : ℝ) + 8)]
  have hL24 : (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 ≤ (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 :=
    pow_le_pow_right₀ hL (by norm_num)
  calc |t - ρ| * (k : ℝ)
      ≤ (((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 * (k : ℝ)) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hdiff hk_pos.le
    _ = ((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 * (k : ℝ) ^ 2 := by ring
    _ ≤ ((r : ℝ) + 2) * ((r : ℝ) + 4) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 *
          (2 * t * ((r : ℝ) + 8) ^ 2) := mul_le_mul_of_nonneg_left htk2 (by positivity)
    _ = ((r : ℝ) + 2) * ((r : ℝ) + 4) * ((r : ℝ) + 8) ^ 2 * (2 * t) *
          (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 := by ring
    _ ≤ ((r : ℝ) + 2) * ((r : ℝ) + 4) * ((r : ℝ) + 8) ^ 2 * (2 * t) *
          (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 := mul_le_mul_of_nonneg_left hL24 (by positivity)
    _ = ((r : ℝ) + 2) * ((r : ℝ) + 4) * ((r : ℝ) + 8) ^ 2 *
          (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 * (2 * t) := by ring

/-- Higher-order (`l ≥ 2`) pointwise bound for `curvTower` on an active stencil interval. -/
private lemma abs_curvTower_high_le {k r j m : ℕ} {ρ t : ℝ}
    (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    |curvTower ρ (m + 2) t| ≤
      curvConst r (m + 2) * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 / (k : ℝ) ^ (m + 2) := by
  have hscale := region_scale_bounds hk hact ht
  have ht_pos : 0 < t := by linarith [hscale.1]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hρ_b := rho_k_bounds hk hρ
  dsimp only [curvTower, curvConst]
  have hexp : (-1 : ℝ) - ((m + 1 : ℕ) : ℝ) = -(((m + 2 : ℕ) : ℝ)) := by push_cast; ring
  rw [hexp, Real.rpow_neg ht_pos.le, Real.rpow_natCast, abs_mul, abs_mul,
    abs_of_pos (by linarith : (0 : ℝ) < ρ / 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t ^ (m + 2))⁻¹)]
  have h1 : ρ / 2 ≤ (k : ℝ) ^ 2 * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 := by linarith [hρ_b.2.2.2.1]
  have h2 : |fallingCoeff (-1) (m + 1)| ≤ ((m + 1).factorial : ℝ) :=
    abs_fallingCoeff_le (by norm_num) (m + 1)
  have h3 : (t ^ (m + 2))⁻¹ ≤ ((r : ℝ) + 8) ^ (2 * (m + 2)) / (k : ℝ) ^ (2 * (m + 2)) := by
    simpa only [one_div] using inv_pow_t_bound_sq hk hact ht (m + 2)
  have h123 := mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (Nat.cast_nonneg _))
    (by positivity) (by positivity)
  have hkpow : (k : ℝ) ^ (2 * (m + 2)) = (k : ℝ) ^ 2 * (k : ℝ) ^ (2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  have halg : ((k : ℝ) ^ 2 * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2) *
      (((m + 1).factorial : ℝ) * (((r : ℝ) + 8) ^ (2 * (m + 2)) / (k : ℝ) ^ (2 * (m + 2)))) =
      ((m + 1).factorial : ℝ) * ((r : ℝ) + 8) ^ (2 * (m + 2)) *
        (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 / (k : ℝ) ^ (2 * m + 2) := by
    rw [hkpow]; have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp <;> ring
  have hL24 : (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 ≤ (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 :=
    pow_le_pow_right₀ hρ_b.1 (by norm_num)
  have hkdeg : (k : ℝ) ^ (m + 2) ≤ (k : ℝ) ^ (2 * m + 2) := pow_le_pow_right₀ hk1 (by omega)
  calc ρ / 2 * (|fallingCoeff (-1) (m + 1)| * (t ^ (m + 2))⁻¹)
      ≤ ((k : ℝ) ^ 2 * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2) *
          (((m + 1).factorial : ℝ) * (((r : ℝ) + 8) ^ (2 * (m + 2)) / (k : ℝ) ^ (2 * (m + 2)))) := h123
    _ = ((m + 1).factorial : ℝ) * ((r : ℝ) + 8) ^ (2 * (m + 2)) *
          (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 2 / (k : ℝ) ^ (2 * m + 2) := halg
    _ ≤ ((m + 1).factorial : ℝ) * ((r : ℝ) + 8) ^ (2 * (m + 2)) *
          (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 / (k : ℝ) ^ (m + 2) := by gcongr

/-- Pointwise derivative bound for `curvTower` on an active stencil interval. -/
private lemma abs_curvTower_le {k r j l : ℕ} {ρ t : ℝ}
    (hk : 1 ≤ k) (hρ : 1 ≤ ρ) (hact : ActiveStencil k r j)
    (ht : t ∈ Set.Icc (1 + (j : ℝ)) (1 + (j : ℝ) + (r : ℝ))) :
    |curvTower ρ l t| ≤
      curvConst r l * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4 / (k : ℝ) ^ l := by
  match l with
  | 0 => exact abs_curvTower_zero_le hk hρ hact ht
  | 1 => exact abs_curvTower_one_le hk hρ hact ht
  | m + 2 => exact abs_curvTower_high_le hk hρ hact ht

/-- The weight `ρ * pinCurv ρ` satisfies a stencil bound of degree four in `1 + |√ρ - k|`. -/
private lemma hasStencilBound_curv {k : ℕ} {ρ : ℝ} (hk : 1 ≤ k) (hρ : 1 ≤ ρ) :
    HasStencilBound k
      (fun r l => curvConst r l * (1 + |Real.sqrt ρ - (k : ℝ)|) ^ 4)
      (fun j => ρ * pinCurv ρ j) := by
  intro r j l m hact hlm
  change |(fwdDiff 1)^[l] (fun n : ℕ => curvTower ρ 0 (1 + (n : ℝ))) (j + m)| ≤ _
  rw [fwdDiff_iter_nat_sample]
  apply fwdDiff_one_abs_le_of_tower l (curvTower ρ) (1 + ((j + m : ℕ) : ℝ))
  · intro order _ t ht
    have hmem := subinterval_mem_stencil hlm ht
    have ht_pos : 0 < t := by linarith [(region_scale_bounds hk hact hmem).1]
    exact curvTower_hasDerivAt (by linarith) ht_pos order
  · intro t ht
    exact abs_curvTower_le hk hρ hact (subinterval_mem_stencil hlm ht)

/-- Pointwise products preserve stencil bounds using the recursive product bound. -/
private lemma hasStencilBound_mul {k : ℕ} (hk : 1 ≤ k) {B₁ B₂ : ℕ → ℕ → ℝ} {g₁ g₂ : ℕ → ℝ}
    (h₁ : HasStencilBound k B₁ g₁) (h₂ : HasStencilBound k B₂ g₂) :
    HasStencilBound k (fun r l => mulBound (B₁ r) (B₂ r) l) (fun j => g₁ j * g₂ j) := by
  intro r j l m hact hlm
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [← mulBound_div_pow (B₁ r) (B₂ r) hk_ne l]
  apply fwdDiff_mul_bound l g₁ g₂ (fun i => B₁ r i / (k : ℝ) ^ i)
    (fun i => B₂ r i / (k : ℝ) ^ i) (j + m)
  · intro i m' him'
    have hidx : j + m + m' = j + (m + m') := by omega
    rw [hidx]
    exact h₁ r j i (m + m') hact (by omega)
  · intro i m' him'
    have hidx : j + m + m' = j + (m + m') := by omega
    rw [hidx]
    exact h₂ r j i (m + m') hact (by omega)

/-- Multiplying two stencil bounds with powers `L ^ d₁` and `L ^ d₂` gives power `L ^ (d₁ + d₂)`. -/
private lemma hasStencilBound_mul_pow {k d₁ d₂ : ℕ} {L : ℝ} (hk : 1 ≤ k)
    {B₁ B₂ : ℕ → ℕ → ℝ} {g₁ g₂ : ℕ → ℝ}
    (h₁ : HasStencilBound k (fun r l => B₁ r l * L ^ d₁) g₁)
    (h₂ : HasStencilBound k (fun r l => B₂ r l * L ^ d₂) g₂) :
    HasStencilBound k (fun r l => mulBound (B₁ r) (B₂ r) l * L ^ (d₁ + d₂))
      (fun j => g₁ j * g₂ j) := by
  have hmul := hasStencilBound_mul hk h₁ h₂
  intro r j l m hact hlm
  have hbound := hmul r j l m hact hlm
  have hscale : mulBound (fun i => B₁ r i * L ^ d₁) (fun i => B₂ r i * L ^ d₂) l =
      mulBound (B₁ r) (B₂ r) l * L ^ (d₁ + d₂) := by
    rw [mulBound_scale_right, mulBound_scale_left, mul_assoc, ← pow_add]
  dsimp only at hbound ⊢
  rwa [hscale] at hbound

/-- Multiplying a symbol by a stencil-bounded weight and dividing by `L ^ n` preserves `IsSymbol 2`. -/
private lemma isSymbol_mul_div {k d n : ℕ} {L : ℝ} {Cf : ℕ → ℝ} {B : ℕ → ℕ → ℝ} {f g : ℕ → ℝ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hdn : d ≤ n)
    (hCf_nonneg : ∀ r, 0 ≤ Cf r) (hB_nonneg : ∀ r l, 0 ≤ B r l)
    (hf : IsSymbol 2 Cf k f)
    (hg : HasStencilBound k (fun r l => B r l * L ^ d) g) :
    IsSymbol 2 (fun r => mulBound Cf (B r) r) k (fun j => f j * g j / L ^ n) := by
  have hL_pos : 0 < L := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_, ?_⟩
  · intro j hne
    apply hf.supp j
    intro hf0; apply hne; simp [hf0]
  · intro r j
    rw [fwdDiff_iter_div_const, abs_div, abs_of_pos (pow_pos hL_pos n)]
    by_cases hact : ActiveStencil k r j
    · have hprod : |(fwdDiff 1)^[r] (fun m => f m * g m) j| ≤
          mulBound Cf (B r) r * L ^ d / (k : ℝ) ^ r := by
        have hstep := fwdDiff_mul_bound r f g
          (fun i => Cf i / (k : ℝ) ^ i) (fun l => B r l * L ^ d / (k : ℝ) ^ l) j
          (fun i m _ => hf.diff i (j + m)) (fun l m hlm => hg r j l m hact hlm)
        rwa [mulBound_div_pow Cf (fun l => B r l * L ^ d) hk_ne r, mulBound_scale_right] at hstep
      have hLn : L ^ d ≤ L ^ n := pow_le_pow_right₀ hL hdn
      have hmul_nonneg : 0 ≤ mulBound Cf (B r) r := mulBound_nonneg hCf_nonneg (hB_nonneg r) r
      rw [div_le_iff₀ (pow_pos hL_pos n)]
      calc |(fwdDiff 1)^[r] (fun m => f m * g m) j|
          ≤ mulBound Cf (B r) r * L ^ d / (k : ℝ) ^ r := hprod
        _ = (mulBound Cf (B r) r / (k : ℝ) ^ r) * L ^ d := by ring
        _ ≤ (mulBound Cf (B r) r / (k : ℝ) ^ r) * L ^ n :=
            mul_le_mul_of_nonneg_left hLn (div_nonneg hmul_nonneg (by positivity))
    · have hzero : ∀ shift ≤ r, f (j + shift) * g (j + shift) = 0 := by
        intro shift hshift
        have hnot : ¬ |Real.sqrt (1 + ((j + shift : ℕ) : ℝ)) - (k : ℝ)| ≤ 2 := fun h =>
          hact ⟨shift, hshift, h⟩
        have hf0 : f (j + shift) = 0 := by by_contra hne; exact hnot (hf.supp (j + shift) hne)
        simp [hf0]
      rw [fwdDiff_iter_eq_zero_on_stencil r j hzero, abs_zero, zero_div]
      exact div_nonneg (mulBound_nonneg hCf_nonneg (hB_nonneg r) r) (by positivity)

/-- Increasing the difference constant sequence preserves the symbol property. -/
private lemma isSymbol_mono {A : ℝ} {C₁ C₂ : ℕ → ℝ} {k : ℕ} {f : ℕ → ℝ}
    (hC : ∀ r, C₁ r ≤ C₂ r) (hf : IsSymbol A C₁ k f) :
    IsSymbol A C₂ k f :=
  ⟨hf.supp, fun r j => le_trans (hf.diff r j) (div_le_div_of_nonneg_right (hC r) (by positivity))⟩

/-- The window times one of the weights `v^{-s/2}`, `v^{-s/2} log v`, `ρ a v^{-s/2}`, `ρ a v^{-s/2} log v`,
`v = (1+j)/ρ`, `a = ½(log v - (v-1))`, is a symbol at the window number `k`, with constants that grow at most
like a power of `1 + |√ρ - k|`. -/
theorem isSymbol_window_weights {η : ℝ → ℝ} (hη : IsCutoff η) : ∃ (C : ℕ → ℝ) (n : ℕ),
    ∀ (k : ℕ) (ρ s : ℝ), 1 ≤ k → 1 ≤ ρ → |s| ≤ 1 →
      IsSymbol 2 C k (fun j => window η k j * pinMult s ρ j / (1 + |Real.sqrt ρ - k|) ^ n) ∧
      IsSymbol 2 C k (fun j => window η k j * (pinMult s ρ j * Real.log ((1 + (j : ℝ)) / ρ)) /
        (1 + |Real.sqrt ρ - k|) ^ n) ∧
      IsSymbol 2 C k (fun j => window η k j * (ρ * pinCurv ρ j * pinMult s ρ j) /
        (1 + |Real.sqrt ρ - k|) ^ n) ∧
      IsSymbol 2 C k (fun j => window η k j * (ρ * pinCurv ρ j * pinMult s ρ j *
        Real.log ((1 + (j : ℝ)) / ρ)) / (1 + |Real.sqrt ρ - k|) ^ n) := by
  obtain ⟨Cw, hCw⟩ := isSymbol_window hη
  have hCw_nonneg : ∀ r : ℕ, 0 ≤ Cw r := fun r => by
    have h := (hCw 1 le_rfl).diff r 0
    simp only [Nat.cast_one, one_pow, div_one] at h
    exact le_trans (abs_nonneg _) h
  let B1 : ℕ → ℕ → ℝ := pinMultConst
  let B2 : ℕ → ℕ → ℝ := fun r l => mulBound (pinMultConst r) (logRatioConst r) l
  let B3 : ℕ → ℕ → ℝ := fun r l => mulBound (curvConst r) (pinMultConst r) l
  let B4 : ℕ → ℕ → ℝ := fun r l => mulBound (B3 r) (logRatioConst r) l
  have hB1 : ∀ r l, 0 ≤ B1 r l := pinMultConst_nonneg
  have hB2 : ∀ r l, 0 ≤ B2 r l := fun r l => mulBound_nonneg (pinMultConst_nonneg r) (logRatioConst_nonneg r) l
  have hB3 : ∀ r l, 0 ≤ B3 r l := fun r l => mulBound_nonneg (curvConst_nonneg r) (pinMultConst_nonneg r) l
  have hB4 : ∀ r l, 0 ≤ B4 r l := fun r l => mulBound_nonneg (hB3 r) (logRatioConst_nonneg r) l
  let C : ℕ → ℝ := fun r =>
    max (max (mulBound Cw (B1 r) r) (mulBound Cw (B2 r) r))
      (max (mulBound Cw (B3 r) r) (mulBound Cw (B4 r) r))
  refine ⟨C, 8, fun k ρ s hk hρ hs => ?_⟩
  have hL : 1 ≤ 1 + |Real.sqrt ρ - (k : ℝ)| := (rho_k_bounds hk hρ).1
  have hw := hCw k hk
  have hg1 := hasStencilBound_pinMult hk hρ hs
  have hglog := hasStencilBound_logRatio hk hρ
  have hgcurv := hasStencilBound_curv hk hρ
  have hg2 := hasStencilBound_mul_pow hk hg1 hglog
  have hg3 := hasStencilBound_mul_pow hk hgcurv hg1
  have hg4 := hasStencilBound_mul_pow hk hg3 hglog
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isSymbol_mono (fun r => le_trans (le_max_left _ _) (le_max_left _ _))
      (isSymbol_mul_div hk hL (by omega) hCw_nonneg hB1 hw hg1)
  · exact isSymbol_mono (fun r => le_trans (le_max_right _ _) (le_max_left _ _))
      (isSymbol_mul_div hk hL (by omega) hCw_nonneg hB2 hw hg2)
  · exact isSymbol_mono (fun r => le_trans (le_max_left _ _) (le_max_right _ _))
      (isSymbol_mul_div hk hL (by omega) hCw_nonneg hB3 hw hg3)
  · exact isSymbol_mono (fun r => le_trans (le_max_right _ _) (le_max_right _ _))
      (isSymbol_mul_div hk hL (by omega) hCw_nonneg hB4 hw hg4)

end LaughlinFQHE.Plane
