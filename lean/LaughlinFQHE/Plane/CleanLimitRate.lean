/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-!
# The telescoping estimate behind the rate `O(1/N)`

A functional that is small of order `r^c / x²` on the slot algebras of the disks `B_r(0)` with
`C r^b < 3 x` is small of order `1 / x²` on observables that these algebras approximate fast enough.
A sequence with increments of order `1 / n²` converges with rate `1 / n`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open Filter Topology

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅)

lemma slotAlgebra_mono (x : ℂ) {r s : ℝ} (h : r ≤ s) : F.slotAlgebra x r ≤ F.slotAlgebra x s := by
  refine StarAlgebra.adjoin_mono ?_
  rintro A ⟨y, hy, rfl⟩
  exact ⟨y, hy.trans h, rfl⟩

-- The norm of one dyadic increment, weighted with the power of the radius `2 r`.
private lemma increment_le {A X Y : 𝔅} {M c r : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hr0 : 0 < r)
    (hX : ‖A - X‖ * r ^ c * r ≤ 2 * M) (hY : ‖A - Y‖ * (2 * r) ^ c * (2 * r) ≤ 2 * M) :
    (2 * r) ^ c * ‖Y - X‖ ≤ 2 ^ c * (3 * M / r) := by
  have hP : (1 : ℝ) ≤ 2 ^ c := Real.one_le_rpow (by norm_num) hc
  rw [Real.mul_rpow (by norm_num) hr0.le] at hY ⊢
  have h7 : ‖Y - X‖ ≤ ‖A - X‖ + ‖A - Y‖ := by
    have := norm_sub_le (A - X) (A - Y)
    rwa [sub_sub_sub_cancel_left] at this
  have h8 : ‖A - X‖ * r ^ c ≤ 2 * M / r := (le_div_iff₀ hr0).mpr hX
  have h9 : ‖A - Y‖ * (2 ^ c * r ^ c) ≤ M / r := by
    rw [le_div_iff₀ hr0]
    linarith
  have h11 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 2 ^ c * r ^ c)
  have h12 := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 ^ c)
  have h13 := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ M / r)
  have e : (2 : ℝ) ^ c * (3 * M / r) = 2 ^ c * (2 * M / r) + 2 ^ c * (M / r) := by ring
  rw [e]
  linarith

-- The start of the telescope.
private lemma start_le {A X : 𝔅} {M c : ℝ} (hc : 0 ≤ c) (hA : ‖A‖ ≤ M)
    (hX : ‖A - X‖ * (2 : ℝ) ^ c * 2 ≤ 2 * M) : 2 ^ c * ‖X‖ ≤ 2 ^ c * (M * (5 - 6 / 2)) := by
  have hP : (1 : ℝ) ≤ 2 ^ c := Real.one_le_rpow (by norm_num) hc
  have hM : 0 ≤ M := (norm_nonneg A).trans hA
  have h4 : ‖X‖ ≤ ‖A‖ + ‖A - X‖ := by
    have := norm_sub_le A (A - X)
    rwa [sub_sub_cancel] at this
  nlinarith [mul_le_mul_of_nonneg_left (h4.trans (add_le_add_left hA _)) (zero_le_one.trans hP),
    mul_le_mul_of_nonneg_right hP hM]

-- The functional on the dyadic approximants: the increments sum up like a geometric series.
private lemma telescope_dyadic {d : 𝔅 →L[ℂ] ℂ} {A : 𝔅} {M b c C G x : ℝ} (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hd : ∀ (r : ℝ) (X : 𝔅), 2 ≤ r → C * r ^ b < 3 * x → X ∈ F.slotAlgebra 0 r →
      ‖d X‖ ≤ G * r ^ c * ‖X‖)
    (hA : ‖A‖ ≤ M) {B : ℕ → 𝔅} (hB : ∀ k, B k ∈ F.slotAlgebra 0 (2 ^ (k + 1)))
    (hB1 : ∀ k, ‖A - B k‖ * ((2 : ℝ) ^ (k + 1)) ^ c * 2 ^ (k + 1) ≤ 2 * M) (m : ℕ)
    (hm : C * ((2 : ℝ) ^ (m + 1)) ^ b < 3 * x) :
    ‖d (B m)‖ ≤ G * (2 ^ c * (M * (5 - 6 / 2 ^ (m + 1)))) := by
  have h2 : ∀ k : ℕ, (2 : ℝ) ≤ 2 ^ (k + 1) := fun k => by
    rw [pow_succ]
    linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := k)]
  induction m with
  | zero =>
    have h3 := hB1 0
    have h5 := hd (2 ^ (0 + 1)) (B 0) (h2 0) hm (hB 0)
    rw [zero_add, pow_one] at h3 h5 ⊢
    rw [mul_assoc] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left (start_le hc hA h3) hG)
  | succ m ih =>
    have h5 := hB1 (m + 1)
    have hs : (2 : ℝ) ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
    have hr0 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    have h3 := ih (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr0.le (by rw [hs]; linarith) hb) hC) hm)
    have h6 := hd _ _ (h2 (m + 1)) hm
      (sub_mem (hB _) (F.slotAlgebra_mono 0 (by rw [hs]; linarith) (hB m)))
    rw [hs] at h5 h6 ⊢
    have h10 := mul_le_mul_of_nonneg_left
      (increment_le hc ((norm_nonneg A).trans hA) hr0 (hB1 m) h5) hG
    have h14 := norm_add_le (d (B m)) (d (B (m + 1) - B m))
    rw [← map_add, add_sub_cancel] at h14
    have e2 : G * (2 ^ c * (M * (5 - 6 / (2 * 2 ^ (m + 1))))) =
        G * (2 ^ c * (M * (5 - 6 / 2 ^ (m + 1)))) + G * (2 ^ c * (3 * M / 2 ^ (m + 1))) := by
      field_simp
      ring
    rw [e2]
    linarith

-- The largest dyadic radius below the threshold.
private lemma exists_dyadic {b C y : ℝ} (hb : 0 < b) (hC : 0 < C) (h : C * 2 ^ b < y) :
    ∃ m : ℕ, C * ((2 : ℝ) ^ (m + 1)) ^ b < y ∧ y ≤ C * 2 ^ b * ((2 : ℝ) ^ (m + 1)) ^ b := by
  have hex : ∃ m : ℕ, y ≤ C * ((2 : ℝ) ^ (m + 1)) ^ b := by
    have h1 : Tendsto (fun m : ℕ => C * ((2 : ℝ) ^ (m + 1)) ^ b) atTop atTop :=
      ((tendsto_rpow_atTop hb).comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp
        (tendsto_add_atTop_nat 1))).const_mul_atTop hC
    exact (h1.eventually_ge_atTop y).exists
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have h1 := Nat.find_spec hex
    rw [h0, zero_add, pow_one] at h1
    linarith
  refine ⟨m, not_le.mp (Nat.find_min hex (by omega)), ?_⟩
  have h1 := Nat.find_spec hex
  rw [hm, pow_succ _ (m + 1), mul_comm _ (2 : ℝ), Real.mul_rpow (by norm_num) (by positivity),
    ← mul_assoc] at h1
  exact h1

/-- The constant of the telescoping estimate. -/
noncomputable def rateConst (b c C E : ℝ) : ℝ := 5 * E * 2 ^ c + 4 * (C * 2 ^ b / 3) ^ 2

-- Above the largest dyadic radius the approximation error is `O(1/x²)`.
private lemma tail_le {M b C x R e : ℝ} (hx : 0 < x) (he : 0 ≤ e) (hR : e * R ^ 2 ≤ 2 * M)
    (h : 3 * x ≤ C * 2 ^ b * R) : e * x ^ 2 ≤ 2 * M * (C * 2 ^ b / 3) ^ 2 := by
  have h6 : x ^ 2 ≤ (C * 2 ^ b / 3) ^ 2 * R ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx.le (by linarith) 2
  have h8 := mul_le_mul_of_nonneg_left h6 he
  have h9 := mul_le_mul_of_nonneg_right hR (sq_nonneg (C * 2 ^ b / 3))
  linarith

/-- **The telescoping estimate.** -/
lemma norm_le_of_dyadic {d : 𝔅 →L[ℂ] ℂ} {A : 𝔅} {M b c C E x : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (hC : 0 < C) (hE : 0 ≤ E) (hx : 0 < x) (hd2 : ∀ X, ‖d X‖ ≤ 2 * ‖X‖)
    (hd : ∀ (r : ℝ) (X : 𝔅), 2 ≤ r → C * r ^ b < 3 * x → X ∈ F.slotAlgebra 0 r →
      ‖d X‖ ≤ E / x ^ 2 * r ^ c * ‖X‖)
    (hA : ‖A‖ ≤ M) {B : ℕ → 𝔅} (hB : ∀ k, B k ∈ F.slotAlgebra 0 (2 ^ (k + 1)))
    (hB1 : ∀ k, ‖A - B k‖ * ((2 : ℝ) ^ (k + 1)) ^ c * 2 ^ (k + 1) ≤ 2 * M)
    (hB2 : ∀ k, ‖A - B k‖ * (((2 : ℝ) ^ (k + 1)) ^ b) ^ 2 ≤ 2 * M) :
    ‖d A‖ ≤ rateConst b c C E * M / x ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg A).trans hA
  have hx2 : 0 < x ^ 2 := by positivity
  have h0 : 0 ≤ 5 * E * 2 ^ c * M := by positivity
  rw [le_div_iff₀ hx2, rateConst]
  rcases le_or_gt (3 * x) (C * 2 ^ b) with h | h
  · have h1 := tail_le (M := M / 2) (b := b) (C := C) (R := 1) hx (norm_nonneg A) (by linarith)
      (by linarith)
    have h2 := mul_le_mul_of_nonneg_right (hd2 A) hx2.le
    have h3 : 0 ≤ (C * 2 ^ b / 3) ^ 2 * M := by positivity
    linarith
  · obtain ⟨m, h1, h2⟩ := exists_dyadic hb hC h
    have h3 := F.telescope_dyadic hc hb.le hC.le (by positivity : 0 ≤ E / x ^ 2) hd hA hB hB1 m h1
    have h4 : ‖d (B m)‖ * x ^ 2 ≤ 5 * E * 2 ^ c * M := by
      have h5 : M * (5 - 6 / 2 ^ (m + 1)) ≤ M * 5 := mul_le_mul_of_nonneg_left
        (by linarith [show (0 : ℝ) ≤ 6 / 2 ^ (m + 1) by positivity]) hM
      calc ‖d (B m)‖ * x ^ 2 ≤ E / x ^ 2 * (2 ^ c * (M * 5)) * x ^ 2 := by
            refine mul_le_mul_of_nonneg_right (h3.trans ?_) hx2.le
            gcongr
        _ = 5 * E * 2 ^ c * M := by field_simp
    have h7 := tail_le hx (norm_nonneg (A - B m)) (hB2 m) h2
    have h10 := norm_add_le (d (B m)) (d (A - B m))
    rw [← map_add, add_sub_cancel] at h10
    have h12 := mul_le_mul_of_nonneg_right (h10.trans (add_le_add_right (hd2 _) _)) hx2.le
    linarith

/-- Increments of order `1/n²` give differences of order `1/n`. -/
lemma norm_sub_le_of_step {u : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T) {n₀ : ℕ} (h0 : 1 ≤ n₀)
    (h : ∀ n, n₀ ≤ n → ‖u (n + 1) - u n‖ ≤ T / (n : ℝ) ^ 2) {n : ℕ} (hn : n₀ ≤ n) (k : ℕ) :
    ‖u (n + k) - u n‖ ≤ 2 * T * (1 / n - 1 / (n + k : ℕ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := h (n + k) (by omega)
    have hp : (1 : ℝ) ≤ (n + k : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + k)
    have h2 : ‖u (n + (k + 1)) - u n‖ ≤ ‖u (n + k + 1) - u (n + k)‖ + ‖u (n + k) - u n‖ := by
      have := norm_add_le (u (n + k + 1) - u (n + k)) (u (n + k) - u n)
      rwa [sub_add_sub_cancel] at this
    have h3 : T / ((n + k : ℕ) : ℝ) ^ 2 ≤
        2 * T * (1 / (n + k : ℕ) - 1 / (n + (k + 1) : ℕ)) := by
      have e : ((n + (k + 1) : ℕ) : ℝ) = ((n + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e]
      generalize ((n + k : ℕ) : ℝ) = p at hp ⊢
      have hp0 : 0 < p := by linarith
      have e2 : 2 * T * (1 / p - 1 / (p + 1)) = T * (2 / (p * (p + 1))) := by
        field_simp
        ring
      rw [e2, div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hT
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Increments of order `1/n²` give a limit with rate `1/n`. -/
lemma exists_limit_of_step {u : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T) {n₀ : ℕ} (h0 : 1 ≤ n₀)
    (h : ∀ n, n₀ ≤ n → ‖u (n + 1) - u n‖ ≤ T / (n : ℝ) ^ 2) :
    ∃ z, Tendsto u atTop (𝓝 z) ∧ ∀ n, n₀ ≤ n → ‖u n - z‖ ≤ 2 * T / n := by
  have h1 : ∀ n, n₀ ≤ n → ∀ k, ‖u (n + k) - u n‖ ≤ 2 * T / n := fun n hn k => by
    refine (norm_sub_le_of_step hT h0 h hn k).trans ?_
    rw [div_eq_mul_one_div (2 * T)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    linarith [show (0 : ℝ) ≤ 1 / (n + k : ℕ) by positivity]
  have h2 : CauchySeq u := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * T / ε)
    refine ⟨max n₀ (n₁ + 1), fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hp : (0 : ℝ) < (max n₀ (n₁ + 1) : ℕ) := by
      exact_mod_cast (by omega : 0 < max n₀ (n₁ + 1))
    have h3 : (n₁ : ℝ) ≤ (max n₀ (n₁ + 1) : ℕ) := by
      exact_mod_cast (by omega : n₁ ≤ max n₀ (n₁ + 1))
    rw [dist_eq_norm]
    refine (h1 _ (le_max_left _ _) k).trans_lt ?_
    rw [div_lt_iff₀ hp]
    rw [div_lt_iff₀ hε] at hn₁
    nlinarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨z, hz, fun n hn => ?_⟩
  have h3 : Tendsto (fun k => ‖u (n + k) - u n‖) atTop (𝓝 ‖z - u n‖) :=
    ((hz.comp (tendsto_add_atTop_nat n)).congr fun k => by
      rw [Function.comp_apply, add_comm]).sub_const _ |>.norm
  rw [norm_sub_rev]
  exact le_of_tendsto h3 (Eventually.of_forall (h1 n hn))

end LaughlinFQHE.Plane.SlotFermions
