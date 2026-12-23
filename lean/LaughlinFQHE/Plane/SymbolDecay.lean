/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.SymbolSteps

/-!
# Symbols paired with coherent coefficients decay

If `c` satisfies the recursion `√(j+1) c_{j+1} = w √(1-εj) c_j` of a coherent state (plane: `ε = 0`)
and `∑ |c_j|² ≤ 1`, then `P(f) = ∑ f(j) e^{ijθ} c_j` is at most `B √k (1 + |w e^{iθ} - ρ_k|)^{-D}` for
every symbol `f`, `ρ_k = √(m/(1-εm))`, `m = k² - 1`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate

/-- The recursion of coherent coefficients at inverse flux `ε`. -/
structure IsCoherent (ε : ℝ) (w : ℂ) (c : ℕ → ℂ) : Prop where
  step : ∀ j : ℕ, ε * j ≤ 1 →
    (Real.sqrt ((j : ℝ) + 1) : ℂ) * c (j + 1) = w * (Real.sqrt (1 - ε * j) : ℂ) * c j
  bound : ∀ s : Finset ℕ, ∑ j ∈ s, ‖c j‖ ^ 2 ≤ 1

/-- `P(f) = ∑_j f(j) e^{ijθ} c_j`. -/
noncomputable def pairing (θ : ℝ) (c : ℕ → ℂ) (f : ℕ → ℝ) : ℂ :=
  ∑' j : ℕ, (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) * c j

lemma IsSymbol.eq_zero {A : ℝ} {C : ℕ → ℝ} {k : ℕ} {f : ℕ → ℝ} (h : IsSymbol A C k f) {j : ℕ}
    (hj : ((k : ℝ) + A) ^ 2 < 1 + j) (hA : 0 ≤ (k : ℝ) + A) : f j = 0 := by
  by_contra h1
  have h2 := (abs_le.mp (h.supp j h1)).2
  have h3 : Real.sqrt (1 + (j : ℝ)) ≤ k + A := by linarith
  have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + j by positivity)
  nlinarith [Real.sqrt_nonneg (1 + (j : ℝ))]

lemma IsSymbol.bdd {A : ℝ} {C : ℕ → ℝ} {k : ℕ} {f : ℕ → ℝ} (h : IsSymbol A C k f) (j : ℕ) :
    |f j| ≤ C 0 := by simpa using h.diff 0 j

lemma IsSymbol.finite {A : ℝ} {C : ℕ → ℝ} {k : ℕ} {f : ℕ → ℝ} (h : IsSymbol A C k f) (hA : 0 ≤ A) :
    ∀ j ∉ Finset.range (⌊((k : ℝ) + A) ^ 2⌋₊ + 1), f j = 0 := by
  intro j hj
  refine h.eq_zero ?_ (by positivity)
  rw [Finset.mem_range, not_lt] at hj
  have h1 := Nat.lt_floor_add_one (((k : ℝ) + A) ^ 2)
  have h2 : ((⌊((k : ℝ) + A) ^ 2⌋₊ : ℝ) + 1) ≤ j := by exact_mod_cast hj
  linarith

/-- The support of a symbol at `k` has at most `4 (A+1) (k+A+1)` elements. -/
lemma IsSymbol.support_card {A : ℝ} {C : ℕ → ℝ} {k : ℕ} {f : ℕ → ℝ} (h : IsSymbol A C k f)
    (hA : 0 ≤ A) (s : Finset ℕ) :
    ((s.filter fun j => f j ≠ 0).card : ℝ) ≤ 4 * (A + 1) * (k + A + 1) := by
  set lo : ℝ := max ((k : ℝ) - A) 0 ^ 2 with hlo
  set hi : ℝ := ((k : ℝ) + A) ^ 2 with hhi
  have hsub : (s.filter fun j => f j ≠ 0) ⊆ Finset.Icc (⌈lo - 1⌉₊) (⌊hi⌋₊) := by
    intro j hj
    have h1 := h.supp j (Finset.mem_filter.mp hj).2
    have h2 := abs_le.mp h1
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + j by positivity)
    have h4 := Real.sqrt_nonneg (1 + (j : ℝ))
    rw [Finset.mem_Icc]
    constructor
    · refine Nat.ceil_le.mpr ?_
      have h5 : max ((k : ℝ) - A) 0 ≤ Real.sqrt (1 + (j : ℝ)) := max_le (by linarith) h4
      have h6 : lo ≤ Real.sqrt (1 + (j : ℝ)) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h5 2
      linarith
    · refine Nat.le_floor ?_
      have h6 : Real.sqrt (1 + (j : ℝ)) ^ 2 ≤ hi := pow_le_pow_left₀ h4 (by linarith) 2
      linarith
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : ((s.filter fun j => f j ≠ 0).card : ℝ) ≤ hi + 1 - (lo - 1) := by
    have h3 : ((s.filter fun j => f j ≠ 0).card : ℝ) ≤ ((⌊hi⌋₊ + 1 - ⌈lo - 1⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast h1
    refine h3.trans ?_
    rcases le_total (⌈lo - 1⌉₊) (⌊hi⌋₊ + 1) with h4 | h4
    · rw [Nat.cast_sub h4]
      have h5 := Nat.floor_le (show 0 ≤ hi by positivity)
      have h6 := Nat.le_ceil (lo - 1)
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le h4]
      have h5 : lo ≤ hi := by
        refine pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by positivity)) 2
      push_cast
      linarith
  refine h2.trans ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases le_total ((k : ℝ) - A) 0 with h3 | h3
  · rw [hlo, max_eq_right h3, hhi]
    nlinarith
  · rw [hlo, max_eq_left h3, hhi]
    nlinarith

lemma pairing_eq_sum {A : ℝ} {C : ℕ → ℝ} {k : ℕ} {f : ℕ → ℝ} (h : IsSymbol A C k f) (hA : 0 ≤ A)
    (θ : ℝ) (c : ℕ → ℂ) {n : ℕ} (hn : ⌊((k : ℝ) + A) ^ 2⌋₊ + 1 ≤ n) :
    pairing θ c f = ∑ j ∈ Finset.range n, (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) * c j :=
  tsum_eq_sum fun j hj => by
    rw [h.finite hA j fun h1 => hj (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp h1) hn))]
    simp

/-- The bound without decay: `|P(f)| ≤ C₀ √(#support)`. -/
lemma norm_pairing_le {A : ℝ} {C : ℕ → ℝ} {k : ℕ} {f : ℕ → ℝ} (h : IsSymbol A C k f) (hA : 0 ≤ A)
    {ε : ℝ} {w : ℂ} {c : ℕ → ℂ} (hc : IsCoherent ε w c) (θ : ℝ) :
    ‖pairing θ c f‖ ≤ C 0 * Real.sqrt (4 * (A + 1) * (k + A + 1)) := by
  classical
  have hC : 0 ≤ C 0 := (abs_nonneg _).trans (h.bdd 0)
  rw [pairing_eq_sum h hA θ c le_rfl]
  set s := Finset.range (⌊((k : ℝ) + A) ^ 2⌋₊ + 1)
  have h1 : ‖∑ j ∈ s, (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) * c j‖ ≤
      ∑ j ∈ s.filter (fun j => f j ≠ 0), C 0 * ‖c j‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h2
    · rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h.bdd j) (norm_nonneg _)
    · rw [not_not] at h2
      rw [h2]; simp
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine Real.le_sqrt_of_sq_le ?_
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (s.filter fun j => f j ≠ 0) (fun _ => (1 : ℝ))
    fun j => ‖c j‖
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h4 := hc.bound (s.filter fun j => f j ≠ 0)
  have h5 := h.support_card hA s
  have h6 : (0 : ℝ) ≤ ((s.filter fun j => f j ≠ 0).card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The exact identity of one step: `(w e^{iθ} - ρ) P(f) = P(T f)`. -/
lemma pairing_lowerStep {A A' : ℝ} {C C' : ℕ → ℝ} {k : ℕ} {f : ℕ → ℝ} (h : IsSymbol A C k f)
    (hA : 0 ≤ A) (hAA : A ≤ A') {ε : ℝ} (hε : 0 ≤ ε) (hεk : ε * ((k : ℝ) + A') ^ 2 ≤ 1 / 2)
    (h' : IsSymbol A' C' k (lowerStep ε k f)) {w : ℂ} {c : ℕ → ℂ} (hc : IsCoherent ε w c) (θ : ℝ) :
    (w * Complex.exp (Complex.I * θ) -
        (Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) : ℂ)) * pairing θ c f =
      pairing θ c (lowerStep ε k f) := by
  set n := ⌊((k : ℝ) + A') ^ 2⌋₊ + 1 with hn
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn1 : ⌊((k : ℝ) + A) ^ 2⌋₊ + 1 ≤ n :=
    Nat.succ_le_succ (Nat.floor_le_floor (pow_le_pow_left₀ (by positivity) (by linarith) 2))
  rw [pairing_eq_sum h' (hA.trans hAA) θ c (Nat.le_succ n), pairing_eq_sum h hA θ c hn1]
  set ρ := Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1)))
  set E : ℕ → ℂ := fun j => Complex.exp (Complex.I * (j * θ : ℝ)) with hE
  have hEs : ∀ j, E (j + 1) = E j * Complex.exp (Complex.I * θ) := fun j => by
    rw [hE]
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfn : f n = 0 := h.finite hA n fun h1 => by
    have := Finset.mem_range.mp h1
    omega
  have h1 : ∑ j ∈ Finset.range (n + 1), (lowerStep ε k f j : ℂ) * E j * c j =
      ∑ j ∈ Finset.range n, (f j : ℂ) * E j * c j * (w * Complex.exp (Complex.I * θ)) -
        ρ * ∑ j ∈ Finset.range n, (f j : ℂ) * E j * c j := by
    have e1 : ∀ j ∈ Finset.range (n + 1), (lowerStep ε k f j : ℂ) * E j * c j =
        ((if j = 0 then 0 else Real.sqrt j *
          (f (j - 1) / Real.sqrt (1 - ε * ((j : ℝ) - 1))) : ℝ) : ℂ) * E j * c j -
          ρ * ((f j : ℂ) * E j * c j) := fun j _ => by
      unfold lowerStep
      push_cast
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_range_succ (fun j => (f j : ℂ) * E j * c j), hfn, Finset.sum_range_succ']
    simp only [Complex.ofReal_zero, zero_mul, add_zero, ite_true, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hfj : f j = 0
    · simp [hfj]
    have hj1 : (1 : ℝ) + j ≤ (k + A) ^ 2 := by
      by_contra h2
      exact hfj (h.eq_zero (not_le.mp h2) (by positivity))
    have hj2 : ε * j ≤ 1 / 2 := by
      have h3 : (j : ℝ) ≤ (k + A') ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left h3 hε).trans hεk
    have hstep := hc.step j (by linarith)
    have hs : (Real.sqrt (1 - ε * j) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    have e2 : ((((j + 1 : ℕ) : ℝ)) - 1) = j := by push_cast; ring
    rw [e2, hEs]
    push_cast
    calc (Real.sqrt ((j : ℝ) + 1) : ℂ) * ((f j : ℂ) / (Real.sqrt (1 - ε * j) : ℂ)) *
          (E j * Complex.exp (Complex.I * θ)) * c (j + 1)
        = (f j : ℂ) / (Real.sqrt (1 - ε * j) : ℂ) * (E j * Complex.exp (Complex.I * θ)) *
          ((Real.sqrt ((j : ℝ) + 1) : ℂ) * c (j + 1)) := by ring
      _ = _ := by rw [hstep]; field_simp
  rw [h1, ← Finset.sum_mul]
  ring

/-- **Decay of the pairing of symbols with coherent coefficients.** -/
theorem symbol_decay (A : ℝ) (hA : 0 ≤ A) (C : ℕ → ℝ) (D : ℕ) : ∃ A' B : ℝ, A ≤ A' ∧ 0 ≤ B ∧
    ∀ (k : ℕ) (ε θ : ℝ) (w : ℂ) (c : ℕ → ℂ) (f : ℕ → ℝ), 1 ≤ k → 0 ≤ ε →
      ε * ((k : ℝ) + A') ^ 2 ≤ 1 / 2 → IsCoherent ε w c → IsSymbol A C k f →
      ‖w * Complex.exp (Complex.I * θ) -
          (Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) : ℂ)‖ ^ D *
        ‖pairing θ c f‖ ≤ B * Real.sqrt k := by
  induction D generalizing A C with
  | zero =>
    refine ⟨A, |C 0| * Real.sqrt (4 * (A + 1) * (A + 2)), le_rfl, by positivity, ?_⟩
    intro k ε θ w c f hk _ _ hc hf
    rw [pow_zero, one_mul]
    refine (norm_pairing_le hf hA hc θ).trans ?_
    rw [mul_assoc |C 0|, ← Real.sqrt_mul (by positivity)]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (abs_nonneg _)
    rw [mul_assoc (4 * (A + 1))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  | succ D ih =>
    obtain ⟨A₁, C₁, hA₁, hstep⟩ := IsSymbol.steps A C
    obtain ⟨A', B, hA', hB, hdec⟩ := ih A₁ (hA.trans hA₁) C₁
    refine ⟨A', B, hA₁.trans hA', hB, ?_⟩
    intro k ε θ w c f hk hε hεk hc hf
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hεk1 : ε * ((k : ℝ) + A₁) ^ 2 ≤ 1 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hε) hεk
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h1 := (hstep k ε f hk hε hεk1 hf).1
    have h2 := hdec k ε θ w c (lowerStep ε k f) hk hε hεk hc h1
    rw [← pairing_lowerStep hf hA hA₁ hε hεk1 h1 hc θ, norm_mul, ← mul_assoc, ← pow_succ] at h2
    exact h2

end LaughlinFQHE.Plane
