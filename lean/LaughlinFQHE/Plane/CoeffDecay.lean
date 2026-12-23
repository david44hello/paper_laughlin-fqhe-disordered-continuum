/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Plane.Coordinates
public import LaughlinFQHE.Plane.SymbolDecay
public import LaughlinFQHE.Plane.SymbolWindow

/-!
# Frame coefficients of translated orbitals decay (Lemma 2.3, (2.15))

`⟨k_z, z_x⟩` and `⟨W_z ϕ_1, z_x⟩` are `O((1 + |z - x|)^{-D})` for every `D`, uniformly in `z` and in the
slot `x`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate

/-! ## 1. Coherent coefficients -/

lemma sqrt_factorial_succ (j : ℕ) : Real.sqrt ((j + 1).factorial : ℝ) =
    Real.sqrt ((j : ℝ) + 1) * Real.sqrt (j.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  push_cast
  rfl

/-- The coefficients of `k_z` satisfy the recursion of a coherent state. -/
lemma isCoherent_coherentCoeff (z : ℂ) :
    IsCoherent 0 (conj z / (Real.sqrt 2 : ℂ)) (coherentCoeff z) where
  step j _ := by
    rw [zero_mul, sub_zero, Real.sqrt_one, Complex.ofReal_one, mul_one]
    simp only [coherentCoeff]
    rw [sqrt_factorial_succ, Complex.ofReal_mul, pow_succ]
    have h2 : (Real.sqrt ((j : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have h3 : (Real.sqrt (j.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  bound s := by
    have h := hasSum_braket (isLLL_coherentState z) (isLLL_coherentState z)
    have h1 : braket (coherentState z) (coherentState z) = 1 := by
      rw [coherentState_eq_magTrans, braket_magTrans (isLLL_fockBargmann 0) (isLLL_fockBargmann 0),
        braket_fockBargmann, if_pos rfl]
    rw [h1] at h
    have h2 : HasSum (fun j => ‖coherentCoeff z j‖ ^ 2) 1 := by
      have h3 := Complex.hasSum_re h
      rw [Complex.one_re] at h3
      refine h3.congr_fun fun j => ?_
      rw [coeff_coherentState, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    exact sum_le_hasSum s (fun _ _ => by positivity) h2

/-- `⟨ϕ_j, W_z ϕ_1⟩ = √j c_{j-1}(z) - (z/√2) c_j(z)`. -/
lemma magTransMatrixElem_one (z : ℂ) (j : ℕ) : magTransMatrixElem 1 j z =
    (Real.sqrt (j : ℝ) : ℂ) * coherentCoeff z (j - 1) -
      z / (Real.sqrt 2 : ℂ) * coherentCoeff z j := by
  cases j with
  | zero =>
    simp only [magTransMatrixElem, coherentCoeff]
    simp
    ring
  | succ n =>
    have h1 : min 1 (n + 1) + 1 = 2 := by omega
    have h2 : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have h3 : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have h4 : ((n.factorial : ℕ) : ℂ) =
        (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
    have h5 : (n : ℂ) + 1 = (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    have h6 : (((n + 1).factorial : ℕ) : ℂ) =
        ((Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) *
          ((Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, h4, ← h5]
      push_cast
      rfl
    have h7 : Real.sqrt (((n + 1).factorial : ℝ) / ((1 : ℕ).factorial : ℝ)) =
        Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
      rw [Nat.factorial_one, Nat.cast_one, div_one, sqrt_factorial_succ]
    have h8 : Real.sqrt ((n + 1 : ℕ) : ℝ) = Real.sqrt ((n : ℝ) + 1) := by push_cast; rfl
    simp only [magTransMatrixElem, coherentCoeff]
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, h7, h8,
      sqrt_factorial_succ]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      zero_add, pow_one, Nat.sub_self, pow_zero, Nat.add_sub_cancel, Complex.ofReal_mul]
    rw [h6, h4]
    generalize Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) = e
    generalize conj z / (Real.sqrt 2 : ℂ) = w
    generalize hs : (Real.sqrt ((n : ℝ) + 1) : ℂ) = s at h2 ⊢
    generalize ht : (Real.sqrt (n.factorial : ℝ) : ℂ) = t at h3 ⊢
    rw [neg_div]
    generalize z / (Real.sqrt 2 : ℂ) = v
    field_simp
    ring

/-! ## 2. Pairings with symbols -/

lemma one_add_pow_le_two_pow {u : ℝ} (hu : 0 ≤ u) (D : ℕ) : (1 + u) ^ D ≤ 2 ^ D * (1 + u ^ D) := by
  have h0 : 0 ≤ u ^ D := by positivity
  rcases le_total u 1 with h | h
  · calc (1 + u) ^ D ≤ 2 ^ D := pow_le_pow_left₀ (by positivity) (by linarith) D
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  · calc (1 + u) ^ D ≤ (2 * u) ^ D := pow_le_pow_left₀ (by positivity) (by linarith) D
      _ = 2 ^ D * u ^ D := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The distance of `z` from the center `√(2m) e^{iθ}`. -/
lemma norm_sub_center (z : ℂ) (θ : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ‖z - (Real.sqrt (2 * m) : ℂ) * Complex.exp (Complex.I * θ)‖ =
      Real.sqrt 2 * ‖conj z / (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ) -
        (Real.sqrt m : ℂ)‖ := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hexp : Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hn : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have h3 : conj (z - (Real.sqrt (2 * m) : ℂ) * Complex.exp (Complex.I * θ)) =
      conj z - (Real.sqrt (2 * m) : ℂ) * Complex.exp (-(Complex.I * θ)) := by
    rw [map_sub, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
  have h4 : (Real.sqrt 2 : ℂ) * (conj z / (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ) -
      (Real.sqrt m : ℂ)) =
      (conj z - (Real.sqrt (2 * m) : ℂ) * Complex.exp (-(Complex.I * θ))) *
        Complex.exp (Complex.I * θ) := by
    rw [sub_mul, mul_assoc _ (Complex.exp (-(Complex.I * θ))), hexp, mul_one,
      Real.sqrt_mul (by norm_num), Complex.ofReal_mul, mul_sub]
    congr 1
    field_simp
  have h5 : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  calc _ = ‖conj (z - (Real.sqrt (2 * m) : ℂ) * Complex.exp (Complex.I * θ))‖ :=
        (Complex.norm_conj _).symm
    _ = ‖(conj z - (Real.sqrt (2 * m) : ℂ) * Complex.exp (-(Complex.I * θ))) *
          Complex.exp (Complex.I * θ)‖ := by rw [h3, norm_mul, hn, mul_one]
    _ = _ := by rw [← h4, norm_mul, h5]

lemma num_sq_sub_one_nonneg {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- Pairings of the coherent coefficients with a class of symbols decay. -/
lemma pairing_decay (A : ℝ) (hA : 0 ≤ A) (C : ℕ → ℝ) (D : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (k : ℕ) (θ : ℝ) (z : ℂ) (f : ℕ → ℝ), 1 ≤ k → IsSymbol A C k f →
      (1 + ‖z - (Real.sqrt (2 * ((k : ℝ) ^ 2 - 1)) : ℂ) * Complex.exp (Complex.I * θ)‖) ^ D *
        ‖pairing θ (coherentCoeff z) f‖ ≤ B * Real.sqrt k := by
  obtain ⟨A₀, B₀, -, hB₀, h₀⟩ := symbol_decay A hA C 0
  obtain ⟨A₁, B₁, -, hB₁, h₁⟩ := symbol_decay A hA C D
  refine ⟨2 ^ D * (B₀ + Real.sqrt 2 ^ D * B₁), by positivity, fun k θ z f hk hf => ?_⟩
  have e0 := h₀ k 0 θ _ _ f hk le_rfl (by rw [zero_mul]; norm_num) (isCoherent_coherentCoeff z) hf
  have e1 := h₁ k 0 θ _ _ f hk le_rfl (by rw [zero_mul]; norm_num) (isCoherent_coherentCoeff z) hf
  rw [zero_mul, sub_zero, div_one] at e0 e1
  rw [pow_zero, one_mul] at e0
  rw [norm_sub_center z θ (num_sq_sub_one_nonneg hk)]
  set u := ‖conj z / (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ) -
    (Real.sqrt ((k : ℝ) ^ 2 - 1) : ℂ)‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have h2 := one_add_pow_le_two_pow (mul_nonneg (Real.sqrt_nonneg 2) hu0) D
  rw [mul_pow] at h2
  calc _ ≤ 2 ^ D * (1 + Real.sqrt 2 ^ D * u ^ D) * ‖pairing θ (coherentCoeff z) f‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = 2 ^ D * (‖pairing θ (coherentCoeff z) f‖ +
          Real.sqrt 2 ^ D * (u ^ D * ‖pairing θ (coherentCoeff z) f‖)) := by ring
    _ ≤ 2 ^ D * (B₀ * Real.sqrt k + Real.sqrt 2 ^ D * (B₁ * Real.sqrt k)) := by gcongr
    _ = _ := by ring

/-- The angle `2πℓ/L_k` of a slot. -/
noncomputable def Slot.angle (x : Slot) : ℝ := 2 * Real.pi * (x.2.val : ℝ) / (x.len : ℝ)

lemma Slot.center_eq (x : Slot) : x.center =
    (Real.sqrt (2 * ((x.num : ℝ) ^ 2 - 1)) : ℂ) * Complex.exp (Complex.I * x.angle) := by
  rw [Slot.center, Slot.angle]
  congr 2
  push_cast
  ring

lemma Slot.one_le_num (x : Slot) : 1 ≤ x.num := Nat.le_add_left 1 x.1

lemma conj_atomCoeff (η : ℝ → ℝ) (x : Slot) (j : ℕ) : conj (atomCoeff η x j) =
    (((Real.sqrt (x.len : ℝ))⁻¹ : ℝ) : ℂ) *
      ((window η x.num j : ℂ) * Complex.exp (Complex.I * (j * x.angle : ℝ))) := by
  have h1 : conj (-(2 * Real.pi * Complex.I * (j : ℂ) * (x.2.val : ℂ) / (x.len : ℂ))) =
      Complex.I * (j * x.angle : ℝ) := by
    simp only [Slot.angle, map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_natCast, map_ofNat]
    push_cast
    ring
  rw [atomCoeff, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, h1]
  push_cast
  ring

variable {η : ℝ → ℝ}

/-- `⟨z_x, ψ⟩` in coordinates. -/
lemma braket_atomFn (hη : IsCutoff η) (x : Slot) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    braket (atomFn η x) ψ = (((Real.sqrt (x.len : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑' j : ℕ, (window η x.num j : ℂ) * Complex.exp (Complex.I * (j * x.angle : ℝ)) *
        braket (fockBargmann j) ψ := by
  rw [← (hasSum_braket (isLLL_atomFn hη x) hψ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [coeff_atomFn hη, conj_atomCoeff]
  ring

lemma sqrt_num_le (x : Slot) : (Real.sqrt (x.len : ℝ))⁻¹ * Real.sqrt x.num ≤ 1 := by
  have h1 : (0 : ℝ) < x.len := by
    rw [Slot.len]
    positivity
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr h1), mul_one]
  refine Real.sqrt_le_sqrt ?_
  exact_mod_cast (by rw [Slot.num, Slot.len]; omega : x.num ≤ x.len)

/-- From a bound for the pairing to a bound for the coefficient. -/
lemma decay_of_pairing {x : Slot} {P : ℂ} {u B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B) (D : ℕ)
    (h : (1 + u) ^ D * ‖P‖ ≤ B * Real.sqrt x.num) :
    ‖(((Real.sqrt (x.len : ℝ))⁻¹ : ℝ) : ℂ) * P‖ ≤ B * ((1 + u) ^ D)⁻¹ := by
  have h1 := sqrt_num_le x
  have h2 : (0 : ℝ) ≤ (Real.sqrt (x.len : ℝ))⁻¹ := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc (Real.sqrt (x.len : ℝ))⁻¹ * ‖P‖ * (1 + u) ^ D
      = (Real.sqrt (x.len : ℝ))⁻¹ * ((1 + u) ^ D * ‖P‖) := by ring
    _ ≤ (Real.sqrt (x.len : ℝ))⁻¹ * (B * Real.sqrt x.num) := mul_le_mul_of_nonneg_left h h2
    _ = B * ((Real.sqrt (x.len : ℝ))⁻¹ * Real.sqrt x.num) := by ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left h1 hB
    _ = B := mul_one B

/-! ## 3. The two decay bounds -/

/-- **(2.15) for coherent states:** `|⟨k_z, z_x⟩| ≤ C_D (1 + |z - x|)^{-D}`. -/
theorem coherentState_decay (hη : IsCutoff η) (D : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : ℂ) (x : Slot),
    ‖braket (coherentState z) (atomFn η x)‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  obtain ⟨C, hC⟩ := isSymbol_window hη
  obtain ⟨B, hB, h⟩ := pairing_decay 2 (by norm_num) C D
  refine ⟨B, hB, fun z x => ?_⟩
  have h1 := h x.num x.angle z _ x.one_le_num (hC x.num x.one_le_num)
  rw [← Slot.center_eq] at h1
  rw [← conj_braket, Complex.norm_conj, braket_atomFn hη x (isLLL_coherentState z)]
  simp only [coeff_coherentState]
  exact decay_of_pairing (norm_nonneg _) hB D h1

/-- The pairing of a window with the coefficients of `W_z ϕ_1` is a pairing of the raised window with
the coherent coefficients, up to the distance of `z` from the center. -/
lemma pairing_excited {f : ℕ → ℝ} {M : ℕ} (hf : ∀ j, M ≤ j → f j = 0) (k : ℕ) (hk : 1 ≤ k)
    (θ : ℝ) (z : ℂ) :
    ∑' j : ℕ, (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) * magTransMatrixElem 1 j z =
      Complex.exp (Complex.I * θ) * pairing θ (coherentCoeff z) (raiseStep 0 k f) +
        ((Real.sqrt (2 * ((k : ℝ) ^ 2 - 1)) : ℂ) * Complex.exp (Complex.I * θ) - z) /
          (Real.sqrt 2 : ℂ) * pairing θ (coherentCoeff z) f := by
  set c := coherentCoeff z with hc
  set E : ℕ → ℂ := fun j => Complex.exp (Complex.I * (j * θ : ℝ)) with hE
  have hE1 : ∀ j, E (j + 1) = Complex.exp (Complex.I * θ) * E j := fun j => by
    simp only [hE]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfin : ∀ g : ℕ → ℂ, (∀ j, M ≤ j → g j = 0) → Summable g := fun g hg =>
    summable_of_ne_finset_zero (s := Finset.range M) fun j hj =>
      hg j (not_lt.mp fun h => hj (Finset.mem_range.mpr h))
  have s1 : Summable fun j : ℕ => (f j : ℂ) * E j * ((Real.sqrt (j : ℝ) : ℂ) * c (j - 1)) :=
    hfin _ fun j hj => by rw [hf j hj]; simp
  have s2 : Summable fun j : ℕ => (f j : ℂ) * E j * c j :=
    hfin _ fun j hj => by rw [hf j hj]; simp
  have s3 : Summable fun j : ℕ => (f (j + 1) : ℂ) * E j * ((Real.sqrt ((j : ℝ) + 1) : ℂ) * c j) :=
    hfin _ fun j hj => by rw [hf (j + 1) (by omega)]; simp
  have e1 : ∑' j : ℕ, (f j : ℂ) * E j * ((Real.sqrt (j : ℝ) : ℂ) * c (j - 1)) =
      Complex.exp (Complex.I * θ) *
        ∑' j : ℕ, (f (j + 1) : ℂ) * E j * ((Real.sqrt ((j : ℝ) + 1) : ℂ) * c j) := by
    rw [s1.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero, zero_add,
      Nat.add_sub_cancel, hE1, Nat.cast_add, Nat.cast_one]
    exact tsum_congr fun j => by ring
  have e2 : pairing θ c (raiseStep 0 k f) =
      ∑' j : ℕ, (f (j + 1) : ℂ) * E j * ((Real.sqrt ((j : ℝ) + 1) : ℂ) * c j) -
        (Real.sqrt ((k : ℝ) ^ 2 - 1) : ℂ) * ∑' j : ℕ, (f j : ℂ) * E j * c j := by
    rw [← tsum_mul_left, ← s3.tsum_sub (s2.mul_left _), pairing]
    refine tsum_congr fun j => ?_
    simp only [raiseStep, zero_mul, sub_zero, Real.sqrt_one, mul_one, hE]
    push_cast
    ring
  have e3 : ∑' j : ℕ, (f j : ℂ) * E j * magTransMatrixElem 1 j z =
      ∑' j : ℕ, (f j : ℂ) * E j * ((Real.sqrt (j : ℝ) : ℂ) * c (j - 1)) -
        z / (Real.sqrt 2 : ℂ) * ∑' j : ℕ, (f j : ℂ) * E j * c j := by
    rw [← tsum_mul_left, ← s1.tsum_sub (s2.mul_left _)]
    refine tsum_congr fun j => ?_
    rw [magTransMatrixElem_one]
    ring
  have e4 : pairing θ c f = ∑' j : ℕ, (f j : ℂ) * E j * c j := rfl
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3 : (Real.sqrt (2 * ((k : ℝ) ^ 2 - 1)) : ℂ) =
      (Real.sqrt 2 : ℂ) * (Real.sqrt ((k : ℝ) ^ 2 - 1) : ℂ) := by
    rw [Real.sqrt_mul (by norm_num), Complex.ofReal_mul]
  rw [e3, e1, e2, e4, h3]
  generalize ∑' j : ℕ, (f (j + 1) : ℂ) * E j * ((Real.sqrt ((j : ℝ) + 1) : ℂ) * c j) = X
  generalize ∑' j : ℕ, (f j : ℂ) * E j * c j = Y
  field_simp
  ring

/-- **(2.15) for the first excited orbital:** `|⟨W_z ϕ_1, z_x⟩| ≤ C_D (1 + |z - x|)^{-D}`. -/
theorem excitedState_decay (hη : IsCutoff η) (D : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : ℂ) (x : Slot),
    ‖braket (magTrans z (fockBargmann 1)) (atomFn η x)‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  obtain ⟨C, hC⟩ := isSymbol_window hη
  obtain ⟨A', C', hA', hsteps⟩ := IsSymbol.steps 2 C
  obtain ⟨B₁, hB₁, h₁⟩ := pairing_decay A' (by linarith) C' D
  obtain ⟨B₂, hB₂, h₂⟩ := pairing_decay 2 (by norm_num) C (D + 1)
  refine ⟨B₁ + B₂, by positivity, fun z x => ?_⟩
  have hx := x.one_le_num
  have hs := (hsteps x.num 0 _ hx le_rfl (by rw [zero_mul]; norm_num) (hC x.num hx)).2
  have e1 := h₁ x.num x.angle z _ hx hs
  have e2 := h₂ x.num x.angle z _ hx (hC x.num hx)
  rw [← Slot.center_eq] at e1 e2
  rw [← conj_braket, Complex.norm_conj,
    braket_atomFn hη x (isLLL_magTrans (isLLL_fockBargmann 1) z)]
  simp only [coeff_magTrans]
  refine decay_of_pairing (norm_nonneg _) (by positivity) D ?_
  rw [pairing_excited (fun j hj => window_eq_zero_of_le hη hj) x.num hx x.angle z,
    ← Slot.center_eq]
  set u := ‖z - x.center‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have hn : ‖Complex.exp (Complex.I * x.angle)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have h5 : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have h6 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.one_le_sqrt]
    norm_num
  have h7 : ‖(x.center - z) / (Real.sqrt 2 : ℂ)‖ ≤ 1 + u := by
    rw [norm_div, h5, norm_sub_rev]
    refine (div_le_self hu0 h6).trans (by linarith)
  set P₁ := pairing x.angle (coherentCoeff z) (raiseStep 0 x.num (window η x.num))
  set P₂ := pairing x.angle (coherentCoeff z) (window η x.num)
  calc (1 + u) ^ D * ‖Complex.exp (Complex.I * x.angle) * P₁ +
          (x.center - z) / (Real.sqrt 2 : ℂ) * P₂‖
      ≤ (1 + u) ^ D * (‖P₁‖ + (1 + u) * ‖P₂‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
        rw [norm_mul, norm_mul, hn, one_mul]
        gcongr
    _ = (1 + u) ^ D * ‖P₁‖ + (1 + u) ^ (D + 1) * ‖P₂‖ := by ring
    _ ≤ B₁ * Real.sqrt x.num + B₂ * Real.sqrt x.num := add_le_add e1 e2
    _ = _ := by ring

end LaughlinFQHE.Plane
