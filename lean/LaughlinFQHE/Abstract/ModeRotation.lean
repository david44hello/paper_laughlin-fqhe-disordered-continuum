/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.PairModel

/-!
# Rotation of fermionic modes

Two families of modes `b`, `b'` that are both compatible with the same auxiliary modes `a` are conjugate by
a unitary `u` with `‖u - 1‖ ≤ π ∑ ‖b_i - b'_i‖`. This replaces the comparison of two Bogoliubov maps by
their trace norm distance.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators ComplexConjugate

/-- The generator `-i ∑_i (a_i* b_i - b_i* a_i)` rotating modes `a` into `-b`. -/
def modeRotGen {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} (a b : Fin m → 𝔅) : 𝔅 :=
  (-Complex.I) • ∑ i, (star (a i) * b i - star (b i) * a i)

/-- The mode-rotation generator is self-adjoint. -/
lemma modeRotGen_selfAdjoint {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} (a b : Fin m → 𝔅) :
    IsSelfAdjoint (modeRotGen a b) := by
  change star (modeRotGen a b) = modeRotGen a b
  have hI : star (-Complex.I) = Complex.I := by
    rw [star_neg, ← starRingEnd_apply, Complex.conj_I, neg_neg]
  simp only [modeRotGen, star_smul, hI, star_sum, star_sub, star_mul, star_star]
  rw [neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
  simp only [neg_sub]

/-- Multiplying the mode-rotation generator by `i` recovers `∑_i (a_i* b_i - b_i* a_i)`. -/
lemma I_smul_modeRotGen {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} (a b : Fin m → 𝔅) :
    Complex.I • modeRotGen a b = ∑ i, (star (a i) * b i - star (b i) * a i) := by
  rw [modeRotGen, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- Commutator of a product expressed via anticommutators. -/
lemma comm_mul_eq_anticomm {𝔅 : Type*} [Ring 𝔅] (X Y Z : 𝔅) :
    X * Y * Z - Z * (X * Y) = X * (Y * Z + Z * Y) - (X * Z + Z * X) * Y := by
  simp only [mul_add, add_mul, mul_assoc]
  abel

/-- Commutator of one generator summand with `a k`. -/
lemma comm_modeRotTerm_a {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} {a b : Fin m → 𝔅}
    (h : IsCAR (Sum.elim a b)) (i k : Fin m) :
    (star (a i) * b i - star (b i) * a i) * a k - a k * (star (a i) * b i - star (b i) * a i) =
      if i = k then -b k else 0 := by
  have h1 : (star (a i) * b i) * a k - a k * (star (a i) * b i) = if i = k then -b k else 0 := by
    rw [comm_mul_eq_anticomm]
    have hba : b i * a k + a k * b i = 0 := h.anti (Sum.inr i) (Sum.inl k)
    have haa : star (a i) * a k + a k * star (a i) = if i = k then 1 else 0 := by
      have hc := h.car (Sum.inl k) (Sum.inl i)
      simp only [Sum.elim_inl, Sum.inl.injEq] at hc
      rw [add_comm, hc]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    rw [hba, mul_zero, zero_sub, haa]
    split_ifs with hik
    · subst hik; simp
    · simp
  have h2 : (star (b i) * a i) * a k - a k * (star (b i) * a i) = 0 := by
    rw [comm_mul_eq_anticomm]
    have haa : a i * a k + a k * a i = 0 := h.anti (Sum.inl i) (Sum.inl k)
    have hba : star (b i) * a k + a k * star (b i) = 0 := by
      rw [add_comm]
      simpa using h.car (Sum.inl k) (Sum.inr i)
    rw [haa, hba, mul_zero, zero_mul, sub_zero]
  have hsub : (star (a i) * b i - star (b i) * a i) * a k -
      a k * (star (a i) * b i - star (b i) * a i) =
      ((star (a i) * b i) * a k - a k * (star (a i) * b i)) -
      ((star (b i) * a i) * a k - a k * (star (b i) * a i)) := by
    simp only [sub_mul, mul_sub]; abel
  rw [hsub, h1, h2, sub_zero]

/-- Commutator of one generator summand with `b k`. -/
lemma comm_modeRotTerm_b {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} {a b : Fin m → 𝔅}
    (h : IsCAR (Sum.elim a b)) (i k : Fin m) :
    (star (a i) * b i - star (b i) * a i) * b k - b k * (star (a i) * b i - star (b i) * a i) =
      if i = k then a k else 0 := by
  have h1 : (star (a i) * b i) * b k - b k * (star (a i) * b i) = 0 := by
    rw [comm_mul_eq_anticomm]
    have hbb : b i * b k + b k * b i = 0 := h.anti (Sum.inr i) (Sum.inr k)
    have hab : star (a i) * b k + b k * star (a i) = 0 := by
      rw [add_comm]
      simpa using h.car (Sum.inr k) (Sum.inl i)
    rw [hbb, hab, mul_zero, zero_mul, sub_zero]
  have h2 : (star (b i) * a i) * b k - b k * (star (b i) * a i) = if i = k then -a k else 0 := by
    rw [comm_mul_eq_anticomm]
    have hab : a i * b k + b k * a i = 0 := h.anti (Sum.inl i) (Sum.inr k)
    have hbb : star (b i) * b k + b k * star (b i) = if i = k then 1 else 0 := by
      have hc := h.car (Sum.inr k) (Sum.inr i)
      simp only [Sum.elim_inr, Sum.inr.injEq] at hc
      rw [add_comm, hc]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    rw [hab, mul_zero, zero_sub, hbb]
    split_ifs with hik
    · subst hik; simp
    · simp
  have hsub : (star (a i) * b i - star (b i) * a i) * b k -
      b k * (star (a i) * b i - star (b i) * a i) =
      ((star (a i) * b i) * b k - b k * (star (a i) * b i)) -
      ((star (b i) * a i) * b k - b k * (star (b i) * a i)) := by
    simp only [sub_mul, mul_sub]; abel
  rw [hsub, h1, h2, zero_sub]
  split_ifs <;> simp

/-- The commutator `[i K, a k]` equals `-b k`. -/
lemma comm_I_smul_modeRotGen_a {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} {a b : Fin m → 𝔅}
    (h : IsCAR (Sum.elim a b)) (k : Fin m) :
    (Complex.I • modeRotGen a b) * a k - a k * (Complex.I • modeRotGen a b) = -b k := by
  rw [I_smul_modeRotGen, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp [comm_modeRotTerm_a h]

/-- The commutator `[i K, b k]` equals `a k`. -/
lemma comm_I_smul_modeRotGen_b {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} {a b : Fin m → 𝔅}
    (h : IsCAR (Sum.elim a b)) (k : Fin m) :
    (Complex.I • modeRotGen a b) * b k - b k * (Complex.I • modeRotGen a b) = a k := by
  rw [I_smul_modeRotGen, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp [comm_modeRotTerm_b h]

/-- Evolving `a k` by the mode-rotation generator for time `π / 2` yields `-b k`. -/
lemma evolve_modeRotGen_a {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} {a b : Fin m → 𝔅}
    (h : IsCAR (Sum.elim a b)) (k : Fin m) :
    evolve (modeRotGen a b) (Real.pi / 2) (a k) = -b k := by
  let K := modeRotGen a b
  let g : ℝ → 𝔅 := fun s => Real.cos s • a k - Real.sin s • b k
  let g' : ℝ → 𝔅 := fun s => (-Real.sin s) • a k - Real.cos s • b k
  have hg : ∀ s, HasDerivAt g (g' s) s := fun s =>
    ((Real.hasDerivAt_cos s).smul_const (a k)).sub ((Real.hasDerivAt_sin s).smul_const (b k))
  have hode : ∀ s, Complex.I • (K * g s - g s * K) = g' s := fun s => by
    have ha : (Complex.I • K) * a k - a k * (Complex.I • K) = -b k := comm_I_smul_modeRotGen_a h k
    have hb : (Complex.I • K) * b k - b k * (Complex.I • K) = a k := comm_I_smul_modeRotGen_b h k
    have hsplit : Complex.I • (K * g s - g s * K) =
        Real.cos s • ((Complex.I • K) * a k - a k * (Complex.I • K)) -
          Real.sin s • ((Complex.I • K) * b k - b k * (Complex.I • K)) := by
      rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
      have hlin : ∀ S : 𝔅, S * g s - g s * S =
          Real.cos s • (S * a k - a k * S) - Real.sin s • (S * b k - b k * S) := fun S => by
        simp only [g, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
      exact hlin (Complex.I • K)
    rw [hsplit, ha, hb]
    simp only [g', smul_neg, neg_smul]
    abel
  have hpi : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_pos.le (by norm_num)
  have hle : ‖evolve K (Real.pi / 2) (g 0) - g (Real.pi / 2)‖ ≤ 0 * (Real.pi / 2) :=
    norm_evolve_sub_curve_le (modeRotGen_selfAdjoint a b) hpi hg fun s _ _ => by
      rw [hode s, sub_self, norm_zero]
  rw [zero_mul] at hle
  have heq : evolve K (Real.pi / 2) (g 0) = g (Real.pi / 2) :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  simpa [K, g, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two] using heq

/-- For self-adjoint `K`, `e^{itK}` has norm at most `1`. -/
lemma norm_expI_le_one {𝔅 : Type*} [CStarAlgebra 𝔅] {K : 𝔅} (hK : IsSelfAdjoint K) (t : ℝ) :
    ‖expI K t‖ ≤ 1 := by
  have h1 : ‖(1 : 𝔅)‖ * ‖(1 : 𝔅)‖ = ‖(1 : 𝔅)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
  have hu2 : ‖expI K t‖ * ‖expI K t‖ = ‖(1 : 𝔅)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_expI hK t, expI_neg_mul]
  have h0 : 0 ≤ ‖expI K t‖ := norm_nonneg _
  have h10 : 0 ≤ ‖(1 : 𝔅)‖ := norm_nonneg 1
  have h1_le : ‖(1 : 𝔅)‖ ≤ 1 := by nlinarith
  nlinarith

/-- Negating the time argument of `expI` is the same as negating the generator. -/
lemma expI_neg_eq {𝔅 : Type*} [CStarAlgebra 𝔅] (K : 𝔅) (t : ℝ) :
    expI K (-t) = expI (-K) t := by
  simp only [expI, smul_neg, neg_smul]

/-- Derivative of the interaction unitary `e^{irK'} e^{-irK}`. -/
lemma hasDerivAt_expI_mul_expI_neg {𝔅 : Type*} [CStarAlgebra 𝔅] (K K' : 𝔅) (r : ℝ) :
    HasDerivAt (fun s => expI K' s * expI K (-s))
      (expI K' r * (Complex.I • (K' - K)) * expI K (-r)) r := by
  have h1 : HasDerivAt (expI K') (expI K' r * (Complex.I • K')) r := hasDerivAt_expI K' r
  have h2 : HasDerivAt (fun s => expI K (-s)) ((Complex.I • (-K)) * expI K (-r)) r := by
    simpa [expI_neg_eq] using hasDerivAt_expI' (-K) r
  convert h1.mul h2 using 1
  simp only [smul_sub, smul_neg, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
  abel

/-- For self-adjoint `K, K'` and `t ≥ 0`, `‖e^{itK'} e^{-itK} - 1‖ ≤ ‖K' - K‖ * t`. -/
lemma norm_expI_mul_expI_neg_sub_one_le {𝔅 : Type*} [CStarAlgebra 𝔅] {K K' : 𝔅}
    (hK : IsSelfAdjoint K) (hK' : IsSelfAdjoint K') {t : ℝ} (ht : 0 ≤ t) :
    ‖expI K' t * expI K (-t) - 1‖ ≤ ‖K' - K‖ * t := by
  let φ : ℝ → 𝔅 := fun s => expI K' s * expI K (-s)
  have h0 : φ 0 = 1 := by simp [φ, expI_zero]
  have hbound : ∀ r, ‖expI K' r * (Complex.I • (K' - K)) * expI K (-r)‖ ≤ ‖K' - K‖ := by
    intro r
    have h1 : ‖expI K' r‖ ≤ 1 := norm_expI_le_one hK' r
    have h2 : ‖expI K (-r)‖ ≤ 1 := norm_expI_le_one hK (-r)
    have h3 : ‖Complex.I • (K' - K)‖ = ‖K' - K‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
    calc ‖expI K' r * (Complex.I • (K' - K)) * expI K (-r)‖
        ≤ ‖expI K' r * (Complex.I • (K' - K))‖ * ‖expI K (-r)‖ := norm_mul_le _ _
      _ ≤ (‖expI K' r‖ * ‖Complex.I • (K' - K)‖) * ‖expI K (-r)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Complex.I • (K' - K)‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖K' - K‖ := by rw [one_mul, mul_one, h3]
  have hmv : ‖φ t - φ 0‖ ≤ ‖K' - K‖ * ‖t - 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hasDerivAt_expI_mul_expI_neg K K' r).hasDerivWithinAt)
      (fun r _ => hbound r)
      (Set.mem_univ 0) (Set.mem_univ t)
  rw [h0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at hmv
  exact hmv

/-- The difference of two mode-rotation generators has norm at most `2 ∑_i ‖b_i - b'_i‖`. -/
lemma norm_modeRotGen_sub_le {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} {a b b' : Fin m → 𝔅}
    (h : IsCAR (Sum.elim a b)) :
    ‖modeRotGen a b' - modeRotGen a b‖ ≤ 2 * ∑ i, ‖b i - b' i‖ := by
  have hdiff : modeRotGen a b' - modeRotGen a b =
      (-Complex.I) • ∑ i, (star (a i) * (b' i - b i) - star (b' i - b i) * a i) := by
    rw [modeRotGen, modeRotGen, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, sub_mul, star_sub]
    abel
  rw [hdiff, norm_smul, norm_neg, Complex.norm_I, one_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have ha : ‖a i‖ ≤ 1 := h.norm_mode_le (Sum.inl i)
  have h1 : ‖star (a i) * (b' i - b i)‖ ≤ ‖b i - b' i‖ := by
    calc ‖star (a i) * (b' i - b i)‖
        ≤ ‖star (a i)‖ * ‖b' i - b i‖ := norm_mul_le _ _
      _ = ‖a i‖ * ‖b i - b' i‖ := by rw [norm_star, norm_sub_rev]
      _ ≤ 1 * ‖b i - b' i‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖b i - b' i‖ := one_mul _
  have h2 : ‖star (b' i - b i) * a i‖ ≤ ‖b i - b' i‖ := by
    calc ‖star (b' i - b i) * a i‖
        ≤ ‖star (b' i - b i)‖ * ‖a i‖ := norm_mul_le _ _
      _ = ‖b i - b' i‖ * ‖a i‖ := by rw [norm_star, norm_sub_rev]
      _ ≤ ‖b i - b' i‖ * 1 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ = ‖b i - b' i‖ := mul_one _
  calc ‖star (a i) * (b' i - b i) - star (b' i - b i) * a i‖
      ≤ ‖star (a i) * (b' i - b i)‖ + ‖star (b' i - b i) * a i‖ := norm_sub_le _ _
    _ ≤ ‖b i - b' i‖ + ‖b i - b' i‖ := add_le_add h1 h2
    _ = 2 * ‖b i - b' i‖ := (two_mul _).symm

/-- Conjugating `b` by `w' w*` gives `b'` whenever `w` and `w'` rotate `a` to `-b` and `-b'`. -/
lemma conj_mode_of_rot {𝔅 : Type*} [CStarAlgebra 𝔅] {w w' a b b' : 𝔅}
    (hww : star w * w = 1) (hrot : w * a * star w = -b) (hrot' : w' * a * star w' = -b') :
    (w' * star w) * b * star (w' * star w) = b' := by
  have hneg : -((w' * star w) * b * star (w' * star w)) = -b' := by
    calc -((w' * star w) * b * star (w' * star w))
        = (w' * star w) * (-b) * (w * star w') := by
            rw [star_mul, star_star, mul_neg, neg_mul]
      _ = (w' * star w) * (w * a * star w) * (w * star w') := by rw [← hrot]
      _ = w' * (star w * w) * a * (star w * w) * star w' := by simp only [mul_assoc]
      _ = w' * a * star w' := by rw [hww, mul_one, mul_one]
      _ = -b' := hrot'
  exact neg_inj.mp hneg

/-- If `(a, b)` and `(a, b')` satisfy the canonical anticommutation relations, then there is a unitary
`u` with `u b_i u* = b'_i` for all `i` and `‖u - 1‖ ≤ π ∑_i ‖b_i - b'_i‖`. -/
theorem exists_mode_rotation {𝔅 : Type*} [CStarAlgebra 𝔅] {m : ℕ} (a b b' : Fin m → 𝔅)
    (h : IsCAR (Sum.elim a b)) (h' : IsCAR (Sum.elim a b')) :
    ∃ u ∈ unitary 𝔅, (∀ i, u * b i * star u = b' i) ∧
      ‖u - 1‖ ≤ Real.pi * ∑ i, ‖b i - b' i‖ := by
  let K := modeRotGen a b
  let K' := modeRotGen a b'
  have hK : IsSelfAdjoint K := modeRotGen_selfAdjoint a b
  have hK' : IsSelfAdjoint K' := modeRotGen_selfAdjoint a b'
  let w := expI K (Real.pi / 2)
  let w' := expI K' (Real.pi / 2)
  have hsw_eq : star w = expI K (-(Real.pi / 2)) := star_expI hK (Real.pi / 2)
  have hw' : w' ∈ unitary 𝔅 := expI_mem_unitary hK' (Real.pi / 2)
  have hsw : star w ∈ unitary 𝔅 := by
    rw [hsw_eq]
    exact expI_mem_unitary hK (-(Real.pi / 2))
  have hww : star w * w = 1 := by
    rw [hsw_eq]
    exact expI_neg_mul K (Real.pi / 2)
  refine ⟨w' * star w, mul_mem hw' hsw, ?_, ?_⟩
  · intro i
    have hrot : w * a i * star w = -b i := by
      have hev : evolve K (Real.pi / 2) (a i) = -b i := evolve_modeRotGen_a h i
      rwa [evolve, ← star_expI hK (Real.pi / 2)] at hev
    have hrot' : w' * a i * star w' = -b' i := by
      have hev : evolve K' (Real.pi / 2) (a i) = -b' i := evolve_modeRotGen_a h' i
      rwa [evolve, ← star_expI hK' (Real.pi / 2)] at hev
    exact conj_mode_of_rot hww hrot hrot'
  · have hpi : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_pos.le (by norm_num)
    have hstep : ‖w' * star w - 1‖ ≤ ‖K' - K‖ * (Real.pi / 2) := by
      rw [hsw_eq]
      exact norm_expI_mul_expI_neg_sub_one_le hK hK' hpi
    have hKdiff : ‖K' - K‖ ≤ 2 * ∑ i, ‖b i - b' i‖ := norm_modeRotGen_sub_le h
    calc ‖w' * star w - 1‖
        ≤ ‖K' - K‖ * (Real.pi / 2) := hstep
      _ ≤ (2 * ∑ i, ‖b i - b' i‖) * (Real.pi / 2) := mul_le_mul_of_nonneg_right hKdiff hpi
      _ = Real.pi * ∑ i, ‖b i - b' i‖ := by ring

end LaughlinFQHE.Abstract
