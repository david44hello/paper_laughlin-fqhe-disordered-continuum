/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Dynamics
public import LaughlinFQHE.Plane.SphereDecay

/-!
# The vectors of the sphere outside the northern slots

A slot `x` is northern for the flux `q` if `4 x.num² ≤ q`. The coherent and the excited orbital at a
point `|z|² ≤ q/16` have weight `O(q^{-k})`, for every `k`, on the other slots.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate

variable {η : ℝ → ℝ}

/-- Only finitely many slots see the orbitals `0, ..., q`. -/
theorem sphereFrameCoeff_eq_zero (hη : IsCutoff η) {q : ℕ} (u : ℕ → ℂ) {x : Slot}
    (hx : q + 3 < x.num) : sphereFrameCoeff η q u x = 0 := by
  unfold sphereFrameCoeff
  apply Finset.sum_eq_zero
  intro j hj
  have hjq : j ≤ q := by
    have := Finset.mem_range.mp hj
    omega
  have hwindow : window η x.num j = 0 :=
    window_eq_zero_of_lt hη (by omega)
  have hatom : atomCoeff η x j = 0 := by
    simp [atomCoeff, hwindow]
  simp [hatom]

/-- Finite sums of complex summable families have the sum of their limits. -/
private lemma sphere_tail_hasSum_sum {Index Domain : Type*} (indices : Finset Index)
    {terms : Index → Domain → ℂ} {limits : Index → ℂ}
    (hsum : ∀ index ∈ indices, HasSum (terms index) (limits index)) :
    HasSum (fun entry => ∑ index ∈ indices, terms index entry)
      (∑ index ∈ indices, limits index) := by
  classical
  revert hsum
  induction indices using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty] using
        (hasSum_zero : HasSum (fun _ : Domain => (0 : ℂ)) 0)
  | @insert index indices hindex inductionHyp =>
      intro hsum
      have current := hsum index (Finset.mem_insert_self _ _)
      have rest := inductionHyp (fun entry hentry =>
        hsum entry (Finset.mem_insert_of_mem hentry))
      simpa only [Finset.sum_insert hindex] using current.add rest

/-- Parseval for two basis orbitals gives the Gram identity for atom coordinates. -/
private lemma sphere_tail_atom_gram (hη : IsCutoff η) (first second : ℕ) :
    HasSum (fun slot : Slot =>
      atomCoeff η slot first * conj (atomCoeff η slot second))
      (if first = second then (1 : ℂ) else 0) := by
  simpa only [coeff_atomFn hη, braket_fockBargmann] using
    (hasSum_frame hη (isLLL_fockBargmann first) (isLLL_fockBargmann second))

/-- The complexification of the squared norm is the conjugate product. -/
private lemma sphere_tail_complex_norm_sq (value : ℂ) :
    ((‖value‖ ^ 2 : ℝ) : ℂ) = conj value * value := by
  rw [mul_comm (conj value) value, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Expanding a finite coefficient square produces a double Gram sum. -/
private lemma sphere_tail_norm_expansion (indices : Finset ℕ)
    (atoms vector : ℕ → ℂ) :
    ((‖∑ index ∈ indices, conj (atoms index) * vector index‖ ^ 2 : ℝ) : ℂ) =
      ∑ first ∈ indices, ∑ second ∈ indices,
        (atoms first * conj (atoms second)) *
          (conj (vector first) * vector second) := by
  classical
  rw [sphere_tail_complex_norm_sq, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  simp [mul_assoc, mul_left_comm, mul_comm]

/-- The frame preserves the energy of every finite orbital vector. -/
private lemma sphere_tail_hasSum_coeff_sq (hη : IsCutoff η) (flux : ℕ)
    (vector : ℕ → ℂ) :
    HasSum (fun slot : Slot =>
      ((‖sphereFrameCoeff η flux vector slot‖ ^ 2 : ℝ) : ℂ))
      ((∑ index ∈ Finset.range (flux + 1), ‖vector index‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let indices := Finset.range (flux + 1)
  have hsum : HasSum (fun slot : Slot =>
      ∑ first ∈ indices, ∑ second ∈ indices,
        (atomCoeff η slot first * conj (atomCoeff η slot second)) *
          (conj (vector first) * vector second))
      (∑ first ∈ indices, ∑ second ∈ indices,
        (if first = second then (1 : ℂ) else 0) *
          (conj (vector first) * vector second)) := by
    apply sphere_tail_hasSum_sum indices
    intro first _
    apply sphere_tail_hasSum_sum indices
    intro second _
    exact (sphere_tail_atom_gram hη first second).mul_right _
  convert hsum using 1
  · funext slot
    exact sphere_tail_norm_expansion indices (fun index => atomCoeff η slot index) vector
  · change (algebraMap ℝ ℂ) (∑ index ∈ indices, ‖vector index‖ ^ 2) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro first hfirst
    change ((‖vector first‖ ^ 2 : ℝ) : ℂ) = _
    rw [sphere_tail_complex_norm_sq]
    simp [ite_mul, hfirst]

/-- Restricting the frame energy to finitely many slots can only decrease it. -/
private lemma sphere_tail_coeff_energy_le (hη : IsCutoff η) (flux : ℕ)
    (vector : ℕ → ℂ) (slots : Finset Slot) :
    ∑ slot ∈ slots, ‖sphereFrameCoeff η flux vector slot‖ ^ 2 ≤
      ∑ index ∈ Finset.range (flux + 1), ‖vector index‖ ^ 2 := by
  have hreal : HasSum
      (fun slot : Slot => ‖sphereFrameCoeff η flux vector slot‖ ^ 2)
      (∑ index ∈ Finset.range (flux + 1), ‖vector index‖ ^ 2) := by
    exact Complex.reCLM.hasSum (sphere_tail_hasSum_coeff_sq hη flux vector)
  exact (hreal.summable.sum_le_tsum slots (fun _ _ => sq_nonneg _)).trans_eq
    hreal.tsum_eq

/-- Summation over the orbital type agrees with summation over the natural-number range. -/
private lemma sphere_tail_sum_orbital (flux : ℕ) (weight : ℕ → ℝ) :
    (∑ index ∈ Finset.range (flux + 1), weight index) =
      ∑ index : Sphere.Orbital flux, weight index.val := by
  classical
  refine Finset.sum_bij
    (fun index hindex =>
      (⟨index, Finset.mem_range.mp hindex⟩ : Sphere.Orbital flux))
    ?_ ?_ ?_ ?_
  · intro index hindex
    exact Finset.mem_univ _
  · intro first hfirst second hsecond hequal
    exact congrArg Fin.val hequal
  · intro index hindex
    exact ⟨index.val, Finset.mem_range.mpr index.isLt, rfl⟩
  · intro index hindex
    rfl

/-- The frame coefficients of the two rotated orbitals have square sum at most one. -/
theorem sphere_bessel (hη : IsCutoff η) {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) (s : Finset Slot) :
    ∑ x ∈ s, ‖sphereFrameCoeff η q (Sphere.coherentVec q z) x‖ ^ 2 ≤ 1 ∧
      ∑ x ∈ s, ‖sphereFrameCoeff η q (Sphere.excitedVec q z) x‖ ^ 2 ≤ 1 := by
  have normalized := Sphere.coherentVec_excitedVec_orthonormal hq
    (show z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))) by
      simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have coherent_energy :
      ∑ index ∈ Finset.range (q + 1), ‖Sphere.coherentVec q z index‖ ^ 2 = 1 := by
    rw [sphere_tail_sum_orbital]
    exact normalized.1
  have excited_energy :
      ∑ index ∈ Finset.range (q + 1), ‖Sphere.excitedVec q z index‖ ^ 2 = 1 := by
    rw [sphere_tail_sum_orbital]
    exact normalized.2
  exact ⟨(sphere_tail_coeff_energy_le hη q (Sphere.coherentVec q z) s).trans_eq
      coherent_energy,
    (sphere_tail_coeff_energy_le hη q (Sphere.excitedVec q z) s).trans_eq
      excited_energy⟩

/-- At large flux, a southern window vanishes below orbital index `flux / 8`. -/
private lemma sphere_tail_window_low_eq_zero (hη : IsCutoff η) {flux index : ℕ}
    (hlarge : 256 ≤ flux) {slot : Slot} (hsouth : flux < 4 * slot.num ^ 2)
    (hindex : index < flux / 8) : window η slot.num index = 0 := by
  apply window_eq_zero hη
  by_contra hfar
  have hnear := abs_lt.mp (lt_of_not_ge hfar)
  have hsmall : 8 * (index + 1) ≤ flux := by omega
  have hsmall_real : 8 * ((index : ℝ) + 1) ≤ (flux : ℝ) := by
    exact_mod_cast hsmall
  have hsouth_real : (flux : ℝ) < 4 * (slot.num : ℝ) ^ 2 := by
    exact_mod_cast hsouth
  have hlarge_real : (256 : ℝ) ≤ (flux : ℝ) := by
    exact_mod_cast hlarge
  have hsquare : Real.sqrt (1 + (index : ℝ)) ^ 2 = 1 + (index : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hnumber : (slot.num : ℝ) ≤ Real.sqrt (1 + (index : ℝ)) + 2 := by
    linarith [hnear.1]
  have hproduct := mul_nonneg (sub_nonneg.mpr hnumber)
    (show 0 ≤ Real.sqrt (1 + (index : ℝ)) + 2 + (slot.num : ℝ) by positivity)
  nlinarith [sq_nonneg (Real.sqrt (1 + (index : ℝ)) - 4)]

/-- Removing low orbital coordinates does not change a southern frame coefficient. -/
private lemma sphere_tail_restrict_coeff (hη : IsCutoff η) {flux : ℕ}
    (hlarge : 256 ≤ flux) {slot : Slot} (hsouth : flux < 4 * slot.num ^ 2)
    (vector : ℕ → ℂ) :
    sphereFrameCoeff η flux vector slot =
      sphereFrameCoeff η flux
        (fun index => if flux / 8 ≤ index then vector index else 0) slot := by
  classical
  unfold sphereFrameCoeff
  apply Finset.sum_congr rfl
  intro index hindex
  by_cases hlower : flux / 8 ≤ index
  · simp only [if_pos hlower]
  · have hwindow := sphere_tail_window_low_eq_zero hη hlarge hsouth
      (lt_of_not_ge hlower)
    have hatom : atomCoeff η slot index = 0 := by
      simp [atomCoeff, hwindow]
    simp [if_neg hlower, hatom]

/-- Southern frame energy is bounded by the energy of the high orbital coordinates. -/
private lemma sphere_tail_southern_energy_le (hη : IsCutoff η) {flux : ℕ}
    (hlarge : 256 ≤ flux) (vector : ℕ → ℂ) (slots : Finset Slot)
    (hsouth : ∀ slot ∈ slots, flux < 4 * slot.num ^ 2) :
    ∑ slot ∈ slots, ‖sphereFrameCoeff η flux vector slot‖ ^ 2 ≤
      ∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
        ‖vector index‖ ^ 2 := by
  classical
  let restricted : ℕ → ℂ :=
    fun index => if flux / 8 ≤ index then vector index else 0
  calc
    ∑ slot ∈ slots, ‖sphereFrameCoeff η flux vector slot‖ ^ 2 =
        ∑ slot ∈ slots, ‖sphereFrameCoeff η flux restricted slot‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro slot hslot
      exact congrArg (fun value : ℂ => ‖value‖ ^ 2)
        (sphere_tail_restrict_coeff hη hlarge (hsouth slot hslot) vector)
    _ ≤ ∑ index ∈ Finset.range (flux + 1), ‖restricted index‖ ^ 2 :=
      sphere_tail_coeff_energy_le hη flux restricted slots
    _ = ∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
        ‖vector index‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro index hindex
      by_cases hlower : flux / 8 ≤ index <;> simp [restricted, hlower]

/-- The binomial parameter is at most `1 / 32` on the smaller chart disk. -/
private lemma sphere_tail_probability_bounds {flux : ℕ} (hlarge : 256 ≤ flux)
    {point : ℂ} (hpoint : ‖point‖ ^ 2 ≤ (flux : ℝ) / 16) :
    0 ≤ ‖point‖ ^ 2 / (2 * (flux : ℝ)) ∧
      ‖point‖ ^ 2 / (2 * (flux : ℝ)) ≤ 1 / 32 := by
  have hflux : (0 : ℝ) < (flux : ℝ) := by
    exact_mod_cast (show 0 < flux by omega)
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- The squared coherent coefficient is its binomial probability weight. -/
private lemma sphere_tail_coherent_norm_sq (flux : ℕ) (point : ℂ) (index : ℕ)
    (hprob : ‖point‖ ^ 2 / (2 * (flux : ℝ)) ≤ 1) :
    ‖Sphere.coherentVec flux point index‖ ^ 2 =
      (‖point‖ ^ 2 / (2 * (flux : ℝ))) ^ index *
        (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) ^ (flux - index) *
          (flux.choose index : ℝ) := by
  have hradial : 0 ≤ 1 - ‖point‖ ^ 2 / (2 * (flux : ℝ)) := by
    linarith
  have hbase :
      ‖conj point / (Real.sqrt (2 * (flux : ℝ)) : ℂ)‖ ^ 2 =
        ‖point‖ ^ 2 / (2 * (flux : ℝ)) := by
    rw [norm_div, div_pow, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  rw [Sphere.coherentVec, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← pow_mul, mul_comm (flux - index) 2, pow_mul, Real.sq_sqrt hradial]
  rw [norm_pow, ← pow_mul, mul_comm index 2, pow_mul, hbase]
  ring

/-- The binomial theorem bounds the coherent exponential moment at weight two. -/
private lemma sphere_tail_coherent_moment {flux : ℕ} (hlarge : 256 ≤ flux)
    {point : ℂ} (hpoint : ‖point‖ ^ 2 ≤ (flux : ℝ) / 16) :
    ∑ index ∈ Finset.range (flux + 1),
      (2 : ℝ) ^ index * ‖Sphere.coherentVec flux point index‖ ^ 2 ≤
        (33 / 32 : ℝ) ^ flux := by
  let probability : ℝ := ‖point‖ ^ 2 / (2 * (flux : ℝ))
  have hprob := sphere_tail_probability_bounds hlarge hpoint
  have hprob_one : ‖point‖ ^ 2 / (2 * (flux : ℝ)) ≤ 1 :=
    hprob.2.trans (by norm_num)
  calc
    ∑ index ∈ Finset.range (flux + 1),
        (2 : ℝ) ^ index * ‖Sphere.coherentVec flux point index‖ ^ 2 =
        ∑ index ∈ Finset.range (flux + 1),
          (2 * probability) ^ index * (1 - probability) ^ (flux - index) *
            (flux.choose index : ℝ) := by
      apply Finset.sum_congr rfl
      intro index _
      rw [sphere_tail_coherent_norm_sq flux point index hprob_one, mul_pow]
      dsimp [probability]
      ring
    _ = (2 * probability + (1 - probability)) ^ flux := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        (add_pow (2 * probability) (1 - probability) flux).symm
    _ = (1 + probability) ^ flux := by
      congr 1
      ring
    _ ≤ (33 / 32 : ℝ) ^ flux := by
      apply pow_le_pow_left₀ (by dsimp [probability]; positivity)
      · dsimp [probability]
        linarith [hprob.2]

/-- A weighted moment bounds the energy above the orbital cutoff. -/
private lemma sphere_tail_weighted_energy (flux : ℕ) (weight : ℕ → ℝ)
    (hnonneg : ∀ index, 0 ≤ weight index) :
    (2 : ℝ) ^ (flux / 8) *
        (∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
          weight index) ≤
      ∑ index ∈ Finset.range (flux + 1), (2 : ℝ) ^ index * weight index := by
  classical
  calc
    (2 : ℝ) ^ (flux / 8) *
        (∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
          weight index) =
        ∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
          (2 : ℝ) ^ (flux / 8) * weight index := by
      rw [Finset.mul_sum]
    _ ≤ ∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
        (2 : ℝ) ^ index * weight index := by
      apply Finset.sum_le_sum
      intro index hindex
      apply mul_le_mul_of_nonneg_right _ (hnonneg index)
      exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hindex).2
    _ ≤ ∑ index ∈ Finset.range (flux + 1), (2 : ℝ) ^ index * weight index := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro index _ _
      exact mul_nonneg (by positivity) (hnonneg index)

/-- Grouping the flux into blocks of eight gives a rational geometric decay factor. -/
private lemma sphere_tail_geometric_factor (flux : ℕ) :
    (33 / 32 : ℝ) ^ flux ≤
      2 * ((3 / 4 : ℝ) ^ (flux / 8) * (2 : ℝ) ^ (flux / 8)) := by
  have hbase : (33 / 32 : ℝ) ^ 8 ≤ (3 / 4 : ℝ) * 2 := by
    norm_num
  have hremainder : (33 / 32 : ℝ) ^ (flux % 8) ≤ 2 := by
    calc
      (33 / 32 : ℝ) ^ (flux % 8) ≤ (33 / 32 : ℝ) ^ 7 := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
      _ ≤ 2 := by norm_num
  have hsplit : (33 / 32 : ℝ) ^ flux =
      ((33 / 32 : ℝ) ^ 8) ^ (flux / 8) * (33 / 32 : ℝ) ^ (flux % 8) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  calc
    (33 / 32 : ℝ) ^ flux =
        ((33 / 32 : ℝ) ^ 8) ^ (flux / 8) *
          (33 / 32 : ℝ) ^ (flux % 8) := hsplit
    _ ≤ ((3 / 4 : ℝ) * 2) ^ (flux / 8) * 2 := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by positivity) hbase _
      · exact hremainder
      · positivity
      · positivity
    _ = 2 * ((3 / 4 : ℝ) ^ (flux / 8) * (2 : ℝ) ^ (flux / 8)) := by
      rw [mul_pow]
      ring

/-- A rational geometric sequence is bounded by a decaying real exponential. -/
private lemma sphere_tail_geometric_exp (blocks : ℕ) :
    (3 / 4 : ℝ) ^ blocks ≤ Real.exp (-(blocks : ℝ) / 4) := by
  have hbase : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  calc
    (3 / 4 : ℝ) ^ blocks ≤ (Real.exp (-(1 / 4 : ℝ))) ^ blocks :=
      pow_le_pow_left₀ (by norm_num) hbase _
    _ = Real.exp (-(blocks : ℝ) / 4) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- The exponential series bounds a monomial times the inverse exponential. -/
private lemma sphere_tail_monomial_exp (degree blocks : ℕ) :
    ((blocks : ℝ) / 4) ^ degree * Real.exp (-(blocks : ℝ) / 4) ≤
      (degree.factorial : ℝ) := by
  have hfactorial : (0 : ℝ) < (degree.factorial : ℝ) := by positivity
  have hseries :
      ((blocks : ℝ) / 4) ^ degree ≤
        Real.exp ((blocks : ℝ) / 4) * (degree.factorial : ℝ) :=
    (div_le_iff₀ hfactorial).mp
      (Real.pow_div_factorial_le_exp ((blocks : ℝ) / 4) (by positivity) degree)
  calc
    ((blocks : ℝ) / 4) ^ degree * Real.exp (-(blocks : ℝ) / 4) ≤
        (Real.exp ((blocks : ℝ) / 4) * (degree.factorial : ℝ)) *
          Real.exp (-(blocks : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hseries (by positivity)
    _ = (degree.factorial : ℝ) := by
      have hcancel : (blocks : ℝ) / 4 + -(blocks : ℝ) / 4 = 0 := by ring
      rw [mul_right_comm, ← Real.exp_add, hcancel, Real.exp_zero, one_mul]

/-- Every polynomial is uniformly dominated by the blockwise geometric decay. -/
private lemma sphere_tail_polynomial_geometric (degree : ℕ) {flux : ℕ}
    (hlarge : 256 ≤ flux) :
    (flux : ℝ) ^ degree * (3 / 4 : ℝ) ^ (flux / 8) ≤
      (36 : ℝ) ^ degree * (degree.factorial : ℝ) := by
  have hflux : flux ≤ 9 * (flux / 8) := by omega
  have hflux_real : (flux : ℝ) ≤ 9 * ((flux / 8 : ℕ) : ℝ) := by
    exact_mod_cast hflux
  have hrescale :
      (9 * ((flux / 8 : ℕ) : ℝ)) ^ degree =
        (36 : ℝ) ^ degree * (((flux / 8 : ℕ) : ℝ) / 4) ^ degree := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    (flux : ℝ) ^ degree * (3 / 4 : ℝ) ^ (flux / 8) ≤
        (9 * ((flux / 8 : ℕ) : ℝ)) ^ degree *
          Real.exp (-((flux / 8 : ℕ) : ℝ) / 4) := by
      exact mul_le_mul
        (pow_le_pow_left₀ (by positivity) hflux_real degree)
        (sphere_tail_geometric_exp (flux / 8)) (by positivity) (by positivity)
    _ = (36 : ℝ) ^ degree *
        ((((flux / 8 : ℕ) : ℝ) / 4) ^ degree *
          Real.exp (-((flux / 8 : ℕ) : ℝ) / 4)) := by
      rw [hrescale]
      ring
    _ ≤ (36 : ℝ) ^ degree * (degree.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left (sphere_tail_monomial_exp degree (flux / 8))
        (by positivity)

/-- The common exponential-moment bound gives a geometric high-coordinate tail. -/
private lemma sphere_tail_geometric_energy {flux : ℕ} (weight : ℕ → ℝ)
    (hnonneg : ∀ index, 0 ≤ weight index)
    (hmoment : (∑ index ∈ Finset.range (flux + 1),
      (2 : ℝ) ^ index * weight index) ≤
        8 * (flux : ℝ) * (33 / 32 : ℝ) ^ flux) :
    (∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
      weight index) ≤
        16 * (flux : ℝ) * (3 / 4 : ℝ) ^ (flux / 8) := by
  have hpositive : (0 : ℝ) < (2 : ℝ) ^ (flux / 8) := by positivity
  have hbound :
      (2 : ℝ) ^ (flux / 8) *
          (∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
            weight index) ≤
        (2 : ℝ) ^ (flux / 8) *
          (16 * (flux : ℝ) * (3 / 4 : ℝ) ^ (flux / 8)) := by
    calc
      (2 : ℝ) ^ (flux / 8) *
          (∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
            weight index) ≤
          8 * (flux : ℝ) * (33 / 32 : ℝ) ^ flux :=
        (sphere_tail_weighted_energy flux weight hnonneg).trans hmoment
      _ ≤ 8 * (flux : ℝ) *
          (2 * ((3 / 4 : ℝ) ^ (flux / 8) * (2 : ℝ) ^ (flux / 8))) :=
        mul_le_mul_of_nonneg_left (sphere_tail_geometric_factor flux) (by positivity)
      _ = (2 : ℝ) ^ (flux / 8) *
          (16 * (flux : ℝ) * (3 / 4 : ℝ) ^ (flux / 8)) := by
        ring
  have hcanceled := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ ((2 : ℝ) ^ (flux / 8))⁻¹ by positivity)
  simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpositive), one_mul] using hcanceled

/-- The common exponential-moment bound gives decay to every inverse-flux order. -/
private lemma sphere_tail_of_moment (order : ℕ) {flux : ℕ} (hlarge : 256 ≤ flux)
    (weight : ℕ → ℝ) (hnonneg : ∀ index, 0 ≤ weight index)
    (hmoment : (∑ index ∈ Finset.range (flux + 1),
      (2 : ℝ) ^ index * weight index) ≤
        8 * (flux : ℝ) * (33 / 32 : ℝ) ^ flux) :
    (∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
      weight index) ≤
        (16 * (36 : ℝ) ^ (order + 1) * ((order + 1).factorial : ℝ)) *
          ((flux : ℝ) ^ order)⁻¹ := by
  have hflux : (0 : ℝ) < (flux : ℝ) := by
    exact_mod_cast (show 0 < flux by omega)
  have hgeometric := sphere_tail_geometric_energy weight hnonneg hmoment
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    (∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
        weight index) * (flux : ℝ) ^ order ≤
        (16 * (flux : ℝ) * (3 / 4 : ℝ) ^ (flux / 8)) * (flux : ℝ) ^ order :=
      mul_le_mul_of_nonneg_right hgeometric (by positivity)
    _ = 16 * ((flux : ℝ) ^ (order + 1) * (3 / 4 : ℝ) ^ (flux / 8)) := by
      rw [pow_succ]
      ring
    _ ≤ 16 * ((36 : ℝ) ^ (order + 1) * ((order + 1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (sphere_tail_polynomial_geometric (order + 1) hlarge)
        (by norm_num)
    _ = 16 * (36 : ℝ) ^ (order + 1) * ((order + 1).factorial : ℝ) := by
      ring

/-- Shifting a nonnegative sequence by natural predecessor costs at most a factor of three. -/
private lemma sphere_tail_shift_moment (flux : ℕ) (weight : ℕ → ℝ)
    (hnonneg : ∀ index, 0 ≤ weight index) :
    (∑ index ∈ Finset.range (flux + 1), (2 : ℝ) ^ index * weight (index - 1)) ≤
      3 * ∑ index ∈ Finset.range (flux + 1), (2 : ℝ) ^ index * weight index := by
  have hprefix :
      (∑ index ∈ Finset.range flux, (2 : ℝ) ^ index * weight index) ≤
        ∑ index ∈ Finset.range (flux + 1), (2 : ℝ) ^ index * weight index := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hnonneg flux))
  have hzero :
      weight 0 ≤ ∑ index ∈ Finset.range (flux + 1),
        (2 : ℝ) ^ index * weight index := by
    simpa only [pow_zero, one_mul] using
      (Finset.single_le_sum
        (f := fun index => (2 : ℝ) ^ index * weight index)
        (fun index _ => mul_nonneg (by positivity) (hnonneg index))
        (Finset.mem_range.mpr (show 0 < flux + 1 by omega)))
  calc
    (∑ index ∈ Finset.range (flux + 1), (2 : ℝ) ^ index * weight (index - 1)) =
        2 * (∑ index ∈ Finset.range flux, (2 : ℝ) ^ index * weight index) +
          weight 0 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.zero_sub, pow_zero, one_mul, pow_succ]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro index _
      ring
    _ ≤ 3 * ∑ index ∈ Finset.range (flux + 1),
        (2 : ℝ) ^ index * weight index := by
      linarith

/-- Pascal's identity gives the balance between consecutive binomial coefficients. -/
private lemma sphere_tail_choose_balance (flux index : ℕ) :
    ((index : ℝ) + 1) * (flux.choose (index + 1) : ℝ) =
      ((flux : ℝ) - index) * (flux.choose index : ℝ) := by
  induction flux generalizing index with
  | zero =>
      cases index <;> simp
  | succ flux inductionHyp =>
      cases index with
      | zero => simp
      | succ index =>
          have hfirst := inductionHyp index
          have hsecond := inductionHyp (index + 1)
          simp only [Nat.cast_add, Nat.cast_one] at hsecond
          simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
          nlinarith

/-- Taking square roots gives the balance needed for the raising coefficient. -/
private lemma sphere_tail_sqrt_choose_succ {flux index : ℕ} (hindex : index ≤ flux) :
    Real.sqrt ((index : ℝ) + 1) * Real.sqrt (flux.choose (index + 1) : ℝ) =
      Real.sqrt (flux.choose index : ℝ) * Real.sqrt ((flux : ℝ) - index) := by
  rw [← Real.sqrt_mul (show 0 ≤ (index : ℝ) + 1 by positivity),
    ← Real.sqrt_mul (show 0 ≤ (flux.choose index : ℝ) by positivity)]
  congr 1
  nlinarith [sphere_tail_choose_balance flux index]

/-- The flux-dependent square root separates into numerator and denominator. -/
private lemma sphere_tail_sqrt_flux {flux index : ℕ} (hflux : 1 ≤ flux)
    (hindex : index ≤ flux) :
    Real.sqrt (1 - 1 / (flux : ℝ) * (index : ℝ)) =
      Real.sqrt ((flux : ℝ) - index) / Real.sqrt (flux : ℝ) := by
  have hpositive : (0 : ℝ) < (flux : ℝ) := by
    exact_mod_cast (show 0 < flux by omega)
  have hindex_real : (index : ℝ) ≤ (flux : ℝ) := by exact_mod_cast hindex
  have hidentity :
      1 - 1 / (flux : ℝ) * (index : ℝ) =
        ((flux : ℝ) - index) / (flux : ℝ) := by
    field_simp [ne_of_gt hpositive]
    <;> ring
  rw [hidentity, Real.sqrt_div (sub_nonneg.mpr hindex_real)]

/-- The first term of the excited vector is a raised coherent coefficient. -/
private lemma sphere_tail_excited_first {flux : ℕ} (hflux : 1 ≤ flux)
    (point : ℂ) {index : ℕ} (hindex : index ≤ flux) :
    (Real.sqrt ((flux.choose index : ℝ) / (flux : ℝ)) : ℂ) *
        ((index : ℂ) *
          (Real.sqrt (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) ^ (flux - index + 1) *
          (conj point / (Real.sqrt (2 * (flux : ℝ)) : ℂ)) ^ (index - 1)) =
      ((Real.sqrt (index : ℝ) *
          Real.sqrt (1 - 1 / (flux : ℝ) * ((index : ℝ) - 1)) : ℝ) : ℂ) *
        Sphere.coherentVec flux point (index - 1) := by
  cases index with
  | zero => simp
  | succ previous =>
    have hbalance :
        (Real.sqrt ((previous : ℝ) + 1) : ℂ) *
            (Real.sqrt (flux.choose (previous + 1) : ℝ) : ℂ) =
          (Real.sqrt (flux.choose previous : ℝ) : ℂ) *
            (Real.sqrt ((flux : ℝ) - previous) : ℂ) := by
      exact_mod_cast sphere_tail_sqrt_choose_succ (by omega : previous ≤ flux)
    have hsplit : ((previous : ℂ) + 1) =
        (Real.sqrt ((previous : ℝ) + 1) : ℂ) *
          (Real.sqrt ((previous : ℝ) + 1) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    have hpred : ((previous + 1 : ℕ) : ℝ) - 1 = previous := by push_cast; ring
    have hreal : ((previous + 1 : ℕ) : ℝ) = (previous : ℝ) + 1 := by push_cast; rfl
    have hcomplex : ((previous + 1 : ℕ) : ℂ) = (previous : ℂ) + 1 := by push_cast; rfl
    rw [hpred, hreal, hcomplex,
      sphere_tail_sqrt_flux hflux (by omega : previous ≤ flux), Sphere.coherentVec,
      Real.sqrt_div (Nat.cast_nonneg _),
      show flux - (previous + 1) + 1 = flux - previous by omega,
      Nat.add_sub_cancel, hsplit]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
    generalize
      (Real.sqrt (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) ^ (flux - previous) =
        radialPower
    generalize (conj point / (Real.sqrt (2 * (flux : ℝ)) : ℂ)) ^ previous = phasePower
    linear_combination
      ((Real.sqrt ((previous : ℝ) + 1) : ℂ) * radialPower * phasePower /
        (Real.sqrt (flux : ℝ) : ℂ)) * hbalance

/-- The second term of the excited vector is a slope times a coherent coefficient. -/
private lemma sphere_tail_excited_second {flux : ℕ} (hflux : 1 ≤ flux)
    {point : ℂ} (hradial : 0 < 1 - ‖point‖ ^ 2 / (2 * (flux : ℝ)))
    {index : ℕ} (hindex : index ≤ flux) :
    (Real.sqrt ((flux.choose index : ℝ) / (flux : ℝ)) : ℂ) *
        (((flux : ℂ) - (index : ℂ)) * (point / (Real.sqrt (2 * (flux : ℝ)) : ℂ)) *
          (Real.sqrt (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) ^ (flux - index - 1) *
          (conj point / (Real.sqrt (2 * (flux : ℝ)) : ℂ)) ^ index) =
      ((1 - 1 / (flux : ℝ) * index : ℝ) : ℂ) *
        (point / ((Real.sqrt 2 : ℂ) *
          (Real.sqrt (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) : ℂ))) *
        Sphere.coherentVec flux point index := by
  have hpositive : (0 : ℝ) < (flux : ℝ) := by
    exact_mod_cast (show 0 < flux by omega)
  have hradial_ne : (Real.sqrt (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hradial).ne'
  have hflux_ne : (Real.sqrt (flux : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpositive).ne'
  have htwo_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hfactor : ((1 - 1 / (flux : ℝ) * index : ℝ) : ℂ) =
      ((flux : ℂ) - index) /
        ((Real.sqrt (flux : ℝ) : ℂ) * (Real.sqrt (flux : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpositive.le]
    have hcast_ne : (flux : ℂ) ≠ 0 := by exact_mod_cast hpositive.ne'
    push_cast
    field_simp
  rw [hfactor, Sphere.coherentVec, Real.sqrt_div (Nat.cast_nonneg _)]
  rcases hindex.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨previous, hprevious⟩ : ∃ previous, flux - index = previous + 1 :=
      ⟨flux - index - 1, by omega⟩
    rw [hprevious, Nat.add_sub_cancel]
    generalize (conj point / (Real.sqrt (2 * (flux : ℝ)) : ℂ)) ^ index = phasePower
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
    generalize (Real.sqrt (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) : ℂ) = radialRoot
      at hradial_ne ⊢
    generalize (Real.sqrt (flux : ℝ) : ℂ) = fluxRoot at hflux_ne ⊢
    generalize (Real.sqrt 2 : ℂ) = twoRoot at htwo_ne ⊢
    field_simp
    ring

/-- The squared raising multiplier is at most the flux. -/
private lemma sphere_tail_raising_multiplier_bound {flux index : ℕ}
    (hflux : 1 ≤ flux) (hindex : index ≤ flux) :
    ‖((Real.sqrt (index : ℝ) *
      Real.sqrt (1 - 1 / (flux : ℝ) * ((index : ℝ) - 1)) : ℝ) : ℂ)‖ ^ 2 ≤
        (flux : ℝ) := by
  have hpositive : (0 : ℝ) < (flux : ℝ) := by
    exact_mod_cast (show 0 < flux by omega)
  have hindex_real : (index : ℝ) ≤ (flux : ℝ) := by exact_mod_cast hindex
  have hratio : ((index : ℝ) - 1) / (flux : ℝ) ≤ 1 :=
    (div_le_one hpositive).mpr (by linarith)
  have hratio' : 1 / (flux : ℝ) * ((index : ℝ) - 1) ≤ 1 := by
    simpa [div_eq_mul_inv, mul_comm] using hratio
  have hradial : 0 ≤ 1 - 1 / (flux : ℝ) * ((index : ℝ) - 1) := by
    linarith
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hradial]
  by_cases hzero : index = 0
  · simp [hzero]
  · have hone : (1 : ℝ) ≤ (index : ℝ) := by
      exact_mod_cast (show 1 ≤ index by omega)
    have hnonneg : 0 ≤ 1 / (flux : ℝ) * ((index : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ (index : ℝ) by positivity) hnonneg]

/-- On the smaller chart disk, the squared slope is at most the flux. -/
private lemma sphere_tail_slope_bound {flux : ℕ} (hlarge : 256 ≤ flux)
    {point : ℂ} (hpoint : ‖point‖ ^ 2 ≤ (flux : ℝ) / 16) :
    ‖point / ((Real.sqrt 2 : ℂ) *
      (Real.sqrt (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) : ℂ))‖ ^ 2 ≤
        (flux : ℝ) := by
  have hprob := sphere_tail_probability_bounds hlarge hpoint
  have hradial : 0 < 1 - ‖point‖ ^ 2 / (2 * (flux : ℝ)) := by
    linarith [hprob.2]
  have hdenominator :
      1 ≤ 2 * (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) := by
    linarith [hprob.2]
  have hflux_denominator :=
    mul_le_mul_of_nonneg_left hdenominator (Nat.cast_nonneg flux : (0 : ℝ) ≤ flux)
  rw [norm_div, div_pow, norm_mul, mul_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt hradial.le]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg flux : (0 : ℝ) ≤ (flux : ℝ))]

/-- The second excited multiplier also has squared norm at most the flux. -/
private lemma sphere_tail_second_multiplier_bound {flux : ℕ} (hlarge : 256 ≤ flux)
    {point : ℂ} (hpoint : ‖point‖ ^ 2 ≤ (flux : ℝ) / 16)
    {index : ℕ} (hindex : index ≤ flux) :
    ‖((1 - 1 / (flux : ℝ) * index : ℝ) : ℂ) *
      (point / ((Real.sqrt 2 : ℂ) *
        (Real.sqrt (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) : ℂ)))‖ ^ 2 ≤
          (flux : ℝ) := by
  have hpositive : (0 : ℝ) < (flux : ℝ) := by
    exact_mod_cast (show 0 < flux by omega)
  have hindex_real : (index : ℝ) ≤ (flux : ℝ) := by exact_mod_cast hindex
  have hratio : (index : ℝ) / (flux : ℝ) ≤ 1 :=
    (div_le_one hpositive).mpr hindex_real
  have hratio' : 1 / (flux : ℝ) * (index : ℝ) ≤ 1 := by
    simpa [div_eq_mul_inv, mul_comm] using hratio
  have hnonneg : 0 ≤ 1 / (flux : ℝ) * (index : ℝ) := by positivity
  have hfactor :
      ‖((1 - 1 / (flux : ℝ) * index : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith
  rw [norm_mul, mul_pow]
  exact (mul_le_mul hfactor (sphere_tail_slope_bound hlarge hpoint)
    (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)

/-- Two multipliers bounded in squared norm give a two-coordinate energy bound. -/
private lemma sphere_tail_two_term_bound {firstMultiplier secondMultiplier firstValue
    secondValue : ℂ} {scale : ℝ}
    (hfirst : ‖firstMultiplier‖ ^ 2 ≤ scale)
    (hsecond : ‖secondMultiplier‖ ^ 2 ≤ scale) :
    ‖firstMultiplier * firstValue - secondMultiplier * secondValue‖ ^ 2 ≤
      2 * scale * (‖firstValue‖ ^ 2 + ‖secondValue‖ ^ 2) := by
  have htriangle := norm_sub_le (firstMultiplier * firstValue)
    (secondMultiplier * secondValue)
  have hsquare :
      ‖firstMultiplier * firstValue - secondMultiplier * secondValue‖ ^ 2 ≤
        (‖firstMultiplier * firstValue‖ + ‖secondMultiplier * secondValue‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htriangle 2
  have hfirst_product :
      ‖firstMultiplier * firstValue‖ ^ 2 ≤ scale * ‖firstValue‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hfirst (sq_nonneg _)
  have hsecond_product :
      ‖secondMultiplier * secondValue‖ ^ 2 ≤ scale * ‖secondValue‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hsecond (sq_nonneg _)
  nlinarith [sq_nonneg
    (‖firstMultiplier * firstValue‖ - ‖secondMultiplier * secondValue‖)]

/-- Each excited coefficient is controlled by two neighboring coherent coefficients. -/
private lemma sphere_tail_excited_coordinate_bound {flux : ℕ} (hlarge : 256 ≤ flux)
    {point : ℂ} (hpoint : ‖point‖ ^ 2 ≤ (flux : ℝ) / 16)
    {index : ℕ} (hindex : index ≤ flux) :
    ‖Sphere.excitedVec flux point index‖ ^ 2 ≤
      2 * (flux : ℝ) *
        (‖Sphere.coherentVec flux point (index - 1)‖ ^ 2 +
          ‖Sphere.coherentVec flux point index‖ ^ 2) := by
  have hflux : 1 ≤ flux := by omega
  have hprob := sphere_tail_probability_bounds hlarge hpoint
  have hradial : 0 < 1 - ‖point‖ ^ 2 / (2 * (flux : ℝ)) := by
    linarith [hprob.2]
  have hidentity : Sphere.excitedVec flux point index =
      ((Real.sqrt (index : ℝ) *
          Real.sqrt (1 - 1 / (flux : ℝ) * ((index : ℝ) - 1)) : ℝ) : ℂ) *
          Sphere.coherentVec flux point (index - 1) -
        (((1 - 1 / (flux : ℝ) * index : ℝ) : ℂ) *
          (point / ((Real.sqrt 2 : ℂ) *
            (Real.sqrt (1 - ‖point‖ ^ 2 / (2 * (flux : ℝ))) : ℂ)))) *
          Sphere.coherentVec flux point index := by
    rw [Sphere.excitedVec, mul_sub,
      sphere_tail_excited_first hflux point hindex,
      sphere_tail_excited_second hflux hradial hindex]
  rw [hidentity]
  exact sphere_tail_two_term_bound
    (sphere_tail_raising_multiplier_bound hflux hindex)
    (sphere_tail_second_multiplier_bound hlarge hpoint hindex)

/-- The neighboring-coordinate bound gives the required excited exponential moment. -/
private lemma sphere_tail_excited_moment {flux : ℕ} (hlarge : 256 ≤ flux)
    {point : ℂ} (hpoint : ‖point‖ ^ 2 ≤ (flux : ℝ) / 16) :
    (∑ index ∈ Finset.range (flux + 1),
      (2 : ℝ) ^ index * ‖Sphere.excitedVec flux point index‖ ^ 2) ≤
        8 * (flux : ℝ) * (33 / 32 : ℝ) ^ flux := by
  have hshift := sphere_tail_shift_moment flux
    (fun index => ‖Sphere.coherentVec flux point index‖ ^ 2)
    (fun _ => sq_nonneg _)
  have hmoment := sphere_tail_coherent_moment hlarge hpoint
  calc
    (∑ index ∈ Finset.range (flux + 1),
        (2 : ℝ) ^ index * ‖Sphere.excitedVec flux point index‖ ^ 2) ≤
        ∑ index ∈ Finset.range (flux + 1),
          (2 : ℝ) ^ index * (2 * (flux : ℝ) *
            (‖Sphere.coherentVec flux point (index - 1)‖ ^ 2 +
              ‖Sphere.coherentVec flux point index‖ ^ 2)) := by
      apply Finset.sum_le_sum
      intro index hindex
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sphere_tail_excited_coordinate_bound hlarge hpoint
        (by have := Finset.mem_range.mp hindex; omega)
    _ = 2 * (flux : ℝ) *
        ((∑ index ∈ Finset.range (flux + 1),
          (2 : ℝ) ^ index * ‖Sphere.coherentVec flux point (index - 1)‖ ^ 2) +
        (∑ index ∈ Finset.range (flux + 1),
          (2 : ℝ) ^ index * ‖Sphere.coherentVec flux point index‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro index _ <;> ring
    _ ≤ 2 * (flux : ℝ) *
        (3 * (∑ index ∈ Finset.range (flux + 1),
          (2 : ℝ) ^ index * ‖Sphere.coherentVec flux point index‖ ^ 2) +
        (∑ index ∈ Finset.range (flux + 1),
          (2 : ℝ) ^ index * ‖Sphere.coherentVec flux point index‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith [hshift]) (by positivity)
    _ = 8 * (flux : ℝ) * (∑ index ∈ Finset.range (flux + 1),
        (2 : ℝ) ^ index * ‖Sphere.coherentVec flux point index‖ ^ 2) := by ring
    _ ≤ 8 * (flux : ℝ) * (33 / 32 : ℝ) ^ flux :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)

/-- The remaining analytic estimate concerns only the high coordinates of the two orbitals. -/
private lemma sphere_tail_coordinate_estimate (order : ℕ) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (flux : ℕ) (point : ℂ), 256 ≤ flux → ‖point‖ ^ 2 ≤ (flux : ℝ) / 16 →
        (∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
          ‖Sphere.coherentVec flux point index‖ ^ 2) ≤
            constant * ((flux : ℝ) ^ order)⁻¹ ∧
        (∑ index ∈ (Finset.range (flux + 1)).filter (fun index => flux / 8 ≤ index),
          ‖Sphere.excitedVec flux point index‖ ^ 2) ≤
            constant * ((flux : ℝ) ^ order)⁻¹ := by
  refine ⟨16 * (36 : ℝ) ^ (order + 1) * ((order + 1).factorial : ℝ),
    by positivity, ?_⟩
  intro flux point hlarge hpoint
  have hflux : (256 : ℝ) ≤ (flux : ℝ) := by exact_mod_cast hlarge
  have hcoherent :
      (∑ index ∈ Finset.range (flux + 1),
        (2 : ℝ) ^ index * ‖Sphere.coherentVec flux point index‖ ^ 2) ≤
          8 * (flux : ℝ) * (33 / 32 : ℝ) ^ flux := by
    apply (sphere_tail_coherent_moment hlarge hpoint).trans
    calc
      (33 / 32 : ℝ) ^ flux = 1 * (33 / 32 : ℝ) ^ flux := by ring
      _ ≤ 8 * (flux : ℝ) * (33 / 32 : ℝ) ^ flux :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact ⟨sphere_tail_of_moment order hlarge
      (fun index => ‖Sphere.coherentVec flux point index‖ ^ 2)
      (fun _ => sq_nonneg _) hcoherent,
    sphere_tail_of_moment order hlarge
      (fun index => ‖Sphere.excitedVec flux point index‖ ^ 2)
      (fun _ => sq_nonneg _) (sphere_tail_excited_moment hlarge hpoint)⟩

/-- **The weight outside the northern slots.** -/
theorem sphere_tail (hη : IsCutoff η) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) (z : ℂ) (s : Finset Slot), 1 ≤ q → ‖z‖ ^ 2 ≤ (q : ℝ) / 16 →
      (∀ x ∈ s, q < 4 * x.num ^ 2) →
      ∑ x ∈ s, ‖sphereFrameCoeff η q (Sphere.coherentVec q z) x‖ ^ 2 ≤ C * ((q : ℝ) ^ k)⁻¹ ∧
        ∑ x ∈ s, ‖sphereFrameCoeff η q (Sphere.excitedVec q z) x‖ ^ 2 ≤ C * ((q : ℝ) ^ k)⁻¹ := by
  obtain ⟨constant, hconstant, hbound⟩ := sphere_tail_coordinate_estimate k
  refine ⟨constant + (256 : ℝ) ^ k, by positivity, ?_⟩
  intro q z s hq hz hs
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have compare : constant * ((q : ℝ) ^ k)⁻¹ ≤
      (constant + (256 : ℝ) ^ k) * ((q : ℝ) ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  by_cases hlarge : 256 ≤ q
  · have coordinate_bound := hbound q z hlarge hz
    exact ⟨((sphere_tail_southern_energy_le hη hlarge
        (Sphere.coherentVec q z) s hs).trans coordinate_bound.1).trans compare,
      ((sphere_tail_southern_energy_le hη hlarge
        (Sphere.excitedVec q z) s hs).trans coordinate_bound.2).trans compare⟩
  · have hchart : ‖z‖ < Real.sqrt (2 * (q : ℝ)) := by
      have hsqrt := Real.sqrt_nonneg (2 * (q : ℝ))
      have hsquare := Real.sq_sqrt (show 0 ≤ 2 * (q : ℝ) by positivity)
      nlinarith [norm_nonneg z]
    have bound := sphere_bessel hη hq hchart s
    have hqle : (q : ℝ) ≤ 256 := by
      exact_mod_cast (show q ≤ 256 by omega)
    have hpowers : (q : ℝ) ^ k ≤ (256 : ℝ) ^ k := by
      gcongr <;> linarith
    have one_le : (1 : ℝ) ≤ (256 : ℝ) ^ k * ((q : ℝ) ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      simpa using hpowers
    have compare_small : (256 : ℝ) ^ k * ((q : ℝ) ^ k)⁻¹ ≤
        (constant + (256 : ℝ) ^ k) * ((q : ℝ) ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hconstant) (by positivity)
    exact ⟨bound.1.trans (one_le.trans compare_small),
      bound.2.trans (one_le.trans compare_small)⟩

/-- Bessel's inequality bounds each individual rotated-orbital coefficient by one. -/
private lemma sphere_coeff_norm_le_one (hη : IsCutoff η) {flux : ℕ}
    (hflux : 1 ≤ flux) {point : ℂ}
    (hpoint : ‖point‖ < Real.sqrt (2 * (flux : ℝ))) (slot : Slot) :
    ‖sphereFrameCoeff η flux (Sphere.coherentVec flux point) slot‖ ≤ 1 ∧
      ‖sphereFrameCoeff η flux (Sphere.excitedVec flux point) slot‖ ≤ 1 := by
  have bound := sphere_bessel hη hflux hpoint ({slot} : Finset Slot)
  simp only [Finset.sum_singleton] at bound
  constructor
  · nlinarith [bound.1,
      sq_nonneg (‖sphereFrameCoeff η flux (Sphere.coherentVec flux point) slot‖ - 1)]
  · nlinarith [bound.2,
      sq_nonneg (‖sphereFrameCoeff η flux (Sphere.excitedVec flux point) slot‖ - 1)]

/-- Twice the window number bounds the norm of a slot center. -/
private lemma sphere_tail_center_norm_le (slot : Slot) :
    ‖slot.center‖ ≤ 2 * (slot.num : ℝ) := by
  have phase_norm :
      ‖Complex.exp (Complex.I * (slot.angle : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [Slot.center_eq, norm_mul, phase_norm, mul_one]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    Real.sqrt (2 * ((slot.num : ℝ) ^ 2 - 1)) ≤
        Real.sqrt ((2 * (slot.num : ℝ)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (slot.num : ℝ)]
    _ = 2 * (slot.num : ℝ) := Real.sqrt_sq (by positivity)

/-- Bounded flux bounds the distance between a chart point and a northern center. -/
private lemma sphere_tail_distance_le {flux : ℕ} {point : ℂ} {slot : Slot}
    {threshold : ℝ} (hpoint : ‖point‖ < Real.sqrt (2 * (flux : ℝ)))
    (hnorth : 4 * slot.num ^ 2 ≤ flux) (hflux : (flux : ℝ) ≤ threshold) :
    1 + ‖point - slot.center‖ ≤ 2 * threshold + 3 := by
  have hindex : 4 * (slot.num : ℝ) ^ 2 ≤ (flux : ℝ) := by
    exact_mod_cast hnorth
  have sqrt_le : Real.sqrt (2 * (flux : ℝ)) ≤ (flux : ℝ) + 1 := by
    calc
      Real.sqrt (2 * (flux : ℝ)) ≤
          Real.sqrt (((flux : ℝ) + 1) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg (flux : ℝ)]
      _ = (flux : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have center_le : ‖slot.center‖ ≤ (flux : ℝ) + 1 := by
    apply (sphere_tail_center_norm_le slot).trans
    nlinarith [sq_nonneg ((slot.num : ℝ) - 1), sq_nonneg (slot.num : ℝ)]
  have triangle := norm_sub_le point slot.center
  linarith

/-- At sufficiently large flux, northern slots satisfy the margin required by sphere decay. -/
private lemma sphere_tail_flux_condition {margin : ℝ} (hmargin : 0 ≤ margin)
    {flux : ℕ} {slot : Slot} (hnorth : 4 * slot.num ^ 2 ≤ flux)
    (hlarge : 32 * (margin + 1) ^ 2 ≤ (flux : ℝ)) :
    ((slot.num : ℝ) + margin) ^ 2 ≤ (flux : ℝ) / 2 := by
  have hindex : 4 * (slot.num : ℝ) ^ 2 ≤ (flux : ℝ) := by
    exact_mod_cast hnorth
  have hmargin_sq : 24 * margin ^ 2 ≤ (flux : ℝ) := by
    nlinarith [sq_nonneg margin]
  nlinarith [sq_nonneg ((slot.num : ℝ) - 2 * margin)]

/-- **Decay on the northern slots,** with constants for all `q ≥ 1`. -/
theorem north_decay (hη : IsCutoff η) (D : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (q : ℕ) (z : ℂ) (x : Slot), 1 ≤ q → ‖z‖ < Real.sqrt (2 * (q : ℝ)) → 4 * x.num ^ 2 ≤ q →
      ‖sphereFrameCoeff η q (Sphere.coherentVec q z) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
      ‖sphereFrameCoeff η q (Sphere.excitedVec q z) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  obtain ⟨margin, constant, hmargin, hconstant, hdecay⟩ := sphere_decay hη D
  let threshold : ℝ := 32 * (margin + 1) ^ 2
  have hthreshold : 0 ≤ threshold := by
    dsimp [threshold]
    positivity
  have hpower : 0 ≤ (2 * threshold + 3) ^ D := by positivity
  refine ⟨constant + (2 * threshold + 3) ^ D, add_nonneg hconstant hpower, ?_⟩
  intro q z x hq hz hx
  have compare :
      constant * ((1 + ‖z - x.center‖) ^ D)⁻¹ ≤
        (constant + (2 * threshold + 3) ^ D) * ((1 + ‖z - x.center‖) ^ D)⁻¹ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hpower) (by positivity)
  by_cases hlarge : threshold ≤ (q : ℝ)
  · have hnorth := sphere_tail_flux_condition hmargin hx hlarge
    have bound := hdecay q z x hq hz hnorth
    exact ⟨bound.1.trans compare, bound.2.trans compare⟩
  · have bound := sphere_coeff_norm_le_one hη hq hz x
    have distance_bound : 1 + ‖z - x.center‖ ≤ 2 * threshold + 3 :=
      sphere_tail_distance_le hz hx (le_of_lt (lt_of_not_ge hlarge))
    have powers : (1 + ‖z - x.center‖) ^ D ≤ (2 * threshold + 3) ^ D := by
      gcongr <;> linarith [norm_nonneg (z - x.center)]
    have one_le :
        (1 : ℝ) ≤ (2 * threshold + 3) ^ D * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      simpa using powers
    have compare_small :
        (2 * threshold + 3) ^ D * ((1 + ‖z - x.center‖) ^ D)⁻¹ ≤
          (constant + (2 * threshold + 3) ^ D) * ((1 + ‖z - x.center‖) ^ D)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hconstant) (by positivity)
    exact ⟨bound.1.trans (one_le.trans compare_small),
      bound.2.trans (one_le.trans compare_small)⟩

end LaughlinFQHE.Plane
