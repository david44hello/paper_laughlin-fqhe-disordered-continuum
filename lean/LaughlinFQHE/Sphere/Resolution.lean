/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model
import all LaughlinFQHE.Sphere.Orthonormal

/-!
# Coherent resolution of the Hamiltonians of the sphere

`H_q` and the disorder term as integrals over the Lambert disk of pairs in rotated orbitals:
`U(g_z) e_0 = k_z^{(q)}` and `U(g_z) e_1`, `g_z ∈ SU(2)` the rotation that takes the north pole to the
point of the chart `z` ((2.5), (2.8) and (2.9) of the paper).
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-- The coefficients `binom(q,j)^{1/2} s^{q-j} t̄^j` of the coherent state `k_z^{(q)} = U(g_z) e_0`,
`t = z/√(2q)`, `s = √(1 - |t|²)`. -/
noncomputable def coherentVec (q : ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  ((Real.sqrt (q.choose j : ℝ) * Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (q - j) : ℝ) : ℂ) *
    (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ j

/-- The coefficients `(binom(q,j)/q)^{1/2} (j s^{q-j+1} t̄^{j-1} - (q-j) t s^{q-j-1} t̄^j)` of the rotated
first excited orbital `U(g_z) e_1`. -/
noncomputable def excitedVec (q : ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  (Real.sqrt ((q.choose j : ℝ) / (q : ℝ)) : ℂ) *
    ((j : ℂ) * (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j + 1) *
        (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (j - 1) -
      ((q : ℂ) - (j : ℂ)) * (z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) *
        (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j - 1) *
        (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ j)

/-- `c(f) = ∑_j conj(f_j) c_j`. -/
noncomputable def fieldOp (q : ℕ) (f : ℕ → ℂ) : FockOp q :=
  ∑ j : Orbital q, conj (f j.val) • annihilate q j

/-- The pair annihilator `B(U(g_z)^{⊗2} v_0) = c(U(g_z) e_1) c(U(g_z) e_0)`, `v_0 = e_0 ∧ e_1`. -/
noncomputable def pairOp (q : ℕ) (z : ℂ) : FockOp q :=
  fieldOp q (excitedVec q z) * fieldOp q (coherentVec q z)

/-! ## 1. The chart coordinates and the pair amplitude -/

/-- The real chart coordinate `s = √(1 - |t|²)`. -/
private noncomputable def chartS (q : ℕ) (z : ℂ) : ℝ := Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ)))

/-- The complex chart coordinate `t̄`. -/
private noncomputable def chartW (q : ℕ) (z : ℂ) : ℂ := conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)

/-- `|t|² = |z|²/(2q)`. -/
private lemma chart_mul (q : ℕ) (z : ℂ) :
    z / (Real.sqrt (2 * (q : ℝ)) : ℂ) * chartW q z = ((‖z‖ ^ 2 / (2 * (q : ℝ)) : ℝ) : ℂ) := by
  have h1 : (Real.sqrt (2 * (q : ℝ)) : ℂ) * (Real.sqrt (2 * (q : ℝ)) : ℂ) =
      ((2 * (q : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have h2 : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, complex_conj_mul_self_norm_sq]
  rw [chartW, div_mul_div_comm, h1, h2, Complex.ofReal_div]

/-- `conj t̄ = t`. -/
private lemma conj_chartW (q : ℕ) (z : ℂ) :
    conj (chartW q z) = z / (Real.sqrt (2 * (q : ℝ)) : ℂ) := by
  rw [chartW, map_div₀, Complex.conj_conj, Complex.conj_ofReal]

/-- `s² = 1 - |t|²` on the disk. -/
private lemma chartS_sq {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :
    chartS q z ^ 2 = 1 - ‖z‖ ^ 2 / (2 * (q : ℝ)) :=
  Real.sq_sqrt (lambert_weight_nonneg q hq z hz)

/-- `s² + |t|² = 1` on the disk. -/
private lemma chart_identity {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :
    (chartS q z : ℂ) ^ 2 + z / (Real.sqrt (2 * (q : ℝ)) : ℂ) * chartW q z = 1 := by
  rw [chart_mul, ← Complex.ofReal_pow, chartS_sq hq hz, ← Complex.ofReal_add, sub_add_cancel,
    Complex.ofReal_one]

/-- The coherent state in the chart coordinates. -/
private lemma coherentVec_eq (q : ℕ) (z : ℂ) (j : ℕ) :
    coherentVec q z j =
      (Real.sqrt (q.choose j : ℝ) : ℂ) * (chartS q z : ℂ) ^ (q - j) * chartW q z ^ j := by
  simp only [coherentVec, chartS, chartW, Complex.ofReal_mul, Complex.ofReal_pow]

/-- The excited state in the chart coordinates. -/
private lemma excitedVec_eq (q : ℕ) (z : ℂ) (j : ℕ) :
    excitedVec q z j = (Real.sqrt ((q.choose j : ℝ) / (q : ℝ)) : ℂ) *
      ((j : ℂ) * (chartS q z : ℂ) ^ (q - j + 1) * chartW q z ^ (j - 1) -
        ((q : ℂ) - (j : ℂ)) * (z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) *
          (chartS q z : ℂ) ^ (q - j - 1) * chartW q z ^ j) := rfl

/-- A factor zero makes a cut-off natural subtraction harmless. -/
private lemma natCast_mul_pow_pred (n : ℕ) (x : ℂ) : (n : ℂ) * x ^ (n - 1) * x = n * x ^ n := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]

/-- The bracket of the pair amplitude: `j s² - (q-j)|t|² - i s² + (q-i)|t|² = j - i`. -/
private lemma bracket_identity {q i j : ℕ} (hij : i < j) (hj : j ≤ q) {s v w : ℂ}
    (h : s ^ 2 + v * w = 1) :
    s ^ (q - i) * w ^ i *
        ((j : ℂ) * s ^ (q - j + 1) * w ^ (j - 1) - ((q : ℂ) - j) * v * s ^ (q - j - 1) * w ^ j) -
      s ^ (q - j) * w ^ j *
        ((i : ℂ) * s ^ (q - i + 1) * w ^ (i - 1) - ((q : ℂ) - i) * v * s ^ (q - i - 1) * w ^ i) =
      ((j : ℂ) - i) * s ^ (2 * q - 1 - i - j) * w ^ (i + j - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = i + 1 + d + r := ⟨q - (i + 1 + d), by omega⟩
  have hr := natCast_mul_pow_pred r s
  have hi := natCast_mul_pow_pred i w
  rw [show i + 1 + d + r - i = d + r + 1 by omega, show i + 1 + d + r - (i + 1 + d) = r by omega,
    show i + 1 + d - 1 = i + d by omega, show d + r + 1 - 1 = d + r by omega,
    show 2 * (i + 1 + d + r) - 1 - i - (i + 1 + d) = d + 2 * r by omega,
    show i + (i + 1 + d) - 1 = 2 * i + d by omega]
  push_cast
  linear_combination (-(s ^ (d + r) * w ^ (2 * i + 1 + d) * v)) * hr -
    (s ^ (d + 2 * r + 2) * w ^ (i + d)) * hi +
    (((d : ℂ) + 1) * s ^ (d + 2 * r) * w ^ (2 * i + d)) * h

/-- The pair amplitude `k_i e_j - k_j e_i = (j-i) (C_i C_j/q)^{1/2} s^{2q-1-i-j} t̄^{i+j-1}`. -/
private lemma pair_amplitude {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) {i j : ℕ} (hij : i < j) (hj : j ≤ q) :
    coherentVec q z i * excitedVec q z j - coherentVec q z j * excitedVec q z i =
      ((((j : ℝ) - (i : ℝ)) * (Real.sqrt (q.choose i : ℝ) * Real.sqrt (q.choose j : ℝ) /
        Real.sqrt (q : ℝ)) : ℝ) : ℂ) *
        ((chartS q z : ℂ) ^ (2 * q - 1 - i - j) * chartW q z ^ (i + j - 1)) := by
  have h := bracket_identity hij hj (chart_identity hq hz)
  rw [coherentVec_eq, coherentVec_eq, excitedVec_eq, excitedVec_eq,
    Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
  push_cast
  linear_combination ((Real.sqrt (q.choose i : ℝ) : ℂ) * (Real.sqrt (q.choose j : ℝ) : ℂ) /
    (Real.sqrt (q : ℝ) : ℂ)) * h

/-! ## 2. The pair operator in the pair channels -/

/-- The amplitude `a_p(z) = binom(2q-2,p)^{1/2} s^{2q-2-p} t̄^p` of the pair channel `p`. -/
private noncomputable def pairAmp (q p : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt ((2 * q - 2).choose p : ℝ) : ℂ) * (chartS q z : ℂ) ^ (2 * q - 2 - p) * chartW q z ^ p

/-- The number `Z` of `pairCoeff` is `q binom(2q-2,p)`. -/
private lemma pairCoeff_norm {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    ((p : ℝ) + 1) * (2 * (q : ℝ) - ((p : ℝ) + 1)) / (2 * (2 * (q : ℝ) - 1)) *
      ((2 * q).choose (p + 1) : ℝ) = q * ((2 * q - 2).choose p : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [show 2 * (m + 1) - 2 = 2 * m by omega] at hp ⊢
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
  have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) p
  have h2 := Nat.choose_mul_succ_eq (2 * m) p
  have h1' : ((2 * m + 1 : ℝ) + 1) * ((2 * m + 1).choose p : ℝ) =
      ((2 * m + 1 + 1).choose (p + 1) : ℝ) * ((p : ℝ) + 1) := by exact_mod_cast h1
  have h2' : ((2 * m).choose p : ℝ) * (2 * m + 1) =
      ((2 * m + 1).choose p : ℝ) * (2 * m + 1 - p) := by
    have h3 : ((2 * m + 1 - p : ℕ) : ℝ) = 2 * m + 1 - p := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h3]; exact_mod_cast h2
  have h4 : (2 * (2 * ((m + 1 : ℕ) : ℝ) - 1)) ≠ 0 := by
    push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  rw [div_mul_eq_mul_div, div_eq_iff h4]
  push_cast
  linear_combination (-(2 * (m : ℝ) + 1 - p)) * h1' - (2 * (m : ℝ) + 2) * h2'

/-- `v_p(i,j) binom(2q-2,p)^{1/2} = (j-i) (C_i C_j/q)^{1/2}` for `i + j = p + 1`. -/
private lemma pairCoeff_mul_sqrt {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) {i j : Orbital q}
    (h : i.val + j.val = p + 1) :
    pairCoeff q p i j * Real.sqrt ((2 * q - 2).choose p : ℝ) =
      ((j.val : ℝ) - (i.val : ℝ)) * (Real.sqrt (q.choose i.val : ℝ) *
        Real.sqrt (q.choose j.val : ℝ) / Real.sqrt (q : ℝ)) := by
  have hB : Real.sqrt ((2 * q - 2).choose p : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hp)).ne'
  have hq' : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hq)).ne'
  rw [pairCoeff, ite_eq_left h, pairCoeff_norm hq hp, Real.sqrt_div (by positivity),
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp

/-- The product of two annihilation operators in the occupation basis. -/
private lemma annihilate_mul_apply {q : ℕ} (i j : Orbital q) (S T : Occ q) :
    (annihilate q i * annihilate q j) S T =
      if j ∈ T ∧ i ∈ T.erase j ∧ S = (T.erase j).erase i then
        (-1 : ℂ) ^ ((T.erase j).filter (fun k => k < i)).card *
          (-1 : ℂ) ^ (T.filter (fun k => k < j)).card else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (T.erase j)]
  · by_cases hj : j ∈ T <;> by_cases hi : i ∈ T.erase j ∧ S = (T.erase j).erase i <;>
      simp only [annihilate, hj, hi, true_and, false_and, and_true, ite_true, ite_false, zero_mul,
        mul_zero]
  · intro R _ hR
    simp [annihilate, hR]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `c_i c_j = - c_j c_i` for `i < j`. -/
private lemma annihilate_anticomm_of_lt {q : ℕ} {i j : Orbital q} (hij : i < j) :
    annihilate q i * annihilate q j = -(annihilate q j * annihilate q i) := by
  ext S T
  rw [Matrix.neg_apply, annihilate_mul_apply, annihilate_mul_apply, Finset.erase_right_comm]
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · have h1 : (T.erase j).filter (fun k => k < i) = T.filter (fun k => k < i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(h.2.trans hij).ne, h.1⟩, h.2⟩⟩
      have h2 : (T.erase i).filter (fun k => k < j) = (T.filter (fun k => k < j)).erase i := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
      have h3 : ((T.filter (fun k => k < j)).erase i).card + 1 =
          (T.filter (fun k => k < j)).card :=
        Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi, hij⟩)
      have hi' : i ∈ T.erase j := Finset.mem_erase.mpr ⟨hij.ne, hi⟩
      have hj' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨hij.ne', hj⟩
      simp only [hi, hj, hi', hj', true_and]
      split_ifs
      · rw [h1, h2, ← h3, pow_succ]
        ring
      · simp
    · simp [hj]
  · simp [hi]

/-- `c_i² = 0`. -/
private lemma annihilate_mul_self {q : ℕ} (i : Orbital q) : annihilate q i * annihilate q i = 0 := by
  ext S T
  rw [annihilate_mul_apply]
  simp

/-- A double sum without diagonal is a sum over the pairs `i < j`. -/
private lemma sum_sum_eq_sum_lt {q : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Orbital q → Orbital q → M) (hF : ∀ i, F i i = 0) :
    ∑ a, ∑ b, F a b = ∑ i, ∑ j, if i < j then F j i + F i j else 0 := by
  have h1 : ∀ a b, F a b = (if b < a then F a b else 0) + (if a < b then F a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [hF]
    · simp [h, h.not_gt]
  calc
    _ = ∑ a, ∑ b, ((if b < a then F a b else 0) + (if a < b then F a b else 0)) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b
    _ = ∑ i, ∑ j, ((if i < j then F j i else 0) + (if i < j then F i j else 0)) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      split_ifs <;> simp

/-- The product of two smeared fields as a sum over the pairs `i < j`. -/
private lemma fieldOp_mul_fieldOp {q : ℕ} (f g : ℕ → ℂ) :
    fieldOp q f * fieldOp q g = ∑ i : Orbital q, ∑ j : Orbital q,
      if i < j then conj (g i.val * f j.val - g j.val * f i.val) •
        (annihilate q j * annihilate q i) else 0 := by
  have h : fieldOp q f * fieldOp q g = ∑ a : Orbital q, ∑ b : Orbital q,
      (conj (f a.val) * conj (g b.val)) • (annihilate q a * annihilate q b) := by
    simp only [fieldOp, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [h, sum_sum_eq_sum_lt _ fun i => by rw [annihilate_mul_self, smul_zero]]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [annihilate_anticomm_of_lt hij, smul_neg, ← neg_smul, ← add_smul, map_sub, map_mul, map_mul]
    congr 1
    ring
  · rfl

/-- `B(z) = ∑_p conj(a_p(z)) B(v_p)` on the disk. -/
private lemma pairOp_eq_sum {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :
    pairOp q z = ∑ p ∈ Finset.range (2 * q - 1), conj (pairAmp q p z) • pairAnnihilate q p := by
  have h : ∑ p ∈ Finset.range (2 * q - 1), conj (pairAmp q p z) • pairAnnihilate q p =
      ∑ i : Orbital q, ∑ j : Orbital q, ∑ p ∈ Finset.range (2 * q - 1),
        conj (pairAmp q p z) • (if i < j then (pairCoeff q p i j : ℂ) •
          (annihilate q j * annihilate q i) else 0) := by
    simp only [pairAnnihilate, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h, pairOp, fieldOp_mul_fieldOp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · have hij' : i.val < j.val := hij
    have hj : j.val ≤ q := Nat.le_of_lt_succ j.isLt
    rw [Finset.sum_eq_single (i.val + j.val - 1)]
    · have hsum : i.val + j.val = (i.val + j.val - 1) + 1 := by omega
      have hp : i.val + j.val - 1 ≤ 2 * q - 2 := by omega
      rw [smul_smul, pair_amplitude hq hz hij' hj, ← pairCoeff_mul_sqrt hq hp hsum, pairAmp,
        show 2 * q - 1 - i.val - j.val = 2 * q - 2 - (i.val + j.val - 1) by omega]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    · intro p _ hp
      have : ¬ (i.val + j.val = p + 1) := by omega
      rw [pairCoeff, ite_eq_right this,Complex.ofReal_zero, zero_smul, smul_zero]
    · intro hp
      exact absurd (Finset.mem_range.mpr (by omega)) hp
  · simp

/-! ## 3. The integrals over the disk -/

/-- A continuous function is integrable on the disk. -/
private lemma integrableOn_disk {f : ℂ → ℂ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (Metric.ball (0 : ℂ) r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
    Metric.ball_subset_closedBall

/-- The coordinate `s` is continuous. -/
private lemma continuous_chartS (q : ℕ) : Continuous fun z => (chartS q z : ℂ) := by
  unfold chartS
  fun_prop

/-- The coordinate `t̄` is continuous. -/
private lemma continuous_chartW (q : ℕ) : Continuous (chartW q) := by
  unfold chartW
  exact Complex.continuous_conj.div_const _

/-- The amplitudes are continuous. -/
private lemma continuous_pairAmp (q p : ℕ) : Continuous (pairAmp q p) :=
  (continuous_const.mul ((continuous_chartS q).pow _)).mul ((continuous_chartW q).pow _)

/-- The coefficients of the coherent states are continuous. -/
private lemma continuous_coherentVec (q j : ℕ) : Continuous fun z => coherentVec q z j := by
  simp only [coherentVec_eq]
  exact (continuous_const.mul ((continuous_chartS q).pow _)).mul ((continuous_chartW q).pow _)

/-- A rotation multiplies `a_p` by a phase. -/
private lemma pairAmp_mul_unit (q p : ℕ) {rot : ℂ} (hrot : ‖rot‖ = 1) (z : ℂ) :
    pairAmp q p (rot * z) = conj rot ^ p * pairAmp q p z := by
  have h1 : chartS q (rot * z) = chartS q z := by rw [chartS, norm_mul, hrot, one_mul, chartS]
  have h2 : chartW q (rot * z) = conj rot * chartW q z := by
    rw [chartW, map_mul, mul_div_assoc, chartW]
  rw [pairAmp, h1, h2, mul_pow, pairAmp]
  ring

/-- Different amplitudes are orthogonal on the disk. -/
private lemma pairAmp_offDiagonal (q : ℕ) {p p' : ℕ} (hne : p ≠ p') :
    ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      pairAmp q p z * conj (pairAmp q p' z) = 0 := by
  obtain ⟨rot, hrot, hprim⟩ := exists_unit_primitiveRoot (p + p' + 1) (by omega)
  have hinv := disk_integral_mul_unit (Real.sqrt (2 * (q : ℝ))) rot hrot
    fun z => pairAmp q p z * conj (pairAmp q p' z)
  have hphase : ∀ z, pairAmp q p (rot * z) * conj (pairAmp q p' (rot * z)) =
      (conj rot ^ p * rot ^ p') * (pairAmp q p z * conj (pairAmp q p' z)) := fun z => by
    rw [pairAmp_mul_unit q p hrot, pairAmp_mul_unit q p' hrot, map_mul, map_pow, Complex.conj_conj]
    ring
  simp only [hphase] at hinv
  rw [integral_const_mul] at hinv
  have hunit : conj rot ^ p * rot ^ p = 1 := by
    rw [← mul_pow, complex_conj_mul_self_norm_sq, hrot]
    simp
  have hone : conj rot ^ p * rot ^ p' ≠ 1 := fun h => by
    have h0 : conj rot ^ p ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hunit
      exact zero_ne_one hunit
    exact hne (hprim.pow_inj (by omega) (by omega) (mul_left_cancel₀ h0 (hunit.trans h.symm)))
  by_contra hI
  exact hone (mul_right_cancel₀ hI (hinv.trans (one_mul _).symm))

/-- The squared norm of `a_p` on the disk is `2πq/(2q-1)`. -/
private lemma pairAmp_diagonal {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      pairAmp q p z * conj (pairAmp q p z) =
        ((2 * Real.pi * (q : ℝ) / (2 * (q : ℝ) - 1) : ℝ) : ℂ) := by
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      pairAmp q p z * conj (pairAmp q p z) = (((2 * q - 2).choose p : ℝ) : ℂ) *
        (((‖z‖ ^ 2 / (2 * (q : ℝ))) ^ p *
          (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (2 * q - 2 - p) : ℝ) : ℂ) := fun z hz => by
    have h1 : (Real.sqrt ((2 * q - 2).choose p : ℝ) : ℂ) *
        (Real.sqrt ((2 * q - 2).choose p : ℝ) : ℂ) = (((2 * q - 2).choose p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← chart_mul, ← chartS_sq hq hz,
      ← h1, pairAmp]
    simp only [map_mul, map_pow, Complex.conj_ofReal, conj_chartW, Complex.ofReal_pow]
    ring
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpt, integral_const_mul,
    lambert_radial_moment_changeVariables q hq, beta_polynomial_integral, ← Complex.ofReal_mul]
  congr 1
  have hfac : (((2 * q - 2).choose p : ℝ) * (p.factorial : ℝ)) * ((2 * q - 2 - p).factorial : ℝ) =
      ((2 * q - 2).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hp
  have hsucc : ((p + (2 * q - 2 - p) + 1).factorial : ℝ) =
      (2 * (q : ℝ) - 1) * ((2 * q - 2).factorial : ℝ) := by
    rw [show p + (2 * q - 2 - p) + 1 = 2 * q - 2 + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    rw [show 2 * q - 2 + 1 = 2 * q - 1 by omega, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hq1 : (2 * (q : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h1 : ((2 * q - 2).choose p : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hp).ne'
  have h2 : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  have h3 : ((2 * q - 2 - p).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [hsucc, ← hfac]
  field_simp

/-- The matrix entries of `B(z)* B(z)` in the pair channels. -/
private lemma pairOp_sq_apply {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) (S T : Occ q) :
    ((pairOp q z)ᴴ * pairOp q z) S T =
      ∑ p ∈ Finset.range (2 * q - 1), ∑ p' ∈ Finset.range (2 * q - 1),
        pairAmp q p z * conj (pairAmp q p' z) *
          ((pairAnnihilate q p)ᴴ * pairAnnihilate q p') S T := by
  rw [pairOp_eq_sum hq hz, Matrix.conjTranspose_sum, Finset.sum_mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]
  simp

/-- `H_q = (2q-1)/(2πq) ∫ B(z)* B(z) d²z` over the Lambert disk. -/
theorem hamiltonian_eq_integral {q : ℕ} (hq : 1 ≤ q) (S T : Occ q) :
    hamiltonian q S T = (((2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ)) : ℝ) : ℂ) *
      ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))), ((pairOp q z)ᴴ * pairOp q z) S T := by
  classical
  have hq1 : (2 * (q : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hint : ∀ p p' : ℕ, IntegrableOn (fun z => pairAmp q p z * conj (pairAmp q p' z) *
      ((pairAnnihilate q p)ᴴ * pairAnnihilate q p') S T)
      (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) := fun p p' =>
    integrableOn_disk (((continuous_pairAmp q p).mul
      (Complex.continuous_conj.comp (continuous_pairAmp q p'))).mul continuous_const) _
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      (fun z hz => pairOp_sq_apply hq hz S T),
    integral_finsetSum _ fun p _ => integrable_finsetSum _ fun p' _ => hint p p',
    Finset.mul_sum, hamiltonian, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≤ 2 * q - 2 := by have := Finset.mem_range.mp hp; omega
  rw [integral_finsetSum _ fun p' _ => hint p p', Finset.sum_eq_single p]
  · rw [integral_mul_const, pairAmp_diagonal hq hp', ← mul_assoc, ← Complex.ofReal_mul]
    rw [show (2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ)) *
      (2 * Real.pi * (q : ℝ) / (2 * (q : ℝ) - 1)) = 1 by field_simp]
    rw [Complex.ofReal_one, one_mul]
  · intro p' _ hne
    rw [integral_mul_const, pairAmp_offDiagonal q hne.symm, zero_mul]
  · intro h
    exact absurd hp h

/-- The orbital `e_j` is `((q+1)/(2πq))^{1/2} conj(k_z)_j`. -/
private lemma orbitalFn_eq (q : ℕ) (j : Orbital q) (z : ℂ) :
    orbitalFn q j z = (Real.sqrt (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ))) : ℂ) *
      conj (coherentVec q z j.val) := by
  rw [coherentVec_eq, orbitalFn, Real.sqrt_mul (by positivity)]
  simp only [map_mul, map_pow, Complex.conj_ofReal, conj_chartW, Complex.ofReal_mul,
    Complex.ofReal_pow, chartS]
  ring

/-- The matrix entries of `c*(k_z) c(k_z)`. -/
private lemma fieldOp_sq_apply (q : ℕ) (f : ℕ → ℂ) (S T : Occ q) :
    ((fieldOp q f)ᴴ * fieldOp q f) S T = ∑ i : Orbital q, ∑ j : Orbital q,
      f i.val * conj (f j.val) * ((annihilate q i)ᴴ * annihilate q j) S T := by
  rw [fieldOp, Matrix.conjTranspose_sum, Finset.sum_mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]
  simp

/-- `dΓ(T_q(φ)) = (q+1)/(2πq) ∫ φ(z) c*(k_z) c(k_z) d²z` over the Lambert disk. -/
theorem secondQuant_eq_integral {q : ℕ} (hq : 1 ≤ q) {φ : ℂ → ℝ} (hφ : IsDisorder φ) (S T : Occ q) :
    secondQuant q (toeplitz q φ) S T = (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) : ℝ) *
      ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
        (φ z : ℂ) * ((fieldOp q (coherentVec q z))ᴴ * fieldOp q (coherentVec q z)) S T := by
  classical
  have hint : ∀ i j : Orbital q, IntegrableOn (fun z => (φ z : ℂ) *
      (coherentVec q z i.val * conj (coherentVec q z j.val) *
        ((annihilate q i)ᴴ * annihilate q j) S T))
      (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) := fun i j => by
    refine Integrable.bdd_mul (c := 1) ?_ ?_ ?_
    · exact integrableOn_disk (((continuous_coherentVec q i.val).mul
        (Complex.continuous_conj.comp (continuous_coherentVec q j.val))).mul continuous_const) _
    · exact (Complex.measurable_ofReal.comp hφ.1).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hφ.2 z
  have hc : (Real.sqrt (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ))) : ℂ) *
      (Real.sqrt (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ))) : ℂ) =
      ((((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp only [fieldOp_sq_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j,
    Finset.mul_sum, secondQuant, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, toeplitz, ← integral_mul_const, ← integral_const_mul]
  congr 1
  funext z
  rw [orbitalFn_eq, orbitalFn_eq, ← hc, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- The variance of the binomial distribution. -/
private lemma binomial_variance (q : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (q + 1), ((q : ℝ) * x - j) ^ 2 *
      ((q.choose j : ℝ) * x ^ j * (1 - x) ^ (q - j)) = q * x * (1 - x) := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.variance ℝ q)
  simpa [Polynomial.eval_finsetSum,bernsteinPolynomial] using h

/-- `|t̄|² = |z|²/(2q)`. -/
private lemma norm_chartW_sq (q : ℕ) (z : ℂ) : ‖chartW q z‖ ^ 2 = ‖z‖ ^ 2 / (2 * (q : ℝ)) := by
  rw [chartW, norm_div, div_pow, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]

/-- The weight of the coherent state is the binomial weight. -/
private lemma norm_coherentVec_sq {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) (j : ℕ) :
    ‖coherentVec q z j‖ ^ 2 = (‖z‖ ^ 2 / (2 * (q : ℝ))) ^ j *
      (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (q - j) * (q.choose j : ℝ) := by
  rw [coherentVec_eq, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _),
    ← pow_mul, ← pow_mul, mul_comm (q - j) 2, mul_comm j 2, pow_mul, pow_mul, sq_abs,
    chartS_sq hq hz, norm_chartW_sq]
  ring

/-- The bracket of the excited orbital: `s² j - (q-j)|t|² = j - q|t|²`. -/
private lemma excited_bracket {q j : ℕ} (hj : j ≤ q) {s v w : ℂ} (h : s ^ 2 + v * w = 1) :
    w * s * ((j : ℂ) * s ^ (q - j + 1) * w ^ (j - 1) -
        ((q : ℂ) - j) * v * s ^ (q - j - 1) * w ^ j) =
      ((j : ℂ) - q * (v * w)) * s ^ (q - j) * w ^ j := by
  obtain ⟨r, rfl⟩ : ∃ r, q = j + r := ⟨q - j, by omega⟩
  have hr := natCast_mul_pow_pred r s
  have hi := natCast_mul_pow_pred j w
  rw [show j + r - j = r by omega]
  push_cast
  linear_combination (s ^ (r + 2)) * hi - (v * w ^ (j + 1)) * hr + ((j : ℂ) * s ^ r * w ^ j) * h

/-- `s² |t|² |(e_z)_j|²` is the binomial weight times `(q|t|² - j)²/q`. -/
private lemma norm_excitedVec_sq {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) {j : ℕ} (hj : j ≤ q) :
    (‖z‖ ^ 2 / (2 * (q : ℝ))) * (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) * ‖excitedVec q z j‖ ^ 2 =
      ((q : ℝ) * (‖z‖ ^ 2 / (2 * (q : ℝ))) - j) ^ 2 * ((q.choose j : ℝ) *
        (‖z‖ ^ 2 / (2 * (q : ℝ))) ^ j * (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (q - j)) / q := by
  have hb := excited_bracket hj (chart_identity hq hz)
  have key : chartW q z * (chartS q z : ℂ) * excitedVec q z j =
      ((Real.sqrt ((q.choose j : ℝ) / (q : ℝ)) *
        ((j : ℝ) - (q : ℝ) * (‖z‖ ^ 2 / (2 * (q : ℝ)))) * chartS q z ^ (q - j) : ℝ) : ℂ) *
          chartW q z ^ j := by
    rw [chart_mul] at hb
    rw [excitedVec_eq]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_pow]
    linear_combination (Real.sqrt ((q.choose j : ℝ) / (q : ℝ)) : ℂ) * hb
  have h := congrArg (fun x : ℂ => ‖x‖ ^ 2) key
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
  rw [norm_chartW_sq, chartS_sq hq hz, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul,
    mul_comm (q - j) 2, mul_comm j 2, pow_mul, pow_mul, sq_abs, chartS_sq hq hz,
    norm_chartW_sq] at h
  rw [h]
  ring

/-- At the north pole the excited orbital is `e_1`. -/
private lemma excitedVec_zero {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    excitedVec q 0 j = if j = 1 then 1 else 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hs : chartS q 0 = 1 := by simp [chartS]
  have hw : chartW q 0 = 0 := by simp [chartW]
  rw [excitedVec_eq, hs, hw]
  rcases j with _ | _ | j
  · simp
  · simp [hq0]
  · simp

/-- On the disk the rotated orbitals are orthonormal. -/
theorem coherentVec_excitedVec_orthonormal {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :
    ∑ j : Orbital q, ‖coherentVec q z j.val‖ ^ 2 = 1 ∧
      ∑ j : Orbital q, ‖excitedVec q z j.val‖ ^ 2 = 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · rw [Fin.sum_univ_eq_sum_range (fun j => ‖coherentVec q z j‖ ^ 2) (q + 1),
      Finset.sum_congr rfl fun j _ => norm_coherentVec_sq hq hz j, ← add_pow, add_sub_cancel,
      one_pow]
  · rw [Fin.sum_univ_eq_sum_range (fun j => ‖excitedVec q z j‖ ^ 2) (q + 1)]
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [Finset.sum_eq_single 1]
      · rw [excitedVec_zero hq, ite_eq_left rfl]
        simp
      · intro j _ hj
        rw [excitedVec_zero hq, ite_eq_right hj]
        simp
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · have hx : 0 < ‖z‖ ^ 2 / (2 * (q : ℝ)) := by positivity
      have hy : 0 < 1 - ‖z‖ ^ 2 / (2 * (q : ℝ)) := by
        have hlt : ‖z‖ < Real.sqrt (2 * (q : ℝ)) := by simpa using hz
        rw [sub_pos, div_lt_one (by positivity)]
        exact (Real.lt_sqrt (norm_nonneg z)).mp hlt
      refine mul_left_cancel₀ (mul_pos hx hy).ne' ?_
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j hj =>
        norm_excitedVec_sq hq hz (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
        ← Finset.sum_div, binomial_variance]
      field_simp

end LaughlinFQHE.Sphere
