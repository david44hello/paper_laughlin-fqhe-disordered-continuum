/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CoeffDecay
public import LaughlinFQHE.Sphere.Resolution

/-! # Frame coefficients of the rotated orbitals of the sphere decay, uniformly in the flux -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate

/-- The coefficient `⟨z_x, J_q u⟩ = ∑_{j ≤ q} conj⟨ϕ_j, z_x⟩ u_j` of a vector `u` of the sphere in the
planar frame. -/
noncomputable def sphereFrameCoeff (η : ℝ → ℝ) (q : ℕ) (u : ℕ → ℂ) (x : Slot) : ℂ :=
  ∑ j ∈ Finset.range (q + 1), conj (atomCoeff η x j) * u j

/-! ## 1. The rotated orbitals in the chart -/

/-- The slope `w = z̄/(√2 s)`, `s = √(1 - |z|²/(2q))`, of the recursion of the coherent state. -/
private noncomputable def slope (q : ℕ) (z : ℂ) : ℂ :=
  conj z / ((Real.sqrt 2 : ℂ) * (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ))

/-- On the disk `s² = 1 - |z|²/(2q)` is positive. -/
private lemma chart_pos {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) :
    0 < 1 - ‖z‖ ^ 2 / (2 * (q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h := (Real.lt_sqrt (norm_nonneg z)).mp hz
  rw [sub_pos, div_lt_one (by positivity)]
  exact h

/-- `√(j+1) √binom(q,j+1) = √binom(q,j) √(q-j)`. -/
private lemma sqrt_choose_succ {q j : ℕ} (hj : j ≤ q) :
    Real.sqrt ((j : ℝ) + 1) * Real.sqrt (q.choose (j + 1) : ℝ) =
      Real.sqrt (q.choose j : ℝ) * Real.sqrt ((q : ℝ) - j) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  have h : (q.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (q.choose j : ℝ) * ((q - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq q j
  rw [Nat.cast_sub hj] at h
  linarith

/-- `√(1 - j/q) = √(q-j)/√q`. -/
private lemma sqrt_flux {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    Real.sqrt (1 - 1 / (q : ℝ) * t) = Real.sqrt ((q : ℝ) - t) / Real.sqrt (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← Real.sqrt_div' _ hq0.le]
  congr 1
  field_simp

/-- The coherent state of the sphere satisfies the recursion at inverse flux `1/q`. -/
private lemma isCoherent_coherentVec {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) :
    IsCoherent (1 / (q : ℝ)) (slope q z) (Sphere.coherentVec q z) where
  step j hj := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hjq : j ≤ q := by
      rw [one_div, inv_mul_le_iff₀ hq0, mul_one] at hj
      exact_mod_cast hj
    have hs : (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (chart_pos hq hz)).ne'
    have hr : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne'
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1 : (Real.sqrt ((j : ℝ) + 1) : ℂ) * (Real.sqrt (q.choose (j + 1) : ℝ) : ℂ) =
        (Real.sqrt (q.choose j : ℝ) : ℂ) * (Real.sqrt ((q : ℝ) - j) : ℂ) := by
      exact_mod_cast sqrt_choose_succ hjq
    rw [sqrt_flux hq, Sphere.coherentVec, Sphere.coherentVec, slope,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rcases hjq.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨n, hn⟩ : ∃ n, q - j = n + 1 := ⟨q - j - 1, by omega⟩
      have hn' : q - (j + 1) = n := by omega
      rw [hn, hn']
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
      generalize (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) = s at hs ⊢
      simp only [pow_succ]
      generalize (conj z / ((Real.sqrt 2 : ℂ) * (Real.sqrt (q : ℝ) : ℂ))) ^ j = T
      generalize (Real.sqrt (q : ℝ) : ℂ) = r at hr ⊢
      generalize (Real.sqrt 2 : ℂ) = t at h2 ⊢
      generalize (Real.sqrt ((j : ℝ) + 1) : ℂ) = a at h1 ⊢
      generalize (Real.sqrt (q.choose (j + 1) : ℝ) : ℂ) = b' at h1 ⊢
      generalize (Real.sqrt (q.choose j : ℝ) : ℂ) = b at h1 ⊢
      generalize (Real.sqrt ((q : ℝ) - j) : ℂ) = d at h1 ⊢
      calc a * (b' * s ^ n * (T * (conj z / (t * r))))
          = (a * b') * (s ^ n * T * (conj z / (t * r))) := by ring
        _ = (b * d) * (s ^ n * T * (conj z / (t * r))) := by rw [h1]
        _ = _ := by field_simp
  bound s := by
    have hball : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))) := mem_ball_zero_iff.mpr hz
    have h1 := (Sphere.coherentVec_excitedVec_orthonormal hq hball).1
    rw [Fin.sum_univ_eq_sum_range (fun j => ‖Sphere.coherentVec q z j‖ ^ 2) (q + 1)] at h1
    have h0 : ∀ j, j ∉ Finset.range (q + 1) → ‖Sphere.coherentVec q z j‖ ^ 2 = 0 := by
      intro j hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Sphere.coherentVec, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [← h1]
    calc ∑ j ∈ s, ‖Sphere.coherentVec q z j‖ ^ 2
        ≤ ∑ j ∈ s ∪ Finset.range (q + 1), ‖Sphere.coherentVec q z j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun _ _ _ => by positivity
      _ = _ := (Finset.sum_subset Finset.subset_union_right fun j _ hj => h0 j hj).symm

/-- The conjugate of the slope is `z/(√2 s)`. -/
private lemma conj_slope (q : ℕ) (z : ℂ) : conj (slope q z) =
    z / ((Real.sqrt 2 : ℂ) * (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ)) := by
  rw [slope, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_ofReal]

/-- The first half of the excited orbital is the raised coherent state. -/
private lemma excited_first {q : ℕ} (hq : 1 ≤ q) (z : ℂ) {j : ℕ} (hj : j ≤ q) :
    (Real.sqrt ((q.choose j : ℝ) / (q : ℝ)) : ℂ) *
        ((j : ℂ) * (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j + 1) *
          (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ (j - 1)) =
      ((Real.sqrt (j : ℝ) * Real.sqrt (1 - 1 / (q : ℝ) * ((j : ℝ) - 1)) : ℝ) : ℂ) *
        Sphere.coherentVec q z (j - 1) := by
  cases j with
  | zero => simp
  | succ n =>
    have h1 : (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt (q.choose (n + 1) : ℝ) : ℂ) =
        (Real.sqrt (q.choose n : ℝ) : ℂ) * (Real.sqrt ((q : ℝ) - n) : ℂ) := by
      exact_mod_cast sqrt_choose_succ (by omega : n ≤ q)
    have h2 : ((n : ℂ) + 1) = (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    have h3 : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    have h4 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    have h5 : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
    rw [h3, h4, h5, sqrt_flux hq, Sphere.coherentVec, Real.sqrt_div (Nat.cast_nonneg _),
      show q - (n + 1) + 1 = q - n by omega, Nat.add_sub_cancel, h2]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
    generalize (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - n) = S
    generalize (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ n = T
    linear_combination ((Real.sqrt ((n : ℝ) + 1) : ℂ) * S * T / (Real.sqrt (q : ℝ) : ℂ)) * h1

/-- The second half of the excited orbital is a multiple of the coherent state. -/
private lemma excited_second {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ)))
    {j : ℕ} (hj : j ≤ q) :
    (Real.sqrt ((q.choose j : ℝ) / (q : ℝ)) : ℂ) *
        (((q : ℂ) - (j : ℂ)) * (z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) *
          (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ^ (q - j - 1) *
          (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ j) =
      ((1 - 1 / (q : ℝ) * j : ℝ) : ℂ) * conj (slope q z) * Sphere.coherentVec q z j := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (chart_pos hq hz)).ne'
  have hr : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne'
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3 : ((1 - 1 / (q : ℝ) * j : ℝ) : ℂ) = ((q : ℂ) - j) /
      ((Real.sqrt (q : ℝ) : ℂ) * (Real.sqrt (q : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0.le]
    have hq1 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    push_cast
    field_simp
  rw [h3, conj_slope, Sphere.coherentVec, Real.sqrt_div (Nat.cast_nonneg _)]
  rcases hj.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨n, hn⟩ : ∃ n, q - j = n + 1 := ⟨q - j - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    generalize (conj z / (Real.sqrt (2 * (q : ℝ)) : ℂ)) ^ j = T
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
    generalize (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) = s at hs ⊢
    generalize (Real.sqrt (q : ℝ) : ℂ) = r at hr ⊢
    generalize (Real.sqrt 2 : ℂ) = t at h2 ⊢
    field_simp
    ring

/-- `U(g_z) e_1` in terms of `U(g_z) e_0`: `√j √(1-ε(j-1)) c_{j-1} - (1-εj) w̄ c_j`, `ε = 1/q`. -/
private lemma excitedVec_eq_coherentVec {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ))) {j : ℕ} (hj : j ≤ q) :
    Sphere.excitedVec q z j =
      ((Real.sqrt (j : ℝ) * Real.sqrt (1 - 1 / (q : ℝ) * ((j : ℝ) - 1)) : ℝ) : ℂ) *
          Sphere.coherentVec q z (j - 1) -
        ((1 - 1 / (q : ℝ) * j : ℝ) : ℂ) * conj (slope q z) * Sphere.coherentVec q z j := by
  rw [← excited_first hq z hj, ← excited_second hq hz hj, Sphere.excitedVec, mul_sub]

/-! ## 2. The distance in the chart -/

/-- Two factors at least one that do not shrink the radial distance do not shrink the distance. -/
private lemma norm_sub_le_scaled {a b r : ℝ} {u : ℂ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 0 ≤ r)
    (h : (‖u‖ - r) ^ 2 ≤ (a * ‖u‖ - b * r) ^ 2) :
    ‖u - (r : ℂ)‖ ≤ ‖(a : ℂ) * u - ((b * r : ℝ) : ℂ)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h2 : u.re ≤ ‖u‖ := Complex.re_le_norm u
  have h3 : 0 ≤ (a * b - 1) * (r * (‖u‖ - u.re)) :=
    mul_nonneg (by nlinarith) (mul_nonneg hr (by linarith))
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination h + 2 * h3 + (a ^ 2 - 1) * h1

/-- `u ↦ u/√(1 - ε|u|²)` does not shrink the distance from a point of the positive axis. -/
private lemma norm_sub_le_chart {ε r : ℝ} {u : ℂ} (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hu1 : ε * ‖u‖ ^ 2 < 1) (hr1 : ε * r ^ 2 < 1) :
    ‖u - (r : ℂ)‖ ≤ ‖(((Real.sqrt (1 - ε * ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) * u -
      (((Real.sqrt (1 - ε * r ^ 2))⁻¹ * r : ℝ) : ℂ)‖ := by
  have hone : ∀ t : ℝ, ε * t ^ 2 < 1 → 1 ≤ (Real.sqrt (1 - ε * t ^ 2))⁻¹ := fun t ht =>
    (one_le_inv₀ (Real.sqrt_pos.mpr (by linarith))).mpr
      (Real.sqrt_le_one.mpr (by nlinarith [mul_nonneg hε (sq_nonneg t)]))
  have hmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ε * t ^ 2 < 1 →
      (Real.sqrt (1 - ε * s ^ 2))⁻¹ ≤ (Real.sqrt (1 - ε * t ^ 2))⁻¹ := fun s t hs hst ht => by
    refine inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt ?_)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst 2) hε
    linarith
  have hu0 := norm_nonneg u
  refine norm_sub_le_scaled (hone _ hu1) (hone _ hr1) hr ?_
  have ha := hone _ hu1
  have hb := hone _ hr1
  rw [sq_le_sq]
  rcases le_total r ‖u‖ with h | h
  · have hab := hmono r ‖u‖ hr h hu1
    generalize (Real.sqrt (1 - ε * ‖u‖ ^ 2))⁻¹ = a at ha hab ⊢
    generalize (Real.sqrt (1 - ε * r ^ 2))⁻¹ = b at hb hab ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_right hab hr, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  · have hab := hmono ‖u‖ r hu0 h hr1
    generalize (Real.sqrt (1 - ε * ‖u‖ ^ 2))⁻¹ = a at ha hab ⊢
    generalize (Real.sqrt (1 - ε * r ^ 2))⁻¹ = b at hb hab ⊢
    rw [abs_sub_comm, abs_sub_comm (a * ‖u‖), abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_right hab hu0,
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]

/-- The distance of `z` from a center is at most twice the distance that `symbol_decay` controls. -/
private lemma one_add_dist_le {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < Real.sqrt (2 * (q : ℝ)))
    (θ : ℝ) {m : ℝ} (hm : 0 ≤ m) (hm1 : 1 / (q : ℝ) * m < 1) :
    1 + ‖z - (Real.sqrt (2 * m) : ℂ) * Complex.exp (Complex.I * θ)‖ ≤
      2 * (1 + ‖slope q z * Complex.exp (Complex.I * θ) -
        (Real.sqrt (m / (1 - 1 / (q : ℝ) * m)) : ℂ)‖) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  set u : ℂ := conj z / (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ) with hu
  have hnu : 1 / (q : ℝ) * ‖u‖ ^ 2 = ‖z‖ ^ 2 / (2 * (q : ℝ)) := by
    rw [hu, norm_mul, hn, mul_one, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt (by norm_num)]
    field_simp
  have hu1 : 1 / (q : ℝ) * ‖u‖ ^ 2 < 1 := by
    rw [hnu]
    linarith [chart_pos hq hz]
  have hr1 : 1 / (q : ℝ) * Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm]
  have h := norm_sub_le_chart (by positivity) (Real.sqrt_nonneg m) hu1 hr1
  rw [hnu, Real.sq_sqrt hm] at h
  have e1 : (((Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))))⁻¹ : ℝ) : ℂ) * u =
      slope q z * Complex.exp (Complex.I * θ) := by
    rw [hu, slope, Complex.ofReal_inv]
    generalize (Real.sqrt (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) : ℂ) = s
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have e2 : (Real.sqrt (1 - 1 / (q : ℝ) * m))⁻¹ * Real.sqrt m =
      Real.sqrt (m / (1 - 1 / (q : ℝ) * m)) := by
    rw [Real.sqrt_div hm]
    exact (div_eq_inv_mul _ _).symm
  rw [e1, e2] at h
  rw [norm_sub_center z θ hm]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h3 := mul_le_mul h2 h (norm_nonneg _) (by norm_num)
  linarith

/-! ## 3. Pairings with symbols -/

/-- The northern condition for a constant gives it for every smaller constant. -/
private lemma flux_mono {ε A A' : ℝ} {k : ℕ} (hε : 0 ≤ ε) (hA : 0 ≤ A) (hAA : A ≤ A')
    (h : ε * ((k : ℝ) + A') ^ 2 ≤ 1 / 2) : ε * ((k : ℝ) + A) ^ 2 ≤ 1 / 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hε) h
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- Decay of the pairing in powers of one plus the distance. -/
private lemma pairing_decay_one_add (A : ℝ) (hA : 0 ≤ A) (C : ℕ → ℝ) (D : ℕ) :
    ∃ A' B : ℝ, A ≤ A' ∧ 0 ≤ B ∧
    ∀ (k : ℕ) (ε θ : ℝ) (w : ℂ) (c : ℕ → ℂ) (f : ℕ → ℝ), 1 ≤ k → 0 ≤ ε →
      ε * ((k : ℝ) + A') ^ 2 ≤ 1 / 2 → IsCoherent ε w c → IsSymbol A C k f →
      (1 + ‖w * Complex.exp (Complex.I * θ) -
          (Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) : ℂ)‖) ^ D *
        ‖pairing θ c f‖ ≤ B * Real.sqrt k := by
  obtain ⟨A₀, B₀, hA₀, hB₀, h₀⟩ := symbol_decay A hA C 0
  obtain ⟨A₁, B₁, hA₁, hB₁, h₁⟩ := symbol_decay A hA C D
  refine ⟨max A₀ A₁, 2 ^ D * (B₀ + B₁), hA₀.trans (le_max_left _ _), by positivity, ?_⟩
  intro k ε θ w c f hk hε hεk hc hf
  have e0 := h₀ k ε θ w c f hk hε
    (flux_mono hε (hA.trans hA₀) (le_max_left _ _) hεk) hc hf
  have e1 := h₁ k ε θ w c f hk hε
    (flux_mono hε (hA.trans hA₁) (le_max_right _ _) hεk) hc hf
  rw [pow_zero, one_mul] at e0
  set u := ‖w * Complex.exp (Complex.I * θ) -
    (Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) : ℂ)‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  calc _ ≤ 2 ^ D * (1 + u ^ D) * ‖pairing θ c f‖ :=
        mul_le_mul_of_nonneg_right (one_add_pow_le_two_pow hu0 D) (norm_nonneg _)
    _ = 2 ^ D * (‖pairing θ c f‖ + u ^ D * ‖pairing θ c f‖) := by ring
    _ ≤ 2 ^ D * (B₀ * Real.sqrt k + B₁ * Real.sqrt k) := by gcongr
    _ = _ := by ring

/-- A difference vanishes if the sequence vanishes on its stencil. -/
private lemma fwdDiff_iter_eq_zero {f : ℕ → ℝ} (r j : ℕ) (h : ∀ i ≤ r, f (j + i) = 0) :
    (fwdDiff 1)^[r] f j = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [smul_eq_mul, mul_one, h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), smul_zero]

/-- The product rule for the factor `j - m`. -/
private lemma fwdDiff_iter_centered (m : ℝ) (f : ℕ → ℝ) (r : ℕ) : ∀ j : ℕ,
    (fwdDiff 1)^[r] (fun i : ℕ => ((i : ℝ) - m) * f i) j =
      ((j : ℝ) + r - m) * (fwdDiff 1)^[r] f j + r * (fwdDiff 1)^[r - 1] f j := by
  induction r with
  | zero => intro j; simp
  | succ r ih =>
    intro j
    have h1 : ∀ (g : ℕ → ℝ) (n i : ℕ), (fwdDiff 1)^[n + 1] g i =
        (fwdDiff 1)^[n] g (i + 1) - (fwdDiff 1)^[n] g i := fun g n i => by
      rw [Function.iterate_succ_apply']
      rfl
    rw [h1, ih, ih, Nat.add_sub_cancel, h1 f r j]
    cases r with
    | zero => simp; ring
    | succ n =>
      rw [Nat.add_sub_cancel, h1 f n (j + 1), h1 f n j]
      push_cast
      ring

/-- `(j - m) f(j)/k` is a symbol if `f` is one, `m = k² - 1`. -/
private lemma isSymbol_centered {A : ℝ} (hA : 0 ≤ A) (C : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) {f : ℕ → ℝ}
    (hf : IsSymbol A C k f) :
    IsSymbol A (fun r => (A * (A + 2) + r) * C r + r * C (r - 1)) k
      (fun j : ℕ => ((j : ℝ) - ((k : ℝ) ^ 2 - 1)) * f j / k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hC : ∀ r, 0 ≤ C r := fun r => by
    have h := (abs_nonneg _).trans (hf.diff r 0)
    by_contra hneg
    exact absurd h (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp hneg) (by positivity)))
  have hsup : ∀ j, f j ≠ 0 → |(j : ℝ) - ((k : ℝ) ^ 2 - 1)| ≤ A * (A + 2) * k := fun j hj => by
    have h1 := hf.supp j hj
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + j by positivity)
    have h3 := Real.sqrt_nonneg (1 + (j : ℝ))
    set v := Real.sqrt (1 + (j : ℝ))
    have h4 : (j : ℝ) - ((k : ℝ) ^ 2 - 1) = (v - k) * (v + k) := by linear_combination -h2
    rw [h4, abs_mul, abs_of_nonneg (by positivity : 0 ≤ v + k), mul_assoc]
    refine mul_le_mul h1 ?_ (by positivity) hA
    have h5 := (abs_le.mp h1).2
    nlinarith
  refine ⟨fun j hj => hf.supp j fun h => hj (by simp only [h, mul_zero, zero_div]), fun r j => ?_⟩
  have e1 : (fun j : ℕ => ((j : ℝ) - ((k : ℝ) ^ 2 - 1)) * f j / k) =
      (k : ℝ)⁻¹ • fun j : ℕ => ((j : ℝ) - ((k : ℝ) ^ 2 - 1)) * f j := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [e1, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, fwdDiff_iter_centered, abs_mul,
    abs_of_pos (inv_pos.mpr hk0), inv_mul_le_iff₀ hk0]
  have e2 : |((j : ℝ) + r - ((k : ℝ) ^ 2 - 1)) * (fwdDiff 1)^[r] f j| ≤
      (A * (A + 2) + r) * k * (C r / (k : ℝ) ^ r) := by
    by_cases h : ∀ i ≤ r, f (j + i) = 0
    · rw [fwdDiff_iter_eq_zero r j h, mul_zero, abs_zero]
      have := hC r
      positivity
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      rw [abs_mul]
      refine mul_le_mul ?_ (hf.diff r j) (abs_nonneg _) (by positivity)
      have h1 := abs_le.mp (hsup (j + i) hne)
      have h2 : (i : ℝ) ≤ r := by exact_mod_cast hi
      have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h4 : (r : ℝ) ≤ r * k := le_mul_of_one_le_right (Nat.cast_nonneg r) hk1
      push_cast at h1
      rw [abs_le]
      constructor <;> nlinarith [h1.1, h1.2]
  have e3 : |(r : ℝ) * (fwdDiff 1)^[r - 1] f j| ≤ k * (r * C (r - 1) / (k : ℝ) ^ r) := by
    cases r with
    | zero => simp
    | succ n =>
      rw [abs_mul, Nat.abs_cast, Nat.add_sub_cancel]
      refine (mul_le_mul_of_nonneg_left (hf.diff n j) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [pow_succ]
      field_simp
  refine (abs_add_le _ _).trans ((add_le_add e2 e3).trans (le_of_eq ?_))
  ring

/-! ## 4. The two orbitals -/

/-- The coefficient of the planar frame as a sum over all `j`. -/
private lemma sphereFrameCoeff_eq {η : ℝ → ℝ} (hη : IsCutoff η) {q : ℕ} (u : ℕ → ℂ) {x : Slot}
    (hx : (x.num + 2) ^ 2 ≤ q) : sphereFrameCoeff η q u x =
      (((Real.sqrt (x.len : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑' j : ℕ, (window η x.num j : ℂ) * Complex.exp (Complex.I * (j * x.angle : ℝ)) * u j := by
  rw [tsum_eq_sum (s := Finset.range (q + 1)) fun j hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [window_eq_zero_of_le hη (by omega)]
      simp,
    sphereFrameCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conj_atomCoeff]
  ring

/-- The pairing with the excited orbital is a sum of three pairings with the coherent state. -/
private lemma pairing_excitedVec {f : ℕ → ℝ} {M : ℕ} (hf : ∀ j, M ≤ j → f j = 0) {k : ℕ}
    (hk : 1 ≤ k) (θ : ℝ) {ε : ℝ} (hm : ε * ((k : ℝ) ^ 2 - 1) < 1) (w : ℂ) (c e : ℕ → ℂ)
    (he : ∀ j, f j ≠ 0 → e j = ((Real.sqrt (j : ℝ) * Real.sqrt (1 - ε * ((j : ℝ) - 1)) : ℝ) : ℂ) *
      c (j - 1) - ((1 - ε * j : ℝ) : ℂ) * conj w * c j) :
    ∑' j : ℕ, (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) * e j =
      Complex.exp (Complex.I * θ) * pairing θ c (raiseStep ε k f) +
        ((1 - ε * ((k : ℝ) ^ 2 - 1) : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) *
          (Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) : ℂ) - conj w) *
          pairing θ c f +
        ((ε * k : ℝ) : ℂ) * conj w *
          pairing θ c (fun j : ℕ => ((j : ℝ) - ((k : ℝ) ^ 2 - 1)) * f j / k) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hm0 := num_sq_sub_one_nonneg hk
  set m : ℝ := (k : ℝ) ^ 2 - 1 with hmdef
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
  have hρ : Real.sqrt (m * (1 - ε * m)) = (1 - ε * m) * Real.sqrt (m / (1 - ε * m)) := by
    have h1 : 0 < 1 - ε * m := by linarith
    rw [Real.sqrt_mul hm0, Real.sqrt_div hm0, mul_div_assoc', eq_div_iff
      (Real.sqrt_pos.mpr h1).ne', mul_assoc, Real.mul_self_sqrt h1.le, mul_comm]
  have s1 : Summable fun j : ℕ => (f j : ℂ) * E j *
      (((Real.sqrt (j : ℝ) * Real.sqrt (1 - ε * ((j : ℝ) - 1)) : ℝ) : ℂ) * c (j - 1)) :=
    hfin _ fun j hj => by rw [hf j hj]; simp
  have s2 : Summable fun j : ℕ => (f j : ℂ) * E j * c j :=
    hfin _ fun j hj => by rw [hf j hj]; simp
  have s3 : Summable fun j : ℕ => (f (j + 1) : ℂ) * E j *
      (((Real.sqrt ((j : ℝ) + 1) * Real.sqrt (1 - ε * j) : ℝ) : ℂ) * c j) :=
    hfin _ fun j hj => by rw [hf (j + 1) (by omega)]; simp
  have s4 : Summable fun j : ℕ => (((((j : ℝ) - m) * f j / k : ℝ)) : ℂ) * E j * c j :=
    hfin _ fun j hj => by rw [hf j hj]; simp
  have e1 : ∑' j : ℕ, (f j : ℂ) * E j *
      (((Real.sqrt (j : ℝ) * Real.sqrt (1 - ε * ((j : ℝ) - 1)) : ℝ) : ℂ) * c (j - 1)) =
      Complex.exp (Complex.I * θ) * ∑' j : ℕ, (f (j + 1) : ℂ) * E j *
        (((Real.sqrt ((j : ℝ) + 1) * Real.sqrt (1 - ε * j) : ℝ) : ℂ) * c j) := by
    rw [s1.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero, zero_add,
      Nat.add_sub_cancel, hE1, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact tsum_congr fun j => by ring
  have e2 : pairing θ c (raiseStep ε k f) =
      ∑' j : ℕ, (f (j + 1) : ℂ) * E j *
          (((Real.sqrt ((j : ℝ) + 1) * Real.sqrt (1 - ε * j) : ℝ) : ℂ) * c j) -
        (Real.sqrt (m * (1 - ε * m)) : ℂ) * ∑' j : ℕ, (f j : ℂ) * E j * c j := by
    rw [← tsum_mul_left, ← s3.tsum_sub (s2.mul_left _), pairing]
    refine tsum_congr fun j => ?_
    simp only [raiseStep, hE, ← hmdef]
    push_cast
    ring
  have e3 : ∑' j : ℕ, (f j : ℂ) * E j * e j =
      ∑' j : ℕ, (f j : ℂ) * E j *
          (((Real.sqrt (j : ℝ) * Real.sqrt (1 - ε * ((j : ℝ) - 1)) : ℝ) : ℂ) * c (j - 1)) -
        ((1 - ε * m : ℝ) : ℂ) * conj w * ∑' j : ℕ, (f j : ℂ) * E j * c j +
        ((ε * k : ℝ) : ℂ) * conj w *
          ∑' j : ℕ, (((((j : ℝ) - m) * f j / k : ℝ)) : ℂ) * E j * c j := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← s1.tsum_sub (s2.mul_left _),
      ← (s1.sub (s2.mul_left _)).tsum_add (s4.mul_left _)]
    refine tsum_congr fun j => ?_
    by_cases hj : f j = 0
    · rw [hj]; simp
    · rw [he j hj]
      push_cast
      field_simp
      ring
  have e4 : pairing θ c f = ∑' j : ℕ, (f j : ℂ) * E j * c j := rfl
  have e5 : pairing θ c (fun j : ℕ => ((j : ℝ) - m) * f j / k) =
      ∑' j : ℕ, (((((j : ℝ) - m) * f j / k : ℝ)) : ℂ) * E j * c j := rfl
  rw [e3, e1, e2, e4, e5, hρ]
  push_cast
  ring

/-- The distance factor of the window term is the distance of `symbol_decay`. -/
private lemma norm_exp_mul_sub_conj (θ ρ : ℝ) (w : ℂ) :
    ‖Complex.exp (Complex.I * θ) * (ρ : ℂ) - conj w‖ =
      ‖w * Complex.exp (Complex.I * θ) - (ρ : ℂ)‖ := by
  have hn : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hexp : conj (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  have h1 : conj (Complex.exp (Complex.I * θ) * (ρ : ℂ) - conj w) * Complex.exp (Complex.I * θ) =
      -(w * Complex.exp (Complex.I * θ) - (ρ : ℂ)) := by
    rw [map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    linear_combination (ρ : ℂ) * hexp
  rw [← norm_neg (w * _ - _), ← h1, norm_mul, hn, mul_one, Complex.norm_conj]

/-- `ε k |w| ≤ 1 + distance` in the northern half. -/
private lemma flux_mul_norm_le {ε : ℝ} {k : ℕ} (hk : 1 ≤ k) (hε : 0 ≤ ε)
    (h : ε * (k : ℝ) ^ 2 ≤ 1 / 2) (θ : ℝ) (w : ℂ) :
    ε * k * ‖w‖ ≤ 1 + ‖w * Complex.exp (Complex.I * θ) -
      (Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) : ℂ)‖ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 := num_sq_sub_one_nonneg hk
  have hn : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hρ : Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) ≤ 2 * k := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg hε hm0]
  have hw : ‖w‖ ≤ ‖w * Complex.exp (Complex.I * θ) -
      (Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) : ℂ)‖ +
      Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) := by
    have h1 := norm_sub_norm_le (w * Complex.exp (Complex.I * θ))
      (Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) : ℂ)
    rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
    linarith
  set u := ‖w * Complex.exp (Complex.I * θ) -
    (Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) : ℂ)‖
  have hu0 : 0 ≤ u := norm_nonneg _
  have h2 : ε * k ≤ 1 / 2 := by nlinarith [mul_nonneg hε (by linarith : (0 : ℝ) ≤ k)]
  calc ε * k * ‖w‖ ≤ ε * k * (u + 2 * k) :=
        mul_le_mul_of_nonneg_left (hw.trans (by linarith)) (by positivity)
    _ = ε * k * u + 2 * (ε * (k : ℝ) ^ 2) := by ring
    _ ≤ 1 / 2 * u + 2 * (1 / 2) := by gcongr
    _ ≤ 1 + u := by linarith

/-- The pairing with the excited orbital decays if the three pairings of `pairing_excitedVec` do. -/
private lemma norm_excited_le {u a B₁ B₂ B₃ K : ℝ} {D : ℕ} {E P₁ P₂ P₃ v y : ℂ} (hu : 0 ≤ u)
    (hE : ‖E‖ = 1) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hv : ‖v‖ = u) (hy : ‖y‖ ≤ 1 + u)
    (h₁ : (1 + u) ^ D * ‖P₁‖ ≤ B₁ * K) (h₂ : (1 + u) ^ (D + 1) * ‖P₂‖ ≤ B₂ * K)
    (h₃ : (1 + u) ^ (D + 1) * ‖P₃‖ ≤ B₃ * K) :
    (1 + u) ^ D * ‖E * P₁ + (a : ℂ) * v * P₂ + y * P₃‖ ≤ (B₁ + B₂ + B₃) * K := by
  have h4 : ‖E * P₁ + (a : ℂ) * v * P₂ + y * P₃‖ ≤ ‖P₁‖ + (1 + u) * ‖P₂‖ + (1 + u) * ‖P₃‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, hE, one_mul]
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0, hv]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      nlinarith
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  calc _ ≤ (1 + u) ^ D * (‖P₁‖ + (1 + u) * ‖P₂‖ + (1 + u) * ‖P₃‖) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (1 + u) ^ D * ‖P₁‖ + (1 + u) ^ (D + 1) * ‖P₂‖ + (1 + u) ^ (D + 1) * ‖P₃‖ := by ring
    _ ≤ B₁ * K + B₂ * K + B₃ * K := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- From the distance of `symbol_decay` to the distance of the plane. -/
private lemma pow_dist_mono {u v p B K : ℝ} {D : ℕ} (hu : 0 ≤ u) (huv : 1 + u ≤ 2 * (1 + v))
    (hp : 0 ≤ p) (h : (1 + v) ^ D * p ≤ B * K) : (1 + u) ^ D * p ≤ 2 ^ D * B * K := by
  calc (1 + u) ^ D * p ≤ (2 * (1 + v)) ^ D * p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) huv D) hp
    _ = 2 ^ D * ((1 + v) ^ D * p) := by rw [mul_pow]; ring
    _ ≤ 2 ^ D * (B * K) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- For the slots `x` of the northern half and every point `z` of the Lambert disk of flux `q`,
`|⟨z_x, J_q U(g_z) e_0⟩|` and `|⟨z_x, J_q U(g_z) e_1⟩|` are at most `B_D (1 + |z - x|)^{-D}`, with
constants that do not depend on `q`. -/
theorem sphere_decay {η : ℝ → ℝ} (hη : IsCutoff η) (D : ℕ) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (q : ℕ) (z : ℂ) (x : Slot), 1 ≤ q → ‖z‖ < Real.sqrt (2 * (q : ℝ)) →
      ((x.num : ℝ) + A) ^ 2 ≤ q / 2 →
      ‖sphereFrameCoeff η q (Sphere.coherentVec q z) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
      ‖sphereFrameCoeff η q (Sphere.excitedVec q z) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  obtain ⟨C, hC⟩ := isSymbol_window hη
  obtain ⟨A', C', hA', hsteps⟩ := IsSymbol.steps 2 C
  obtain ⟨A₀, B₀, hA₀, hB₀, h₀⟩ := pairing_decay_one_add 2 (by norm_num) C D
  obtain ⟨A₁, B₁, hA₁, hB₁, h₁⟩ := pairing_decay_one_add A' (by linarith) C' D
  obtain ⟨A₂, B₂, hA₂, hB₂, h₂⟩ := pairing_decay_one_add 2 (by norm_num) C (D + 1)
  obtain ⟨A₃, B₃, hA₃, hB₃, h₃⟩ := pairing_decay_one_add 2 (by norm_num)
    (fun r => (2 * (2 + 2) + r) * C r + r * C (r - 1)) (D + 1)
  refine ⟨A₀ + A₁ + A₂ + A₃, 2 ^ D * (B₀ + (B₁ + B₂ + B₃)), by linarith, by positivity, ?_⟩
  intro q z x hq hz hx
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hk := x.one_le_num
  have hk1 : (1 : ℝ) ≤ x.num := by exact_mod_cast hk
  have hε : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have hflux : 1 / (q : ℝ) * ((x.num : ℝ) + (A₀ + A₁ + A₂ + A₃)) ^ 2 ≤ 1 / 2 := by
    rw [one_div, inv_mul_le_iff₀ hq0]
    linarith
  have hfl : ∀ a, 0 ≤ a → a ≤ A₀ + A₁ + A₂ + A₃ → 1 / (q : ℝ) * ((x.num : ℝ) + a) ^ 2 ≤ 1 / 2 :=
    fun a ha0 ha => flux_mono hε ha0 ha hflux
  have hk2 : 1 / (q : ℝ) * (x.num : ℝ) ^ 2 ≤ 1 / 2 := by
    simpa using hfl 0 le_rfl (by linarith)
  have hm0 := num_sq_sub_one_nonneg hk
  have hεm0 : 0 ≤ 1 / (q : ℝ) * ((x.num : ℝ) ^ 2 - 1) := mul_nonneg hε hm0
  have hεm : 1 / (q : ℝ) * ((x.num : ℝ) ^ 2 - 1) ≤ 1 / 2 := by
    rw [mul_sub, mul_one]
    linarith
  have hxq : (x.num + 2) ^ 2 ≤ q := by
    have h : ((x.num : ℝ) + 2) ^ 2 ≤ ((x.num : ℝ) + (A₀ + A₁ + A₂ + A₃)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h' : ((x.num : ℝ) + 2) ^ 2 ≤ q := by linarith
    exact_mod_cast h'
  have hcoh := isCoherent_coherentVec hq hz
  have hwin := hC x.num hk
  have hdist := one_add_dist_le hq hz x.angle hm0 (by linarith)
  rw [← Slot.center_eq] at hdist
  have e0 := h₀ x.num _ x.angle _ _ _ hk hε (hfl A₀ (by linarith) (by linarith)) hcoh hwin
  have e1 := h₁ x.num _ x.angle _ _ _ hk hε (hfl A₁ (by linarith) (by linarith)) hcoh
    (hsteps x.num _ _ hk hε (hfl A' (by linarith) (by linarith)) hwin).2
  have e2 := h₂ x.num _ x.angle _ _ _ hk hε (hfl A₂ (by linarith) (by linarith)) hcoh hwin
  have e3 := h₃ x.num _ x.angle _ _ _ hk hε (hfl A₃ (by linarith) (by linarith)) hcoh
    (isSymbol_centered (by norm_num) C hk hwin)
  have hlast := flux_mul_norm_le hk hε hk2 x.angle (slope q z)
  rw [sphereFrameCoeff_eq hη _ hxq, sphereFrameCoeff_eq hη _ hxq]
  have hK := Real.sqrt_nonneg (x.num : ℝ)
  constructor
  · refine decay_of_pairing (norm_nonneg _) (by positivity) D ?_
    refine pow_dist_mono (norm_nonneg _) hdist (norm_nonneg _) (e0.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hK
  · refine decay_of_pairing (norm_nonneg _) (by positivity) D ?_
    refine pow_dist_mono (norm_nonneg _) hdist (norm_nonneg _) ?_
    rw [pairing_excitedVec (M := (x.num + 2) ^ 2) (fun j hj => window_eq_zero_of_le hη hj) hk
      x.angle (by linarith) (slope q z) (Sphere.coherentVec q z) _ fun j hj =>
        excitedVec_eq_coherentVec hq hz (by
          by_contra hlt
          exact hj (window_eq_zero_of_le hη (by omega)))]
    refine (norm_excited_le (norm_nonneg _) ?_ (by linarith) (by linarith)
      (norm_exp_mul_sub_conj _ _ _) ?_ e1 e2 e3).trans ?_
    · rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    · rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hlast
    · exact mul_le_mul_of_nonneg_right (by linarith) hK

/-- **Decay for general symbols.** The sums of the two rotated orbitals of the sphere against a symbol `f` at the
window number `k` with the phases `e^{ijθ}` decay in the distance of `z` from `√(2(k²-1)) e^{iθ}`, uniformly in the
flux. -/
theorem sphere_symbol_decay (A : ℝ) (hA : 0 ≤ A) (C : ℕ → ℝ) (D : ℕ) : ∃ S B : ℝ, 0 ≤ S ∧ 0 ≤ B ∧
    ∀ (q : ℕ) (z : ℂ) (k : ℕ) (θ : ℝ) (f : ℕ → ℝ), 1 ≤ q → ‖z‖ < Real.sqrt (2 * (q : ℝ)) → 1 ≤ k →
      ((k : ℝ) + S) ^ 2 ≤ q / 2 → IsSymbol A C k f →
      ‖∑ j ∈ Finset.range (q + 1), (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) *
        Sphere.coherentVec q z j‖ ≤ B * Real.sqrt k *
          ((1 + ‖z - (Real.sqrt (2 * ((k : ℝ) ^ 2 - 1)) : ℂ) * Complex.exp (Complex.I * θ)‖) ^ D)⁻¹ ∧
      ‖∑ j ∈ Finset.range (q + 1), (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) *
        Sphere.excitedVec q z j‖ ≤ B * Real.sqrt k *
          ((1 + ‖z - (Real.sqrt (2 * ((k : ℝ) ^ 2 - 1)) : ℂ) * Complex.exp (Complex.I * θ)‖) ^ D)⁻¹ := by
  obtain ⟨A', C', hA', hsteps⟩ := IsSymbol.steps A C
  obtain ⟨A₀, B₀, hA₀, hB₀, h₀⟩ := pairing_decay_one_add A hA C D
  obtain ⟨A₁, B₁, hA₁, hB₁, h₁⟩ := pairing_decay_one_add A' (by linarith) C' D
  obtain ⟨A₂, B₂, hA₂, hB₂, h₂⟩ := pairing_decay_one_add A hA C (D + 1)
  obtain ⟨A₃, B₃, hA₃, hB₃, h₃⟩ := pairing_decay_one_add A hA
    (fun r => (A * (A + 2) + r) * C r + r * C (r - 1)) (D + 1)
  refine ⟨A₀ + A₁ + A₂ + A₃, 2 ^ D * (B₀ + (B₁ + B₂ + B₃)), by linarith, by positivity, ?_⟩
  intro q z k θ f hq hz hk hx hf
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have hflux : 1 / (q : ℝ) * ((k : ℝ) + (A₀ + A₁ + A₂ + A₃)) ^ 2 ≤ 1 / 2 := by
    rw [one_div, inv_mul_le_iff₀ hq0]
    linarith
  have hfl : ∀ a, 0 ≤ a → a ≤ A₀ + A₁ + A₂ + A₃ → 1 / (q : ℝ) * ((k : ℝ) + a) ^ 2 ≤ 1 / 2 :=
    fun a ha0 ha => flux_mono hε ha0 ha hflux
  have hk2 : 1 / (q : ℝ) * (k : ℝ) ^ 2 ≤ 1 / 2 := by
    simpa using hfl 0 le_rfl (by linarith)
  have hm0 := num_sq_sub_one_nonneg hk
  have hεm0 : 0 ≤ 1 / (q : ℝ) * ((k : ℝ) ^ 2 - 1) := mul_nonneg hε hm0
  have hεm : 1 / (q : ℝ) * ((k : ℝ) ^ 2 - 1) ≤ 1 / 2 := by
    rw [mul_sub, mul_one]
    linarith
  set M := ⌊((k : ℝ) + A) ^ 2⌋₊ + 1 with hM
  have hfin := hf.finite hA
  have hMq : M ≤ q + 1 := by
    have h1 : ((k : ℝ) + A) ^ 2 ≤ ((k : ℝ) + (A₀ + A₁ + A₂ + A₃)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ⌊((k : ℝ) + A) ^ 2⌋₊ ≤ q := Nat.floor_le_of_le (by linarith)
    omega
  have hzero : ∀ j, M ≤ j → f j = 0 := fun j hj => hfin j (by rw [Finset.mem_range, not_lt]; exact hj)
  have hsum : ∀ e : ℕ → ℂ, ∑ j ∈ Finset.range (q + 1), (f j : ℂ) *
      Complex.exp (Complex.I * (j * θ : ℝ)) * e j =
        ∑' j : ℕ, (f j : ℂ) * Complex.exp (Complex.I * (j * θ : ℝ)) * e j := fun e =>
    (tsum_eq_sum fun j hj => by
      rw [hzero j (by rw [Finset.mem_range, not_lt] at hj; omega)]
      simp).symm
  have hcoh := isCoherent_coherentVec hq hz
  have hdist := one_add_dist_le hq hz θ hm0 (by linarith)
  have e0 := h₀ k _ θ _ _ _ hk hε (hfl A₀ (by linarith) (by linarith)) hcoh hf
  have e1 := h₁ k _ θ _ _ _ hk hε (hfl A₁ (by linarith) (by linarith)) hcoh
    (hsteps k _ _ hk hε (hfl A' (by linarith) (by linarith)) hf).2
  have e2 := h₂ k _ θ _ _ _ hk hε (hfl A₂ (by linarith) (by linarith)) hcoh hf
  have e3 := h₃ k _ θ _ _ _ hk hε (hfl A₃ (by linarith) (by linarith)) hcoh
    (isSymbol_centered hA C hk hf)
  have hlast := flux_mul_norm_le hk hε hk2 θ (slope q z)
  have hK := Real.sqrt_nonneg (k : ℝ)
  have hfinish : ∀ p : ℝ, 0 ≤ p → (1 + ‖z - (Real.sqrt (2 * ((k : ℝ) ^ 2 - 1)) : ℂ) *
      Complex.exp (Complex.I * θ)‖) ^ D * p ≤ 2 ^ D * (B₀ + (B₁ + B₂ + B₃)) * Real.sqrt k →
      p ≤ 2 ^ D * (B₀ + (B₁ + B₂ + B₃)) * Real.sqrt k *
        ((1 + ‖z - (Real.sqrt (2 * ((k : ℝ) ^ 2 - 1)) : ℂ) *
          Complex.exp (Complex.I * θ)‖) ^ D)⁻¹ := fun p _ h => by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  rw [hsum, hsum]
  constructor
  · refine hfinish _ (norm_nonneg _) (pow_dist_mono (norm_nonneg _) hdist (norm_nonneg _) (e0.trans ?_))
    exact mul_le_mul_of_nonneg_right (by linarith) hK
  · refine hfinish _ (norm_nonneg _) (pow_dist_mono (norm_nonneg _) hdist (norm_nonneg _) ?_)
    rw [pairing_excitedVec (M := M) hzero hk θ (by linarith) (slope q z) (Sphere.coherentVec q z) _
      fun j hj => excitedVec_eq_coherentVec hq hz (by
          by_contra hlt
          exact hj (hzero j (by omega)))]
    refine (norm_excited_le (norm_nonneg _) ?_ (by linarith) (by linarith)
      (norm_exp_mul_sub_conj _ _ _) ?_ e1 e2 e3).trans ?_
    · rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    · rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hlast
    · exact mul_le_mul_of_nonneg_right (by linarith) hK

end LaughlinFQHE.Plane
