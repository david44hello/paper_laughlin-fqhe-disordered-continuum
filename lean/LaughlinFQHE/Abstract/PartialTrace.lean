/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.PairModel

/-!
# Locality from commutators

An observable of finitely many fermion modes that nearly commutes with the modes outside a set `X` is close to
an observable of the modes in `X`: average over the outside modes one after the other.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators ComplexConjugate

namespace PartialTrace

section CStar

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-- The norm of a nonnegative real cast to `ℂ` equals itself. -/
lemma norm_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

/-- Triangle inequality for a sum of three elements. -/
lemma norm_add₃_le (x y z : 𝔅) : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
  (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)

/-- Triangle inequality for a sum of four elements. -/
lemma norm_add₄_le (x y z w : 𝔅) : ‖x + y + z + w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ :=
  (norm_add_le (x + y + z) w).trans (add_le_add (norm_add₃_le x y z) le_rfl)

/-- Triangle inequality for differences: `‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖`. -/
lemma norm_sub_le_sub_add_sub (x y z : 𝔅) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  have heq : x - z = (x - y) + (y - z) := by abel
  rw [heq]; exact norm_add_le _ _

/-- In any C*-algebra, the norm of `1` is at most `1`. -/
lemma norm_one_le_one : ‖(1 : 𝔅)‖ ≤ 1 := by
  have h1 : ‖(1 : 𝔅)‖ * ‖(1 : 𝔅)‖ = ‖(1 : 𝔅)‖ := by
    simpa using (CStarRing.norm_star_mul_self (x := (1 : 𝔅))).symm
  have h0 : 0 ≤ ‖(1 : 𝔅)‖ := norm_nonneg _
  nlinarith

/-- An element `u` with `u* u = 1` has norm at most `1`. -/
lemma norm_le_one_of_star_mul_self {u : 𝔅} (hu : star u * u = 1) : ‖u‖ ≤ 1 := by
  have hsq : ‖u‖ * ‖u‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hu]
    exact norm_one_le_one
  have h0 : 0 ≤ ‖u‖ := norm_nonneg u
  nlinarith

/-- If self-adjoint commuting `u, w` satisfy `u^2 + w^2 = 1`, then `‖u‖ ≤ 1`. -/
lemma norm_le_one_of_sq_add_sq_eq_one {u w : 𝔅} (hu : star u = u) (hw : star w = w)
    (hcomm : u * w = w * u) (hsq : u * u + w * w = 1) : ‖u‖ ≤ 1 := by
  let v : 𝔅 := u + Complex.I • w
  have hsv : star v = u - Complex.I • w := by
    rw [star_add, star_smul, Complex.star_def, Complex.conj_I, hu, hw, neg_smul, sub_eq_add_neg]
  have hunit : star v * v = 1 := by
    rw [hsv]
    calc (u - Complex.I • w) * (u + Complex.I • w)
        = (u - Complex.I • w) * u + (u - Complex.I • w) * (Complex.I • w) := mul_add _ _ _
      _ = (u * u - Complex.I • (w * u)) +
            (Complex.I • (u * w) - (Complex.I * Complex.I) • (w * w)) := by
          simp only [sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
      _ = u * u + w * w := by rw [hcomm, Complex.I_mul_I, neg_one_smul]; abel
      _ = 1 := hsq
  have hv : ‖v‖ ≤ 1 := norm_le_one_of_star_mul_self hunit
  have hv' : ‖star v‖ ≤ 1 := by rwa [norm_star]
  have hu_eq : u = ((1 / 2 : ℝ) : ℂ) • (v + star v) := by
    have hsum : v + star v = (2 : ℂ) • u := by
      rw [hsv]; simp only [v, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    rw [hsum, smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]
  rw [hu_eq, norm_smul, norm_ofReal_nonneg (by norm_num)]
  have htri := norm_add_le v (star v)
  linarith

/-- Iterative approximation to `1 - √(1 - s)` for `‖s‖ < 1`. -/
noncomputable def sqrtIter (s : 𝔅) : ℕ → 𝔅
  | 0 => 0
  | n + 1 => ((1 / 2 : ℝ) : ℂ) • (s + sqrtIter s n * sqrtIter s n)

/-- Every iterate `sqrtIter s n` is self-adjoint when `s` is self-adjoint. -/
lemma sqrtIter_star {s : 𝔅} (hs : star s = s) : ∀ n, star (sqrtIter s n) = sqrtIter s n
  | 0 => by simp [sqrtIter]
  | n + 1 => by
      simp only [sqrtIter, star_smul, Complex.star_def, Complex.conj_ofReal, star_add, star_mul,
        hs, sqrtIter_star hs n]

/-- Every iterate `sqrtIter s n` commutes with any element commuting with `s`. -/
lemma sqrtIter_comm {s t : 𝔅} (ht : t * s = s * t) : ∀ n, t * sqrtIter s n = sqrtIter s n * t
  | 0 => by simp [sqrtIter]
  | n + 1 => by
      have ih := sqrtIter_comm ht n
      simp only [sqrtIter, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ht]
      congr 2
      rw [← mul_assoc, ih, mul_assoc, ih, ← mul_assoc]

/-- Any two iterates `sqrtIter s m` and `sqrtIter s n` commute. -/
lemma sqrtIter_comm_self (s : 𝔅) : ∀ m n, sqrtIter s m * sqrtIter s n = sqrtIter s n * sqrtIter s m
  | 0, _ => by simp [sqrtIter]
  | m + 1, n => by
      have hs : s * sqrtIter s n = sqrtIter s n * s := sqrtIter_comm rfl n
      have ih := sqrtIter_comm_self s m n
      simp only [sqrtIter, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hs]
      congr 2
      rw [mul_assoc, ih, ← mul_assoc, ih, mul_assoc]

/-- The iterates `sqrtIter s n` stay bounded by `1 - √(1 - ‖s‖)`. -/
lemma norm_sqrtIter_le {s : 𝔅} (hs : ‖s‖ < 1) :
    ∀ n, ‖sqrtIter s n‖ ≤ 1 - Real.sqrt (1 - ‖s‖)
  | 0 => by
      have hle : Real.sqrt (1 - ‖s‖) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith [norm_nonneg s])).trans_eq Real.sqrt_one
      simp only [sqrtIter, norm_zero]
      linarith
  | n + 1 => by
      set q : ℝ := 1 - Real.sqrt (1 - ‖s‖)
      have hsq : Real.sqrt (1 - ‖s‖) * Real.sqrt (1 - ‖s‖) = 1 - ‖s‖ :=
        Real.mul_self_sqrt (by linarith)
      have hq_eq : (1 / 2 : ℝ) * (‖s‖ + q * q) = q := by dsimp only [q]; nlinarith
      have ih : ‖sqrtIter s n‖ ≤ q := norm_sqrtIter_le hs n
      have h0 : 0 ≤ ‖sqrtIter s n‖ := norm_nonneg _
      have hle : ‖s + sqrtIter s n * sqrtIter s n‖ ≤ ‖s‖ + q * q :=
        (norm_add_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans (by nlinarith)))
      calc ‖sqrtIter s (n + 1)‖
          = (1 / 2 : ℝ) * ‖s + sqrtIter s n * sqrtIter s n‖ := by
            rw [sqrtIter, norm_smul, norm_ofReal_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖s‖ + q * q) := by linarith
        _ = q := hq_eq

/-- Successive differences of `sqrtIter s` decay geometrically with ratio `1 - √(1 - ‖s‖)`. -/
lemma norm_sqrtIter_succ_sub_le {s : 𝔅} (hs : ‖s‖ < 1) :
    ∀ n, ‖sqrtIter s (n + 1) - sqrtIter s n‖ ≤
      ‖sqrtIter s 1‖ * (1 - Real.sqrt (1 - ‖s‖)) ^ n
  | 0 => by simp [sqrtIter]
  | n + 1 => by
      set q : ℝ := 1 - Real.sqrt (1 - ‖s‖)
      have hx : ‖sqrtIter s (n + 1)‖ ≤ q := norm_sqrtIter_le hs (n + 1)
      have hy : ‖sqrtIter s n‖ ≤ q := norm_sqrtIter_le hs n
      have hih := norm_sqrtIter_succ_sub_le hs n
      have hcomm := sqrtIter_comm_self s (n + 1) n
      have hdiff : sqrtIter s (n + 2) - sqrtIter s (n + 1) =
          ((1 / 2 : ℝ) : ℂ) • ((sqrtIter s (n + 1) + sqrtIter s n) *
            (sqrtIter s (n + 1) - sqrtIter s n)) := by
        calc sqrtIter s (n + 2) - sqrtIter s (n + 1)
            = ((1 / 2 : ℝ) : ℂ) • (s + sqrtIter s (n + 1) * sqrtIter s (n + 1)) -
                ((1 / 2 : ℝ) : ℂ) • (s + sqrtIter s n * sqrtIter s n) := rfl
          _ = ((1 / 2 : ℝ) : ℂ) • ((s + sqrtIter s (n + 1) * sqrtIter s (n + 1)) -
                (s + sqrtIter s n * sqrtIter s n)) := (smul_sub _ _ _).symm
          _ = ((1 / 2 : ℝ) : ℂ) • ((sqrtIter s (n + 1) + sqrtIter s n) *
                (sqrtIter s (n + 1) - sqrtIter s n)) := by
              congr 1; simp only [add_mul, mul_sub, hcomm]; abel
      have h1 : ‖sqrtIter s (n + 1) + sqrtIter s n‖ ≤ 2 * q := by
        have := norm_add_le (sqrtIter s (n + 1)) (sqrtIter s n); linarith
      have hprod : ‖(sqrtIter s (n + 1) + sqrtIter s n) * (sqrtIter s (n + 1) - sqrtIter s n)‖ ≤
          (2 * q) * (‖sqrtIter s 1‖ * q ^ n) :=
        (norm_mul_le _ _).trans
          (mul_le_mul h1 hih (norm_nonneg _) (by linarith [norm_nonneg (sqrtIter s n)]))
      rw [hdiff, norm_smul, norm_ofReal_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * ‖(sqrtIter s (n + 1) + sqrtIter s n) *
              (sqrtIter s (n + 1) - sqrtIter s n)‖
          ≤ (1 / 2 : ℝ) * ((2 * q) * (‖sqrtIter s 1‖ * q ^ n)) := by linarith
        _ = ‖sqrtIter s 1‖ * q ^ (n + 1) := by rw [pow_succ]; ring

/-- For `‖s‖ < 1`, the sequence `sqrtIter s` converges to a fixed point `L = ½(s + L²)`. -/
lemma exists_limit_sqrtIter {s : 𝔅} (hs : ‖s‖ < 1) :
    ∃ L : 𝔅, Filter.Tendsto (sqrtIter s) Filter.atTop (nhds L) ∧
      L = ((1 / 2 : ℝ) : ℂ) • (s + L * L) := by
  set q : ℝ := 1 - Real.sqrt (1 - ‖s‖)
  have hq0 : 0 ≤ q := by
    have hle : Real.sqrt (1 - ‖s‖) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith [norm_nonneg s])).trans_eq Real.sqrt_one
    linarith
  have hq1 : q < 1 := by have := Real.sqrt_pos.mpr (by linarith : 0 < 1 - ‖s‖); linarith
  have hsum : Summable fun n => sqrtIter s (n + 1) - sqrtIter s n :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_sqrtIter_succ_sub_le hs)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _)).of_norm
  let L : 𝔅 := ∑' n, (sqrtIter s (n + 1) - sqrtIter s n)
  have htele : ∀ n, ∑ k ∈ Finset.range n, (sqrtIter s (k + 1) - sqrtIter s k) = sqrtIter s n := by
    intro n; induction n with
    | zero => simp [sqrtIter]
    | succ n ih => rw [Finset.sum_range_succ, ih]; abel
  have htend : Filter.Tendsto (sqrtIter s) Filter.atTop (nhds L) := by
    simpa only [htele] using hsum.hasSum.tendsto_sum_nat
  exact ⟨L, htend, tendsto_nhds_unique (htend.comp (Filter.tendsto_add_atTop_nat 1))
    ((tendsto_const_nhds.add (htend.mul htend)).const_smul _)⟩

/-- Every self-adjoint strict contraction `t` admits a commuting self-adjoint `w` with `t^2 + w^2 = 1`. -/
lemma exists_comm_sqrt_one_sub_sq {t : 𝔅} (ht : star t = t) (hnorm : ‖t‖ < 1) :
    ∃ w : 𝔅, star w = w ∧ t * w = w * t ∧ t * t + w * w = 1 := by
  set s : 𝔅 := t * t
  have hs_star : star s = s := by simp [s, star_mul, ht]
  have hs_norm : ‖s‖ < 1 := (norm_mul_le t t).trans_lt (by nlinarith [norm_nonneg t])
  have ht_comm : t * s = s * t := by simp [s, mul_assoc]
  obtain ⟨L, htend, hL_eq⟩ := exists_limit_sqrtIter hs_norm
  have hL_star : star L = L := by
    have h1 : Filter.Tendsto (fun n => star (sqrtIter s n)) Filter.atTop (nhds (star L)) :=
      (continuous_star.tendsto L).comp htend
    simp_rw [sqrtIter_star hs_star] at h1
    exact tendsto_nhds_unique h1 htend
  have hL_comm : t * L = L * t := by
    have hconst : Filter.Tendsto (fun _ : ℕ => t) Filter.atTop (nhds t) := tendsto_const_nhds
    have h1 : Filter.Tendsto (fun n => t * sqrtIter s n) Filter.atTop (nhds (t * L)) :=
      hconst.mul htend
    have h2 : Filter.Tendsto (fun n => sqrtIter s n * t) Filter.atTop (nhds (L * t)) :=
      htend.mul hconst
    simp_rw [sqrtIter_comm ht_comm] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨1 - L, by simp [hL_star], by simp [mul_sub, sub_mul, hL_comm], ?_⟩
  have h2L : (2 : ℂ) • L = s + L * L := by
    calc (2 : ℂ) • L = (2 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (s + L * L)) := by rw [← hL_eq]
      _ = s + L * L := by rw [smul_smul, show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_smul]
  calc t * t + (1 - L) * (1 - L)
      = s + (1 - (2 : ℂ) • L + L * L) := by
        simp only [s, sub_mul, mul_sub, one_mul, mul_one,
          show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    _ = 1 := by rw [h2L]; abel

/-- Every *-automorphism of a C*-algebra is contractive on self-adjoint elements. -/
lemma norm_starAlgEquiv_le_of_selfAdjoint (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) {y : 𝔅} (hy : star y = y) :
    ‖θ y‖ ≤ ‖y‖ := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  set r : ℝ := ‖y‖ + δ
  have hr : 0 < r := by linarith [norm_nonneg y]
  let t : 𝔅 := ((r⁻¹ : ℝ) : ℂ) • y
  have ht_star : star t = t := by
    simp [t, star_smul, Complex.star_def, Complex.conj_ofReal, hy]
  have ht_norm : ‖t‖ < 1 := by
    rw [norm_smul, norm_ofReal_nonneg (inv_nonneg.mpr hr.le)]
    have hlt : r⁻¹ * ‖y‖ < r⁻¹ * r := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hr)
    rwa [inv_mul_cancel₀ hr.ne'] at hlt
  obtain ⟨w, hw_star, hcomm, hsq⟩ := exists_comm_sqrt_one_sub_sq ht_star ht_norm
  have hθt : ‖θ t‖ ≤ 1 := by
    apply norm_le_one_of_sq_add_sq_eq_one (u := θ t) (w := θ w)
    · rw [← map_star, ht_star]
    · rw [← map_star, hw_star]
    · rw [← map_mul, hcomm, map_mul]
    · rw [← map_mul, ← map_mul, ← map_add, hsq, map_one]
  have hθt_norm : ‖θ t‖ = r⁻¹ * ‖θ y‖ := by
    simp only [t, map_smul, norm_smul, norm_ofReal_nonneg (inv_nonneg.mpr hr.le)]
  rw [hθt_norm] at hθt
  have hmul : r * (r⁻¹ * ‖θ y‖) ≤ r * 1 := mul_le_mul_of_nonneg_left hθt hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at hmul

/-- Every *-automorphism of a C*-algebra is contractive. -/
lemma norm_starAlgEquiv_le (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (x : 𝔅) : ‖θ x‖ ≤ ‖x‖ := by
  have hself : star (star x * x) = star x * x := by simp [star_mul]
  have h1 : ‖θ (star x * x)‖ ≤ ‖star x * x‖ := norm_starAlgEquiv_le_of_selfAdjoint θ hself
  have h2 : ‖θ x‖ * ‖θ x‖ ≤ ‖x‖ * ‖x‖ := by
    rw [← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self]
    simpa [map_mul, map_star] using h1
  have h3 : 0 ≤ ‖θ x‖ := norm_nonneg _
  have h4 : 0 ≤ ‖x‖ := norm_nonneg _
  by_contra hlt
  push_neg at hlt
  nlinarith

/-- Averaging `Q` with `θ Q` does not increase distance from a `θ`-invariant element `A`. -/
lemma norm_sub_evenPart_le (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) {A : 𝔅} (hev : θ A = A) (Q : 𝔅) :
    ‖A - ((1 / 2 : ℝ) : ℂ) • (Q + θ Q)‖ ≤ ‖A - Q‖ := by
  have h2A : ((1 / 2 : ℝ) : ℂ) • (A + A) = A := by
    rw [show A + A = (2 : ℂ) • A by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul],
      smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]
  have heq : A - ((1 / 2 : ℝ) : ℂ) • (Q + θ Q) =
      ((1 / 2 : ℝ) : ℂ) • ((A - Q) + θ (A - Q)) := by
    conv_lhs => rw [← h2A]
    rw [← smul_sub, map_sub, hev]
    congr 1; abel
  rw [heq, norm_smul, norm_ofReal_nonneg (by norm_num)]
  have h1 : ‖(A - Q) + θ (A - Q)‖ ≤ ‖A - Q‖ + ‖θ (A - Q)‖ := norm_add_le _ _
  have h2 : ‖θ (A - Q)‖ ≤ ‖A - Q‖ := norm_starAlgEquiv_le θ (A - Q)
  linarith

/-- Scalar multiplication preserves membership in a `StarSubalgebra ℂ 𝔅`. -/
lemma smul_mem_starSubalgebra {S : StarSubalgebra ℂ 𝔅} {x : 𝔅} (c : ℂ) (hx : x ∈ S) :
    c • x ∈ S := by
  rw [Algebra.smul_def]
  exact mul_mem (algebraMap_mem S c) hx

/-- Conjugating by an element of norm at most `1` does not increase the norm. -/
lemma norm_conj_le {u : 𝔅} (hu : ‖u‖ ≤ 1) (A : 𝔅) : ‖u * A * u‖ ≤ ‖A‖ :=
  calc ‖u * A * u‖ ≤ ‖u * A‖ * ‖u‖ := norm_mul_le _ _
    _ ≤ (‖u‖ * ‖A‖) * ‖u‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (1 * ‖A‖) * 1 := by gcongr
    _ = ‖A‖ := by ring

/-- Distance between `A` and `u A u` for an involution `u` of norm at most `1`. -/
lemma norm_sub_conj_le {u : 𝔅} (hsq : u * u = 1) (hu : ‖u‖ ≤ 1) (A : 𝔅) :
    ‖A - u * A * u‖ ≤ ‖A * u - u * A‖ := by
  have heq : A - u * A * u = (A * u - u * A) * u := by
    rw [sub_mul, mul_assoc A u u, hsq, mul_one]
  rw [heq]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

/-- Commutator norm bound for conjugation by `u` anticommuting with `γ`. -/
lemma norm_comm_conj_le_of_anticomm {u γ : 𝔅} (hu : ‖u‖ ≤ 1) (hanti : u * γ + γ * u = 0) (A : 𝔅) :
    ‖(u * A * u) * γ - γ * (u * A * u)‖ ≤ ‖A * γ - γ * A‖ := by
  have h1 : u * γ = -(γ * u) := eq_neg_of_add_eq_zero_left hanti
  have h2 : γ * u = -(u * γ) := eq_neg_of_add_eq_zero_right hanti
  have heq : (u * A * u) * γ - γ * (u * A * u) = -(u * (A * γ - γ * A) * u) := by
    have t1 : (u * A * u) * γ = -(u * A * γ * u) := by
      rw [mul_assoc (u * A) u γ, h1]; simp only [mul_neg, mul_assoc]
    have t2 : γ * (u * A * u) = -(u * γ * A * u) := by
      rw [← mul_assoc γ (u * A) u, ← mul_assoc γ u A, h2]; simp only [neg_mul, mul_assoc]
    rw [t1, t2]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [heq, norm_neg]
  exact norm_conj_le hu _

/-- Commutator norm bound for conjugation by `u` commuting with `γ`. -/
lemma norm_comm_conj_le_of_comm {u γ : 𝔅} (hu : ‖u‖ ≤ 1) (hcomm : u * γ = γ * u) (A : 𝔅) :
    ‖(u * A * u) * γ - γ * (u * A * u)‖ ≤ ‖A * γ - γ * A‖ := by
  have heq : (u * A * u) * γ - γ * (u * A * u) = u * (A * γ - γ * A) * u := by
    have t1 : (u * A * u) * γ = u * A * γ * u := by
      rw [mul_assoc (u * A) u γ, hcomm]; simp only [mul_assoc]
    have t2 : γ * (u * A * u) = u * γ * A * u := by
      rw [← mul_assoc γ (u * A) u, ← mul_assoc γ u A, ← hcomm]
    rw [t1, t2]
    simp only [mul_sub, sub_mul, mul_assoc]
  rw [heq]
  exact norm_conj_le hu _

/-- Conjugation by an involution `u` (`u^2 = 1`) is multiplicative. -/
lemma conj_mul_of_sq_one {u : 𝔅} (hsq : u * u = 1) (X Y : 𝔅) :
    u * (X * Y) * u = (u * X * u) * (u * Y * u) := by
  calc u * (X * Y) * u = u * X * 1 * Y * u := by simp only [mul_one, mul_assoc]
    _ = u * X * (u * u) * Y * u := by rw [hsq]
    _ = (u * X * u) * (u * Y * u) := by simp only [mul_assoc]

/-- The *-subalgebra of elements on which `θ` is involutive. -/
def involutiveAlg (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) : StarSubalgebra ℂ 𝔅 where
  carrier := {B | θ (θ B) = B}
  mul_mem' := by
    rintro A B hA hB
    change θ (θ A) = A at hA
    change θ (θ B) = B at hB
    show θ (θ (A * B)) = A * B
    simp only [map_mul, hA, hB]
  add_mem' := by
    rintro A B hA hB
    change θ (θ A) = A at hA
    change θ (θ B) = B at hB
    show θ (θ (A + B)) = A + B
    simp only [map_add, hA, hB]
  algebraMap_mem' r := by
    show θ (θ (algebraMap ℂ 𝔅 r)) = algebraMap ℂ 𝔅 r
    rw [Algebra.algebraMap_eq_smul_one]; simp only [map_smul, map_one]
  star_mem' := by
    rintro A hA
    change θ (θ A) = A at hA
    show θ (θ (star A)) = star A
    simp only [map_star, hA]

/-- The *-subalgebra of elements mapped by `θ` into a given *-subalgebra `S`. -/
def thetaInvAlg (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (S : StarSubalgebra ℂ 𝔅) : StarSubalgebra ℂ 𝔅 where
  carrier := {B | θ B ∈ S}
  mul_mem' := by rintro A B hA hB; show θ (A * B) ∈ S; rw [map_mul]; exact mul_mem hA hB
  add_mem' := by rintro A B hA hB; show θ (A + B) ∈ S; rw [map_add]; exact add_mem hA hB
  algebraMap_mem' r := by
    show θ (algebraMap ℂ 𝔅 r) ∈ S
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_mem S r
  star_mem' := by rintro A hA; show θ (star A) ∈ S; rw [map_star]; exact star_mem hA

/-- The *-subalgebra of elements satisfying `u * P = θ P * u` for a self-adjoint involution `u`. -/
def majAnticommAlg (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) {u : 𝔅} (hu_star : star u = u) (hu_sq : u * u = 1) :
    StarSubalgebra ℂ 𝔅 where
  carrier := {P | u * P = θ P * u}
  mul_mem' := by
    rintro P Q hP hQ
    show u * (P * Q) = θ (P * Q) * u
    rw [← mul_assoc, hP, mul_assoc, hQ, ← mul_assoc, map_mul]
  add_mem' := by
    rintro P Q hP hQ
    show u * (P + Q) = θ (P + Q) * u
    rw [mul_add, hP, hQ, ← add_mul, map_add]
  algebraMap_mem' r := by
    show u * algebraMap ℂ 𝔅 r = θ (algebraMap ℂ 𝔅 r) * u
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
  star_mem' := by
    rintro P hP
    show u * star P = θ (star P) * u
    have h1 : star P * u = u * θ (star P) := by
      have hstar := congrArg star hP
      simp only [star_mul, hu_star] at hstar
      rw [map_star]
      exact hstar
    calc u * star P = u * (star P * u) * u := by rw [mul_assoc, mul_assoc, hu_sq, mul_one]
      _ = u * (u * θ (star P)) * u := by rw [h1]
      _ = θ (star P) * u := by rw [← mul_assoc, hu_sq, one_mul]

/-- The *-subalgebra of elements commuting with a self-adjoint element `u`. -/
def majCommAlg {u : 𝔅} (hu_star : star u = u) : StarSubalgebra ℂ 𝔅 where
  carrier := {P | u * P = P * u}
  mul_mem' := by
    rintro P Q hP hQ
    show u * (P * Q) = P * Q * u
    rw [← mul_assoc, hP, mul_assoc, hQ, ← mul_assoc]
  add_mem' := by
    rintro P Q hP hQ
    show u * (P + Q) = (P + Q) * u
    rw [mul_add, hP, hQ, add_mul]
  algebraMap_mem' r := by
    show u * algebraMap ℂ 𝔅 r = algebraMap ℂ 𝔅 r * u
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := by
    rintro P hP
    show u * star P = star P * u
    have hstar := congrArg star hP
    simp only [star_mul, hu_star] at hstar
    exact hstar.symm

end CStar

section ModesBase

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι : Type*}

/-- First Majorana operator `γ₁(w) = a_w + a_w*` of mode `w`. -/
def maj₁ (a : ι → 𝔅) (w : ι) : 𝔅 := a w + star (a w)

/-- Second Majorana operator `γ₂(w) = i (a_w - a_w*)` of mode `w`. -/
def maj₂ (a : ι → 𝔅) (w : ι) : 𝔅 := Complex.I • (a w - star (a w))

/-- Third Majorana operator `γ₃(w) = i γ₁(w) γ₂(w)` of mode `w`. -/
def maj₃ (a : ι → 𝔅) (w : ι) : 𝔅 := Complex.I • (maj₁ a w * maj₂ a w)

/-- Single-mode averaging map `T_w(A) = ¼ (A + γ₁ A γ₁ + γ₂ A γ₂ + γ₃ A γ₃)`. -/
noncomputable def modeAvg (a : ι → 𝔅) (w : ι) (A : 𝔅) : 𝔅 :=
  ((1 / 4 : ℝ) : ℂ) •
    (A + maj₁ a w * A * maj₁ a w + maj₂ a w * A * maj₂ a w + maj₃ a w * A * maj₃ a w)

/-- Sum of commutator norms of `A` with `γ₁(w)` and `γ₂(w)`. -/
noncomputable def majComm (a : ι → 𝔅) (w : ι) (A : 𝔅) : ℝ :=
  ‖A * maj₁ a w - maj₁ a w * A‖ + ‖A * maj₂ a w - maj₂ a w * A‖

/-- Repeated single-mode averaging along a list of modes. -/
noncomputable def modeAvgList (a : ι → 𝔅) : List ι → 𝔅 → 𝔅
  | [], A => A
  | w :: l, A => modeAvgList a l (modeAvg a w A)

/-- The algebraic *-subalgebra generated by the modes in a finite set `X`. -/
def modeAlg (a : ι → 𝔅) (X : Finset ι) : StarSubalgebra ℂ 𝔅 :=
  StarAlgebra.adjoin ℂ {b : 𝔅 | ∃ x ∈ X, b = a x}

/-- Every mode in `X` belongs to `modeAlg a X`. -/
lemma mode_mem_modeAlg {a : ι → 𝔅} {X : Finset ι} {x : ι} (hx : x ∈ X) : a x ∈ modeAlg a X :=
  StarAlgebra.adjoin_le_iff.mp le_rfl ⟨x, hx, rfl⟩

/-- `modeAlg` is monotone in the finite set of modes. -/
lemma modeAlg_mono {a : ι → 𝔅} {X Y : Finset ι} (hXY : X ⊆ Y) : modeAlg a X ≤ modeAlg a Y :=
  StarAlgebra.adjoin_le_iff.mpr fun _ ⟨x, hx, hb⟩ => hb ▸ mode_mem_modeAlg (hXY hx)

/-- `γ₁(w)` is self-adjoint. -/
lemma star_maj₁ (a : ι → 𝔅) (w : ι) : star (maj₁ a w) = maj₁ a w := by
  simp [maj₁, add_comm]

/-- `γ₂(w)` is self-adjoint. -/
lemma star_maj₂ (a : ι → 𝔅) (w : ι) : star (maj₂ a w) = maj₂ a w := by
  simp only [maj₂, star_smul, Complex.star_def, Complex.conj_I, star_sub, star_star, neg_smul,
    smul_sub]
  abel

/-- Product identity `γ₁(w) γ₂(w) = (-i) γ₃(w)`. -/
lemma maj₁_mul_maj₂ (a : ι → 𝔅) (w : ι) : maj₁ a w * maj₂ a w = (-Complex.I) • maj₃ a w := by
  rw [maj₃, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Parity action on `γ₁(w)`: `θ(γ₁(w)) = -γ₁(w)`. -/
lemma theta_maj₁ {a : ι → 𝔅} (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x) (w : ι) :
    θ (maj₁ a w) = -maj₁ a w := by
  rw [maj₁, map_add, map_star, hθ w, star_neg]; abel

/-- Parity action on `γ₂(w)`: `θ(γ₂(w)) = -γ₂(w)`. -/
lemma theta_maj₂ {a : ι → 𝔅} (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x) (w : ι) :
    θ (maj₂ a w) = -maj₂ a w := by
  rw [maj₂, map_smul, map_sub, map_star, hθ w, star_neg]
  simp only [smul_sub, smul_neg]
  abel

/-- Parity action on `γ₃(w)`: `θ(γ₃(w)) = γ₃(w)`. -/
lemma theta_maj₃ {a : ι → 𝔅} (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x) (w : ι) :
    θ (maj₃ a w) = maj₃ a w := by
  rw [maj₃, map_smul, map_mul, theta_maj₁ θ hθ, theta_maj₂ θ hθ, neg_mul_neg]

/-- `modeAvg` commutes with the parity automorphism `θ`. -/
lemma theta_modeAvg {a : ι → 𝔅} (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x) (w : ι) (A : 𝔅) :
    θ (modeAvg a w A) = modeAvg a w (θ A) := by
  simp only [modeAvg, map_smul, map_add, map_mul, theta_maj₁ θ hθ, theta_maj₂ θ hθ,
    theta_maj₃ θ hθ, neg_mul, mul_neg, neg_neg]

/-- Single-mode averaging is additive. -/
lemma modeAvg_add (a : ι → 𝔅) (w : ι) (A B : 𝔅) :
    modeAvg a w (A + B) = modeAvg a w A + modeAvg a w B := by
  simp only [modeAvg, mul_add, add_mul, ← smul_add]
  congr 1; abel

/-- Single-mode averaging respects subtraction. -/
lemma modeAvg_sub (a : ι → 𝔅) (w : ι) (A B : 𝔅) :
    modeAvg a w (A - B) = modeAvg a w A - modeAvg a w B := by
  simp only [modeAvg, mul_sub, sub_mul, ← smul_sub]
  congr 1; abel

/-- Repeated averaging respects subtraction. -/
lemma modeAvgList_sub (a : ι → 𝔅) :
    ∀ (l : List ι) (A B : 𝔅), modeAvgList a l (A - B) = modeAvgList a l A - modeAvgList a l B
  | [], _, _ => rfl
  | w :: l, A, B => by simp only [modeAvgList, modeAvg_sub, modeAvgList_sub a l]

/-- Any element anticommuting with `a_v` and `a_v*` anticommutes with `γ₁(v)` and `γ₂(v)`. -/
lemma anticomm_maj_of_anticomm {a : ι → 𝔅} {X : 𝔅} {v : ι}
    (h1 : X * a v + a v * X = 0) (h2 : X * star (a v) + star (a v) * X = 0) :
    (X * maj₁ a v + maj₁ a v * X = 0) ∧ (X * maj₂ a v + maj₂ a v * X = 0) := by
  constructor
  · simp only [maj₁, mul_add, add_mul]
    calc X * a v + X * star (a v) + (a v * X + star (a v) * X)
        = (X * a v + a v * X) + (X * star (a v) + star (a v) * X) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  · simp only [maj₂, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul]
    have hsub : (X * a v - X * star (a v)) + (a v * X - star (a v) * X) = 0 := by
      calc (X * a v - X * star (a v)) + (a v * X - star (a v) * X)
          = (X * a v + a v * X) - (X * star (a v) + star (a v) * X) := by abel
        _ = 0 := by rw [h1, h2, sub_zero]
    rw [hsub, smul_zero]

/-- Half of `majComm` is bounded by `‖[A, a_w]‖ + ‖[A, a_w*]‖`. -/
lemma half_majComm_le (a : ι → 𝔅) (w : ι) (A : 𝔅) :
    (1 / 2 : ℝ) * majComm a w A ≤ ‖A * a w - a w * A‖ + ‖A * star (a w) - star (a w) * A‖ := by
  have h1 : ‖A * maj₁ a w - maj₁ a w * A‖ ≤
      ‖A * a w - a w * A‖ + ‖A * star (a w) - star (a w) * A‖ := by
    have heq : A * maj₁ a w - maj₁ a w * A =
        (A * a w - a w * A) + (A * star (a w) - star (a w) * A) := by
      simp only [maj₁, mul_add, add_mul]; abel
    rw [heq]; exact norm_add_le _ _
  have h2 : ‖A * maj₂ a w - maj₂ a w * A‖ ≤
      ‖A * a w - a w * A‖ + ‖A * star (a w) - star (a w) * A‖ := by
    have heq : A * maj₂ a w - maj₂ a w * A =
        Complex.I • ((A * a w - a w * A) - (A * star (a w) - star (a w) * A)) := by
      simp only [maj₂, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sub, sub_mul]
      congr 1; abel
    rw [heq, norm_smul, Complex.norm_I, one_mul]
    exact norm_sub_le _ _
  unfold majComm
  linarith

/-- `θ` is an involution on `modeAlg a Z`. -/
lemma theta_involutive_modeAlg {a : ι → 𝔅} (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {Z : Finset ι} {B : 𝔅} (hB : B ∈ modeAlg a Z) : θ (θ B) = B := by
  have hle : modeAlg a Z ≤ involutiveAlg θ := StarAlgebra.adjoin_le_iff.mpr fun b hb => by
    rcases hb with ⟨x, _, rfl⟩
    show θ (θ (a x)) = a x
    rw [hθ x, map_neg, hθ x, neg_neg]
  exact hle hB

/-- `θ` leaves `modeAlg a Z` invariant. -/
lemma theta_mem_modeAlg {a : ι → 𝔅} (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {Z : Finset ι} {B : 𝔅} (hB : B ∈ modeAlg a Z) : θ B ∈ modeAlg a Z := by
  have hle : modeAlg a Z ≤ thetaInvAlg θ (modeAlg a Z) :=
    StarAlgebra.adjoin_le_iff.mpr fun b hb => by
      rcases hb with ⟨x, hx, rfl⟩
      show θ (a x) ∈ modeAlg a Z
      rw [hθ x]
      exact neg_mem (mode_mem_modeAlg hx)
  exact hle hB

/-- Elements of the form `P₁ + P₂ γ₁(w) + P₃ γ₂(w) + P₄ γ₃(w)` with `P_i ∈ modeAlg a Z`. -/
def InSpan (a : ι → 𝔅) (Z : Finset ι) (w : ι) (B : 𝔅) : Prop :=
  ∃ P₁ ∈ modeAlg a Z, ∃ P₂ ∈ modeAlg a Z, ∃ P₃ ∈ modeAlg a Z, ∃ P₄ ∈ modeAlg a Z,
    B = P₁ + P₂ * maj₁ a w + P₃ * maj₂ a w + P₄ * maj₃ a w

/-- `InSpan` is closed under addition. -/
lemma inSpan_add {a : ι → 𝔅} {Z : Finset ι} {w : ι} {B C : 𝔅}
    (hB : InSpan a Z w B) (hC : InSpan a Z w C) : InSpan a Z w (B + C) := by
  rcases hB with ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, rfl⟩
  rcases hC with ⟨Q₁, hQ₁, Q₂, hQ₂, Q₃, hQ₃, Q₄, hQ₄, rfl⟩
  refine ⟨P₁ + Q₁, add_mem hP₁ hQ₁, P₂ + Q₂, add_mem hP₂ hQ₂,
    P₃ + Q₃, add_mem hP₃ hQ₃, P₄ + Q₄, add_mem hP₄ hQ₄, ?_⟩
  simp only [add_mul]; abel

/-- `InSpan` is closed under scalar multiplication. -/
lemma inSpan_smul {a : ι → 𝔅} {Z : Finset ι} {w : ι} (c : ℂ) {B : 𝔅}
    (hB : InSpan a Z w B) : InSpan a Z w (c • B) := by
  rcases hB with ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, rfl⟩
  refine ⟨c • P₁, smul_mem_starSubalgebra c hP₁, c • P₂, smul_mem_starSubalgebra c hP₂,
    c • P₃, smul_mem_starSubalgebra c hP₃, c • P₄, smul_mem_starSubalgebra c hP₄, ?_⟩
  simp only [smul_add, smul_mul_assoc]

/-- `InSpan` contains scalar multiples of `1`. -/
lemma inSpan_algebraMap (a : ι → 𝔅) (Z : Finset ι) (w : ι) (r : ℂ) :
    InSpan a Z w (algebraMap ℂ 𝔅 r) :=
  ⟨algebraMap ℂ 𝔅 r, algebraMap_mem _ r, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by simp⟩

/-- Monotonicity of summing a real-valued function over a list. -/
lemma list_sum_map_le {α : Type*} {f g : α → ℝ} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: l, h => by
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h x (by simp)) (list_sum_map_le fun y hy => h y (by simp [hy]))

end ModesBase

section ModesCAR

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι : Type*} [DecidableEq ι]

/-- The sum of a function over a duplicate-free list equals the sum over its finset. -/
lemma list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ {l : List α}, l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | x :: l, h => by
      rw [List.nodup_cons] at h
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using h.1), list_map_sum_eq_finset_sum f h.2]

/-- Each fermion mode squares to zero: `a_w * a_w = 0`. -/
lemma car_mul_self {a : ι → 𝔅} (h : IsCAR a) (w : ι) : a w * a w = 0 := by
  have h1 : (2 : ℂ) • (a w * a w) = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact h.anti w w
  calc a w * a w = ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • (a w * a w)) := by
        rw [smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]
    _ = 0 := by rw [h1, smul_zero]

/-- The adjoint of each fermion mode squares to zero: `a_w* * a_w* = 0`. -/
lemma car_star_mul_self {a : ι → 𝔅} (h : IsCAR a) (w : ι) : star (a w) * star (a w) = 0 := by
  rw [← star_mul, car_mul_self h w, star_zero]

/-- Canonical anticommutation relation at a single mode: `a_w a_w* + a_w* a_w = 1`. -/
lemma car_self {a : ι → 𝔅} (h : IsCAR a) (w : ι) : a w * star (a w) + star (a w) * a w = 1 := by
  simpa using h.car w w

/-- `γ₁(w)` and `γ₂(w)` anticommute. -/
lemma maj₁_mul_maj₂_add {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₁ a w * maj₂ a w + maj₂ a w * maj₁ a w = 0 := by
  have h3 : (a w + star (a w)) * (a w - star (a w)) +
      (a w - star (a w)) * (a w + star (a w)) = 0 := by
    simp only [add_mul, mul_sub, sub_mul, mul_add, car_mul_self h w, car_star_mul_self h w]
    abel
  calc maj₁ a w * maj₂ a w + maj₂ a w * maj₁ a w
      = Complex.I • ((a w + star (a w)) * (a w - star (a w)) +
          (a w - star (a w)) * (a w + star (a w))) := by
        simp only [maj₁, maj₂, mul_smul_comm, smul_mul_assoc, smul_add]
    _ = 0 := by rw [h3, smul_zero]

/-- Reversed product `γ₂(w) γ₁(w) = -(γ₁(w) γ₂(w))`. -/
lemma maj₂_mul_maj₁ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₂ a w * maj₁ a w = -(maj₁ a w * maj₂ a w) :=
  eq_neg_of_add_eq_zero_right (maj₁_mul_maj₂_add h w)

/-- `γ₃(w)` is self-adjoint. -/
lemma star_maj₃ {a : ι → 𝔅} (h : IsCAR a) (w : ι) : star (maj₃ a w) = maj₃ a w := by
  rw [maj₃, star_smul, Complex.star_def, Complex.conj_I, star_mul, star_maj₁, star_maj₂,
    maj₂_mul_maj₁ h w, neg_smul, smul_neg, neg_neg]

/-- `γ₁(w)` squares to `1`. -/
lemma maj₁_mul_maj₁ {a : ι → 𝔅} (h : IsCAR a) (w : ι) : maj₁ a w * maj₁ a w = 1 := by
  simp only [maj₁, add_mul, mul_add, car_mul_self h w, car_star_mul_self h w, zero_add, add_zero]
  rw [add_comm]
  exact car_self h w

/-- `γ₂(w)` squares to `1`. -/
lemma maj₂_mul_maj₂ {a : ι → 𝔅} (h : IsCAR a) (w : ι) : maj₂ a w * maj₂ a w = 1 := by
  have hsub : (a w - star (a w)) * (a w - star (a w)) = -(1 : 𝔅) := by
    have h0 : (a w - star (a w)) * (a w - star (a w)) = -(a w * star (a w) + star (a w) * a w) := by
      simp only [sub_mul, mul_sub, car_mul_self h w, car_star_mul_self h w]; abel
    rw [h0, car_self h w]
  simp only [maj₂, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, hsub,
    neg_one_smul, neg_neg]

/-- `γ₃(w)` squares to `1`. -/
lemma maj₃_mul_maj₃ {a : ι → 𝔅} (h : IsCAR a) (w : ι) : maj₃ a w * maj₃ a w = 1 := by
  have hsq : (maj₁ a w * maj₂ a w) * (maj₁ a w * maj₂ a w) = -(1 : 𝔅) := by
    calc (maj₁ a w * maj₂ a w) * (maj₁ a w * maj₂ a w)
        = maj₁ a w * (maj₂ a w * maj₁ a w) * maj₂ a w := by simp only [mul_assoc]
      _ = maj₁ a w * (-(maj₁ a w * maj₂ a w)) * maj₂ a w := by rw [maj₂_mul_maj₁ h w]
      _ = -((maj₁ a w * maj₁ a w) * (maj₂ a w * maj₂ a w)) := by
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(1 : 𝔅) := by rw [maj₁_mul_maj₁ h w, maj₂_mul_maj₂ h w, mul_one]
  simp only [maj₃, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, hsq,
    neg_one_smul, neg_neg]

/-- Norm bound `‖γ₁(w)‖ ≤ 1`. -/
lemma norm_maj₁_le {a : ι → 𝔅} (h : IsCAR a) (w : ι) : ‖maj₁ a w‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (by rw [star_maj₁, maj₁_mul_maj₁ h w])

/-- Norm bound `‖γ₂(w)‖ ≤ 1`. -/
lemma norm_maj₂_le {a : ι → 𝔅} (h : IsCAR a) (w : ι) : ‖maj₂ a w‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (by rw [star_maj₂, maj₂_mul_maj₂ h w])

/-- Norm bound `‖γ₃(w)‖ ≤ 1`. -/
lemma norm_maj₃_le {a : ι → 𝔅} (h : IsCAR a) (w : ι) : ‖maj₃ a w‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (by rw [star_maj₃ h w, maj₃_mul_maj₃ h w])

/-- Product identity `γ₂(w) γ₁(w) = i γ₃(w)`. -/
lemma maj₂_mul_maj₁' {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₂ a w * maj₁ a w = Complex.I • maj₃ a w := by
  rw [maj₂_mul_maj₁ h w, maj₁_mul_maj₂, neg_smul, neg_neg]

/-- Product identity `γ₁(w) γ₃(w) = i γ₂(w)`. -/
lemma maj₁_mul_maj₃ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₁ a w * maj₃ a w = Complex.I • maj₂ a w := by
  rw [maj₃, mul_smul_comm, ← mul_assoc, maj₁_mul_maj₁ h w, one_mul]

/-- Product identity `γ₃(w) γ₁(w) = (-i) γ₂(w)`. -/
lemma maj₃_mul_maj₁ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₃ a w * maj₁ a w = (-Complex.I) • maj₂ a w := by
  rw [maj₃, smul_mul_assoc, mul_assoc, maj₂_mul_maj₁ h w, mul_neg, ← mul_assoc,
    maj₁_mul_maj₁ h w, one_mul, smul_neg, neg_smul]

/-- Product identity `γ₂(w) γ₃(w) = (-i) γ₁(w)`. -/
lemma maj₂_mul_maj₃ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₂ a w * maj₃ a w = (-Complex.I) • maj₁ a w := by
  rw [maj₃, mul_smul_comm, ← mul_assoc, maj₂_mul_maj₁ h w, neg_mul, mul_assoc,
    maj₂_mul_maj₂ h w, mul_one, smul_neg, neg_smul]

/-- Product identity `γ₃(w) γ₂(w) = i γ₁(w)`. -/
lemma maj₃_mul_maj₂ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₃ a w * maj₂ a w = Complex.I • maj₁ a w := by
  rw [maj₃, smul_mul_assoc, mul_assoc, maj₂_mul_maj₂ h w, mul_one]

/-- Conjugation identity `γ₂(w) γ₁(w) γ₂(w) = -γ₁(w)`. -/
lemma maj₂_conj_maj₁ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₂ a w * maj₁ a w * maj₂ a w = -maj₁ a w := by
  rw [maj₂_mul_maj₁ h w, neg_mul, mul_assoc, maj₂_mul_maj₂ h w, mul_one]

/-- Conjugation identity `γ₃(w) γ₁(w) γ₃(w) = -γ₁(w)`. -/
lemma maj₃_conj_maj₁ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₃ a w * maj₁ a w * maj₃ a w = -maj₁ a w := by
  rw [maj₃_mul_maj₁ h w, smul_mul_assoc, maj₂_mul_maj₃ h w, smul_smul, neg_mul, mul_neg,
    neg_neg, Complex.I_mul_I, neg_one_smul]

/-- Conjugation identity `γ₁(w) γ₂(w) γ₁(w) = -γ₂(w)`. -/
lemma maj₁_conj_maj₂ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₁ a w * maj₂ a w * maj₁ a w = -maj₂ a w := by
  rw [mul_assoc, maj₂_mul_maj₁ h w, mul_neg, ← mul_assoc, maj₁_mul_maj₁ h w, one_mul]

/-- Conjugation identity `γ₃(w) γ₂(w) γ₃(w) = -γ₂(w)`. -/
lemma maj₃_conj_maj₂ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₃ a w * maj₂ a w * maj₃ a w = -maj₂ a w := by
  rw [maj₃_mul_maj₂ h w, smul_mul_assoc, maj₁_mul_maj₃ h w, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Conjugation identity `γ₁(w) γ₃(w) γ₁(w) = -γ₃(w)`. -/
lemma maj₁_conj_maj₃ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₁ a w * maj₃ a w * maj₁ a w = -maj₃ a w := by
  rw [maj₁_mul_maj₃ h w, smul_mul_assoc, maj₂_mul_maj₁' h w, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Conjugation identity `γ₂(w) γ₃(w) γ₂(w) = -γ₃(w)`. -/
lemma maj₂_conj_maj₃ {a : ι → 𝔅} (h : IsCAR a) (w : ι) :
    maj₂ a w * maj₃ a w * maj₂ a w = -maj₃ a w := by
  rw [maj₂_mul_maj₃ h w, smul_mul_assoc, maj₁_mul_maj₂, smul_smul, neg_mul, mul_neg,
    neg_neg, Complex.I_mul_I, neg_one_smul]

/-- For `w ≠ v`, `γ₁(w), γ₂(w)` anticommute and `γ₃(w)` commutes with `γ₁(v), γ₂(v)`. -/
lemma maj_anticomm_distinct {a : ι → 𝔅} (h : IsCAR a) {w v : ι} (hwv : w ≠ v) :
    ((maj₁ a w * maj₁ a v + maj₁ a v * maj₁ a w = 0 ∧
      maj₂ a w * maj₁ a v + maj₁ a v * maj₂ a w = 0) ∧
      maj₃ a w * maj₁ a v = maj₁ a v * maj₃ a w) ∧
    ((maj₁ a w * maj₂ a v + maj₂ a v * maj₁ a w = 0 ∧
      maj₂ a w * maj₂ a v + maj₂ a v * maj₂ a w = 0) ∧
      maj₃ a w * maj₂ a v = maj₂ a v * maj₃ a w) := by
  obtain ⟨⟨haa, hsa⟩, ⟨has, hss⟩⟩ := h.anticomm hwv
  have ha := anticomm_maj_of_anticomm haa has
  have hs := anticomm_maj_of_anticomm hsa hss
  have hm1 := anticomm_maj_of_anticomm (a := a) (X := maj₁ a v) (v := w)
    (by rw [add_comm]; exact ha.1) (by rw [add_comm]; exact hs.1)
  have hm2 := anticomm_maj_of_anticomm (a := a) (X := maj₂ a v) (v := w)
    (by rw [add_comm]; exact ha.2) (by rw [add_comm]; exact hs.2)
  have h11 : maj₁ a w * maj₁ a v + maj₁ a v * maj₁ a w = 0 := by rw [add_comm]; exact hm1.1
  have h21 : maj₂ a w * maj₁ a v + maj₁ a v * maj₂ a w = 0 := by rw [add_comm]; exact hm1.2
  have h12 : maj₁ a w * maj₂ a v + maj₂ a v * maj₁ a w = 0 := by rw [add_comm]; exact hm2.1
  have h22 : maj₂ a w * maj₂ a v + maj₂ a v * maj₂ a w = 0 := by rw [add_comm]; exact hm2.2
  refine ⟨⟨⟨h11, h21⟩, ?_⟩, ⟨⟨h12, h22⟩, ?_⟩⟩
  · rw [maj₃, smul_mul_assoc, mul_smul_comm]; congr 1; exact commute_of_anticomm h11 h21
  · rw [maj₃, smul_mul_assoc, mul_smul_comm]; congr 1; exact commute_of_anticomm h12 h22

/-- Single-mode averaging is a contraction. -/
lemma norm_modeAvg_le {a : ι → 𝔅} (h : IsCAR a) (w : ι) (A : 𝔅) : ‖modeAvg a w A‖ ≤ ‖A‖ := by
  have h1 : ‖maj₁ a w * A * maj₁ a w‖ ≤ ‖A‖ := norm_conj_le (norm_maj₁_le h w) A
  have h2 : ‖maj₂ a w * A * maj₂ a w‖ ≤ ‖A‖ := norm_conj_le (norm_maj₂_le h w) A
  have h3 : ‖maj₃ a w * A * maj₃ a w‖ ≤ ‖A‖ := norm_conj_le (norm_maj₃_le h w) A
  have htri := norm_add₄_le A (maj₁ a w * A * maj₁ a w)
    (maj₂ a w * A * maj₂ a w) (maj₃ a w * A * maj₃ a w)
  rw [modeAvg, norm_smul, norm_ofReal_nonneg (by norm_num)]
  linarith

/-- Commutator with `γ₃(w)` is bounded by `majComm a w A`. -/
lemma norm_comm_maj₃_le {a : ι → 𝔅} (h : IsCAR a) (w : ι) (A : 𝔅) :
    ‖A * maj₃ a w - maj₃ a w * A‖ ≤ majComm a w A := by
  have heq : A * maj₃ a w - maj₃ a w * A =
      Complex.I • ((A * maj₁ a w - maj₁ a w * A) * maj₂ a w +
        maj₁ a w * (A * maj₂ a w - maj₂ a w * A)) := by
    simp only [maj₃, mul_smul_comm, smul_mul_assoc, ← smul_sub, sub_mul, mul_sub, mul_assoc]
    congr 1; abel
  rw [heq, norm_smul, Complex.norm_I, one_mul]
  have h1 : ‖(A * maj₁ a w - maj₁ a w * A) * maj₂ a w‖ ≤ ‖A * maj₁ a w - maj₁ a w * A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_maj₂_le h w))
  have h2 : ‖maj₁ a w * (A * maj₂ a w - maj₂ a w * A)‖ ≤ ‖A * maj₂ a w - maj₂ a w * A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_maj₁_le h w))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Single-mode averaging moves `A` by at most half of `majComm a w A`. -/
lemma norm_sub_modeAvg_le {a : ι → 𝔅} (h : IsCAR a) (w : ι) (A : 𝔅) :
    ‖A - modeAvg a w A‖ ≤ (1 / 2 : ℝ) * majComm a w A := by
  have h4A : ((1 / 4 : ℝ) : ℂ) • (A + A + A + A) = A := by
    have h4 : A + A + A + A = ((4 : ℝ) : ℂ) • A := by
      rw [show ((4 : ℝ) : ℂ) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_smul, one_smul]
    rw [h4, smul_smul, show ((1 / 4 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) = 1 by norm_num, one_smul]
  have hdiff : A - modeAvg a w A = ((1 / 4 : ℝ) : ℂ) •
      ((A - maj₁ a w * A * maj₁ a w) + (A - maj₂ a w * A * maj₂ a w) +
        (A - maj₃ a w * A * maj₃ a w)) := by
    calc A - modeAvg a w A
        = ((1 / 4 : ℝ) : ℂ) • (A + A + A + A) - modeAvg a w A := by rw [h4A]
      _ = ((1 / 4 : ℝ) : ℂ) • ((A + A + A + A) -
            (A + maj₁ a w * A * maj₁ a w + maj₂ a w * A * maj₂ a w +
              maj₃ a w * A * maj₃ a w)) := by rw [modeAvg, ← smul_sub]
      _ = ((1 / 4 : ℝ) : ℂ) • ((A - maj₁ a w * A * maj₁ a w) +
            (A - maj₂ a w * A * maj₂ a w) + (A - maj₃ a w * A * maj₃ a w)) := by
          congr 1; abel
  have h1 := norm_sub_conj_le (maj₁_mul_maj₁ h w) (norm_maj₁_le h w) A
  have h2 := norm_sub_conj_le (maj₂_mul_maj₂ h w) (norm_maj₂_le h w) A
  have h3 := (norm_sub_conj_le (maj₃_mul_maj₃ h w) (norm_maj₃_le h w) A).trans
    (norm_comm_maj₃_le h w A)
  rw [hdiff, norm_smul, norm_ofReal_nonneg (by norm_num)]
  have htri := norm_add₃_le (A - maj₁ a w * A * maj₁ a w)
    (A - maj₂ a w * A * maj₂ a w) (A - maj₃ a w * A * maj₃ a w)
  unfold majComm at h3 ⊢
  linarith

/-- Averaging at `w` does not increase the commutator norm with a compatible operator `γ`. -/
lemma norm_comm_modeAvg_le {a : ι → 𝔅} (h : IsCAR a) {w : ι} {γ : 𝔅}
    (h1 : maj₁ a w * γ + γ * maj₁ a w = 0) (h2 : maj₂ a w * γ + γ * maj₂ a w = 0)
    (h3 : maj₃ a w * γ = γ * maj₃ a w) (A : 𝔅) :
    ‖modeAvg a w A * γ - γ * modeAvg a w A‖ ≤ ‖A * γ - γ * A‖ := by
  have heq : modeAvg a w A * γ - γ * modeAvg a w A =
      ((1 / 4 : ℝ) : ℂ) • ((A * γ - γ * A) +
        ((maj₁ a w * A * maj₁ a w) * γ - γ * (maj₁ a w * A * maj₁ a w)) +
        ((maj₂ a w * A * maj₂ a w) * γ - γ * (maj₂ a w * A * maj₂ a w)) +
        ((maj₃ a w * A * maj₃ a w) * γ - γ * (maj₃ a w * A * maj₃ a w))) := by
    simp only [modeAvg, smul_mul_assoc, mul_smul_comm, ← smul_sub, add_mul, mul_add]
    congr 1; abel
  have b1 := norm_comm_conj_le_of_anticomm (norm_maj₁_le h w) h1 A
  have b2 := norm_comm_conj_le_of_anticomm (norm_maj₂_le h w) h2 A
  have b3 := norm_comm_conj_le_of_comm (norm_maj₃_le h w) h3 A
  rw [heq, norm_smul, norm_ofReal_nonneg (by norm_num)]
  have htri := norm_add₄_le (A * γ - γ * A)
    ((maj₁ a w * A * maj₁ a w) * γ - γ * (maj₁ a w * A * maj₁ a w))
    ((maj₂ a w * A * maj₂ a w) * γ - γ * (maj₂ a w * A * maj₂ a w))
    ((maj₃ a w * A * maj₃ a w) * γ - γ * (maj₃ a w * A * maj₃ a w))
  linarith

/-- Averaging at `w` does not increase `majComm` at a distinct mode `v ≠ w`. -/
lemma majComm_modeAvg_le {a : ι → 𝔅} (h : IsCAR a) {w v : ι} (hwv : w ≠ v) (A : 𝔅) :
    majComm a v (modeAvg a w A) ≤ majComm a v A := by
  obtain ⟨⟨⟨h11, h21⟩, h31⟩, ⟨⟨h12, h22⟩, h32⟩⟩ := maj_anticomm_distinct h hwv
  exact add_le_add (norm_comm_modeAvg_le h h11 h21 h31 A) (norm_comm_modeAvg_le h h12 h22 h32 A)

/-- Repeated averaging is a contraction. -/
lemma norm_modeAvgList_le {a : ι → 𝔅} (h : IsCAR a) :
    ∀ (l : List ι) (A : 𝔅), ‖modeAvgList a l A‖ ≤ ‖A‖
  | [], _ => le_rfl
  | w :: l, A => (norm_modeAvgList_le h l _).trans (norm_modeAvg_le h w A)

/-- Distance from `A` to `modeAvgList a l A` is bounded by half the sum of `majComm` over `l`. -/
lemma norm_sub_modeAvgList_le {a : ι → 𝔅} (h : IsCAR a) :
    ∀ {l : List ι}, l.Nodup → ∀ A : 𝔅,
      ‖A - modeAvgList a l A‖ ≤ (l.map fun w => (1 / 2 : ℝ) * majComm a w A).sum
  | [], _, A => by simp [modeAvgList]
  | w :: l, hnd, A => by
      rw [List.nodup_cons] at hnd
      simp only [modeAvgList, List.map_cons, List.sum_cons]
      have h1 : ‖A - modeAvg a w A‖ ≤ (1 / 2 : ℝ) * majComm a w A := norm_sub_modeAvg_le h w A
      have h2 : ‖modeAvg a w A - modeAvgList a l (modeAvg a w A)‖ ≤
          (l.map fun v => (1 / 2 : ℝ) * majComm a v (modeAvg a w A)).sum :=
        norm_sub_modeAvgList_le h hnd.2 (modeAvg a w A)
      have h3 : (l.map fun v => (1 / 2 : ℝ) * majComm a v (modeAvg a w A)).sum ≤
          (l.map fun v => (1 / 2 : ℝ) * majComm a v A).sum := by
        apply list_sum_map_le
        intro v hv
        have hwv : w ≠ v := fun heq => hnd.1 (heq ▸ hv)
        have hmaj := majComm_modeAvg_le h hwv A
        linarith
      have htri := norm_sub_le_sub_add_sub A (modeAvg a w A) (modeAvgList a l (modeAvg a w A))
      linarith

/-- The *-subalgebra of elements belonging to `modeAlg a Z` for some finite set `Z`. -/
def finModeAlg (a : ι → 𝔅) : StarSubalgebra ℂ 𝔅 where
  carrier := {B | ∃ Z : Finset ι, B ∈ modeAlg a Z}
  mul_mem' := by
    rintro A B ⟨X, hA⟩ ⟨Y, hB⟩
    exact ⟨X ∪ Y, mul_mem (modeAlg_mono Finset.subset_union_left hA)
      (modeAlg_mono Finset.subset_union_right hB)⟩
  add_mem' := by
    rintro A B ⟨X, hA⟩ ⟨Y, hB⟩
    exact ⟨X ∪ Y, add_mem (modeAlg_mono Finset.subset_union_left hA)
      (modeAlg_mono Finset.subset_union_right hB)⟩
  algebraMap_mem' r := ⟨∅, algebraMap_mem _ r⟩
  star_mem' := by rintro A ⟨X, hA⟩; exact ⟨X, star_mem hA⟩

/-- Every element of the algebraic *-subalgebra of all modes lies in `modeAlg a Z` for some finite `Z`. -/
lemma mem_finModeAlg {a : ι → 𝔅} {Q : 𝔅} (hQ : Q ∈ StarAlgebra.adjoin ℂ (Set.range a)) :
    ∃ Z : Finset ι, Q ∈ modeAlg a Z := by
  have hle : StarAlgebra.adjoin ℂ (Set.range a) ≤ finModeAlg a :=
    StarAlgebra.adjoin_le_iff.mpr fun b hb => by
      rcases hb with ⟨x, rfl⟩
      exact ⟨{x}, mode_mem_modeAlg (Finset.mem_singleton_self x)⟩
  exact hle hQ

/-- Moving `γ₁(w)` past an element of `modeAlg a Z` (`w ∉ Z`) applies `θ`. -/
lemma maj₁_mul_mem_modeAlg {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅)
    (hθ : ∀ x, θ (a x) = -a x) {Z : Finset ι} {w : ι} (hw : w ∉ Z) {P : 𝔅} (hP : P ∈ modeAlg a Z) :
    maj₁ a w * P = θ P * maj₁ a w := by
  have hle : modeAlg a Z ≤ majAnticommAlg θ (star_maj₁ a w) (maj₁_mul_maj₁ h w) :=
    StarAlgebra.adjoin_le_iff.mpr fun b hb => by
      rcases hb with ⟨x, hx, rfl⟩
      show maj₁ a w * a x = θ (a x) * maj₁ a w
      have hwx : w ≠ x := fun heq => hw (heq ▸ hx)
      obtain ⟨⟨h1, h2⟩, _⟩ := h.anticomm hwx
      rw [hθ x, maj₁, add_mul, neg_mul, mul_add, eq_neg_of_add_eq_zero_left h1,
        eq_neg_of_add_eq_zero_left h2]
      abel
  exact hle hP

/-- Moving `γ₂(w)` past an element of `modeAlg a Z` (`w ∉ Z`) applies `θ`. -/
lemma maj₂_mul_mem_modeAlg {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅)
    (hθ : ∀ x, θ (a x) = -a x) {Z : Finset ι} {w : ι} (hw : w ∉ Z) {P : 𝔅} (hP : P ∈ modeAlg a Z) :
    maj₂ a w * P = θ P * maj₂ a w := by
  have hle : modeAlg a Z ≤ majAnticommAlg θ (star_maj₂ a w) (maj₂_mul_maj₂ h w) :=
    StarAlgebra.adjoin_le_iff.mpr fun b hb => by
      rcases hb with ⟨x, hx, rfl⟩
      show maj₂ a w * a x = θ (a x) * maj₂ a w
      have hwx : w ≠ x := fun heq => hw (heq ▸ hx)
      obtain ⟨⟨h1, h2⟩, _⟩ := h.anticomm hwx
      rw [hθ x, maj₂, smul_mul_assoc, neg_mul, mul_smul_comm, sub_mul, mul_sub,
        eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
      simp only [smul_sub, smul_neg]
      abel
  exact hle hP

/-- `γ₃(w)` commutes with every element of `modeAlg a Z` (`w ∉ Z`). -/
lemma maj₃_mul_mem_modeAlg {a : ι → 𝔅} (h : IsCAR a) {Z : Finset ι} {w : ι} (hw : w ∉ Z)
    {P : 𝔅} (hP : P ∈ modeAlg a Z) : maj₃ a w * P = P * maj₃ a w := by
  have hle : modeAlg a Z ≤ majCommAlg (star_maj₃ h w) :=
    StarAlgebra.adjoin_le_iff.mpr fun b hb => by
      rcases hb with ⟨x, hx, rfl⟩
      show maj₃ a w * a x = a x * maj₃ a w
      have hwx : w ≠ x := fun heq => hw (heq ▸ hx)
      obtain ⟨⟨h1, h2⟩, _⟩ := h.anticomm hwx
      have hm := anticomm_maj_of_anticomm (a := a) (X := a x) (v := w)
        (by rw [add_comm]; exact h1) (by rw [add_comm]; exact h2)
      have ha1 : maj₁ a w * a x + a x * maj₁ a w = 0 := by rw [add_comm]; exact hm.1
      have ha2 : maj₂ a w * a x + a x * maj₂ a w = 0 := by rw [add_comm]; exact hm.2
      rw [maj₃, smul_mul_assoc, mul_smul_comm]
      congr 1
      exact commute_of_anticomm ha1 ha2
  exact hle hP

/-- Conjugating `P ∈ modeAlg a Z` (`w ∉ Z`) by `γ₁(w)` yields `θ P`. -/
lemma maj₁_conj_mem_modeAlg {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅)
    (hθ : ∀ x, θ (a x) = -a x) {Z : Finset ι} {w : ι} (hw : w ∉ Z) {P : 𝔅} (hP : P ∈ modeAlg a Z) :
    maj₁ a w * P * maj₁ a w = θ P := by
  rw [maj₁_mul_mem_modeAlg h θ hθ hw hP, mul_assoc, maj₁_mul_maj₁ h w, mul_one]

/-- Conjugating `P ∈ modeAlg a Z` (`w ∉ Z`) by `γ₂(w)` yields `θ P`. -/
lemma maj₂_conj_mem_modeAlg {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅)
    (hθ : ∀ x, θ (a x) = -a x) {Z : Finset ι} {w : ι} (hw : w ∉ Z) {P : 𝔅} (hP : P ∈ modeAlg a Z) :
    maj₂ a w * P * maj₂ a w = θ P := by
  rw [maj₂_mul_mem_modeAlg h θ hθ hw hP, mul_assoc, maj₂_mul_maj₂ h w, mul_one]

/-- Conjugating `P ∈ modeAlg a Z` (`w ∉ Z`) by `γ₃(w)` fixes `P`. -/
lemma maj₃_conj_mem_modeAlg {a : ι → 𝔅} (h : IsCAR a) {Z : Finset ι} {w : ι} (hw : w ∉ Z)
    {P : 𝔅} (hP : P ∈ modeAlg a Z) : maj₃ a w * P * maj₃ a w = P := by
  rw [maj₃_mul_mem_modeAlg h hw hP, mul_assoc, maj₃_mul_maj₃ h w, mul_one]

/-- `InSpan` is closed under `*`. -/
lemma inSpan_star {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {Z : Finset ι} {w : ι} (hw : w ∉ Z) {B : 𝔅} (hB : InSpan a Z w B) : InSpan a Z w (star B) := by
  rcases hB with ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, rfl⟩
  refine ⟨star P₁, star_mem hP₁, θ (star P₂), theta_mem_modeAlg θ hθ (star_mem hP₂),
    θ (star P₃), theta_mem_modeAlg θ hθ (star_mem hP₃), star P₄, star_mem hP₄, ?_⟩
  simp only [star_add, star_mul, star_maj₁, star_maj₂, star_maj₃ h w,
    maj₁_mul_mem_modeAlg h θ hθ hw (star_mem hP₂),
    maj₂_mul_mem_modeAlg h θ hθ hw (star_mem hP₃),
    maj₃_mul_mem_modeAlg h hw (star_mem hP₄)]

/-- `InSpan` is closed under right multiplication by elements of `modeAlg a Z`. -/
lemma inSpan_mul_mem_modeAlg {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅)
    (hθ : ∀ x, θ (a x) = -a x) {Z : Finset ι} {w : ι} (hw : w ∉ Z) {B Q : 𝔅}
    (hB : InSpan a Z w B) (hQ : Q ∈ modeAlg a Z) : InSpan a Z w (B * Q) := by
  rcases hB with ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, rfl⟩
  refine ⟨P₁ * Q, mul_mem hP₁ hQ, P₂ * θ Q, mul_mem hP₂ (theta_mem_modeAlg θ hθ hQ),
    P₃ * θ Q, mul_mem hP₃ (theta_mem_modeAlg θ hθ hQ), P₄ * Q, mul_mem hP₄ hQ, ?_⟩
  simp only [add_mul, mul_assoc, maj₁_mul_mem_modeAlg h θ hθ hw hQ,
    maj₂_mul_mem_modeAlg h θ hθ hw hQ, maj₃_mul_mem_modeAlg h hw hQ]

/-- `InSpan` is closed under right multiplication by `γ₁(w)`. -/
lemma inSpan_mul_maj₁ {a : ι → 𝔅} (h : IsCAR a) {Z : Finset ι} {w : ι} {B : 𝔅}
    (hB : InSpan a Z w B) : InSpan a Z w (B * maj₁ a w) := by
  rcases hB with ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, rfl⟩
  refine ⟨P₂, hP₂, P₁, hP₁, (-Complex.I) • P₄, smul_mem_starSubalgebra _ hP₄,
    Complex.I • P₃, smul_mem_starSubalgebra _ hP₃, ?_⟩
  simp only [add_mul, mul_assoc, maj₁_mul_maj₁ h w, mul_one, maj₂_mul_maj₁' h w, maj₃_mul_maj₁ h w,
    mul_smul_comm, smul_mul_assoc]
  abel

/-- `InSpan` is closed under right multiplication by `γ₂(w)`. -/
lemma inSpan_mul_maj₂ {a : ι → 𝔅} (h : IsCAR a) {Z : Finset ι} {w : ι} {B : 𝔅}
    (hB : InSpan a Z w B) : InSpan a Z w (B * maj₂ a w) := by
  rcases hB with ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, rfl⟩
  refine ⟨P₃, hP₃, Complex.I • P₄, smul_mem_starSubalgebra _ hP₄, P₁, hP₁,
    (-Complex.I) • P₂, smul_mem_starSubalgebra _ hP₂, ?_⟩
  simp only [add_mul, mul_assoc, maj₁_mul_maj₂, maj₂_mul_maj₂ h w, mul_one, maj₃_mul_maj₂ h w,
    mul_smul_comm, smul_mul_assoc]
  abel

/-- `InSpan` is closed under right multiplication by `γ₃(w)`. -/
lemma inSpan_mul_maj₃ {a : ι → 𝔅} (h : IsCAR a) {Z : Finset ι} {w : ι} {B : 𝔅}
    (hB : InSpan a Z w B) : InSpan a Z w (B * maj₃ a w) := by
  rw [maj₃, mul_smul_comm, ← mul_assoc]
  exact inSpan_smul Complex.I (inSpan_mul_maj₂ h (inSpan_mul_maj₁ h hB))

/-- `InSpan` is closed under multiplication. -/
lemma inSpan_mul {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {Z : Finset ι} {w : ι} (hw : w ∉ Z) {B C : 𝔅}
    (hB : InSpan a Z w B) (hC : InSpan a Z w C) : InSpan a Z w (B * C) := by
  rcases hC with ⟨Q₁, hQ₁, Q₂, hQ₂, Q₃, hQ₃, Q₄, hQ₄, rfl⟩
  have h1 := inSpan_mul_mem_modeAlg h θ hθ hw hB hQ₁
  have h2 := inSpan_mul_maj₁ h (inSpan_mul_mem_modeAlg h θ hθ hw hB hQ₂)
  have h3 := inSpan_mul_maj₂ h (inSpan_mul_mem_modeAlg h θ hθ hw hB hQ₃)
  have h4 := inSpan_mul_maj₃ h (inSpan_mul_mem_modeAlg h θ hθ hw hB hQ₄)
  have heq : B * (Q₁ + Q₂ * maj₁ a w + Q₃ * maj₂ a w + Q₄ * maj₃ a w) =
      B * Q₁ + (B * Q₂) * maj₁ a w + (B * Q₃) * maj₂ a w + (B * Q₄) * maj₃ a w := by
    simp only [mul_add, mul_assoc]
  rw [heq]
  exact inSpan_add (inSpan_add (inSpan_add h1 h2) h3) h4

/-- The *-subalgebra spanned by `modeAlg a Z` and `{1, γ₁(w), γ₂(w), γ₃(w)}`. -/
def spanAlg {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {Z : Finset ι} {w : ι} (hw : w ∉ Z) : StarSubalgebra ℂ 𝔅 where
  carrier := {B | InSpan a Z w B}
  mul_mem' hB hC := inSpan_mul h θ hθ hw hB hC
  add_mem' hB hC := inSpan_add hB hC
  algebraMap_mem' r := inSpan_algebraMap a Z w r
  star_mem' hB := inSpan_star h θ hθ hw hB

/-- Every element of `modeAlg a (insert w Z)` lies in `InSpan a Z w`. -/
lemma modeAlg_insert_le_inSpan {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅)
    (hθ : ∀ x, θ (a x) = -a x) {Z : Finset ι} {w : ι} (hw : w ∉ Z) {B : 𝔅}
    (hB : B ∈ modeAlg a (insert w Z)) : InSpan a Z w B := by
  have hle : modeAlg a (insert w Z) ≤ spanAlg h θ hθ hw :=
    StarAlgebra.adjoin_le_iff.mpr fun b hb => by
      rcases hb with ⟨x, hx, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hxZ
      · refine ⟨0, zero_mem _, ((1 / 2 : ℝ) : ℂ) • (1 : 𝔅),
          smul_mem_starSubalgebra _ (one_mem _),
          ((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) • (1 : 𝔅),
          smul_mem_starSubalgebra _ (one_mem _), 0, zero_mem _, ?_⟩
        have hc1 : ((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) * Complex.I = ((1 / 2 : ℝ) : ℂ) := by
          calc ((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) * Complex.I
              = ((1 / 2 : ℝ) : ℂ) * -(Complex.I * Complex.I) := by ring
            _ = ((1 / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
        simp only [zero_add, zero_mul, add_zero, smul_mul_assoc, one_mul, maj₁, maj₂, smul_smul,
          hc1, ← smul_add]
        have hsum : (a x + star (a x)) + (a x - star (a x)) = (2 : ℂ) • a x := by
          rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
        rw [hsum, smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]
      · exact ⟨a x, mode_mem_modeAlg hxZ, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  exact hle hB

/-- Averaging at `w ∉ Z` fixes an even element of `modeAlg a Z`. -/
lemma modeAvg_even_mem {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {Z : Finset ι} {w : ι} (hw : w ∉ Z) {Q : 𝔅} (hQ : Q ∈ modeAlg a Z) (hQev : θ Q = Q) :
    modeAvg a w Q = Q := by
  rw [modeAvg, maj₁_conj_mem_modeAlg h θ hθ hw hQ, maj₂_conj_mem_modeAlg h θ hθ hw hQ,
    maj₃_conj_mem_modeAlg h hw hQ, hQev]
  have h4 : Q + Q + Q + Q = ((4 : ℝ) : ℂ) • Q := by
    rw [show ((4 : ℝ) : ℂ) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_smul, one_smul]
  rw [h4, smul_smul, show ((1 / 4 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) = 1 by norm_num, one_smul]

/-- Averaging at `w ∉ Z` kills `Q * γ₁(w)` for odd `Q ∈ modeAlg a Z`. -/
lemma modeAvg_odd_mul_maj₁ {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {Z : Finset ι} {w : ι} (hw : w ∉ Z) {Q : 𝔅} (hQ : Q ∈ modeAlg a Z) (hQodd : θ Q = -Q) :
    modeAvg a w (Q * maj₁ a w) = 0 := by
  rw [modeAvg, conj_mul_of_sq_one (maj₁_mul_maj₁ h w), conj_mul_of_sq_one (maj₂_mul_maj₂ h w),
    conj_mul_of_sq_one (maj₃_mul_maj₃ h w), maj₁_conj_mem_modeAlg h θ hθ hw hQ,
    maj₂_conj_mem_modeAlg h θ hθ hw hQ, maj₃_conj_mem_modeAlg h hw hQ, hQodd,
    show maj₁ a w * maj₁ a w * maj₁ a w = maj₁ a w by rw [maj₁_mul_maj₁ h w, one_mul],
    maj₂_conj_maj₁ h w, maj₃_conj_maj₁ h w]
  have h0 : Q * maj₁ a w + (-Q) * maj₁ a w + (-Q) * (-maj₁ a w) + Q * (-maj₁ a w) = 0 := by
    simp only [neg_mul, mul_neg, neg_neg]; abel
  rw [h0, smul_zero]

/-- Averaging at `w ∉ Z` kills `Q * γ₂(w)` for odd `Q ∈ modeAlg a Z`. -/
lemma modeAvg_odd_mul_maj₂ {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {Z : Finset ι} {w : ι} (hw : w ∉ Z) {Q : 𝔅} (hQ : Q ∈ modeAlg a Z) (hQodd : θ Q = -Q) :
    modeAvg a w (Q * maj₂ a w) = 0 := by
  rw [modeAvg, conj_mul_of_sq_one (maj₁_mul_maj₁ h w), conj_mul_of_sq_one (maj₂_mul_maj₂ h w),
    conj_mul_of_sq_one (maj₃_mul_maj₃ h w), maj₁_conj_mem_modeAlg h θ hθ hw hQ,
    maj₂_conj_mem_modeAlg h θ hθ hw hQ, maj₃_conj_mem_modeAlg h hw hQ, hQodd,
    maj₁_conj_maj₂ h w,
    show maj₂ a w * maj₂ a w * maj₂ a w = maj₂ a w by rw [maj₂_mul_maj₂ h w, one_mul],
    maj₃_conj_maj₂ h w]
  have h0 : Q * maj₂ a w + (-Q) * (-maj₂ a w) + (-Q) * maj₂ a w + Q * (-maj₂ a w) = 0 := by
    simp only [neg_mul, mul_neg, neg_neg]; abel
  rw [h0, smul_zero]

/-- Averaging at `w ∉ Z` kills `Q * γ₃(w)` for even `Q ∈ modeAlg a Z`. -/
lemma modeAvg_even_mul_maj₃ {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {Z : Finset ι} {w : ι} (hw : w ∉ Z) {Q : 𝔅} (hQ : Q ∈ modeAlg a Z) (hQev : θ Q = Q) :
    modeAvg a w (Q * maj₃ a w) = 0 := by
  rw [modeAvg, conj_mul_of_sq_one (maj₁_mul_maj₁ h w), conj_mul_of_sq_one (maj₂_mul_maj₂ h w),
    conj_mul_of_sq_one (maj₃_mul_maj₃ h w), maj₁_conj_mem_modeAlg h θ hθ hw hQ,
    maj₂_conj_mem_modeAlg h θ hθ hw hQ, maj₃_conj_mem_modeAlg h hw hQ, hQev,
    maj₁_conj_maj₃ h w, maj₂_conj_maj₃ h w,
    show maj₃ a w * maj₃ a w * maj₃ a w = maj₃ a w by rw [maj₃_mul_maj₃ h w, one_mul]]
  have h0 : Q * maj₃ a w + Q * (-maj₃ a w) + Q * (-maj₃ a w) + Q * maj₃ a w = 0 := by
    simp only [mul_neg]; abel
  rw [h0, smul_zero]

/-- Averaging at `w ∉ Z` maps an even element of `modeAlg a (insert w Z)` into `modeAlg a Z`. -/
lemma modeAvg_mem_modeAlg_of_insert {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅)
    (hθ : ∀ x, θ (a x) = -a x) {Z : Finset ι} {w : ι} (hw : w ∉ Z) {B : 𝔅}
    (hB : B ∈ modeAlg a (insert w Z)) (hBev : θ B = B) : modeAvg a w B ∈ modeAlg a Z := by
  obtain ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, hBeq⟩ := modeAlg_insert_le_inSpan h θ hθ hw hB
  let Q₁ : 𝔅 := ((1 / 2 : ℝ) : ℂ) • (P₁ + θ P₁)
  let Q₂ : 𝔅 := ((1 / 2 : ℝ) : ℂ) • (P₂ - θ P₂)
  let Q₃ : 𝔅 := ((1 / 2 : ℝ) : ℂ) • (P₃ - θ P₃)
  let Q₄ : 𝔅 := ((1 / 2 : ℝ) : ℂ) • (P₄ + θ P₄)
  have hQ₁ : Q₁ ∈ modeAlg a Z := smul_mem_starSubalgebra _ (add_mem hP₁ (theta_mem_modeAlg θ hθ hP₁))
  have hQ₂ : Q₂ ∈ modeAlg a Z := smul_mem_starSubalgebra _ (sub_mem hP₂ (theta_mem_modeAlg θ hθ hP₂))
  have hQ₃ : Q₃ ∈ modeAlg a Z := smul_mem_starSubalgebra _ (sub_mem hP₃ (theta_mem_modeAlg θ hθ hP₃))
  have hQ₄ : Q₄ ∈ modeAlg a Z := smul_mem_starSubalgebra _ (add_mem hP₄ (theta_mem_modeAlg θ hθ hP₄))
  have hQ₁_ev : θ Q₁ = Q₁ := by
    simp only [Q₁, map_smul, map_add, theta_involutive_modeAlg θ hθ hP₁, add_comm]
  have hQ₂_odd : θ Q₂ = -Q₂ := by
    simp only [Q₂, map_smul, map_sub, theta_involutive_modeAlg θ hθ hP₂, ← smul_neg, neg_sub]
  have hQ₃_odd : θ Q₃ = -Q₃ := by
    simp only [Q₃, map_smul, map_sub, theta_involutive_modeAlg θ hθ hP₃, ← smul_neg, neg_sub]
  have hQ₄_ev : θ Q₄ = Q₄ := by
    simp only [Q₄, map_smul, map_add, theta_involutive_modeAlg θ hθ hP₄, add_comm]
  have hθB : θ B = θ P₁ + (-θ P₂) * maj₁ a w + (-θ P₃) * maj₂ a w + θ P₄ * maj₃ a w := by
    rw [hBeq]
    simp only [map_add, map_mul, theta_maj₁ θ hθ, theta_maj₂ θ hθ, theta_maj₃ θ hθ, mul_neg, neg_mul]
  have h2B : B = ((1 / 2 : ℝ) : ℂ) • (B + θ B) := by
    rw [hBev, show B + B = (2 : ℂ) • B by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul],
      smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]
  have hB_split : B = Q₁ + Q₂ * maj₁ a w + Q₃ * maj₂ a w + Q₄ * maj₃ a w := by
    rw [h2B, hθB, hBeq]
    simp only [Q₁, Q₂, Q₃, Q₄, smul_add, smul_sub, smul_neg, smul_mul_assoc, sub_mul, add_mul, neg_mul]
    abel
  rw [hB_split, modeAvg_add, modeAvg_add, modeAvg_add,
    modeAvg_even_mem h θ hθ hw hQ₁ hQ₁_ev,
    modeAvg_odd_mul_maj₁ h θ hθ hw hQ₂ hQ₂_odd,
    modeAvg_odd_mul_maj₂ h θ hθ hw hQ₃ hQ₃_odd,
    modeAvg_even_mul_maj₃ h θ hθ hw hQ₄ hQ₄_ev, add_zero, add_zero, add_zero]
  exact hQ₁

/-- Repeated averaging over a duplicate-free list disjoint from `X` maps even elements into `modeAlg a X`. -/
lemma modeAvgList_mem_and_even {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅)
    (hθ : ∀ x, θ (a x) = -a x) (X : Finset ι) :
    ∀ {l : List ι}, l.Nodup → Disjoint l.toFinset X →
      ∀ {P : 𝔅}, P ∈ modeAlg a (X ∪ l.toFinset) → θ P = P →
        modeAvgList a l P ∈ modeAlg a X ∧ θ (modeAvgList a l P) = modeAvgList a l P
  | [], _, _, P, hP, hPev => by
      simp only [modeAvgList]
      exact ⟨by simpa using hP, hPev⟩
  | w :: l, hnd, hdisj, P, hP, hPev => by
      rw [List.nodup_cons] at hnd
      have hw_not_l : w ∉ l.toFinset := by simpa using hnd.1
      have hw_not_X : w ∉ X := fun hwX => Finset.disjoint_left.mp hdisj (by simp) hwX
      have hw_not_U : w ∉ X ∪ l.toFinset := by simp [hw_not_X, hw_not_l]
      have hU : X ∪ (w :: l).toFinset = insert w (X ∪ l.toFinset) := by ext x; simp
      rw [hU] at hP
      have h1 : modeAvg a w P ∈ modeAlg a (X ∪ l.toFinset) :=
        modeAvg_mem_modeAlg_of_insert h θ hθ hw_not_U hP hPev
      have h2 : θ (modeAvg a w P) = modeAvg a w P := by rw [theta_modeAvg θ hθ, hPev]
      have hdisj' : Disjoint l.toFinset X :=
        hdisj.mono_left fun x hx => by simp at hx ⊢; exact Or.inr hx
      exact modeAvgList_mem_and_even h θ hθ X hnd.2 hdisj' h1 h2

end ModesCAR

end PartialTrace

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι : Type*} [DecidableEq ι]

open PartialTrace

/-- **Partial traces.** `θ` is an automorphism with `θ(a_x) = -a_x`, and `θ(A) = A` says that `A` is even. If the
commutators of `A` with all modes outside `X` have the sum at most `c`, then `A` is up to `2c` an even
observable of the modes in `X`. -/
theorem exists_near_of_comm {a : ι → 𝔅} (h : IsCAR a) (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (hθ : ∀ x, θ (a x) = -a x)
    {X : Finset ι} {A : 𝔅} (hA : A ∈ (StarAlgebra.adjoin ℂ (Set.range a)).topologicalClosure)
    (hev : θ A = A) {c : ℝ}
    (hc : ∀ σ : Finset ι, Disjoint σ X →
      ∑ w ∈ σ, (‖A * a w - a w * A‖ + ‖A * star (a w) - star (a w) * A‖) ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ∈ StarAlgebra.adjoin ℂ {b : 𝔅 | ∃ x ∈ X, b = a x}, θ B = B ∧ ‖A - B‖ ≤ 2 * c + ε := by
  have hc0 : 0 ≤ c := by simpa using hc ∅ (Finset.disjoint_empty_left X)
  have hA' : A ∈ closure (StarAlgebra.adjoin ℂ (Set.range a) : Set 𝔅) := hA
  obtain ⟨Q, hQ, hAQ⟩ := Metric.mem_closure_iff.mp hA' (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hAQ
  obtain ⟨Z, hQZ⟩ := mem_finModeAlg hQ
  set Y : Finset ι := X ∪ Z
  have hQY : Q ∈ modeAlg a Y := modeAlg_mono Finset.subset_union_right hQZ
  let P : 𝔅 := ((1 / 2 : ℝ) : ℂ) • (Q + θ Q)
  have hPY : P ∈ modeAlg a Y :=
    smul_mem_starSubalgebra _ (add_mem hQY (theta_mem_modeAlg θ hθ hQY))
  have hPev : θ P = P := by
    simp only [P, map_smul, map_add, theta_involutive_modeAlg θ hθ hQY, add_comm]
  have hAP : ‖A - P‖ ≤ ε / 2 := (norm_sub_evenPart_le θ hev Q).trans hAQ.le
  set σ : Finset ι := Y \ X
  set l : List ι := σ.toList
  have hl_nd : l.Nodup := Finset.nodup_toList σ
  have hl_set : l.toFinset = σ := by ext x; simp [l]
  have hl_disj : Disjoint l.toFinset X := by rw [hl_set]; exact Finset.sdiff_disjoint
  have hU : X ∪ l.toFinset = Y := by
    rw [hl_set]; exact Finset.union_sdiff_of_subset Finset.subset_union_left
  obtain ⟨hBmem, hBev⟩ := modeAvgList_mem_and_even h θ hθ X hl_nd hl_disj (by rwa [hU]) hPev
  refine ⟨modeAvgList a l P, hBmem, hBev, ?_⟩
  have h1 : ‖A - modeAvgList a l A‖ ≤ c := by
    calc ‖A - modeAvgList a l A‖
        ≤ (l.map fun w => (1 / 2 : ℝ) * majComm a w A).sum := norm_sub_modeAvgList_le h hl_nd A
      _ = ∑ w ∈ σ, (1 / 2 : ℝ) * majComm a w A := by
            rw [list_map_sum_eq_finset_sum _ hl_nd, hl_set]
      _ ≤ ∑ w ∈ σ, (‖A * a w - a w * A‖ + ‖A * star (a w) - star (a w) * A‖) :=
            Finset.sum_le_sum fun w _ => half_majComm_le a w A
      _ ≤ c := hc σ Finset.sdiff_disjoint
  have h2 : ‖modeAvgList a l A - modeAvgList a l P‖ ≤ ε / 2 := by
    rw [← modeAvgList_sub]; exact (norm_modeAvgList_le h l (A - P)).trans hAP
  have htri := norm_sub_le_sub_add_sub A (modeAvgList a l A) (modeAvgList a l P)
  linarith

end LaughlinFQHE.Abstract
