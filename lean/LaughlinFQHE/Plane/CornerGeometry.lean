/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Plane.CurrentLimit

/-!
# Pairs of symbols whose cuts meet in a bounded region only

`Corner a M f g`: wherever `f` changes near `z` and `g` changes near `w`, the points `z`, `w` are at
most `a (δ₁ + δ₂ + |z - w|) + M` away from the origin. This is what (4.13) is used for. It holds for
two crossing lines, and uniformly in `L` for the boxes of Lemma 4.3 with a fixed height.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

/-- The cuts of `f` and `g` meet in a bounded region only. -/
def Corner (a M : ℝ) (f g : ℂ → ℝ) : Prop := ∀ z z' w w' : ℂ, f z' ≠ f z → g w' ≠ g w →
  ‖z‖ + ‖w‖ ≤ a * (‖z' - z‖ + ‖w' - w‖ + ‖z - w‖) + M

/-- The largest radius on which `f` is constant around `z`, or any radius if `f` is constant. -/
lemma exists_radius (f : ℂ → ℝ) (z : ℂ) : (∀ w, f w = f z) ∨ ∃ d : ℝ, 0 ≤ d ∧
    (∀ w, ‖w - z‖ < d → f w = f z) ∧ ∀ ε > 0, ∃ w, f w ≠ f z ∧ ‖w - z‖ < d + ε := by
  by_cases h : ∀ w, f w = f z
  · exact Or.inl h
  · obtain ⟨w₀, hw₀⟩ := not_forall.mp h
    have hne : {w | f w ≠ f z}.Nonempty := ⟨w₀, hw₀⟩
    refine Or.inr ⟨Metric.infDist z {w | f w ≠ f z}, Metric.infDist_nonneg, fun w hw => ?_,
      fun ε hε => ?_⟩
    · by_contra hcon
      have h1 := Metric.infDist_le_dist_of_mem (x := z) (s := {w | f w ≠ f z}) hcon
      rw [dist_comm, dist_eq_norm] at h1
      linarith
    · obtain ⟨w, hw, h1⟩ := (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right
        (Metric.infDist z {w | f w ≠ f z}) hε)
      exact ⟨w, hw, by rwa [dist_comm, dist_eq_norm] at h1⟩

/-- For a corner pair there are radii on which the symbols are constant around `z` and `w`, such that
the product of the three decay factors controls the distance from the origin. -/
theorem Corner.exists_radii {a M : ℝ} {f g : ℂ → ℝ} (h : Corner a M f g) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (z w : ℂ) : ∃ d e : ℝ, 0 ≤ d ∧ 0 ≤ e ∧ (∀ v, ‖v - z‖ < d → f v = f z) ∧
      (∀ v, ‖v - w‖ < e → g v = g w) ∧
      1 + ‖z‖ + ‖w‖ ≤ (a + M + 1) * ((1 + d) * (1 + e) * (1 + ‖z - w‖)) := by
  have hz := norm_nonneg z
  have hw := norm_nonneg w
  have hzw := norm_nonneg (z - w)
  rcases exists_radius f z with h1 | ⟨d, hd, h1, h1'⟩
  · refine ⟨‖z‖ + ‖w‖, 0, by positivity, le_rfl, fun v _ => h1 v, fun v hv =>
      absurd hv (not_lt.mpr (norm_nonneg _)), ?_⟩
    have h2 : 0 ≤ (‖z‖ + ‖w‖) * ‖z - w‖ := by positivity
    nlinarith [mul_nonneg (add_nonneg ha hM)
      (by positivity : (0 : ℝ) ≤ (1 + (‖z‖ + ‖w‖)) * (1 + ‖z - w‖))]
  rcases exists_radius g w with h2 | ⟨e, he, h2, h2'⟩
  · refine ⟨0, ‖z‖ + ‖w‖, le_rfl, by positivity, fun v hv =>
      absurd hv (not_lt.mpr (norm_nonneg _)), fun v _ => h2 v, ?_⟩
    have h3 : 0 ≤ (‖z‖ + ‖w‖) * ‖z - w‖ := by positivity
    nlinarith [mul_nonneg (add_nonneg ha hM)
      (by positivity : (0 : ℝ) ≤ (1 + (‖z‖ + ‖w‖)) * (1 + ‖z - w‖))]
  refine ⟨d, e, hd, he, h1, h2, ?_⟩
  have h3 : ‖z‖ + ‖w‖ ≤ a * (d + e + ‖z - w‖) + M := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < ε / (2 * (a + 1)) := by positivity
    obtain ⟨z', hz', hz1⟩ := h1' _ hε'
    obtain ⟨w', hw', hw1⟩ := h2' _ hε'
    have h4 := h z z' w w' hz' hw'
    have h5 : a * (‖z' - z‖ + ‖w' - w‖ + ‖z - w‖) ≤
        a * (d + e + ‖z - w‖ + 2 * (ε / (2 * (a + 1)))) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    have h6 : a * (2 * (ε / (2 * (a + 1)))) ≤ ε := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h4 : 1 + d + e + ‖z - w‖ ≤ (1 + d) * (1 + e) * (1 + ‖z - w‖) := by
    nlinarith [mul_nonneg hd he, mul_nonneg hd hzw, mul_nonneg he hzw,
      mul_nonneg (mul_nonneg hd he) hzw]
  have h5 : (a + M + 1) * (1 + d + e + ‖z - w‖) ≤
      (a + M + 1) * ((1 + d) * (1 + e) * (1 + ‖z - w‖)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith [mul_nonneg hM (add_nonneg (add_nonneg hd he) hzw), mul_nonneg ha hd]

/-! ## The pairs of the proof -/

/-- Coordinates are bounded by norms. -/
lemma abs_coord_le (z w : ℂ) : |z.re - w.re| ≤ ‖z - w‖ ∧ |z.im - w.im| ≤ ‖z - w‖ :=
  ⟨by simpa using Complex.abs_re_le_norm (z - w), by simpa using Complex.abs_im_le_norm (z - w)⟩

/-- The vertical line and a symbol that changes only in a horizontal strip. -/
theorem corner_cutRe {b : ℝ} (hb : 0 ≤ b) {g : ℂ → ℝ}
    (hg : ∀ w w' : ℂ, g w' ≠ g w → |w.im| ≤ b + ‖w' - w‖) : Corner 4 (2 * b) (cutRe 0) g := by
  intro z z' w w' hz hw
  have h1 := hg w w' hw
  have h2 : |z.re| ≤ ‖z' - z‖ := by
    have h3 := (abs_coord_le z' z).1
    unfold cutRe at hz
    rw [abs_le] at h3 ⊢
    by_cases h4 : 0 ≤ z.re <;> by_cases h5 : 0 ≤ z'.re
    · simp [h4, h5] at hz
    · constructor <;> linarith
    · constructor <;> linarith
    · simp [h4, h5] at hz
  have h3 := (abs_coord_le z w)
  have h4 := Complex.norm_le_abs_re_add_abs_im z
  have h5 := Complex.norm_le_abs_re_add_abs_im w
  have h6 : |z.im| ≤ |w.im| + |z.im - w.im| := by
    have := abs_add_le w.im (z.im - w.im); rwa [add_sub_cancel] at this
  have h7 : |w.re| ≤ |z.re| + |z.re - w.re| := by
    have := abs_sub_abs_le_abs_sub w.re z.re; rw [abs_sub_comm] at this; linarith
  have h8 := norm_nonneg (z' - z)
  have h9 := norm_nonneg (w' - w)
  have h10 := norm_nonneg (z - w)
  linarith [h3.1, h3.2]

/-- The half planes `{x₂ ≥ b}`. -/
lemma cutIm_change {b : ℝ} {w w' : ℂ} (h : cutIm b w' ≠ cutIm b w) : |w.im| ≤ |b| + ‖w' - w‖ := by
  have h1 := (abs_coord_le w' w).2
  have h2 : |w.im - b| ≤ ‖w' - w‖ := by
    unfold cutIm at h
    rw [abs_le] at h1 ⊢
    by_cases h4 : b ≤ w.im <;> by_cases h5 : b ≤ w'.im
    · simp [h4, h5] at h
    · constructor <;> linarith
    · constructor <;> linarith
    · simp [h4, h5] at h
  have h3 := abs_add_le (w.im - b) b
  rw [sub_add_cancel] at h3
  linarith

/-- The clamp changes only in the strip `0 ≤ x₂ ≤ L`. -/
lemma clampIm_change {L : ℝ} (hL : 0 ≤ L) {w w' : ℂ} (h : clampIm L w' ≠ clampIm L w) :
    |w.im| ≤ L + ‖w' - w‖ := by
  have h1 := (abs_coord_le w' w).2
  rw [abs_le] at h1 ⊢
  unfold clampIm at h
  by_contra hcon
  rw [not_and_or, not_le, not_le] at hcon
  have h0 := norm_nonneg (w' - w)
  rcases hcon with h2 | h2
  · refine h ?_
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  · refine h ?_
    rw [min_eq_right (le_max_of_le_left (by linarith)), min_eq_right (le_max_of_le_left (by linarith))]

/-- The indicator function of the strip `{0 ≤ x₂ < M}`. -/
noncomputable def stripIm (M : ℝ) (z : ℂ) : ℝ := cutIm 0 z - cutIm M z

/-- The indicator function of the box `[-L, L] × [0, M)`. -/
noncomputable def boxTwo (L M : ℝ) (z : ℂ) : ℝ := stripRe L z * stripIm M z

/-- The estimate for the boxes: `a` lies in the first box, `p` outside, `c` in the second box. -/
private lemma boxes_aux {L M S : ℝ} (hM : 0 ≤ M) (hL : M ≤ L) {a p c z : ℂ}
    (ha : (0 ≤ a.re ∧ a.re ≤ 2 * L) ∧ |a.im| ≤ 2 * L)
    (hp : ¬ ((0 ≤ p.re ∧ p.re ≤ 2 * L) ∧ |p.im| ≤ 2 * L)) (hc : |c.re| ≤ L ∧ 0 ≤ c.im ∧ c.im < M)
    (h1 : ‖a - c‖ ≤ S) (h2 : ‖p - c‖ ≤ S) (h3 : ‖a - p‖ ≤ S) (h4 : ‖a - z‖ ≤ S) :
    ‖z‖ ≤ 5 * S + M := by
  have k1 := abs_coord_le a c
  have k2 := abs_coord_le p c
  have k3 := abs_coord_le a p
  have k4 := Complex.norm_le_abs_re_add_abs_im a
  have k5 : ‖z‖ ≤ ‖a‖ + ‖a - z‖ := by
    have := norm_sub_le a (a - z); rwa [sub_sub_cancel] at this
  have hS : 0 ≤ S := (norm_nonneg _).trans h1
  suffices h : ‖a‖ ≤ 4 * S + M by linarith
  obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
  obtain ⟨hc1, hc2, hc3⟩ := hc
  simp only [abs_le] at k1 k2 k3 hc1 ha3 hp
  by_cases hp1 : p.re < 0
  · have h5 : |a.re| ≤ S := abs_le.mpr ⟨by linarith, by linarith⟩
    have h6 : |a.im| ≤ S + M := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have h5 : L ≤ S := by
      by_contra hcon
      exact hp ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have h6 : |a.re| ≤ 2 * L := abs_le.mpr ⟨by linarith, by linarith⟩
    have h7 : |a.im| ≤ 2 * L := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

lemma stripIm_eq (M : ℝ) (z : ℂ) (hM : 0 ≤ M) :
    stripIm M z = if 0 ≤ z.im ∧ z.im < M then 1 else 0 := by
  unfold stripIm cutIm
  by_cases h1 : 0 ≤ z.im <;> by_cases h2 : M ≤ z.im
  · simp [h1, h2]
  · simp [h1, h2, not_le.mp h2]
  · exact absurd (hM.trans h2) h1
  · simp [h1, h2]

lemma boxTwo_eq (L M : ℝ) (z : ℂ) (hM : 0 ≤ M) :
    boxTwo L M z = if |z.re| ≤ L ∧ 0 ≤ z.im ∧ z.im < M then 1 else 0 := by
  rw [boxTwo, stripIm_eq M z hM]
  unfold stripRe
  by_cases h1 : |z.re| ≤ L <;> by_cases h2 : 0 ≤ z.im ∧ z.im < M <;> simp [h1, h2]

/-- The boxes `B₁(L)` and `[-L, L] × [0, M)` meet only near the origin, uniformly in `L ≥ M`. -/
theorem corner_boxes {L M : ℝ} (hM : 0 ≤ M) (hL : M ≤ L) :
    Corner 20 (4 * M) (boxOne L) (boxTwo L M) := by
  intro z z' w w' hz hw
  set S := ‖z' - z‖ + ‖w' - w‖ + ‖z - w‖ with hS
  have e1 := norm_nonneg (z' - z)
  have e2 := norm_nonneg (w' - w)
  have e3 := norm_nonneg (z - w)
  have e4 : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
    have := norm_sub_le z (z - w); rwa [sub_sub_cancel] at this
  suffices h : ‖z‖ ≤ 5 * S + M by nlinarith
  rw [boxTwo_eq L M w' hM, boxTwo_eq L M w hM] at hw
  unfold boxOne at hz
  -- the points of the second box
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℂ, (|c.re| ≤ L ∧ 0 ≤ c.im ∧ c.im < M) ∧ ‖w - c‖ ≤ ‖w' - w‖ := by
    by_cases h1 : |w.re| ≤ L ∧ 0 ≤ w.im ∧ w.im < M
    · exact ⟨w, h1, by simp⟩
    · by_cases h2 : |w'.re| ≤ L ∧ 0 ≤ w'.im ∧ w'.im < M
      · exact ⟨w', h2, (norm_sub_rev _ _).le⟩
      · simp [h1, h2] at hw
  have t1 : ‖z - c‖ ≤ ‖z - w‖ + ‖w - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have t2 : ‖z' - c‖ ≤ ‖z' - z‖ + ‖z - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  by_cases h1 : (0 ≤ z.re ∧ z.re ≤ 2 * L) ∧ |z.im| ≤ 2 * L
  · by_cases h2 : (0 ≤ z'.re ∧ z'.re ≤ 2 * L) ∧ |z'.im| ≤ 2 * L
    · simp only [h1, h2, and_self, if_true, ne_eq, not_true_eq_false] at hz
    · refine boxes_aux hM hL h1 h2 hc (by linarith) (by linarith) ?_ (by simp; linarith)
      rw [norm_sub_rev]; linarith
  · by_cases h2 : (0 ≤ z'.re ∧ z'.re ≤ 2 * L) ∧ |z'.im| ≤ 2 * L
    · exact boxes_aux hM hL h2 h1 hc (by linarith) (by linarith) (by linarith) (by linarith)
    · simp only [h1, h2, if_false, ne_eq, not_true_eq_false] at hz

end LaughlinFQHE.Plane
