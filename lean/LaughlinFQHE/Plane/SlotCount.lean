/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-! # (B.3), second part: quadratic density of the slots -/

@[expose] public section

namespace LaughlinFQHE.Plane

/-- The exponential factor in a slot center has norm one. -/
private lemma slot_center_norm (slot : Slot) :
    ‖slot.center‖ = Real.sqrt (2 * ((slot.num : ℝ) ^ 2 - 1)) := by
  have angle_re :
      (2 * Real.pi * Complex.I * (slot.2.val : ℂ) / (slot.len : ℂ)).re = 0 := by
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
  rw [Slot.center, norm_mul, Complex.norm_exp, angle_re, Real.exp_zero, mul_one]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The first index of a slot is bounded by the norm of its center. -/
private lemma slot_index_le_center_norm (slot : Slot) :
    (slot.1 : ℝ) ≤ ‖slot.center‖ := by
  rw [slot_center_norm]
  simp only [Slot.num, Nat.cast_add, Nat.cast_one]
  have index_nonneg : (0 : ℝ) ≤ (slot.1 : ℝ) := Nat.cast_nonneg _
  have radicand_nonneg :
      0 ≤ 2 * (((slot.1 : ℝ) + 1) ^ 2 - 1) := by
    nlinarith [sq_nonneg (slot.1 : ℝ)]
  have square_le :
      (slot.1 : ℝ) ^ 2 ≤
        (Real.sqrt (2 * (((slot.1 : ℝ) + 1) ^ 2 - 1))) ^ 2 := by
    rw [Real.sq_sqrt radicand_nonneg]
    nlinarith [sq_nonneg (slot.1 : ℝ)]
  exact (sq_le_sq₀ index_nonneg (Real.sqrt_nonneg _)).mp square_le

/-- The squared center norm is a quadratic polynomial in the first index. -/
private lemma slot_center_norm_sq (slot : Slot) :
    ‖slot.center‖ ^ 2 = 2 * (((slot.1 : ℝ) + 1) ^ 2 - 1) := by
  have index_nonneg : (0 : ℝ) ≤ (slot.1 : ℝ) := Nat.cast_nonneg _
  have radicand_nonneg :
      0 ≤ 2 * (((slot.1 : ℝ) + 1) ^ 2 - 1) := by
    nlinarith [sq_nonneg (slot.1 : ℝ)]
  rw [slot_center_norm]
  simpa only [Slot.num, Nat.cast_add, Nat.cast_one] using
    Real.sq_sqrt radicand_nonneg

/-- Twice the window number bounds the center norm from above. -/
private lemma slot_center_norm_upper (slot : Slot) :
    ‖slot.center‖ ≤ 2 * ((slot.1 : ℝ) + 1) := by
  have norm_sq := slot_center_norm_sq slot
  have index_nonneg : (0 : ℝ) ≤ (slot.1 : ℝ) := Nat.cast_nonneg _
  have upper_nonneg : 0 ≤ 2 * ((slot.1 : ℝ) + 1) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) upper_nonneg).mp
  nlinarith [sq_nonneg (slot.1 : ℝ)]

/-- Increasing the first index increases the radius by at least that amount. -/
private lemma slot_radial_gap (innerSlot outerSlot : Slot)
    (index_le : innerSlot.1 ≤ outerSlot.1) :
    (outerSlot.1 : ℝ) - (innerSlot.1 : ℝ) ≤
      ‖outerSlot.center‖ - ‖innerSlot.center‖ := by
  have index_le_real : (innerSlot.1 : ℝ) ≤ (outerSlot.1 : ℝ) := by
    exact_mod_cast index_le
  have inner_sq := slot_center_norm_sq innerSlot
  have outer_sq := slot_center_norm_sq outerSlot
  have inner_upper := slot_center_norm_upper innerSlot
  have difference_nonneg :
      0 ≤ (outerSlot.1 : ℝ) - (innerSlot.1 : ℝ) :=
    sub_nonneg.mpr index_le_real
  have product_nonneg :=
    mul_nonneg difference_nonneg (sub_nonneg.mpr inner_upper)
  have square_bound :
      (‖innerSlot.center‖ + ((outerSlot.1 : ℝ) - (innerSlot.1 : ℝ))) ^ 2 ≤
        ‖outerSlot.center‖ ^ 2 := by
    nlinarith [sq_nonneg ((outerSlot.1 : ℝ) - (innerSlot.1 : ℝ))]
  have shifted_nonneg :
      0 ≤ ‖innerSlot.center‖ + ((outerSlot.1 : ℝ) - (innerSlot.1 : ℝ)) :=
    add_nonneg (norm_nonneg _) difference_nonneg
  have comparison :=
    (sq_le_sq₀ shifted_nonneg (norm_nonneg outerSlot.center)).mp square_bound
  linarith

/-- The distance between centers bounds the ordered difference of their first indices. -/
private lemma slot_index_sub_le_center_dist (innerSlot outerSlot : Slot)
    (index_le : innerSlot.1 ≤ outerSlot.1) :
    (outerSlot.1 : ℝ) - (innerSlot.1 : ℝ) ≤
      ‖outerSlot.center - innerSlot.center‖ := by
  have radial_gap := slot_radial_gap innerSlot outerSlot index_le
  have triangle :=
    norm_add_le (outerSlot.center - innerSlot.center) innerSlot.center
  rw [sub_add_cancel] at triangle
  linarith

/-- Centers belonging to different first indices are separated by at least one. -/
private lemma slot_center_separated_of_index_ne (firstSlot secondSlot : Slot)
    (index_ne : firstSlot.1 ≠ secondSlot.1) :
    1 ≤ ‖firstSlot.center - secondSlot.center‖ := by
  rcases lt_or_gt_of_ne index_ne with index_lt | index_gt
  · have index_gap : (firstSlot.1 : ℝ) + 1 ≤ (secondSlot.1 : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt index_lt)
    have distance_bound :=
      slot_index_sub_le_center_dist firstSlot secondSlot (Nat.le_of_lt index_lt)
    rw [norm_sub_rev] at distance_bound
    linarith
  · have index_gap : (secondSlot.1 : ℝ) + 1 ≤ (firstSlot.1 : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt index_gt)
    have distance_bound :=
      slot_index_sub_le_center_dist secondSlot firstSlot (Nat.le_of_lt index_gt)
    linarith

/-- Bounding the first index leaves only finitely many slots. -/
private lemma slot_index_lt_finite (bound : ℕ) :
    {slot : Slot | slot.1 < bound}.Finite := by
  let inclusion :
      (Σ index : Fin bound, Fin (16 * (index.val + 2))) → Slot :=
    fun slot => ⟨slot.1.val, slot.2⟩
  apply (Set.finite_range inclusion).subset
  intro slot index_lt
  exact ⟨⟨⟨slot.1, index_lt⟩, slot.2⟩, rfl⟩

/-- Membership in a bounded ball gives an upper bound on the first index. -/
private lemma slot_index_bound_of_mem_ball
    (point : ℂ) (radius : ℝ) (slot : Slot)
    (mem_ball : ‖slot.center - point‖ ≤ radius) :
    (slot.1 : ℝ) ≤ radius + ‖point‖ := by
  calc
    (slot.1 : ℝ) ≤ ‖slot.center‖ := slot_index_le_center_norm slot
    _ = ‖(slot.center - point) + point‖ := by rw [sub_add_cancel]
    _ ≤ ‖slot.center - point‖ + ‖point‖ := norm_add_le _ _
    _ ≤ radius + ‖point‖ := by linarith

/-- The first indices of two slots in one ball differ by at most twice its radius. -/
private lemma slot_index_span_of_mem_ball
    (point : ℂ) (radius : ℝ) (innerSlot outerSlot : Slot)
    (index_le : innerSlot.1 ≤ outerSlot.1)
    (inner_mem : ‖innerSlot.center - point‖ ≤ radius)
    (outer_mem : ‖outerSlot.center - point‖ ≤ radius) :
    (outerSlot.1 : ℝ) - (innerSlot.1 : ℝ) ≤ 2 * radius := by
  have centers_close : ‖outerSlot.center - innerSlot.center‖ ≤ 2 * radius := by
    calc
      ‖outerSlot.center - innerSlot.center‖ =
          ‖(outerSlot.center - point) + (point - innerSlot.center)‖ := by
        congr 1
        abel
      _ ≤ ‖outerSlot.center - point‖ + ‖point - innerSlot.center‖ :=
        norm_add_le _ _
      _ = ‖outerSlot.center - point‖ + ‖innerSlot.center - point‖ := by
        rw [norm_sub_rev point innerSlot.center]
      _ ≤ 2 * radius := by linarith
  exact (slot_index_sub_le_center_dist innerSlot outerSlot index_le).trans centers_close

/-- Every bounded ball contains only finitely many slots, including multiplicities. -/
private lemma slot_ball_finite (point : ℂ) (radius : ℝ) :
    {slot : Slot | ‖slot.center - point‖ ≤ radius}.Finite := by
  obtain ⟨bound, bound_gt⟩ := exists_nat_gt (radius + ‖point‖)
  apply (slot_index_lt_finite bound).subset
  intro slot mem_ball
  change slot.1 < bound
  have index_le :=
    slot_index_bound_of_mem_ball point radius slot mem_ball
  exact_mod_cast (lt_of_le_of_lt index_le bound_gt)

/-- The real angular parameter of a slot. -/
private noncomputable def slotAngle (slot : Slot) : ℝ :=
  2 * Real.pi * (slot.2.val : ℝ) / (slot.len : ℝ)

/-- Every slot has strictly positive Fourier length. -/
private lemma slot_length_pos (slot : Slot) :
    0 < (slot.len : ℝ) := by
  dsimp [Slot.len]
  positivity

/-- A slot center has its usual polar representation with a real angle. -/
private lemma slot_center_polar (slot : Slot) :
    slot.center =
      (‖slot.center‖ : ℂ) *
        Complex.exp (Complex.I * (slotAngle slot : ℂ)) := by
  have exponent_eq :
      2 * Real.pi * Complex.I * (slot.2.val : ℂ) / (slot.len : ℂ) =
        Complex.I * (slotAngle slot : ℂ) := by
    dsimp [slotAngle]
    push_cast
    ring
  rw [slot_center_norm]
  exact congrArg
    (fun exponent : ℂ =>
      (Real.sqrt (2 * ((slot.num : ℝ) ^ 2 - 1)) : ℂ) *
        Complex.exp exponent)
    exponent_eq

/-- The chord between two unit complex exponentials is twice a half-angle sine. -/
private lemma exp_imaginary_chord (firstAngle secondAngle : ℝ) :
    ‖Complex.exp (Complex.I * (firstAngle : ℂ)) -
        Complex.exp (Complex.I * (secondAngle : ℂ))‖ =
      2 * |Real.sin ((firstAngle - secondAngle) / 2)| := by
  have exponent_sum :
      Complex.I * (secondAngle : ℂ) +
          Complex.I * ((firstAngle - secondAngle : ℝ) : ℂ) =
        Complex.I * (firstAngle : ℂ) := by
    push_cast
    ring
  have factorization :
      Complex.exp (Complex.I * (firstAngle : ℂ)) -
          Complex.exp (Complex.I * (secondAngle : ℂ)) =
        Complex.exp (Complex.I * (secondAngle : ℂ)) *
          (Complex.exp
            (Complex.I * ((firstAngle - secondAngle : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, exponent_sum]
  rw [factorization, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  norm_num [Real.norm_eq_abs, abs_mul]

/-- Jordan's inequality gives a linear lower bound for chords of angle at most pi. -/
private lemma exp_imaginary_chord_lower (firstAngle secondAngle : ℝ)
    (angle_bound : |firstAngle - secondAngle| ≤ Real.pi) :
    2 / Real.pi * |firstAngle - secondAngle| ≤
      ‖Complex.exp (Complex.I * (firstAngle : ℂ)) -
        Complex.exp (Complex.I * (secondAngle : ℂ))‖ := by
  rw [exp_imaginary_chord]
  have half_bound :
      |(firstAngle - secondAngle) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have sine_bound := Real.mul_abs_le_abs_sin half_bound
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at sine_bound
  nlinarith

/-- On one ring, angular differences are proportional to label differences. -/
private lemma slot_angle_sub (firstSlot secondSlot : Slot)
    (index_eq : firstSlot.1 = secondSlot.1) :
    slotAngle firstSlot - slotAngle secondSlot =
      2 * Real.pi / (firstSlot.len : ℝ) *
        ((firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)) := by
  have length_eq : secondSlot.len = firstSlot.len := by
    simp only [Slot.len, index_eq]
  simp only [slotAngle, length_eq]
  ring

/-- The absolute angular difference on one ring has a positive proportionality factor. -/
private lemma slot_angle_abs_sub (firstSlot secondSlot : Slot)
    (index_eq : firstSlot.1 = secondSlot.1) :
    |slotAngle firstSlot - slotAngle secondSlot| =
      2 * Real.pi / (firstSlot.len : ℝ) *
        |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| := by
  have coefficient_nonneg :
      0 ≤ 2 * Real.pi / (firstSlot.len : ℝ) :=
    div_nonneg (by positivity) (slot_length_pos firstSlot).le
  rw [slot_angle_sub firstSlot secondSlot index_eq, abs_mul,
    abs_of_nonneg coefficient_nonneg]

/-- Labels at most half a Fourier length apart have angular difference at most pi. -/
private lemma slot_angle_sub_le_pi (firstSlot secondSlot : Slot)
    (index_eq : firstSlot.1 = secondSlot.1)
    (label_close :
      2 * |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤
        (firstSlot.len : ℝ)) :
    |slotAngle firstSlot - slotAngle secondSlot| ≤ Real.pi := by
  rw [slot_angle_abs_sub firstSlot secondSlot index_eq,
    div_mul_eq_mul_div, div_le_iff₀ (slot_length_pos firstSlot)]
  have scaled := mul_le_mul_of_nonneg_left label_close Real.pi_pos.le
  nlinarith

/-- For slots on one ring, the center distance is the radius times a unit-circle chord. -/
private lemma slot_center_dist_same_index (firstSlot secondSlot : Slot)
    (index_eq : firstSlot.1 = secondSlot.1) :
    ‖firstSlot.center - secondSlot.center‖ =
      ‖firstSlot.center‖ *
        ‖Complex.exp (Complex.I * (slotAngle firstSlot : ℂ)) -
          Complex.exp (Complex.I * (slotAngle secondSlot : ℂ))‖ := by
  have radii_eq : ‖secondSlot.center‖ = ‖firstSlot.center‖ := by
    simp only [slot_center_norm, Slot.num, index_eq]
  have center_difference :
      firstSlot.center - secondSlot.center =
        (‖firstSlot.center‖ : ℂ) *
          (Complex.exp (Complex.I * (slotAngle firstSlot : ℂ)) -
            Complex.exp (Complex.I * (slotAngle secondSlot : ℂ))) := by
    calc
      firstSlot.center - secondSlot.center =
          (‖firstSlot.center‖ : ℂ) *
              Complex.exp (Complex.I * (slotAngle firstSlot : ℂ)) -
            (‖secondSlot.center‖ : ℂ) *
              Complex.exp (Complex.I * (slotAngle secondSlot : ℂ)) :=
        congrArg₂ (fun first second : ℂ => first - second)
          (slot_center_polar firstSlot) (slot_center_polar secondSlot)
      _ = _ := by rw [radii_eq, mul_sub]
  rw [center_difference, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg firstSlot.center)]

/-- A chord on a half-ring controls the corresponding label difference. -/
private lemma slot_chord_lower_same_index (firstSlot secondSlot : Slot)
    (index_eq : firstSlot.1 = secondSlot.1)
    (label_close :
      2 * |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤
        (firstSlot.len : ℝ)) :
    ‖firstSlot.center‖ *
        (4 * |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| /
          (firstSlot.len : ℝ)) ≤
      ‖firstSlot.center - secondSlot.center‖ := by
  have angle_bound := slot_angle_sub_le_pi firstSlot secondSlot index_eq label_close
  have chord_bound :=
    exp_imaginary_chord_lower (slotAngle firstSlot) (slotAngle secondSlot) angle_bound
  rw [slot_angle_abs_sub firstSlot secondSlot index_eq] at chord_bound
  have coefficient_identity :
      2 / Real.pi *
          (2 * Real.pi / (firstSlot.len : ℝ) *
            |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)|) =
        4 * |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| /
          (firstSlot.len : ℝ) := by
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt (slot_length_pos firstSlot)] <;> ring
  rw [coefficient_identity] at chord_bound
  rw [slot_center_dist_same_index firstSlot secondSlot index_eq]
  exact mul_le_mul_of_nonneg_left chord_bound (norm_nonneg _)

/-- Away from the zero-radius ring, the Fourier length is at most 48 times the radius. -/
private lemma slot_length_le_center_norm (slot : Slot)
    (index_pos : 1 ≤ slot.1) :
    (slot.len : ℝ) ≤ 48 * ‖slot.center‖ := by
  have index_ge_one : (1 : ℝ) ≤ (slot.1 : ℝ) := by
    exact_mod_cast index_pos
  have index_bound := slot_index_le_center_norm slot
  have length_eq : (slot.len : ℝ) = 16 * ((slot.1 : ℝ) + 2) := by
    simp only [Slot.len, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [length_eq]
  linarith

/-- On a positive-radius half-ring, label distance is at most 12 times center distance. -/
private lemma slot_label_sub_le_center_dist (firstSlot secondSlot : Slot)
    (index_eq : firstSlot.1 = secondSlot.1)
    (index_pos : 1 ≤ firstSlot.1)
    (label_close :
      2 * |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤
        (firstSlot.len : ℝ)) :
    |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤
      12 * ‖firstSlot.center - secondSlot.center‖ := by
  have index_ge_one : (1 : ℝ) ≤ (firstSlot.1 : ℝ) := by
    exact_mod_cast index_pos
  have center_pos : 0 < ‖firstSlot.center‖ := by
    have index_bound := slot_index_le_center_norm firstSlot
    linarith
  have chord_bound :=
    slot_chord_lower_same_index firstSlot secondSlot index_eq label_close
  have scaled_lower :
      ‖firstSlot.center‖ *
          (4 * |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)|) ≤
        ‖firstSlot.center - secondSlot.center‖ * (firstSlot.len : ℝ) := by
    apply (div_le_iff₀ (slot_length_pos firstSlot)).mp
    simpa only [mul_div_assoc] using chord_bound
  have length_bound := slot_length_le_center_norm firstSlot index_pos
  have scaled_upper :=
    mul_le_mul_of_nonneg_left length_bound
      (norm_nonneg (firstSlot.center - secondSlot.center))
  by_contra failure
  have positive_product :
      0 < ‖firstSlot.center‖ *
        (|(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| -
          12 * ‖firstSlot.center - secondSlot.center‖) :=
    mul_pos center_pos (sub_pos.mpr (lt_of_not_ge failure))
  nlinarith

/-- Two centers in one ball are at distance at most twice its radius. -/
private lemma slot_center_dist_of_mem_ball
    (point : ℂ) (radius : ℝ) (firstSlot secondSlot : Slot)
    (first_mem : ‖firstSlot.center - point‖ ≤ radius)
    (second_mem : ‖secondSlot.center - point‖ ≤ radius) :
    ‖firstSlot.center - secondSlot.center‖ ≤ 2 * radius := by
  calc
    ‖firstSlot.center - secondSlot.center‖ =
        ‖(firstSlot.center - point) - (secondSlot.center - point)‖ := by
      congr 1
      abel
    _ ≤ ‖firstSlot.center - point‖ + ‖secondSlot.center - point‖ :=
      norm_sub_le _ _
    _ ≤ 2 * radius := by linarith

/-- Labels in one half-ring and one ball have diameter at most 24 times the ball radius. -/
private lemma slot_label_span_of_mem_ball
    (point : ℂ) (radius : ℝ) (firstSlot secondSlot : Slot)
    (index_eq : firstSlot.1 = secondSlot.1)
    (index_pos : 1 ≤ firstSlot.1)
    (label_close :
      2 * |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤
        (firstSlot.len : ℝ))
    (first_mem : ‖firstSlot.center - point‖ ≤ radius)
    (second_mem : ‖secondSlot.center - point‖ ≤ radius) :
    |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤ 24 * radius := by
  have label_bound :=
    slot_label_sub_le_center_dist firstSlot secondSlot index_eq index_pos label_close
  have center_bound :=
    slot_center_dist_of_mem_ball point radius firstSlot secondSlot first_mem second_mem
  linarith

/-- A predicate and its complement partition the cardinality of a finite set. -/
private lemma finset_card_split
    {Element : Type*} [DecidableEq Element]
    (elements : Finset Element) (predicate : Element → Prop)
    [DecidablePred predicate] :
    elements.card =
      (elements.filter predicate).card +
        (elements.filter (fun element => ¬ predicate element)).card := by
  have partition :
      elements = elements.filter predicate ∪
        elements.filter (fun element => ¬ predicate element) := by
    ext element
    by_cases holds : predicate element <;> simp [holds]
  have disjoint :
      Disjoint (elements.filter predicate)
        (elements.filter (fun element => ¬ predicate element)) := by
    apply Finset.disjoint_left.mpr
    intro element first_mem second_mem
    exact (Finset.mem_filter.mp second_mem).2 (Finset.mem_filter.mp first_mem).2
  calc
    elements.card =
        (elements.filter predicate ∪
          elements.filter (fun element => ¬ predicate element)).card :=
      congrArg Finset.card partition
    _ = _ := Finset.card_union_of_disjoint disjoint

/-- A finite set of natural numbers has cardinality at most its diameter plus one. -/
private lemma finset_nat_card_le_of_span
    (indices : Finset ℕ) (width : ℝ) (width_nonneg : 0 ≤ width)
    (span : ∀ first ∈ indices, ∀ second ∈ indices, first ≤ second →
      (second : ℝ) - (first : ℝ) ≤ width) :
    (indices.card : ℝ) ≤ width + 1 := by
  by_cases empty : indices = ∅
  · simp only [empty, Finset.card_empty, Nat.cast_zero]
    linarith
  have nonempty : indices.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  let first := indices.min' nonempty
  let last := indices.max' nonempty
  have first_mem : first ∈ indices := Finset.min'_mem indices nonempty
  have last_mem : last ∈ indices := Finset.max'_mem indices nonempty
  have first_le_last : first ≤ last := Finset.min'_le indices last last_mem
  have subset_interval : indices ⊆ Finset.Icc first last := by
    intro index index_mem
    exact Finset.mem_Icc.mpr
      ⟨Finset.min'_le indices index index_mem,
        Finset.le_max' indices index index_mem⟩
  have card_bound : indices.card ≤ last + 1 - first := by
    calc
      indices.card ≤ (Finset.Icc first last).card :=
        Finset.card_le_card subset_interval
      _ = last + 1 - first := by simp
  have additive_bound : indices.card + first ≤ last + 1 := by omega
  have real_bound :
      (indices.card : ℝ) + (first : ℝ) ≤ (last : ℝ) + 1 := by
    exact_mod_cast additive_bound
  have diameter_bound := span first first_mem last last_mem first_le_last
  linarith

/-- Injective natural labels turn a label-diameter estimate into a cardinality estimate. -/
private lemma finset_card_le_of_label_span
    {Element : Type*} [DecidableEq Element]
    (elements : Finset Element) (label : Element → ℕ)
    (label_injective :
      ∀ first ∈ elements, ∀ second ∈ elements,
        label first = label second → first = second)
    (width : ℝ) (width_nonneg : 0 ≤ width)
    (span : ∀ first ∈ elements, ∀ second ∈ elements,
      |(label first : ℝ) - (label second : ℝ)| ≤ width) :
    (elements.card : ℝ) ≤ width + 1 := by
  classical
  have image_card : (elements.image label).card = elements.card :=
    Finset.card_image_iff.mpr label_injective
  rw [← image_card]
  apply finset_nat_card_le_of_span (elements.image label) width width_nonneg
  intro first first_mem second second_mem ordered
  obtain ⟨firstElement, firstElement_mem, rfl⟩ := Finset.mem_image.mp first_mem
  obtain ⟨secondElement, secondElement_mem, rfl⟩ := Finset.mem_image.mp second_mem
  have label_bound := span firstElement firstElement_mem secondElement secondElement_mem
  linarith [(abs_le.mp label_bound).1]

/-- Uniform bounds on fibers give a product bound for the total cardinality. -/
private lemma finset_card_le_mul_of_fibers
    {Element Key : Type*} [DecidableEq Element] [DecidableEq Key]
    (keys : Finset Key) (elements : Finset Element) (key : Element → Key)
    (bound : ℝ) (bound_nonneg : 0 ≤ bound)
    (maps_to : ∀ element ∈ elements, key element ∈ keys)
    (fiber_bound : ∀ current ∈ keys,
      ((elements.filter (fun element => key element = current)).card : ℝ) ≤ bound) :
    (elements.card : ℝ) ≤ (keys.card : ℝ) * bound := by
  classical
  induction keys using Finset.induction_on generalizing elements with
  | empty =>
      have empty_elements : elements = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro element member
        simpa using maps_to element member
      simp [empty_elements]
  | @insert current keys current_not_mem induction_hyp =>
      let rest := elements.filter (fun element => key element ≠ current)
      have rest_map : ∀ element ∈ rest, key element ∈ keys := by
        intro element member
        have parts := Finset.mem_filter.mp member
        exact (Finset.mem_insert.mp (maps_to element parts.1)).resolve_left parts.2
      have rest_bound : ∀ other ∈ keys,
          ((rest.filter (fun element => key element = other)).card : ℝ) ≤ bound := by
        intro other other_mem
        have subset_fiber :
            rest.filter (fun element => key element = other) ⊆
              elements.filter (fun element => key element = other) := by
          intro element member
          have parts := Finset.mem_filter.mp member
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp parts.1).1, parts.2⟩
        exact le_trans (by exact_mod_cast Finset.card_le_card subset_fiber)
          (fiber_bound other (Finset.mem_insert.mpr (Or.inr other_mem)))
      have remaining := induction_hyp rest rest_map rest_bound
      have current_bound := fiber_bound current (Finset.mem_insert_self _ _)
      have partition :
          (elements.card : ℝ) =
            ((elements.filter (fun element => key element = current)).card : ℝ) +
              (rest.card : ℝ) := by
        exact_mod_cast finset_card_split elements (fun element => key element = current)
      rw [partition, Finset.card_insert_of_notMem current_not_mem,
        Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Both natural coordinates together determine a slot. -/
private lemma slot_eq_of_coordinates (firstSlot secondSlot : Slot)
    (index_eq : firstSlot.1 = secondSlot.1)
    (label_eq : firstSlot.2.val = secondSlot.2.val) :
    firstSlot = secondSlot := by
  rcases firstSlot with ⟨firstIndex, firstLabel⟩
  rcases secondSlot with ⟨secondIndex, secondLabel⟩
  dsimp only at index_eq label_eq
  subst secondIndex
  have labels_eq : firstLabel = secondLabel := Fin.ext label_eq
  cases labels_eq
  rfl

/-- Labels in the same one of two consecutive half-rings are at most a half-length apart. -/
private lemma slot_same_half_label_close (firstSlot secondSlot : Slot)
    (index_eq : firstSlot.1 = secondSlot.1)
    (same_half :
      firstSlot.2.val < 8 * (firstSlot.1 + 2) ↔
        secondSlot.2.val < 8 * (secondSlot.1 + 2)) :
    2 * |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤
      (firstSlot.len : ℝ) := by
  have first_lt := firstSlot.2.isLt
  have second_lt := secondSlot.2.isLt
  have label_nat_bound :
      firstSlot.2.val ≤ secondSlot.2.val + 8 * (firstSlot.1 + 2) ∧
        secondSlot.2.val ≤ firstSlot.2.val + 8 * (firstSlot.1 + 2) := by
    by_cases first_half : firstSlot.2.val < 8 * (firstSlot.1 + 2)
    · have second_half := same_half.mp first_half
      omega
    · have second_half :
          ¬ secondSlot.2.val < 8 * (secondSlot.1 + 2) :=
        fun second_half => first_half (same_half.mpr second_half)
      omega
  have first_le :
      (firstSlot.2.val : ℝ) ≤
        (secondSlot.2.val : ℝ) + 8 * ((firstSlot.1 : ℝ) + 2) := by
    exact_mod_cast label_nat_bound.1
  have second_le :
      (secondSlot.2.val : ℝ) ≤
        (firstSlot.2.val : ℝ) + 8 * ((firstSlot.1 : ℝ) + 2) := by
    exact_mod_cast label_nat_bound.2
  have length_eq :
      (firstSlot.len : ℝ) = 16 * ((firstSlot.1 : ℝ) + 2) := by
    simp only [Slot.len, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have absolute_bound :
      |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤
        8 * ((firstSlot.1 : ℝ) + 2) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [length_eq]
  linarith

/-- One half-ring has at most its label diameter plus one slots. -/
private lemma slot_half_card_bound
    (slots : Finset Slot) (radius : ℝ) (radius_nonneg : 0 ≤ radius)
    (same_index :
      ∀ first ∈ slots, ∀ second ∈ slots, first.1 = second.1)
    (same_half :
      ∀ first ∈ slots, ∀ second ∈ slots,
        first.2.val < 8 * (first.1 + 2) ↔
          second.2.val < 8 * (second.1 + 2))
    (angular_span :
      ∀ first ∈ slots, ∀ second ∈ slots,
        2 * |(first.2.val : ℝ) - (second.2.val : ℝ)| ≤ (first.len : ℝ) →
          |(first.2.val : ℝ) - (second.2.val : ℝ)| ≤ 24 * radius) :
    (slots.card : ℝ) ≤ 24 * radius + 1 := by
  refine finset_card_le_of_label_span slots (fun slot => slot.2.val)
    ?_ (24 * radius) (by positivity) ?_
  · intro first first_mem second second_mem label_eq
    exact slot_eq_of_coordinates first second
      (same_index first first_mem second second_mem) label_eq
  · intro first first_mem second second_mem
    exact angular_span first first_mem second second_mem
      (slot_same_half_label_close first second
        (same_index first first_mem second second_mem)
        (same_half first first_mem second second_mem))

/-- Splitting a ring into its two halves bounds its cardinality by twice a half-ring bound. -/
private lemma slot_ring_card_le_of_angular_span
    (slots : Finset Slot) (radius : ℝ) (radius_nonneg : 0 ≤ radius)
    (same_index :
      ∀ first ∈ slots, ∀ second ∈ slots, first.1 = second.1)
    (angular_span :
      ∀ first ∈ slots, ∀ second ∈ slots,
        2 * |(first.2.val : ℝ) - (second.2.val : ℝ)| ≤ (first.len : ℝ) →
          |(first.2.val : ℝ) - (second.2.val : ℝ)| ≤ 24 * radius) :
    (slots.card : ℝ) ≤ 48 * radius + 2 := by
  classical
  have side_bound (side : Prop) :
      ((slots.filter (fun slot =>
        (slot.2.val < 8 * (slot.1 + 2) ↔ side))).card : ℝ) ≤
          24 * radius + 1 := by
    apply slot_half_card_bound _ radius radius_nonneg
    · intro first first_mem second second_mem
      exact same_index first (Finset.mem_filter.mp first_mem).1
        second (Finset.mem_filter.mp second_mem).1
    · intro first first_mem second second_mem
      exact (Finset.mem_filter.mp first_mem).2.trans
        (Finset.mem_filter.mp second_mem).2.symm
    · intro first first_mem second second_mem label_close
      exact angular_span first (Finset.mem_filter.mp first_mem).1
        second (Finset.mem_filter.mp second_mem).1 label_close
  have lower_bound := side_bound True
  have upper_bound := side_bound False
  simp only [iff_true] at lower_bound
  simp only [iff_false] at upper_bound
  have partition := finset_card_split slots
    (fun slot => slot.2.val < 8 * (slot.1 + 2))
  have partition_real :
      (slots.card : ℝ) =
        ((slots.filter (fun slot => slot.2.val < 8 * (slot.1 + 2))).card : ℝ) +
          ((slots.filter (fun slot => ¬ slot.2.val < 8 * (slot.1 + 2))).card : ℝ) := by
    exact_mod_cast partition
  linarith

/-- The zero-radius ring has only its original 32 labels. -/
private lemma slot_zero_ring_card_bound
    (slots : Finset Slot)
    (index_zero : ∀ slot ∈ slots, slot.1 = 0) :
    slots.card ≤ 32 := by
  classical
  have label_injective :
      Set.InjOn (fun slot : Slot => slot.2.val) (↑slots : Set Slot) := by
    intro first first_mem second second_mem label_eq
    exact slot_eq_of_coordinates first second
      ((index_zero first first_mem).trans (index_zero second second_mem).symm)
      label_eq
  have image_card :
      (slots.image (fun slot => slot.2.val)).card = slots.card :=
    Finset.card_image_iff.mpr label_injective
  have labels_bound :
      slots.image (fun slot => slot.2.val) ⊆ Finset.range 32 := by
    intro label label_mem
    obtain ⟨slot, slot_mem, rfl⟩ := Finset.mem_image.mp label_mem
    apply Finset.mem_range.mpr
    have label_lt := slot.2.isLt
    simpa [index_zero slot slot_mem] using label_lt
  calc
    slots.card = (slots.image (fun slot => slot.2.val)).card := image_card.symm
    _ ≤ (Finset.range 32).card := Finset.card_le_card labels_bound
    _ = 32 := Finset.card_range _

/-- Each ring has a uniform linear bound, allowing separately for the zero-radius ring. -/
private lemma slot_ring_card_bound
    (slots : Finset Slot) (index : ℕ)
    (radius : ℝ) (radius_nonneg : 0 ≤ radius)
    (same_index : ∀ slot ∈ slots, slot.1 = index)
    (angular_span :
      ∀ first ∈ slots, ∀ second ∈ slots,
        1 ≤ first.1 →
          2 * |(first.2.val : ℝ) - (second.2.val : ℝ)| ≤ (first.len : ℝ) →
            |(first.2.val : ℝ) - (second.2.val : ℝ)| ≤ 24 * radius) :
    (slots.card : ℝ) ≤ 48 * radius + 32 := by
  by_cases index_zero : index = 0
  · have zero_count := slot_zero_ring_card_bound slots
      (fun slot slot_mem => (same_index slot slot_mem).trans index_zero)
    have zero_count_real : (slots.card : ℝ) ≤ 32 := by
      exact_mod_cast zero_count
    linarith
  · have positive_count : (slots.card : ℝ) ≤ 48 * radius + 2 := by
      apply slot_ring_card_le_of_angular_span slots radius radius_nonneg
      · intro first first_mem second second_mem
        exact (same_index first first_mem).trans (same_index second second_mem).symm
      · intro first first_mem second second_mem label_close
        have first_index := same_index first first_mem
        have first_pos : 1 ≤ first.1 := by omega
        exact angular_span first first_mem second second_mem first_pos label_close
    linarith

/-- Radial and half-ring label diameter bounds imply a quadratic count of a finite slot set. -/
private lemma slot_ncard_le_of_coordinate_spans
    (slots : Set Slot) (finite_slots : slots.Finite)
    (radius : ℝ) (radius_nonneg : 0 ≤ radius)
    (radial_span :
      ∀ firstSlot ∈ slots, ∀ secondSlot ∈ slots,
        firstSlot.1 ≤ secondSlot.1 →
          (secondSlot.1 : ℝ) - (firstSlot.1 : ℝ) ≤ 2 * radius)
    (angular_span :
      ∀ firstSlot ∈ slots, ∀ secondSlot ∈ slots,
        firstSlot.1 = secondSlot.1 → 1 ≤ firstSlot.1 →
          2 * |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤
              (firstSlot.len : ℝ) →
            |(firstSlot.2.val : ℝ) - (secondSlot.2.val : ℝ)| ≤ 24 * radius) :
    (slots.ncard : ℝ) ≤ 128 * (1 + radius) ^ 2 := by
  classical
  let elements : Finset Slot := finite_slots.toFinset
  let indices : Finset ℕ := elements.image (fun slot => slot.1)
  have index_count : (indices.card : ℝ) ≤ 2 * radius + 1 := by
    apply finset_nat_card_le_of_span indices (2 * radius) (by positivity)
    intro first first_mem second second_mem ordered
    obtain ⟨firstSlot, firstSlot_mem, rfl⟩ := Finset.mem_image.mp first_mem
    obtain ⟨secondSlot, secondSlot_mem, rfl⟩ := Finset.mem_image.mp second_mem
    exact radial_span firstSlot (by simpa [elements] using firstSlot_mem)
      secondSlot (by simpa [elements] using secondSlot_mem) ordered
  have fiber_count : ∀ index ∈ indices,
      ((elements.filter (fun slot => slot.1 = index)).card : ℝ) ≤
        48 * radius + 32 := by
    intro index index_mem
    apply slot_ring_card_bound _ index radius radius_nonneg
    · intro slot slot_mem
      exact (Finset.mem_filter.mp slot_mem).2
    · intro first first_mem second second_mem index_pos label_close
      have first_parts := Finset.mem_filter.mp first_mem
      have second_parts := Finset.mem_filter.mp second_mem
      exact angular_span first (by simpa [elements] using first_parts.1)
        second (by simpa [elements] using second_parts.1)
        (first_parts.2.trans second_parts.2.symm) index_pos label_close
  have total_bound := finset_card_le_mul_of_fibers indices elements
    (fun slot => slot.1) (48 * radius + 32) (by positivity)
    (fun slot slot_mem => Finset.mem_image_of_mem _ slot_mem) fiber_count
  have multiplied := mul_le_mul_of_nonneg_right index_count
    (show 0 ≤ 48 * radius + 32 by positivity)
  have card_eq : elements.card = slots.ncard :=
    (Set.ncard_eq_toFinset_card slots finite_slots).symm
  rw [card_eq] at total_bound
  nlinarith [sq_nonneg radius]

/-- The uniform quadratic estimate follows from the radial and angular diameter bounds. -/
private lemma slot_ball_ncard_bound :
    ∃ constant : ℝ, 0 < constant ∧
      ∀ (point : ℂ) (radius : ℝ), 0 ≤ radius →
        ({slot : Slot | ‖slot.center - point‖ ≤ radius}.ncard : ℝ) ≤
          constant * (1 + radius) ^ 2 := by
  refine ⟨128, by norm_num, ?_⟩
  intro point radius radius_nonneg
  apply slot_ncard_le_of_coordinate_spans
    {slot : Slot | ‖slot.center - point‖ ≤ radius}
    (slot_ball_finite point radius) radius radius_nonneg
  · intro firstSlot first_mem secondSlot second_mem index_le
    exact slot_index_span_of_mem_ball point radius firstSlot secondSlot
      index_le first_mem second_mem
  · intro firstSlot first_mem secondSlot second_mem index_eq index_pos label_close
    exact slot_label_span_of_mem_ball point radius firstSlot secondSlot
      index_eq index_pos label_close first_mem second_mem

/-- `#{x ∈ Λ_∞ : |x - y| ≤ r} ≤ C (1 + r)²` for all `y ∈ ℝ²` and `r ≥ 0`. -/
theorem slot_count : ∃ C : ℝ, 0 < C ∧ ∀ (y : ℂ) (r : ℝ), 0 ≤ r →
    {x : Slot | ‖x.center - y‖ ≤ r}.Finite ∧
      ({x : Slot | ‖x.center - y‖ ≤ r}.ncard : ℝ) ≤ C * (1 + r) ^ 2 := by
  obtain ⟨constant, constant_pos, cardinality_bound⟩ := slot_ball_ncard_bound
  refine ⟨constant, constant_pos, ?_⟩
  intro y r radius_nonneg
  exact ⟨slot_ball_finite y r, cardinality_bound y r radius_nonneg⟩

end LaughlinFQHE.Plane
