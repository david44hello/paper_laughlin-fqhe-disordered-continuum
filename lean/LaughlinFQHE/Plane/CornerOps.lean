/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CohRules
public import LaughlinFQHE.Plane.CornerGeometry

/-!
# Toeplitz operators and corner commutators as operators on `H_LLL`

`[Π f Π, Π g Π] k_z = T_{f - f(z)} T_{g - g(z)} k_z - T_{g - g(z)} T_{f - f(z)} k_z` is small unless both
symbols change near `z`. So for a corner pair the commutator is trace class and rapidly localized at
the origin (Lemma 4.1).
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- Symbols of absolute value at most one. -/
structure IsUnitSymbol (f : ℂ → ℝ) : Prop where
  measurable : Measurable f
  le_one : ∀ z, |f z| ≤ 1

lemma IsUnitSymbol.tame {f : ℂ → ℝ} (h : IsUnitSymbol f) : Tame f where
  measurable := h.measurable
  growth u w := by
    have h1 := abs_sub (f u) (f w)
    have h2 := h.le_one u
    have h3 := h.le_one w
    have h4 := norm_nonneg (u - w)
    linarith

/-- The product of a bounded symbol with a square integrable function. -/
lemma IsUnitSymbol.memLp {f : ℂ → ℝ} (h : IsUnitSymbol f) {u : ℂ → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun w => (f w : ℂ) * u w) 2 volume := by
  refine hu.of_le ((Complex.measurable_ofReal.comp h.measurable).aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (.of_forall fun w => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.le_one w)

lemma braket_self_re (u : ℂ → ℂ) : (braket u u).re = ∫ w, ‖u w‖ ^ 2 := by
  have h1 : ∀ w, conj (u w) * u w = ((‖u w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  unfold braket
  simp only [h1]
  rw [integral_complex_ofReal, Complex.ofReal_re]

lemma _root_.MeasureTheory.MemLp.integrable_sq_norm {u : ℂ → ℂ} (hu : MemLp u 2 volume) :
    Integrable fun w => ‖u w‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

lemma braket_sub_right {u v w : ℂ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hw : MemLp w 2 volume) : braket u (fun x => v x - w x) = braket u v - braket u w := by
  have h1 := integral_sub (integrable_conj_mul hu hv) (integrable_conj_mul hu hw)
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h1
  simp only [Pi.sub_apply]
  ring

lemma braket_sub_left {u v w : ℂ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hw : MemLp w 2 volume) : braket (fun x => u x - v x) w = braket u w - braket v w := by
  rw [← conj_braket, braket_sub_right hw hu hv, map_sub, conj_braket, conj_braket]

/-- `Π` is linear on square integrable functions. -/
lemma bergProj_add_smul {v w : ℂ → ℂ} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) (c : ℂ) :
    bergProj (fun x => v x + c * w x) = fun x => bergProj v x + c * bergProj w x := by
  funext y
  have hk := (isLLL_coherentState y).2
  have h1 : braket (coherentState y) (fun x => v x + c * w x) =
      braket (coherentState y) v + c * braket (coherentState y) w := by
    have h2 := integral_add (integrable_conj_mul hk hv) ((integrable_conj_mul hk hw).const_mul c)
    rw [integral_const_mul] at h2
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h2
    simp only [Pi.add_apply]
    ring
  rw [bergProj_eq_braket, bergProj_eq_braket, bergProj_eq_braket, h1]
  ring

lemma isLLL_sub {u v : ℂ → ℂ} (hu : IsLLL u) (hv : IsLLL v) : IsLLL fun x => u x - v x := by
  simpa using isLLL_sub_sum hu (χ := fun _ => v) (fun _ => hv) {0} fun _ => 1

/-- `Π` does not increase the norm. -/
lemma braket_bergProj_le {v : ℂ → ℂ} (hv : MemLp v 2 volume) :
    (braket (bergProj v) (bergProj v)).re ≤ (braket v v).re := by
  have hl := isLLL_bergProj hv
  have h1 : braket (bergProj v) (bergProj v) = braket (bergProj v) v := braket_bergProj hl hv
  have h2 : braket v (bergProj v) = braket (bergProj v) (bergProj v) := by
    rw [h1, ← conj_braket, ← h1, conj_braket]
  have hd : MemLp (fun w => v w - bergProj v w) 2 volume := hv.sub hl.2
  have h3 : (0 : ℝ) ≤ (braket (fun w => v w - bergProj v w) fun w => v w - bergProj v w).re := by
    rw [braket_self_re]
    exact integral_nonneg fun w => by positivity
  have h4 : braket (fun w => v w - bergProj v w) (fun w => v w - bergProj v w) =
      braket v v - braket v (bergProj v) - (braket (bergProj v) v -
        braket (bergProj v) (bergProj v)) := by
    rw [braket_sub_left hv hl.2 hd, braket_sub_right hv hv hl.2, braket_sub_right hl.2 hv hl.2]
  rw [h4, h2, ← h1, sub_self, sub_zero, Complex.sub_re] at h3
  linarith

/-- Toeplitz operators with symbols of absolute value at most one are contractions of `H_LLL`. -/
theorem isLLLOp_toeplitz {f : ℂ → ℝ} (h : IsUnitSymbol f) : IsLLLOp (toeplitz f) (toeplitz f) 1 := by
  have hadj : ∀ u v, IsLLL u → IsLLL v → braket u (toeplitz f v) = braket (toeplitz f u) v :=
    fun u v hu hv => by
      have h1 : braket u (toeplitz f v) = braket u fun w => (f w : ℂ) * v w :=
        braket_bergProj hu (h.memLp hv.2)
      have h2 : braket v (toeplitz f u) = braket v fun w => (f w : ℂ) * u w :=
        braket_bergProj hv (h.memLp hu.2)
      rw [h1, ← conj_braket v, h2, conj_braket]
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [map_mul, Complex.conj_ofReal]
      ring
  have hbd : ∀ u, IsLLL u → (braket (toeplitz f u) (toeplitz f u)).re ≤
      1 ^ 2 * (braket u u).re := fun u hu => by
    refine (braket_bergProj_le (h.memLp hu.2)).trans ?_
    rw [one_pow, one_mul, braket_self_re, braket_self_re]
    refine integral_mono (h.memLp hu.2).integrable_sq_norm hu.2.integrable_sq_norm fun w => ?_
    simp only [norm_mul, Complex.norm_real]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (h.le_one w)) 2
  exact ⟨fun u hu => isLLL_bergProj (h.memLp hu.2), fun u hu => isLLL_bergProj (h.memLp hu.2), hadj,
    zero_le_one, hbd, hbd⟩

/-- The shifted symbol times a function of `H_LLL`. -/
lemma IsUnitSymbol.memLp_shift {f : ℂ → ℝ} (h : IsUnitSymbol f) {u : ℂ → ℂ} (hu : MemLp u 2 volume) (z : ℂ) :
    MemLp (fun w => ((f w - f z : ℝ) : ℂ) * u w) 2 volume := by
  have h1 := (h.memLp hu).sub (hu.const_mul (f z : ℂ))
  refine h1.congr_norm ?_ ?_ |> fun h2 => h2
  · exact (Complex.measurable_ofReal.comp
      (h.measurable.sub measurable_const)).aestronglyMeasurable.mul hu.aestronglyMeasurable
  · refine .of_forall fun w => ?_
    simp only [Pi.sub_apply]
    push_cast
    rw [sub_mul]

/-- `Π (f u) = f(z) u + Π ((f - f(z)) u)` on `H_LLL`. -/
lemma toeplitz_split {f : ℂ → ℝ} (h : IsUnitSymbol f) {u : ℂ → ℂ} (hu : IsLLL u) (z : ℂ) :
    toeplitz f u = fun w => toeplitz (fun v => f v - f z) u w + (f z : ℂ) * u w := by
  have h1 := bergProj_add_smul (h.memLp_shift hu.2 z) hu.2 (f z : ℂ)
  rw [bergProj_self hu] at h1
  unfold toeplitz
  rw [← h1]
  refine congrArg _ (funext fun w => ?_)
  push_cast
  ring

/-- Toeplitz operators are linear. -/
lemma toeplitz_add_smul {f : ℂ → ℝ} (h : IsUnitSymbol f) {u v : ℂ → ℂ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (c : ℂ) :
    toeplitz f (fun x => u x + c * v x) = fun x => toeplitz f u x + c * toeplitz f v x := by
  have h1 := bergProj_add_smul (h.memLp hu) (h.memLp hv) c
  unfold toeplitz
  rw [← h1]
  exact congrArg _ (funext fun w => by ring)

/-- The corner commutator of two symbols, on `u ∈ H_LLL`. -/
noncomputable def commOp (f g : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  toeplitz f (toeplitz g u) z - toeplitz g (toeplitz f u) z

lemma cornerOp_eq : cornerOp = commOp (cutRe 0) (cutIm 0) := rfl

/-- `[Π f Π, Π g Π]` does not change if constants are subtracted from the symbols. -/
lemma commOp_shift {f g : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) {u : ℂ → ℂ} (hu : IsLLL u) (z : ℂ) :
    commOp f g u = fun w =>
      toeplitz (fun v => f v - f z) (toeplitz (fun v => g v - g z) u) w -
        toeplitz (fun v => g v - g z) (toeplitz (fun v => f v - f z) u) w := by
  have hf1 : IsLLL (toeplitz (fun v => f v - f z) u) := isLLL_bergProj (hf.memLp_shift hu.2 z)
  have hg1 : IsLLL (toeplitz (fun v => g v - g z) u) := isLLL_bergProj (hg.memLp_shift hu.2 z)
  funext w
  have h1 := congrFun (toeplitz_split hf hg1 z) w
  have h2 := congrFun (toeplitz_split hg hf1 z) w
  have h3 := congrFun (toeplitz_split hf hu z) w
  have h4 := congrFun (toeplitz_split hg hu z) w
  have h5 := congrFun (toeplitz_add_smul hf hg1.2 hu.2 (g z : ℂ)) w
  have h6 := congrFun (toeplitz_add_smul hg hf1.2 hu.2 (f z : ℂ)) w
  unfold commOp
  rw [toeplitz_split hg hu z, toeplitz_split hf hu z]
  change toeplitz f (fun x => toeplitz (fun v => g v - g z) u x + (g z : ℂ) * u x) w -
    toeplitz g (fun x => toeplitz (fun v => f v - f z) u x + (f z : ℂ) * u x) w = _
  rw [h5, h6, h1, h2, h3, h4]
  ring

/-- Coherent states are concentrated. -/
lemma conc_coherentState (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z, Conc D C z (coherentState z) := by
  obtain ⟨C, hC, h⟩ := conc_magTrans 0 D
  exact ⟨C, hC, fun z => by rw [coherentState_eq_magTrans]; exact h z⟩

/-- Two Toeplitz operators with symbols that vanish near `z`. -/
lemma conc_two (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (f g : ℂ → ℝ) (z : ℂ) (d e : ℝ), 0 ≤ d → 0 ≤ e →
    (∀ w, |f w| ≤ 2 * (1 + ‖w - z‖)) → (∀ w, |g w| ≤ 2 * (1 + ‖w - z‖)) →
      (∀ v, ‖v - z‖ < d → f v = 0) → (∀ v, ‖v - z‖ < e → g v = 0) →
        Conc D (c * (((1 + d) ^ D)⁻¹ * ((1 + e) ^ D)⁻¹)) z
          (toeplitz f (toeplitz g (coherentState z))) := by
  obtain ⟨c₁, hc₁, h1⟩ := conc_toeplitz D
  obtain ⟨c₂, hc₂, h2⟩ := conc_toeplitz (2 * D + 4)
  obtain ⟨C, hC, h3⟩ := conc_coherentState (2 * (2 * D + 4) + 4)
  refine ⟨c₁ * (c₂ * C), by positivity, fun f g z d e hd he hf hg hfd hge w => ?_⟩
  have h4 := h2 z e C _ g he hC.le (h3 z) hg hge
  refine (h1 z d _ _ f hd (by positivity) h4 hf hfd w).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h5 : ((1 + e) ^ (2 * D + 4))⁻¹ ≤ ((1 + e) ^ D)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  calc c₁ * (c₂ * C * ((1 + e) ^ (2 * D + 4))⁻¹) * ((1 + d) ^ D)⁻¹
      ≤ c₁ * (c₂ * C * ((1 + e) ^ D)⁻¹) * ((1 + d) ^ D)⁻¹ := by gcongr
    _ = _ := by ring

/-- The commutator at a coherent state sees the symbols near `z` only. -/
theorem conc_commOp (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (f g : ℂ → ℝ), IsUnitSymbol f → IsUnitSymbol g → ∀ (z : ℂ)
    (d e : ℝ), 0 ≤ d → 0 ≤ e → (∀ v, ‖v - z‖ < d → f v = f z) → (∀ v, ‖v - z‖ < e → g v = g z) →
      Conc D (c * (((1 + d) ^ D)⁻¹ * ((1 + e) ^ D)⁻¹)) z (commOp f g (coherentState z)) := by
  obtain ⟨c, hc, h1⟩ := conc_two D
  refine ⟨2 * c, by positivity, fun f g hf hg z d e hd he hfd hge w => ?_⟩
  have hf' : ∀ w, |f w - f z| ≤ 2 * (1 + ‖w - z‖) := fun w => hf.tame.growth w z
  have hg' : ∀ w, |g w - g z| ≤ 2 * (1 + ‖w - z‖) := fun w => hg.tame.growth w z
  have k1 := h1 _ _ z d e hd he hf' hg' (fun v hv => sub_eq_zero.mpr (hfd v hv))
    (fun v hv => sub_eq_zero.mpr (hge v hv)) w
  have k2 := h1 _ _ z e d he hd hg' hf' (fun v hv => sub_eq_zero.mpr (hge v hv))
    (fun v hv => sub_eq_zero.mpr (hfd v hv)) w
  rw [commOp_shift hf hg (isLLL_coherentState z) z]
  refine (norm_sub_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
  ring

/-- The distance to the support of a symbol. -/
lemma vanish_near {f : ℂ → ℝ} {R : ℝ} (hR : ∀ z, R < ‖z‖ → f z = 0) (z : ℂ) :
    0 ≤ max (‖z‖ - R) 0 ∧ (∀ v, ‖v - z‖ < max (‖z‖ - R) 0 → f v = 0) ∧
      1 + ‖z‖ ≤ (1 + |R|) * (1 + max (‖z‖ - R) 0) := by
  have h0 := norm_nonneg z
  have h1 := le_abs_self R
  have h2 := abs_nonneg R
  refine ⟨le_max_right _ _, fun v hv => ?_, ?_⟩
  · rcases lt_max_iff.mp hv with h3 | h3
    · refine hR v ?_
      have := norm_sub_norm_le z (z - v)
      rw [sub_sub_cancel, norm_sub_rev] at this
      linarith
    · exact absurd h3 (not_lt.mpr (norm_nonneg _))
  · have h3 := le_max_left (‖z‖ - R) 0
    have h4 := le_max_right (‖z‖ - R) 0
    nlinarith

lemma IsUnitSymbol.growth {f : ℂ → ℝ} (h : IsUnitSymbol f) (z w : ℂ) : |f w| ≤ 2 * (1 + ‖w - z‖) := by
  linarith [h.le_one w, norm_nonneg (w - z)]

/-- The factor of a bounded support. -/
lemma inv_pow_support_le (R : ℝ) (z : ℂ) {m : ℝ} (hm : 0 ≤ m)
    (h : 1 + ‖z‖ ≤ (1 + |R|) * (1 + m)) (D : ℕ) :
    ((1 + m) ^ D)⁻¹ ≤ (1 + |R|) ^ D * ((1 + ‖z‖) ^ D)⁻¹ :=
  Abstract.inv_pow_le_of_le_mul (by positivity) (by positivity) h D

/-- Toeplitz operators with symbols of bounded support have second quantizations. -/
theorem isCohOp_toeplitz {f : ℂ → ℝ} (h : IsUnitSymbol f) {R : ℝ} (hR : ∀ z, R < ‖z‖ → f z = 0) :
    IsCohOp (toeplitz f) (toeplitz f) where
  lll := (isLLLOp_toeplitz h).lll
  lll' := (isLLLOp_toeplitz h).lll'
  adj := (isLLLOp_toeplitz h).adj
  decay D := by
    obtain ⟨c, hc, h1⟩ := conc_toeplitz D
    obtain ⟨C, hC, h2⟩ := conc_coherentState (2 * D + 4)
    refine ⟨c * C * (1 + |R|) ^ D, by positivity, fun z w => ?_⟩
    obtain ⟨k1, k2, k3⟩ := vanish_near hR z
    refine (h1 z _ C _ f k1 hC.le (h2 z) (h.growth z) k2 w).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [mul_assoc (c * C)]
    exact mul_le_mul_of_nonneg_left (inv_pow_support_le R z k1 k3 D) (by positivity)

/-- Products of two of them as well. -/
theorem isCohOp_toeplitz_comp {f g : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) {R : ℝ}
    (hR : ∀ z, R < ‖z‖ → g z = 0) :
    IsCohOp (fun u => toeplitz f (toeplitz g u)) fun u => toeplitz g (toeplitz f u) where
  lll u hu := (isLLLOp_toeplitz hf).lll _ ((isLLLOp_toeplitz hg).lll _ hu)
  lll' u hu := (isLLLOp_toeplitz hg).lll _ ((isLLLOp_toeplitz hf).lll _ hu)
  adj u v hu hv := by
    rw [(isLLLOp_toeplitz hf).adj _ _ hu ((isLLLOp_toeplitz hg).lll _ hv),
      (isLLLOp_toeplitz hg).adj _ _ ((isLLLOp_toeplitz hf).lll _ hu) hv]
  decay D := by
    obtain ⟨c, hc, h1⟩ := conc_two D
    refine ⟨c * (1 + |R|) ^ D, by positivity, fun z w => ?_⟩
    obtain ⟨k1, k2, k3⟩ := vanish_near hR z
    refine (h1 f g z 0 _ le_rfl k1 (hf.growth z) (hg.growth z)
      (fun v hv => absurd hv (not_lt.mpr (norm_nonneg _))) k2 w).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [add_zero, one_pow, inv_one, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_pow_support_le R z k1 k3 D) hc.le

lemma isLLLOp_commOp {f g : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) :
    IsLLLOp (commOp f g) (commOp g f) 2 := by
  have hl : ∀ {p q : ℂ → ℝ}, IsUnitSymbol p → IsUnitSymbol q → ∀ u, IsLLL u → IsLLL (toeplitz p (toeplitz q u)) :=
    fun hp hq u hu => (isLLLOp_toeplitz hp).lll _ ((isLLLOp_toeplitz hq).lll _ hu)
  have hb : ∀ {p q : ℂ → ℝ}, IsUnitSymbol p → IsUnitSymbol q → ∀ u, IsLLL u →
      (braket (toeplitz p (toeplitz q u)) (toeplitz p (toeplitz q u))).re ≤ (braket u u).re :=
    fun hp hq u hu => by
      have h1 := (isLLLOp_toeplitz hp).bound _ ((isLLLOp_toeplitz hq).lll _ hu)
      have h2 := (isLLLOp_toeplitz hq).bound _ hu
      linarith
  have hbd : ∀ {p q : ℂ → ℝ}, IsUnitSymbol p → IsUnitSymbol q → ∀ u, IsLLL u →
      (braket (commOp p q u) (commOp p q u)).re ≤ 2 ^ 2 * (braket u u).re :=
    fun {p q} hp hq u hu => by
    have h1 := hb hp hq u hu
    have h2 := hb hq hp u hu
    have k1 := (hl hp hq u hu).2.integrable_sq_norm
    have k2 := (hl hq hp u hu).2.integrable_sq_norm
    rw [braket_self_re] at h1 h2 ⊢
    have h3 : ∫ w, ‖commOp p q u w‖ ^ 2 ≤ ∫ w, (2 * ‖toeplitz p (toeplitz q u) w‖ ^ 2 +
        2 * ‖toeplitz q (toeplitz p u) w‖ ^ 2) :=
      integral_mono (isLLL_sub (hl hp hq u hu) (hl hq hp u hu)).2.integrable_sq_norm
        ((k1.const_mul 2).add (k2.const_mul 2)) fun w => by
          have h4 := norm_sub_le (toeplitz p (toeplitz q u) w) (toeplitz q (toeplitz p u) w)
          have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
          refine h5.trans ?_
          nlinarith [sq_nonneg (‖toeplitz p (toeplitz q u) w‖ - ‖toeplitz q (toeplitz p u) w‖)]
    rw [integral_add (k1.const_mul 2) (k2.const_mul 2), integral_const_mul, integral_const_mul] at h3
    linarith
  refine ⟨fun u hu => isLLL_sub (hl hf hg u hu) (hl hg hf u hu),
    fun u hu => isLLL_sub (hl hg hf u hu) (hl hf hg u hu), fun u v hu hv => ?_, by norm_num,
    hbd hf hg, hbd hg hf⟩
  have e1 := braket_sub_right hu.2 (hl hf hg v hv).2 (hl hg hf v hv).2
  have e2 := braket_sub_left (hl hg hf u hu).2 (hl hf hg u hu).2 hv.2
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [(isLLLOp_toeplitz hf).adj _ _ hu ((isLLLOp_toeplitz hg).lll _ hv),
    (isLLLOp_toeplitz hg).adj _ _ ((isLLLOp_toeplitz hf).lll _ hu) hv,
    (isLLLOp_toeplitz hg).adj _ _ hu ((isLLLOp_toeplitz hf).lll _ hv),
    (isLLLOp_toeplitz hf).adj _ _ ((isLLLOp_toeplitz hg).lll _ hu) hv]

/-- **Lemma 4.1.** The commutator of a corner pair is trace class and localized at the origin, with
bounds that depend only on the constants of the corner. -/
theorem commOp_decay (D : ℕ) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧
    ∀ f g : ℂ → ℝ, IsUnitSymbol f → IsUnitSymbol g → Corner a M f g → ∀ z,
      Conc D (C * ((1 + ‖z‖) ^ D)⁻¹) z (commOp f g (coherentState z)) := by
  obtain ⟨c, hc, h1⟩ := conc_commOp D
  refine ⟨c * (a + M + 1) ^ D, by positivity, fun f g hf hg h z w => ?_⟩
  obtain ⟨d, e, hd, he, h2, h3, h4⟩ := h.exists_radii ha hM z z
  refine (h1 f g hf hg z d e hd he h2 h3 w).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [← mul_inv, ← mul_pow]
  rw [sub_self, norm_zero, add_zero, mul_one] at h4
  refine Abstract.inv_pow_le_of_le_mul (by positivity) (by positivity) ?_ D
  linarith [norm_nonneg z]

theorem isCohOp_commOp {f g : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) {a M : ℝ} (ha : 0 ≤ a)
    (hM : 0 ≤ M) (h : Corner a M f g) : IsCohOp (commOp f g) (commOp g f) where
  lll := (isLLLOp_commOp hf hg).lll
  lll' := (isLLLOp_commOp hf hg).lll'
  adj := (isLLLOp_commOp hf hg).adj
  decay D := (commOp_decay D ha hM).imp fun _ hC => ⟨hC.1, hC.2 f g hf hg h⟩

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

include hη

lemma field_sub {u v : ℂ → ℂ} (hu : IsLLL u) (hv : IsLLL v) :
    F.field η (fun x => u x - v x) = F.field η u - F.field η v := by
  have h1 := F.field_sub_sum hη hu (χ := fun _ => v) (fun _ => hv) {0} fun _ => 1
  simpa only [Finset.sum_singleton, one_mul, map_one, one_smul] using h1

/-- Continuity of Toeplitz operators in the symbol and in the function. -/
theorem tendsto_field_toeplitz {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hf : ∀ n, IsUnitSymbol (f n)) (hg : IsUnitSymbol g)
    (h : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w))) {u : ℕ → ℂ → ℂ} {v : ℂ → ℂ}
    (hu : ∀ n, IsLLL (u n)) (hv : IsLLL v)
    (huv : Tendsto (fun n => F.field η (u n)) atTop (𝓝 (F.field η v))) :
    Tendsto (fun n => F.field η (toeplitz (f n) (u n))) atTop (𝓝 (F.field η (toeplitz g v))) := by
  have hT : ∀ n, IsLLLOp (toeplitz (f n)) (toeplitz (f n)) 1 := fun n => isLLLOp_toeplitz (hf n)
  -- the functions: `T_n (u_n - v) → 0`
  have h1 : Tendsto (fun n => F.field η (toeplitz (f n) (u n)) - F.field η (toeplitz (f n) v))
      atTop (𝓝 0) := by
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp huv
    refine squeeze_zero_norm (fun n => ?_) h2
    have h3 := F.norm_field_op_le hη (hT n) (isLLL_sub (hu n) hv)
    have h4 : toeplitz (f n) (fun x => u n x - v x) =
        fun x => toeplitz (f n) (u n) x - toeplitz (f n) v x := by
      have h5 := toeplitz_add_smul (hf n) (hu n).2 hv.2 (-1)
      simpa only [neg_one_mul, ← sub_eq_add_neg] using h5
    rwa [h4, F.field_sub hη ((hT n).lll _ (hu n)) ((hT n).lll _ hv), F.field_sub hη (hu n) hv,
      one_mul] at h3
  -- the symbols: `(T_n - T) v → 0`
  have h2 : Tendsto (fun n => F.field η (toeplitz (f n) v) - F.field η (toeplitz g v))
      atTop (𝓝 0) := by
    have hd : ∀ n, MemLp (fun w => ((f n w - g w : ℝ) : ℂ) * v w) 2 volume := fun n => by
      have h3 := ((hf n).memLp hv.2).sub (hg.memLp hv.2)
      refine (memLp_congr_ae (.of_forall fun w => ?_)).mp h3
      simp only [Pi.sub_apply]
      push_cast
      ring
    have h3 : ∀ n, ‖F.field η (toeplitz (f n) v) - F.field η (toeplitz g v)‖ ^ 2 ≤
        ∫ w, ‖((f n w - g w : ℝ) : ℂ) * v w‖ ^ 2 := fun n => by
      rw [← F.field_sub hη ((hT n).lll _ hv) ((isLLLOp_toeplitz hg).lll _ hv),
        F.norm_field hη (isLLL_sub ((hT n).lll _ hv) ((isLLLOp_toeplitz hg).lll _ hv)),
        ← braket_self_re]
      have h4 := bergProj_add_smul ((hf n).memLp hv.2) (hg.memLp hv.2) (-1)
      have h5 : (fun x => toeplitz (f n) v x - toeplitz g v x) =
          bergProj fun w => ((f n w - g w : ℝ) : ℂ) * v w := by
        refine Eq.trans (funext fun x => ?_) (h4.symm.trans (congrArg _ (funext fun x => ?_)))
        · unfold toeplitz; ring
        · push_cast; ring
      rw [h5]
      exact braket_bergProj_le (hd n)
    have h4 : Tendsto (fun n => ∫ w, ‖((f n w - g w : ℝ) : ℂ) * v w‖ ^ 2) atTop (𝓝 0) := by
      have h5 := tendsto_integral_of_dominated_convergence (F := fun n w =>
        ‖((f n w - g w : ℝ) : ℂ) * v w‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun w => 4 * ‖v w‖ ^ 2)
        (fun n => (hd n).integrable_sq_norm.aestronglyMeasurable)
        (hv.2.integrable_sq_norm.const_mul 4) (fun n => .of_forall fun w => ?_)
        (.of_forall fun w => ?_)
      · simpa using h5
      · rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow, Complex.norm_real]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h6 := (abs_sub (f n w) (g w)).trans (add_le_add ((hf n).le_one w) (hg.le_one w))
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (f n w - g w)]
      · have h6 := ((h w).sub_const (g w))
        rw [sub_self] at h6
        have h7 := ((((Complex.continuous_ofReal.tendsto 0).comp h6).mul_const (v w)).norm.pow 2)
        simpa using h7
    have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
    rw [Real.sqrt_zero] at h5
    refine squeeze_zero_norm (fun n => ?_) h5
    exact Real.le_sqrt_of_sq_le (h3 n)
  have h3 := (h1.add h2).add_const (F.field η (toeplitz g v))
  rw [zero_add, zero_add] at h3
  refine h3.congr fun n => ?_
  abel

/-- The second quantized corner commutators converge if the symbols converge with a common corner. -/
theorem tendsto_secondQuant_commOp {f g : ℕ → ℂ → ℝ} {f₀ g₀ : ℂ → ℝ} (hf : ∀ n, IsUnitSymbol (f n))
    (hg : ∀ n, IsUnitSymbol (g n)) (hf₀ : IsUnitSymbol f₀) (hg₀ : IsUnitSymbol g₀) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : ∀ n, Corner a M (f n) (g n)) (h₀ : Corner a M f₀ g₀)
    (hf' : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (f₀ w)))
    (hg' : ∀ w, Tendsto (fun n => g n w) atTop (𝓝 (g₀ w))) :
    Tendsto (fun n => F.secondQuant η (commOp (f n) (g n))) atTop
      (𝓝 (F.secondQuant η (commOp f₀ g₀))) := by
  obtain ⟨C, hC, h1⟩ := commOp_decay 12 ha hM
  refine F.tendsto_secondQuant hη (fun n => isCohOp_commOp (hf n) (hg n) ha hM (h n))
    (isCohOp_commOp hf₀ hg₀ ha hM h₀) hC (fun n z w => ?_) fun z => ?_
  · refine (h1 _ _ (hf n) (hg n) (h n) z w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hC.le) (by positivity))
    exact pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by norm_num)
  · have hz := isLLL_coherentState z
    have k1 := F.tendsto_field_toeplitz hη hg hg₀ hg' (fun _ => hz) hz tendsto_const_nhds
    have k2 := F.tendsto_field_toeplitz hη hf hf₀ hf' (fun _ => hz) hz tendsto_const_nhds
    have k3 := F.tendsto_field_toeplitz hη hf hf₀ hf' (fun n => (isLLLOp_toeplitz (hg n)).lll _ hz)
      ((isLLLOp_toeplitz hg₀).lll _ hz) k1
    have k4 := F.tendsto_field_toeplitz hη hg hg₀ hg' (fun n => (isLLLOp_toeplitz (hf n)).lll _ hz)
      ((isLLLOp_toeplitz hf₀).lll _ hz) k2
    have k5 : ∀ {p q : ℂ → ℝ}, IsUnitSymbol p → IsUnitSymbol q → F.field η (commOp p q (coherentState z)) =
        F.field η (toeplitz p (toeplitz q (coherentState z))) -
          F.field η (toeplitz q (toeplitz p (coherentState z))) := fun hp hq =>
      F.field_sub hη ((isLLLOp_toeplitz hp).lll _ ((isLLLOp_toeplitz hq).lll _ hz))
        ((isLLLOp_toeplitz hq).lll _ ((isLLLOp_toeplitz hp).lll _ hz))
    simp only [k5 (hf _) (hg _), k5 hf₀ hg₀]
    exact k3.sub k4

end SlotFermions

end LaughlinFQHE.Plane
