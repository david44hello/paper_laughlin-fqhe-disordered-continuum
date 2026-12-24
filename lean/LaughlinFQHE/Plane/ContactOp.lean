/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CornerOps

/-!
# The one-particle operator of the contact current

`contactGen f g e = Π([f, Π] e [g, Π] - [g, Π] e [f, Π])Π` for bounded real functions `f`, `g`, `e`. It is
localized where `f` and `g` change and where `e` does not vanish, it is continuous in the three functions,
and for `e = 1` it is the commutator `[Π f Π, Π g Π]`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- `Π([f, Π] e [g, Π] - [g, Π] e [f, Π])Π` on `u ∈ H_LLL`. -/
noncomputable def contactGen (f g e : ℂ → ℝ) (u : ℂ → ℂ) : ℂ → ℂ := bergProj fun z =>
  projComm f (fun w => (e w : ℂ) * projComm g u w) z -
    projComm g (fun w => (e w : ℂ) * projComm f u w) z

/-! ## Elementary `H_LLL`, `braket`, and field-norm helpers -/

/-- Every function in `H_LLL` is square-integrable. -/
private lemma isLLL_memLp {u : ℂ → ℂ} (hu : IsLLL u) : MemLp u 2 volume :=
  hu.2

/-- Every coherent state lies in `H_LLL`. -/
private lemma isLLL_coherentState' (z : ℂ) : IsLLL (coherentState z) :=
  isLLL_coherentState z

/-- Complex conjugation reverses the arguments of `braket`. -/
private lemma braket_conj' (u v : ℂ → ℂ) : conj (braket u v) = braket v u :=
  conj_braket u v

/-- Multiplication by a real-valued function is symmetric with respect to `braket`. -/
private lemma braket_real_mul' (f : ℂ → ℝ) (u v : ℂ → ℂ) :
    braket u (fun w => (f w : ℂ) * v w) = braket (fun w => (f w : ℂ) * u w) v := by
  unfold braket
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- The coherent state at the origin has unit `L²` norm. -/
private lemma braket_coherentState_zero : braket (coherentState 0) (coherentState 0) = 1 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hpi
  have hker1 : ‖bergmanKernel 0 0‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_bergmanKernel]
    simp
  have hker2 : ‖bergmanKernel 0 0‖ = (Real.sqrt (2 * Real.pi))⁻¹ * ‖coherentState 0 0‖ := by
    rw [bergmanKernel_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    congr 1
    simp
  have hnorm0 : ‖coherentState 0 0‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * ‖coherentState 0 0‖ = (2 * Real.pi)⁻¹ :=
      hker2.symm.trans hker1
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpi.le]
    exact mul_left_cancel₀ (inv_ne_zero hs.ne') (h1.trans hinv.symm)
  have hnorm_bk : ‖braket (coherentState 0) (coherentState 0)‖ = 1 := by
    rw [braket_coherentState (isLLL_coherentState 0) 0, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, hnorm0, mul_inv_cancel₀ hs.ne']
  have him : (braket (coherentState 0) (coherentState 0)).im = 0 := by
    have hc : (conj (braket (coherentState 0) (coherentState 0))).im =
        (braket (coherentState 0) (coherentState 0)).im :=
      congrArg Complex.im (conj_braket (coherentState 0) (coherentState 0))
    simp only [Complex.conj_im] at hc
    linarith
  have hre_nn : 0 ≤ (braket (coherentState 0) (coherentState 0)).re := by
    rw [braket_self_re]
    exact integral_nonneg fun _ => sq_nonneg _
  have hreal : braket (coherentState 0) (coherentState 0) =
      ((braket (coherentState 0) (coherentState 0)).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre_nn] at hnorm_bk
  rw [hreal, hnorm_bk]
  simp

/-- A nonnegative real quadratic polynomial has nonpositive discriminant. -/
private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c) : b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
      have hq := hquad ((c + 1) / (2 * b))
      have hmul : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by
        calc 2 * ((c + 1) / (2 * b)) * b = (c + 1) / (2 * b) * (2 * b) := by ring
          _ = c + 1 := div_mul_cancel₀ (c + 1) (by positivity)
      rw [ha0, mul_zero, zero_sub] at hq
      linarith
    rw [hb0, ha0]
    norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : (b / a) * a = b := div_mul_cancel₀ b hapos.ne'
    have h2 : (b / a) ^ 2 * a * a = b ^ 2 := by
      calc (b / a) ^ 2 * a * a = ((b / a) * a) ^ 2 := by ring
        _ = b ^ 2 := by rw [h1]
    have h3 : 2 * (b / a) * b * a = 2 * b ^ 2 := by
      calc 2 * (b / a) * b * a = 2 * ((b / a) * a) * b := by ring
        _ = 2 * b ^ 2 := by rw [h1]; ring
    have h4 : 0 ≤ (b / a) ^ 2 * a * a - 2 * (b / a) * b * a + a * c := by
      calc (0 : ℝ) ≤ ((b / a) ^ 2 * a - 2 * (b / a) * b + c) * a := mul_nonneg (hquad (b / a)) ha
        _ = (b / a) ^ 2 * a * a - 2 * (b / a) * b * a + a * c := by ring
    linarith

/-- Cauchy-Schwarz inequality for `braket` on `L²`. -/
private lemma norm_braket_sq_le {u v : ℂ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ‖braket u v‖ ^ 2 ≤ (braket u u).re * (braket v v).re := by
  have hu2 : Integrable fun w => ‖u w‖ ^ 2 := hu.integrable_sq_norm
  have hv2 : Integrable fun w => ‖v w‖ ^ 2 := hv.integrable_sq_norm
  have huv : Integrable fun w => ‖u w‖ * ‖v w‖ := by
    refine (hu2.add hv2).mono' (hu.aestronglyMeasurable.norm.mul hv.aestronglyMeasurable.norm)
      (.of_forall fun w => ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖u w‖ - ‖v w‖), norm_nonneg (u w), norm_nonneg (v w)]
  have hnorm_le : ‖braket u v‖ ≤ ∫ w, ‖u w‖ * ‖v w‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    rw [norm_mul]
    congr 1
    simp
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ w, ‖u w‖ ^ 2) - 2 * t * (∫ w, ‖u w‖ * ‖v w‖) +
      ∫ w, ‖v w‖ ^ 2 := fun t => by
    have h1 : 0 ≤ ∫ w, (t * ‖u w‖ - ‖v w‖) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h2 : (fun w => (t * ‖u w‖ - ‖v w‖) ^ 2) =
        fun w => (t ^ 2 * ‖u w‖ ^ 2 - 2 * t * (‖u w‖ * ‖v w‖)) + ‖v w‖ ^ 2 := by
      ext w
      ring
    have ht1 : Integrable fun w => t ^ 2 * ‖u w‖ ^ 2 := hu2.const_mul (t ^ 2)
    have ht2 : Integrable fun w => 2 * t * (‖u w‖ * ‖v w‖) := huv.const_mul (2 * t)
    have hsub : Integrable fun w => t ^ 2 * ‖u w‖ ^ 2 - 2 * t * (‖u w‖ * ‖v w‖) := ht1.sub ht2
    rw [h2, integral_add hsub hv2, integral_sub ht1 ht2, integral_const_mul, integral_const_mul] at h1
    exact h1
  have hbc : (∫ w, ‖u w‖ * ‖v w‖) ^ 2 ≤ (∫ w, ‖u w‖ ^ 2) * (∫ w, ‖v w‖ ^ 2) :=
    sq_le_mul_of_quad_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hquad
  rw [braket_self_re, braket_self_re]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hbc

/-- Scaling a function in `H_LLL` stays in `H_LLL`. -/
private lemma isLLL_const_mul {u : ℂ → ℂ} (hu : IsLLL u) (c : ℂ) :
    IsLLL (fun w => c * u w) := by
  obtain ⟨⟨f, hf, hfu⟩, hlp⟩ := hu
  refine ⟨⟨fun w => c * f w, hf.const_mul c, fun w => ?_⟩, hlp.const_mul c⟩
  dsimp only
  rw [hfu w]
  ring

/-- Scaling the second argument of `braket` pulls the constant out. -/
private lemma braket_const_mul_right (u v : ℂ → ℂ) (c : ℂ) :
    braket u (fun w => c * v w) = c * braket u v := by
  unfold braket
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  ring

/-- Scaling the first argument of `braket` pulls out the conjugate constant. -/
private lemma braket_const_mul_left (u v : ℂ → ℂ) (c : ℂ) :
    braket (fun w => c * u w) v = conj c * braket u v := by
  rw [← conj_braket v, braket_const_mul_right, map_mul, conj_braket]

/-- Scaling a function multiplies its squared `L²` norm by `‖c‖ ^ 2`. -/
private lemma braket_const_mul_self_re (u : ℂ → ℂ) (c : ℂ) :
    (braket (fun w => c * u w) (fun w => c * u w)).re = ‖c‖ ^ 2 * (braket u u).re := by
  rw [braket_self_re, braket_self_re, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [norm_mul, mul_pow]

/-- The rank-one operator `v ↦ ⟨k₀, v⟩ u` is a bounded operator on `H_LLL` of norm `‖u‖`. -/
private lemma isLLLOp_rankOne {u : ℂ → ℂ} (hu : IsLLL u) :
    IsLLLOp (fun v w => braket (coherentState 0) v * u w)
      (fun v w => braket u v * coherentState 0 w) (Real.sqrt (braket u u).re) := by
  have hk0 : IsLLL (coherentState 0) := isLLL_coherentState 0
  have hre1 : (braket (coherentState 0) (coherentState 0)).re = 1 := by
    rw [braket_coherentState_zero]
    simp
  have hu_nn : 0 ≤ (braket u u).re := by
    rw [braket_self_re]
    exact integral_nonneg fun _ => sq_nonneg _
  refine
    { lll := fun _ _ => isLLL_const_mul hu _
      lll' := fun _ _ => isLLL_const_mul hk0 _
      adj := fun _ _ _ _ => by
        rw [braket_const_mul_right, braket_const_mul_left, conj_braket, mul_comm]
      nonneg := Real.sqrt_nonneg _
      bound := fun v hv => by
        rw [braket_const_mul_self_re, Real.sq_sqrt hu_nn, mul_comm (braket u u).re]
        have hcs := norm_braket_sq_le hk0.2 hv.2
        rw [hre1, one_mul] at hcs
        exact mul_le_mul_of_nonneg_right hcs hu_nn
      bound' := fun v hv => by
        rw [braket_const_mul_self_re, hre1, mul_one, Real.sq_sqrt hu_nn]
        exact norm_braket_sq_le hu.2 hv.2 }

/-- The field operator norm is bounded by the `L²` norm on `H_LLL`. -/
private lemma norm_field_le' {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}
    (hη : IsCutoff η) {u : ℂ → ℂ} (hu : IsLLL u) :
    ‖F.field η u‖ ≤ Real.sqrt (braket u u).re := by
  have hk0 : IsLLL (coherentState 0) := isLLL_coherentState 0
  have hop := F.norm_field_op_le hη (isLLLOp_rankOne hu) hk0
  have heq : (fun w => braket (coherentState 0) (coherentState 0) * u w) = u := by
    ext w
    rw [braket_coherentState_zero, one_mul]
  rw [heq] at hop
  calc ‖F.field η u‖
      ≤ Real.sqrt (braket u u).re * ‖F.field η (coherentState 0)‖ := hop
    _ ≤ Real.sqrt (braket u u).re * 1 :=
        mul_le_mul_of_nonneg_left (F.norm_field_coherentState_le hη 0) (Real.sqrt_nonneg _)
    _ = Real.sqrt (braket u u).re := mul_one _

/-! ## Boundedness and adjoint of `contactGen` -/

/-- One term `[f, Π] e [g, Π] u` inside the outer Bergman projection of `contactGen`. -/
private noncomputable def contactTerm (f g e : ℂ → ℝ) (u : ℂ → ℂ) : ℂ → ℂ :=
  projComm f fun w => (e w : ℂ) * projComm g u w

/-- The difference `[f, Π] e [g, Π] u - [g, Π] e [f, Π] u` before the outer Bergman projection. -/
private noncomputable def contactBody (f g e : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  contactTerm f g e u z - contactTerm g f e u z

/-- The Bergman projection of a square-integrable function is square-integrable. -/
private lemma memLp_bergProj' {v : ℂ → ℂ} (hv : MemLp v 2 volume) : MemLp (bergProj v) 2 volume :=
  isLLL_memLp (isLLL_bergProj hv)

/-- `[f, Π] v` is square-integrable when `f` is bounded by one and `v ∈ L²`. -/
private lemma memLp_projComm {f : ℂ → ℝ} (hf : IsUnitSymbol f) {v : ℂ → ℂ} (hv : MemLp v 2 volume) :
    MemLp (projComm f v) 2 volume :=
  (hf.memLp (memLp_bergProj' hv)).sub (memLp_bergProj' (hf.memLp hv))

/-- Each term of `contactBody` is square-integrable on `L²`. -/
private lemma memLp_contactTerm {f g e : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) (he : IsUnitSymbol e)
    {u : ℂ → ℂ} (hu : MemLp u 2 volume) : MemLp (contactTerm f g e u) 2 volume :=
  memLp_projComm hf (he.memLp (memLp_projComm hg hu))

/-- The body of `contactGen` is square-integrable on `L²`. -/
private lemma memLp_contactBody {f g e : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) (he : IsUnitSymbol e)
    {u : ℂ → ℂ} (hu : MemLp u 2 volume) : MemLp (contactBody f g e u) 2 volume :=
  (memLp_contactTerm hf hg he hu).sub (memLp_contactTerm hg hf he hu)

/-- Multiplying by a symbol of absolute value at most one does not increase the `L²` norm. -/
private lemma braket_mul_le {f : ℂ → ℝ} (hf : IsUnitSymbol f) {v : ℂ → ℂ} (hv : MemLp v 2 volume) :
    (braket (fun w => (f w : ℂ) * v w) (fun w => (f w : ℂ) * v w)).re ≤ (braket v v).re := by
  rw [braket_self_re, braket_self_re]
  refine integral_mono (hf.memLp hv).integrable_sq_norm hv.integrable_sq_norm fun w => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have h1 : |f w| ^ 2 ≤ 1 := by nlinarith [hf.le_one w, abs_nonneg (f w)]
  nlinarith [sq_nonneg ‖v w‖]

/-- The squared `L²` norm of a difference is at most twice the sum of the squared `L²` norms. -/
private lemma braket_sub_sq_le {u v : ℂ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (braket (fun w => u w - v w) (fun w => u w - v w)).re ≤
      2 * (braket u u).re + 2 * (braket v v).re := by
  rw [braket_self_re, braket_self_re, braket_self_re]
  have h2u : Integrable fun w => 2 * ‖u w‖ ^ 2 := hu.integrable_sq_norm.const_mul 2
  have h2v : Integrable fun w => 2 * ‖v w‖ ^ 2 := hv.integrable_sq_norm.const_mul 2
  have hle : ∫ w, ‖u w - v w‖ ^ 2 ≤ ∫ w, (2 * ‖u w‖ ^ 2 + 2 * ‖v w‖ ^ 2) := by
    refine integral_mono (hu.sub hv).integrable_sq_norm (h2u.add h2v) fun w => ?_
    have htri : ‖u w - v w‖ ≤ ‖u w‖ + ‖v w‖ := norm_sub_le (u w) (v w)
    nlinarith [sq_nonneg (‖u w‖ - ‖v w‖), norm_nonneg (u w - v w), norm_nonneg (u w),
      norm_nonneg (v w)]
  calc ∫ w, ‖u w - v w‖ ^ 2
      ≤ ∫ w, (2 * ‖u w‖ ^ 2 + 2 * ‖v w‖ ^ 2) := hle
    _ = (∫ w, 2 * ‖u w‖ ^ 2) + ∫ w, 2 * ‖v w‖ ^ 2 := integral_add h2u h2v
    _ = 2 * (∫ w, ‖u w‖ ^ 2) + 2 * ∫ w, ‖v w‖ ^ 2 := by rw [integral_const_mul, integral_const_mul]

/-- The commutator `[f, Π]` has squared `L²` norm bound `4`. -/
private lemma braket_projComm_le {f : ℂ → ℝ} (hf : IsUnitSymbol f) {v : ℂ → ℂ} (hv : MemLp v 2 volume) :
    (braket (projComm f v) (projComm f v)).re ≤ 4 * (braket v v).re := by
  have h1 := braket_sub_sq_le (hf.memLp (memLp_bergProj' hv)) (memLp_bergProj' (hf.memLp hv))
  have h2 : (braket (fun w => (f w : ℂ) * bergProj v w)
      (fun w => (f w : ℂ) * bergProj v w)).re ≤ (braket v v).re :=
    (braket_mul_le hf (memLp_bergProj' hv)).trans (braket_bergProj_le hv)
  have h3 : (braket (bergProj fun w => (f w : ℂ) * v w)
      (bergProj fun w => (f w : ℂ) * v w)).re ≤ (braket v v).re :=
    (braket_bergProj_le (hf.memLp hv)).trans (braket_mul_le hf hv)
  change (braket (fun w => (f w : ℂ) * bergProj v w - bergProj (fun x => (f x : ℂ) * v x) w)
    (fun w => (f w : ℂ) * bergProj v w - bergProj (fun x => (f x : ℂ) * v x) w)).re ≤ _
  linarith

/-- Each term of `contactBody` has squared `L²` norm bound `16`. -/
private lemma braket_contactTerm_le {f g e : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) (he : IsUnitSymbol e)
    {u : ℂ → ℂ} (hu : MemLp u 2 volume) :
    (braket (contactTerm f g e u) (contactTerm f g e u)).re ≤ 16 * (braket u u).re := by
  have h1 := braket_projComm_le hf (he.memLp (memLp_projComm hg hu))
  have h2 := braket_mul_le he (memLp_projComm hg hu)
  have h3 := braket_projComm_le hg hu
  unfold contactTerm
  linarith

/-- `contactGen f g e` has operator norm at most `8` on `L²`. -/
private lemma braket_contactGen_le {f g e : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) (he : IsUnitSymbol e)
    {u : ℂ → ℂ} (hu : MemLp u 2 volume) :
    (braket (contactGen f g e u) (contactGen f g e u)).re ≤ 8 ^ 2 * (braket u u).re := by
  have h1 : (braket (contactGen f g e u) (contactGen f g e u)).re ≤
      (braket (fun w => contactTerm f g e u w - contactTerm g f e u w)
        (fun w => contactTerm f g e u w - contactTerm g f e u w)).re :=
    braket_bergProj_le (memLp_contactBody hf hg he hu)
  have h2 := braket_sub_sq_le (memLp_contactTerm hf hg he hu) (memLp_contactTerm hg hf he hu)
  have h3 := braket_contactTerm_le hf hg he hu
  have h4 := braket_contactTerm_le hg hf he hu
  linarith

/-- The Bergman projection is symmetric on `L²`. -/
private lemma braket_bergProj_symm {u v : ℂ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    braket u (bergProj v) = braket (bergProj u) v := by
  calc braket u (bergProj v)
      = conj (braket (bergProj v) u) := (braket_conj' (bergProj v) u).symm
    _ = conj (braket (bergProj v) (bergProj u)) := by rw [braket_bergProj (isLLL_bergProj hv) hu]
    _ = braket (bergProj u) (bergProj v) := braket_conj' _ _
    _ = braket (bergProj u) v := braket_bergProj (isLLL_bergProj hu) hv

/-- `[f, Π]` is skew-adjoint on `L²`. -/
private lemma braket_projComm_skew {f : ℂ → ℝ} (hf : IsUnitSymbol f) {u v : ℂ → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    braket u (projComm f v) = -braket (projComm f u) v := by
  have h1 : braket u (projComm f v) =
      braket u (fun w => (f w : ℂ) * bergProj v w) -
        braket u (bergProj fun w => (f w : ℂ) * v w) :=
    braket_sub_right hu (hf.memLp (memLp_bergProj' hv)) (memLp_bergProj' (hf.memLp hv))
  have h2 : braket (projComm f u) v =
      braket (fun w => (f w : ℂ) * bergProj u w) v -
        braket (bergProj fun w => (f w : ℂ) * u w) v :=
    braket_sub_left (hf.memLp (memLp_bergProj' hu)) (memLp_bergProj' (hf.memLp hu)) hv
  have h3 : braket u (fun w => (f w : ℂ) * bergProj v w) =
      braket (bergProj fun w => (f w : ℂ) * u w) v := by
    rw [braket_real_mul', braket_bergProj_symm (hf.memLp hu) hv]
  have h4 : braket u (bergProj fun w => (f w : ℂ) * v w) =
      braket (fun w => (f w : ℂ) * bergProj u w) v := by
    rw [braket_bergProj_symm hu (hf.memLp hv), braket_real_mul']
  rw [h1, h2, h3, h4, neg_sub]

/-- `contactTerm g f e` is the adjoint of `contactTerm f g e` on `L²`. -/
private lemma braket_contactTerm_adj {f g e : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) (he : IsUnitSymbol e)
    {u v : ℂ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    braket u (contactTerm f g e v) = braket (contactTerm g f e u) v := by
  have hgv := he.memLp (memLp_projComm hg hv)
  have hfu := he.memLp (memLp_projComm hf hu)
  calc braket u (contactTerm f g e v)
      = -braket (projComm f u) (fun w => (e w : ℂ) * projComm g v w) :=
        braket_projComm_skew hf hu hgv
    _ = -braket (fun w => (e w : ℂ) * projComm f u w) (projComm g v) := by
        rw [braket_real_mul']
    _ = -(-braket (contactTerm g f e u) v) := by
        rw [braket_projComm_skew hg hfu hv]
        rfl
    _ = braket (contactTerm g f e u) v := neg_neg _

/-- `contactGen g f e` is the adjoint of `contactGen f g e` on `H_LLL`. -/
private lemma braket_contactGen_adj {f g e : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) (he : IsUnitSymbol e)
    {u v : ℂ → ℂ} (hu : IsLLL u) (hv : IsLLL v) :
    braket u (contactGen f g e v) = braket (contactGen g f e u) v := by
  have hu' := isLLL_memLp hu
  have hv' := isLLL_memLp hv
  have h1 : braket u (contactGen f g e v) = braket u (contactBody f g e v) :=
    braket_bergProj hu (memLp_contactBody hf hg he hv')
  have h2 : braket (contactGen g f e u) v = braket (contactBody g f e u) v := by
    calc braket (bergProj (contactBody g f e u)) v
        = braket (contactBody g f e u) (bergProj v) :=
          (braket_bergProj_symm (memLp_contactBody hg hf he hu') hv').symm
      _ = braket (contactBody g f e u) v := by rw [bergProj_self hv]
  rw [h1, h2]
  have h3 : braket u (contactBody f g e v) =
      braket u (contactTerm f g e v) - braket u (contactTerm g f e v) :=
    braket_sub_right hu' (memLp_contactTerm hf hg he hv') (memLp_contactTerm hg hf he hv')
  have h4 : braket (contactBody g f e u) v =
      braket (contactTerm g f e u) v - braket (contactTerm f g e u) v :=
    braket_sub_left (memLp_contactTerm hg hf he hu') (memLp_contactTerm hf hg he hu') hv'
  rw [h3, h4, braket_contactTerm_adj hf hg he hu' hv', braket_contactTerm_adj hg hf he hu' hv']

/-- The contact operator is a bounded operator of `H_LLL`, with the adjoint `contactGen g f e`. -/
theorem isLLLOp_contactGen {f g e : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) (he : IsUnitSymbol e) :
    ∃ K : ℝ, IsLLLOp (contactGen f g e) (contactGen g f e) K := by
  refine ⟨8, ?_⟩
  exact
    { lll := fun u hu => isLLL_bergProj (memLp_contactBody hf hg he (isLLL_memLp hu))
      lll' := fun u hu => isLLL_bergProj (memLp_contactBody hg hf he (isLLL_memLp hu))
      adj := fun u v hu hv => braket_contactGen_adj hf hg he hu hv
      nonneg := by norm_num
      bound := fun u hu => braket_contactGen_le hf hg he (isLLL_memLp hu)
      bound' := fun u hu => braket_contactGen_le hg hf he (isLLL_memLp hu) }

/-! ## Concentration of the coherent rows -/

/-- Increasing the constant preserves concentration. -/
private lemma Conc.mono_const {D : ℕ} {C C' : ℝ} {z : ℂ} {u : ℂ → ℂ}
    (hu : Conc D C z u) (h : C ≤ C') : Conc D C' z u := fun w =>
  (hu w).trans (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (pow_nonneg (by positivity) D)))

/-- The difference of two concentrated functions is concentrated with the sum of constants. -/
private lemma Conc.sub {D : ℕ} {C₁ C₂ : ℝ} {z : ℂ} {u v : ℂ → ℂ}
    (hu : Conc D C₁ z u) (hv : Conc D C₂ z v) :
    Conc D (C₁ + C₂) z fun w => u w - v w := fun w => by
  calc ‖u w - v w‖
      ≤ ‖u w‖ + ‖v w‖ := norm_sub_le (u w) (v w)
    _ ≤ C₁ * ((1 + ‖w - z‖) ^ D)⁻¹ + C₂ * ((1 + ‖w - z‖) ^ D)⁻¹ := add_le_add (hu w) (hv w)
    _ = (C₁ + C₂) * ((1 + ‖w - z‖) ^ D)⁻¹ := by ring

/-- A higher decay order gives a smaller inverse polynomial factor. -/
private lemma inv_pow_le_of_le {d : ℝ} (hd : 0 ≤ d) {D D' : ℕ} (hD : D ≤ D') :
    ((1 + d) ^ D')⁻¹ ≤ ((1 + d) ^ D)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) D) (pow_le_pow_right₀ (by linarith) hD)

/-- Decreasing the decay order preserves concentration. -/
private lemma Conc.mono_order {D D' : ℕ} {C : ℝ} {z : ℂ} {u : ℂ → ℂ}
    (hC : 0 ≤ C) (hD : D ≤ D') (hu : Conc D' C z u) : Conc D C z u := fun w =>
  (hu w).trans (mul_le_mul_of_nonneg_left (inv_pow_le_of_le (norm_nonneg _) hD) hC)

/-- The Bergman projection maps `Conc (2 * D + 4)` to `Conc D`. -/
private lemma conc_bergProj (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (z : ℂ) (C : ℝ) (u : ℂ → ℂ),
    0 ≤ C → Conc (2 * D + 4) C z u → Conc D (c * C) z (bergProj u) := by
  obtain ⟨c, hc, hT⟩ := conc_toeplitz D
  refine ⟨c, hc, fun z C u hC hu => ?_⟩
  have h1 : toeplitz (fun _ => (1 : ℝ)) u = bergProj u := by
    ext w
    simp [toeplitz]
  have hbd := hT z 0 C u (fun _ => 1) le_rfl hC hu
    (fun w => by simp; linarith [norm_nonneg (w - z)])
    (fun w hw => absurd hw (not_lt.mpr (norm_nonneg _)))
  rw [h1] at hbd
  simpa using hbd

/-- Subtracting a constant from the symbol does not change `[f, Π]` on `L²`. -/
private lemma projComm_shift {f : ℂ → ℝ} (hf : IsUnitSymbol f) {v : ℂ → ℂ} (hv : MemLp v 2 volume)
    (k : ℝ) : projComm f v = projComm (fun w => f w - k) v := by
  have hmul : (fun w => ((f w - k : ℝ) : ℂ) * v w) =
      fun w => (f w : ℂ) * v w + (-(k : ℂ)) * v w := by
    ext w
    push_cast
    ring
  ext z
  simp only [projComm]
  rw [hmul, bergProj_add_smul (hf.memLp hv) hv (-(k : ℂ))]
  push_cast
  ring

/-- A factor bounded by `2` that vanishes on a disk around `z` gives `2 (1 + d)^{-D}`. -/
private lemma conc_mul_two (D : ℕ) {z : ℂ} {d C : ℝ} {u : ℂ → ℂ} {g : ℂ → ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hu : Conc (2 * D) C z u) (hg : ∀ w, |g w| ≤ 2)
    (h0 : ∀ w, ‖w - z‖ < d → g w = 0) :
    Conc D (2 * C * ((1 + d) ^ D)⁻¹) z fun w => (g w : ℂ) * u w := by
  have hhalf : Conc D (C * ((1 + d) ^ D)⁻¹) z fun w => ((g w / 2 : ℝ) : ℂ) * u w :=
    conc_mul D hd hC hu
      (fun w => by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hg w])
      (fun w hw => by rw [h0 w hw, zero_div])
  intro w
  dsimp only
  have heq : (g w : ℂ) * u w = (2 : ℂ) * (((g w / 2 : ℝ) : ℂ) * u w) := by
    push_cast
    ring
  rw [heq, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc 2 * ‖((g w / 2 : ℝ) : ℂ) * u w‖
      ≤ 2 * (C * ((1 + d) ^ D)⁻¹ * ((1 + ‖w - z‖) ^ D)⁻¹) :=
        mul_le_mul_of_nonneg_left (hhalf w) (by norm_num)
    _ = 2 * C * ((1 + d) ^ D)⁻¹ * ((1 + ‖w - z‖) ^ D)⁻¹ := by ring

/-- `[f, Π]` maps `Conc (4 * D + 4)` to `Conc D`, gaining `(1 + d)^{-D}` where `f` is constant. -/
private lemma conc_projComm (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (f : ℂ → ℝ), IsUnitSymbol f →
    ∀ (z : ℂ) (d C : ℝ) (v : ℂ → ℂ), MemLp v 2 volume → 0 ≤ d → 0 ≤ C →
      Conc (4 * D + 4) C z v → (∀ w, ‖w - z‖ < d → f w = f z) →
        Conc D (c * C * ((1 + d) ^ D)⁻¹) z (projComm f v) := by
  obtain ⟨c₁, hc₁, hB⟩ := conc_bergProj (2 * D)
  obtain ⟨c₂, hc₂, hT⟩ := conc_toeplitz D
  refine ⟨2 * c₁ + c₂, by positivity, fun f hf z d C v hv hd hC hconc hconst => ?_⟩
  rw [projComm_shift hf hv (f z)]
  have hle2 : ∀ w, |f w - f z| ≤ 2 := fun w => by
    calc |f w - f z| ≤ |f w| + |f z| := abs_sub (f w) (f z)
      _ ≤ 1 + 1 := add_le_add (hf.le_one w) (hf.le_one z)
      _ = 2 := by norm_num
  have hzero : ∀ w, ‖w - z‖ < d → f w - f z = 0 := fun w hw => sub_eq_zero.mpr (hconst w hw)
  have hterm1 : Conc D (2 * (c₁ * C) * ((1 + d) ^ D)⁻¹) z
      (fun w => ((f w - f z : ℝ) : ℂ) * bergProj v w) :=
    conc_mul_two D hd (mul_nonneg hc₁.le hC)
      (hB z C v hC (hconc.mono_order hC (by omega))) hle2 hzero
  have hterm2 : Conc D (c₂ * C * ((1 + d) ^ D)⁻¹) z (toeplitz (fun w => f w - f z) v) :=
    hT z d C v (fun w => f w - f z) hd hC (hconc.mono_order hC (by omega))
      (fun w => by linarith [hle2 w, norm_nonneg (w - z)]) hzero
  exact (hterm1.sub hterm2).mono_const (le_of_eq (by ring))

/-- Concentration of one term `[f, Π] e [g, Π] k_z` at any order `E`. -/
private lemma conc_contactTerm (E : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f g e : ℂ → ℝ, IsUnitSymbol f → IsUnitSymbol g → IsUnitSymbol e →
      ∀ (z : ℂ) (d d' s : ℝ), 0 ≤ d → 0 ≤ d' → 0 ≤ s →
        (∀ v, ‖v - z‖ < d → f v = f z) → (∀ v, ‖v - z‖ < d' → g v = g z) →
        (∀ v, ‖v - z‖ < s → e v = 0) →
          Conc E (c * (((1 + d) ^ E)⁻¹ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E)⁻¹)) z
            (contactTerm f g e (coherentState z)) := by
  let E₁ : ℕ := 4 * E + 4
  let E₂ : ℕ := 2 * E₁
  let E₃ : ℕ := 4 * E₂ + 4
  obtain ⟨c₁, hc₁, hP1⟩ := conc_projComm E
  obtain ⟨c₂, hc₂, hP2⟩ := conc_projComm E₂
  obtain ⟨C₀, hC₀, hcoh⟩ := conc_coherentState E₃
  refine ⟨c₁ * c₂ * C₀, by positivity,
    fun f g e hf hg he z d d' s hd hd' hs hfd hgd hes => ?_⟩
  have hlp0 : MemLp (coherentState z) 2 volume := isLLL_memLp (isLLL_coherentState' z)
  have hg1 : Conc E₂ (c₂ * C₀ * ((1 + d') ^ E₂)⁻¹) z (projComm g (coherentState z)) :=
    hP2 g hg z d' C₀ (coherentState z) hlp0 hd' hC₀.le (hcoh z) hgd
  have hg2 : Conc E₂ (c₂ * C₀ * ((1 + d') ^ E)⁻¹) z (projComm g (coherentState z)) :=
    hg1.mono_const (mul_le_mul_of_nonneg_left (inv_pow_le_of_le hd' (by omega)) (by positivity))
  have he1 : Conc E₁ (c₂ * C₀ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E₁)⁻¹) z
      (fun w => (e w : ℂ) * projComm g (coherentState z) w) :=
    conc_mul E₁ hs (by positivity) hg2 he.le_one hes
  have he2 : Conc E₁ (c₂ * C₀ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E)⁻¹) z
      (fun w => (e w : ℂ) * projComm g (coherentState z) w) :=
    he1.mono_const (mul_le_mul_of_nonneg_left (inv_pow_le_of_le hs (by omega)) (by positivity))
  have hlp1 : MemLp (fun w => (e w : ℂ) * projComm g (coherentState z) w) 2 volume :=
    he.memLp (memLp_projComm hg hlp0)
  have hf1 : Conc E (c₁ * (c₂ * C₀ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E)⁻¹) * ((1 + d) ^ E)⁻¹) z
      (contactTerm f g e (coherentState z)) :=
    hP1 f hf z d _ _ hlp1 hd (by positivity) he2 hfd
  exact hf1.mono_const (le_of_eq (by ring))

/-- Localization of the coherent rows. -/
theorem conc_contactGen (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ f g e : ℂ → ℝ, IsUnitSymbol f → IsUnitSymbol g → IsUnitSymbol e →
    ∀ (z : ℂ) (d d' s : ℝ), 0 ≤ d → 0 ≤ d' → 0 ≤ s → (∀ v, ‖v - z‖ < d → f v = f z) →
      (∀ v, ‖v - z‖ < d' → g v = g z) → (∀ v, ‖v - z‖ < s → e v = 0) →
        Conc D (c * (((1 + d) ^ D)⁻¹ * ((1 + d') ^ D)⁻¹ * ((1 + s) ^ D)⁻¹)) z
          (contactGen f g e (coherentState z)) := by
  let E : ℕ := 2 * D + 4
  obtain ⟨c₁, hc₁, hT⟩ := conc_contactTerm E
  obtain ⟨c₂, hc₂, hB⟩ := conc_bergProj D
  refine ⟨2 * c₂ * c₁, by positivity,
    fun f g e hf hg he z d d' s hd hd' hs hfd hgd hes => ?_⟩
  have h1 := hT f g e hf hg he z d d' s hd hd' hs hfd hgd hes
  have h2 : Conc E (c₁ * (((1 + d) ^ E)⁻¹ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E)⁻¹)) z
      (contactTerm g f e (coherentState z)) :=
    (hT g f e hg hf he z d' d s hd' hd hs hgd hfd hes).mono_const (le_of_eq (by ring))
  have hbody : Conc E (2 * c₁ * (((1 + d) ^ E)⁻¹ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E)⁻¹)) z
      (contactBody f g e (coherentState z)) :=
    (h1.sub h2).mono_const (le_of_eq (by ring))
  have hgen := hB z _ (contactBody f g e (coherentState z)) (by positivity) hbody
  have hprod : ((1 + d) ^ E)⁻¹ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E)⁻¹ ≤
      ((1 + d) ^ D)⁻¹ * ((1 + d') ^ D)⁻¹ * ((1 + s) ^ D)⁻¹ := by
    have h12 : ((1 + d) ^ E)⁻¹ * ((1 + d') ^ E)⁻¹ ≤ ((1 + d) ^ D)⁻¹ * ((1 + d') ^ D)⁻¹ :=
      mul_le_mul (inv_pow_le_of_le hd (by omega)) (inv_pow_le_of_le hd' (by omega))
        (by positivity) (by positivity)
    exact mul_le_mul h12 (inv_pow_le_of_le hs (by omega)) (by positivity) (by positivity)
  have hconst : c₂ * (2 * c₁ * (((1 + d) ^ E)⁻¹ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E)⁻¹)) ≤
      2 * c₂ * c₁ * (((1 + d) ^ D)⁻¹ * ((1 + d') ^ D)⁻¹ * ((1 + s) ^ D)⁻¹) := by
    calc c₂ * (2 * c₁ * (((1 + d) ^ E)⁻¹ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E)⁻¹))
        = 2 * c₂ * c₁ * (((1 + d) ^ E)⁻¹ * ((1 + d') ^ E)⁻¹ * ((1 + s) ^ E)⁻¹) := by ring
      _ ≤ 2 * c₂ * c₁ * (((1 + d) ^ D)⁻¹ * ((1 + d') ^ D)⁻¹ * ((1 + s) ^ D)⁻¹) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
  exact hgen.mono_const hconst

/-! ## The case `e = 1` -/

/-- `Π [g, Π] u = 0` for `u ∈ H_LLL`. -/
private lemma bergProj_projComm_of_isLLL {g : ℂ → ℝ} (hg : IsUnitSymbol g) {u : ℂ → ℂ} (hu : IsLLL u) :
    bergProj (projComm g u) = fun _ => 0 := by
  have hgu : MemLp (fun w => (g w : ℂ) * u w) 2 volume := hg.memLp (isLLL_memLp hu)
  have hproj : projComm g u =
      fun w => (g w : ℂ) * u w + (-1 : ℂ) * bergProj (fun x => (g x : ℂ) * u x) w := by
    ext w
    simp only [projComm, bergProj_self hu]
    ring
  rw [hproj, bergProj_add_smul hgu (memLp_bergProj' hgu) (-1 : ℂ),
    bergProj_self (isLLL_bergProj hgu)]
  ext w
  ring

/-- For `e = 1`, `[f, Π] [g, Π] u = Π (f Π (g u)) - Π (f g u)` on `H_LLL`. -/
private lemma contactTerm_one {f g : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) {u : ℂ → ℂ}
    (hu : IsLLL u) :
    contactTerm f g (fun _ => 1) u =
      fun z => toeplitz f (toeplitz g u) z - bergProj (fun w => (f w : ℂ) * ((g w : ℂ) * u w)) z := by
  have h1 : (fun w => ((1 : ℝ) : ℂ) * projComm g u w) = projComm g u := by
    ext w
    simp
  have hterm : contactTerm f g (fun _ => 1) u = projComm f (projComm g u) := by
    unfold contactTerm
    rw [h1]
  have hgu : MemLp (fun w => (g w : ℂ) * u w) 2 volume := hg.memLp (isLLL_memLp hu)
  have hfgu : MemLp (fun w => (f w : ℂ) * ((g w : ℂ) * u w)) 2 volume := hf.memLp hgu
  have hftgu : MemLp (fun w => (f w : ℂ) * toeplitz g u w) 2 volume :=
    hf.memLp (memLp_bergProj' hgu)
  have hmul : (fun w => (f w : ℂ) * projComm g u w) =
      fun w => (f w : ℂ) * ((g w : ℂ) * u w) + (-1 : ℂ) * ((f w : ℂ) * toeplitz g u w) := by
    ext w
    simp only [projComm, toeplitz, bergProj_self hu]
    ring
  ext z
  rw [hterm]
  change (f z : ℂ) * bergProj (projComm g u) z -
      bergProj (fun w => (f w : ℂ) * projComm g u w) z =
    toeplitz f (toeplitz g u) z - bergProj (fun w => (f w : ℂ) * ((g w : ℂ) * u w)) z
  rw [bergProj_projComm_of_isLLL hg hu, hmul, bergProj_add_smul hfgu hftgu (-1 : ℂ)]
  simp only [mul_zero, zero_sub, toeplitz]
  ring

/-- Without the cut-off `e` the contact operator is the commutator of the two Toeplitz operators. -/
theorem contactGen_one {f g : ℂ → ℝ} (hf : IsUnitSymbol f) (hg : IsUnitSymbol g) {u : ℂ → ℂ} (hu : IsLLL u) :
    contactGen f g (fun _ => 1) u = commOp f g u := by
  have hcomm : (fun w => (f w : ℂ) * ((g w : ℂ) * u w)) =
      fun w => (g w : ℂ) * ((f w : ℂ) * u w) := by
    ext w
    ring
  have hbody : contactBody f g (fun _ => 1) u = commOp f g u := by
    ext z
    simp only [contactBody, contactTerm_one hf hg hu, contactTerm_one hg hf hu, hcomm, commOp]
    ring
  change bergProj (contactBody f g (fun _ => 1) u) = commOp f g u
  rw [hbody]
  exact bergProj_self ((isLLLOp_commOp hf hg).lll u hu)

/-! ## Continuity in the three symbols -/

/-- The Bergman projection preserves differences of square-integrable functions. -/
private lemma bergProj_sub {u v : ℂ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    bergProj (fun x => u x - v x) = fun x => bergProj u x - bergProj v x := by
  have h : (fun x => u x - v x) = fun x => u x + (-1 : ℂ) * v x := by
    ext x
    ring
  rw [h, bergProj_add_smul hu hv (-1 : ℂ)]
  ext x
  ring

/-- For each `w`, the Bergman kernel `x ↦ Π(w, x)` is a.e. strongly measurable. -/
private lemma aestronglyMeasurable_bergmanKernel (w : ℂ) :
    AEStronglyMeasurable (bergmanKernel w) volume := by
  have heq : bergmanKernel w =
      fun x => ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * conj (coherentState w x) :=
    funext (bergmanKernel_eq w)
  have hconj : Continuous fun x : ℂ => conj x := by
    have h : (fun x : ℂ => conj x) = Complex.conjCLE := by
      ext x
      simp
    rw [h]
    exact Complex.conjCLE.continuous
  rw [heq]
  have hcoh : AEStronglyMeasurable (coherentState w) volume :=
    (isLLL_memLp (isLLL_coherentState' w)).aestronglyMeasurable
  exact (hconj.comp_aestronglyMeasurable hcoh).const_mul _

/-- Uniform fourth-order concentration and pointwise convergence give pointwise convergence of `Π`. -/
private lemma tendsto_bergProj_of_conc {v : ℕ → ℂ → ℂ} {v₀ : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hmeas : ∀ n, AEStronglyMeasurable (v n) volume) (hC : 0 ≤ C)
    (hbd : ∀ n, Conc 4 C z (v n))
    (hlim : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (v₀ x))) (w : ℂ) :
    Tendsto (fun n => bergProj (v n) w) atTop (𝓝 (bergProj v₀ w)) := by
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
  have hdom : Integrable fun x : ℂ => ((2 * Real.pi)⁻¹ * C) * ((1 + ‖x - z‖) ^ 4)⁻¹ :=
    (Abstract.integrable_decay z).const_mul ((2 * Real.pi)⁻¹ * C)
  exact tendsto_integral_of_dominated_convergence
    (fun x : ℂ => ((2 * Real.pi)⁻¹ * C) * ((1 + ‖x - z‖) ^ 4)⁻¹)
    (fun n => (aestronglyMeasurable_bergmanKernel w).mul (hmeas n))
    hdom
    (fun n => Filter.Eventually.of_forall fun x => by
      have hexp : Real.exp (-(‖w - x‖ ^ 2 / 4)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [sq_nonneg ‖w - x‖]
      have hker : ‖bergmanKernel w x‖ ≤ (2 * Real.pi)⁻¹ := by
        rw [norm_bergmanKernel]
        calc (2 * Real.pi)⁻¹ * Real.exp (-(‖w - x‖ ^ 2 / 4))
            ≤ (2 * Real.pi)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp hpi
          _ = (2 * Real.pi)⁻¹ := mul_one _
      calc ‖bergmanKernel w x * v n x‖
          = ‖bergmanKernel w x‖ * ‖v n x‖ := norm_mul _ _
        _ ≤ (2 * Real.pi)⁻¹ * (C * ((1 + ‖x - z‖) ^ 4)⁻¹) :=
            mul_le_mul hker (hbd n x) (norm_nonneg _) hpi
        _ = ((2 * Real.pi)⁻¹ * C) * ((1 + ‖x - z‖) ^ 4)⁻¹ := by ring)
    (Filter.Eventually.of_forall fun x => (hlim x).const_mul (bergmanKernel w x))

/-- Pointwise convergence of `[f_n, Π] v_n` under a uniform fourth-order concentration bound. -/
private lemma tendsto_projComm_of_conc {f : ℕ → ℂ → ℝ} {f₀ : ℂ → ℝ} {v : ℕ → ℂ → ℂ} {v₀ : ℂ → ℂ}
    {C : ℝ} {z : ℂ} (hf : ∀ n, IsUnitSymbol (f n))
    (hf' : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (f₀ w)))
    (hv : ∀ n, MemLp (v n) 2 volume) (hC : 0 ≤ C) (hbd : ∀ n, Conc 4 C z (v n))
    (hv' : ∀ w, Tendsto (fun n => v n w) atTop (𝓝 (v₀ w))) (w : ℂ) :
    Tendsto (fun n => projComm (f n) (v n) w) atTop (𝓝 (projComm f₀ v₀ w)) := by
  have h1 : Tendsto (fun n => (f n w : ℂ) * bergProj (v n) w) atTop
      (𝓝 ((f₀ w : ℂ) * bergProj v₀ w)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hf' w)).mul
      (tendsto_bergProj_of_conc (fun n => (hv n).aestronglyMeasurable) hC hbd hv' w)
  have hfv_bd : ∀ n, Conc 4 C z fun x => (f n x : ℂ) * v n x := fun n x => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |f n x| * ‖v n x‖
        ≤ 1 * (C * ((1 + ‖x - z‖) ^ 4)⁻¹) :=
          mul_le_mul ((hf n).le_one x) (hbd n x) (norm_nonneg _) zero_le_one
      _ = C * ((1 + ‖x - z‖) ^ 4)⁻¹ := one_mul _
  have hfv_lim : ∀ x, Tendsto (fun n => (f n x : ℂ) * v n x) atTop (𝓝 ((f₀ x : ℂ) * v₀ x)) :=
    fun x => (Complex.continuous_ofReal.continuousAt.tendsto.comp (hf' x)).mul (hv' x)
  have h2 : Tendsto (fun n => bergProj (fun x => (f n x : ℂ) * v n x) w) atTop
      (𝓝 (bergProj (fun x => (f₀ x : ℂ) * v₀ x) w)) :=
    tendsto_bergProj_of_conc (fun n => ((hf n).memLp (hv n)).aestronglyMeasurable) hC hfv_bd
      hfv_lim w
  exact h1.sub h2

/-- Uniform fourth-order concentration for `[g, Π] k_z`. -/
private lemma conc_projComm_coherentState_four : ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℝ, IsUnitSymbol g →
    ∀ z, Conc 4 C z (projComm g (coherentState z)) := by
  obtain ⟨c, hc, hP⟩ := conc_projComm 4
  obtain ⟨C₀, hC₀, hcoh⟩ := conc_coherentState 20
  refine ⟨c * C₀, by positivity, fun g hg z => ?_⟩
  have hbd := hP g hg z 0 C₀ (coherentState z) (isLLL_memLp (isLLL_coherentState' z))
    le_rfl hC₀.le (hcoh z) (fun v hv => absurd hv (not_lt.mpr (norm_nonneg _)))
  simpa using hbd

/-- Uniform fourth-order concentration for `contactBody f g e (coherentState z)`. -/
private lemma conc_contactBody_four : ∃ C : ℝ, 0 < C ∧ ∀ f g e : ℂ → ℝ,
    IsUnitSymbol f → IsUnitSymbol g → IsUnitSymbol e → ∀ z, Conc 4 C z (contactBody f g e (coherentState z)) := by
  obtain ⟨c, hc, hT⟩ := conc_contactTerm 4
  refine ⟨2 * c, by positivity, fun f g e hf hg he z => ?_⟩
  have hv : ∀ v : ℂ, ‖v - z‖ < (0 : ℝ) → False := fun v h => (not_lt.mpr (norm_nonneg _)) h
  have h1 : Conc 4 c z (contactTerm f g e (coherentState z)) := by
    simpa using hT f g e hf hg he z 0 0 0 le_rfl le_rfl le_rfl
      (fun v h => (hv v h).elim) (fun v h => (hv v h).elim) (fun v h => (hv v h).elim)
  have h2 : Conc 4 c z (contactTerm g f e (coherentState z)) := by
    simpa using hT g f e hg hf he z 0 0 0 le_rfl le_rfl le_rfl
      (fun v h => (hv v h).elim) (fun v h => (hv v h).elim) (fun v h => (hv v h).elim)
  exact (h1.sub h2).mono_const (le_of_eq (by ring))

/-- Pointwise convergence of `contactTerm (f n) (g n) (e n) (coherentState z)`. -/
private lemma tendsto_contactTerm_pointwise {f g e : ℕ → ℂ → ℝ} {f₀ g₀ e₀ : ℂ → ℝ}
    (hf : ∀ n, IsUnitSymbol (f n)) (hg : ∀ n, IsUnitSymbol (g n)) (he : ∀ n, IsUnitSymbol (e n))
    (hf' : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (f₀ w)))
    (hg' : ∀ w, Tendsto (fun n => g n w) atTop (𝓝 (g₀ w)))
    (he' : ∀ w, Tendsto (fun n => e n w) atTop (𝓝 (e₀ w))) (z w : ℂ) :
    Tendsto (fun n => contactTerm (f n) (g n) (e n) (coherentState z) w) atTop
      (𝓝 (contactTerm f₀ g₀ e₀ (coherentState z) w)) := by
  have hlp0 : MemLp (coherentState z) 2 volume := isLLL_memLp (isLLL_coherentState' z)
  obtain ⟨C₀, hC₀, hcoh⟩ := conc_coherentState 4
  have hv₁ : ∀ x, Tendsto (fun n => projComm (g n) (coherentState z) x) atTop
      (𝓝 (projComm g₀ (coherentState z) x)) :=
    tendsto_projComm_of_conc hg hg' (fun _ => hlp0) hC₀.le (fun _ => hcoh z)
      (fun _ => tendsto_const_nhds)
  obtain ⟨C₁, hC₁, hP1⟩ := conc_projComm_coherentState_four
  have hv₂_bd : ∀ n, Conc 4 C₁ z (fun x => (e n x : ℂ) * projComm (g n) (coherentState z) x) :=
    fun n x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |e n x| * ‖projComm (g n) (coherentState z) x‖
          ≤ 1 * (C₁ * ((1 + ‖x - z‖) ^ 4)⁻¹) :=
            mul_le_mul ((he n).le_one x) (hP1 (g n) (hg n) z x) (norm_nonneg _) zero_le_one
        _ = C₁ * ((1 + ‖x - z‖) ^ 4)⁻¹ := one_mul _
  have hv₂ : ∀ x, Tendsto (fun n => (e n x : ℂ) * projComm (g n) (coherentState z) x) atTop
      (𝓝 ((e₀ x : ℂ) * projComm g₀ (coherentState z) x)) := fun x =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (he' x)).mul (hv₁ x)
  exact tendsto_projComm_of_conc hf hf' (fun n => (he n).memLp (memLp_projComm (hg n) hlp0))
    hC₁.le hv₂_bd hv₂ w

/-- Uniform fourth-order concentration and pointwise convergence give `L²` convergence. -/
private lemma tendsto_integral_sq_sub_of_conc {h : ℕ → ℂ → ℂ} {h₀ : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hC : 0 ≤ C) (hh : ∀ n, MemLp (h n) 2 volume) (hh₀ : MemLp h₀ 2 volume)
    (hbd : ∀ n, Conc 4 C z (h n)) (hbd₀ : Conc 4 C z h₀)
    (hlim : ∀ w, Tendsto (fun n => h n w) atTop (𝓝 (h₀ w))) :
    Tendsto (fun n => ∫ w, ‖h n w - h₀ w‖ ^ 2) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEStronglyMeasurable (fun w => ‖h n w - h₀ w‖ ^ 2) volume :=
    fun n => ((hh n).sub hh₀).integrable_sq_norm.aestronglyMeasurable
  have hdom : Integrable fun w : ℂ => (2 * C) ^ 2 * ((1 + ‖w - z‖) ^ 4)⁻¹ :=
    (Abstract.integrable_decay z).const_mul ((2 * C) ^ 2)
  have hconv : Tendsto (fun n => ∫ w, ‖h n w - h₀ w‖ ^ 2) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence
      (fun w : ℂ => (2 * C) ^ 2 * ((1 + ‖w - z‖) ^ 4)⁻¹)
      hmeas
      hdom
      (fun n => Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        let dec : ℝ := ((1 + ‖w - z‖) ^ 4)⁻¹
        have h1 : ‖h n w - h₀ w‖ ≤ 2 * C * dec := by
          calc ‖h n w - h₀ w‖ ≤ ‖h n w‖ + ‖h₀ w‖ := norm_sub_le _ _
            _ ≤ C * dec + C * dec := add_le_add (hbd n w) (hbd₀ w)
            _ = 2 * C * dec := by ring
        have h1r : 1 ≤ 1 + ‖w - z‖ := le_add_of_nonneg_right (norm_nonneg _)
        have hsq1 : 1 ≤ (1 + ‖w - z‖) ^ 2 := by nlinarith
        have hge1 : 1 ≤ (1 + ‖w - z‖) ^ 4 := by nlinarith
        have hdec_le : dec ≤ 1 := (inv_anti₀ zero_lt_one hge1).trans_eq inv_one
        have hdec_nn : 0 ≤ dec := inv_nonneg.mpr (by linarith)
        have hsq : ‖h n w - h₀ w‖ ^ 2 ≤ (2 * C * dec) ^ 2 := by
          nlinarith [norm_nonneg (h n w - h₀ w)]
        have hdec_sq : dec ^ 2 ≤ dec := by nlinarith
        calc ‖h n w - h₀ w‖ ^ 2
            ≤ (2 * C * dec) ^ 2 := hsq
          _ = (2 * C) ^ 2 * dec ^ 2 := by ring
          _ ≤ (2 * C) ^ 2 * dec := mul_le_mul_of_nonneg_left hdec_sq (sq_nonneg _))
      (Filter.Eventually.of_forall fun w => by
        have ht : Tendsto (fun n => ‖h n w - h₀ w‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp (hlim w)
        simpa [sq] using ht.mul ht)
  simpa using hconv

/-- Continuity in the three functions, for pointwise convergence. -/
theorem tendsto_field_contactGen {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}
    (hη : IsCutoff η) {f g e : ℕ → ℂ → ℝ} {f₀ g₀ e₀ : ℂ → ℝ} (hf : ∀ n, IsUnitSymbol (f n))
    (hg : ∀ n, IsUnitSymbol (g n)) (he : ∀ n, IsUnitSymbol (e n)) (hf₀ : IsUnitSymbol f₀) (hg₀ : IsUnitSymbol g₀)
    (he₀ : IsUnitSymbol e₀) (hf' : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (f₀ w)))
    (hg' : ∀ w, Tendsto (fun n => g n w) atTop (𝓝 (g₀ w)))
    (he' : ∀ w, Tendsto (fun n => e n w) atTop (𝓝 (e₀ w))) (z : ℂ) :
    Tendsto (fun n => F.field η (contactGen (f n) (g n) (e n) (coherentState z))) atTop
      (𝓝 (F.field η (contactGen f₀ g₀ e₀ (coherentState z)))) := by
  have hlp0 : MemLp (coherentState z) 2 volume := isLLL_memLp (isLLL_coherentState' z)
  let h : ℕ → ℂ → ℂ := fun n => contactBody (f n) (g n) (e n) (coherentState z)
  let h₀ : ℂ → ℂ := contactBody f₀ g₀ e₀ (coherentState z)
  have hh : ∀ n, MemLp (h n) 2 volume := fun n => memLp_contactBody (hf n) (hg n) (he n) hlp0
  have hh₀ : MemLp h₀ 2 volume := memLp_contactBody hf₀ hg₀ he₀ hlp0
  obtain ⟨C, hC, hCbd⟩ := conc_contactBody_four
  have hlim : ∀ w, Tendsto (fun n => h n w) atTop (𝓝 (h₀ w)) := fun w =>
    (tendsto_contactTerm_pointwise hf hg he hf' hg' he' z w).sub
      (tendsto_contactTerm_pointwise hg hf he hg' hf' he' z w)
  have hL2 : Tendsto (fun n => ∫ w, ‖h n w - h₀ w‖ ^ 2) atTop (𝓝 0) :=
    tendsto_integral_sq_sub_of_conc hC.le hh hh₀
      (fun n => hCbd (f n) (g n) (e n) (hf n) (hg n) (he n) z)
      (hCbd f₀ g₀ e₀ hf₀ hg₀ he₀ z) hlim
  have hsqrt : Tendsto (fun n => Real.sqrt (∫ w, ‖h n w - h₀ w‖ ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => Real.sqrt (∫ w, ‖h n w - h₀ w‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hL2
    rwa [Real.sqrt_zero] at h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsqrt
  change ‖F.field η (bergProj (h n)) - F.field η (bergProj h₀)‖ ≤ _
  rw [← F.field_sub hη (isLLL_bergProj (hh n)) (isLLL_bergProj hh₀)]
  refine (norm_field_le' F hη (isLLL_sub (isLLL_bergProj (hh n)) (isLLL_bergProj hh₀))).trans ?_
  rw [← bergProj_sub (hh n) hh₀]
  refine (Real.sqrt_le_sqrt (braket_bergProj_le ((hh n).sub hh₀))).trans_eq ?_
  rw [braket_self_re]
  rfl

end LaughlinFQHE.Plane
