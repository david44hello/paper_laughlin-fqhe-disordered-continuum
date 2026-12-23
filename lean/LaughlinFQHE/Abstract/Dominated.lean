/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Converge
public import LaughlinFQHE.Abstract.PairModel

/-!
# Pair interactions under a common bound

All pair interactions on the same modes whose coefficients obey the same decay bounds are
`TimeSystem`s over one dominating lattice system. The parameter `s ∈ [-1, 1]` multiplies the one-body
part. If the coefficients converge point by point, the systems converge.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology ComplexConjugate
open Filter MeasureTheory

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-! ## 1. The parameter -/

/-- The projection of the line onto `[-1, 1]`. -/
noncomputable def clamp (s : ℝ) : ℝ := max (-1) (min 1 s)

lemma abs_clamp_le (s : ℝ) : |clamp s| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clamp_of_abs_le {s : ℝ} (h : |s| ≤ 1) : clamp s = s := by
  rw [clamp, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

lemma clamp_zero : clamp 0 = 0 := clamp_of_abs_le (by simp)

lemma clamp_one : clamp 1 = 1 := clamp_of_abs_le (by simp)

lemma continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

lemma abs_clamp_sub_le (s s' : ℝ) : |clamp s - clamp s'| ≤ |s - s'| := by
  unfold clamp
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

/-! ## 2. The dominating lattice of an energy density -/

namespace DensityFamily

variable {ι T : Type*} [DecidableEq ι] (F : DensityFamily ι T 𝔅)

lemma integral_coeff_nonneg (X : T) : 0 ≤ ∫ z, ‖F.coeff z X‖ :=
  integral_nonneg fun z => norm_nonneg _

lemma norm_smul_one_le {b : ℝ} (hb : 0 ≤ b) : ‖b • (1 : 𝔅)‖ ≤ b := by
  rw [norm_smul, Real.norm_of_nonneg hb]
  refine mul_le_of_le_one_right hb ?_
  rcases subsingleton_or_nontrivial 𝔅 with h | h
  · rw [Subsingleton.elim (1 : 𝔅) 0, norm_zero]
    exact zero_le_one
  · exact CStarRing.norm_one.le

lemma le_norm_smul_one {b : ℝ} {A : 𝔅} (h : ‖A‖ ≤ b) : ‖A‖ ≤ ‖b • (1 : 𝔅)‖ := by
  rcases subsingleton_or_nontrivial 𝔅 with h1 | h1
  · rw [Subsingleton.elim A 0, norm_zero]
    exact norm_nonneg _
  · rwa [norm_smul, CStarRing.norm_one, mul_one, Real.norm_of_nonneg ((norm_nonneg _).trans h)]

/-- The lattice system with the terms `(∫ |c_X(z)| d²z) 1`. -/
noncomputable def domLattice : LatticeSystem ι T 𝔅 where
  pos := F.pos
  density := F.density
  card_le := F.card_le
  loc := F.loc
  loc_closed := F.loc_closed
  loc_mono := F.loc_mono
  term X := (∫ z, ‖F.coeff z X‖) • (1 : 𝔅)
  supp := F.supp
  diam := F.diam
  selfAdjoint X := (IsSelfAdjoint.all _).smul (.one 𝔅)
  supp_nonempty := F.supp_nonempty
  dist_le := F.dist_le_diam
  term_mem X := by
    rw [← Complex.coe_smul]
    exact (F.loc _).smul_mem (one_mem _) _
  comm X Y _ A _ := (Commute.one_left A).smul_left _
  moment D := 4 * F.cst (2 * D + 4) * decayInt
  moment_le D y J := by
    refine (Finset.sum_le_sum fun X _ => ?_).trans (F.moment_integral_le D y J)
    have h0 := F.diam_nonneg X
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (norm_smul_one_le (F.integral_coeff_nonneg X)) (Nat.cast_nonneg _)) (by positivity)

lemma sym_sub (c d : ℂ) (X : T) : F.sym c X - F.sym d X = F.sym (c - d) X := by
  rw [sym, sym, sym, ← smul_sub, sub_smul, star_sub]
  congr 1
  abel

lemma sym_real_mul (r : ℝ) (c : ℂ) (X : T) : F.sym ((r : ℂ) * c) X = r • F.sym c X := by
  rw [sym, sym, mul_smul, star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm,
    Complex.coe_smul]

end DensityFamily

/-! ## 3. Coefficients under the bounds of a pair model -/

/-- `inf_D b_D (1 + r)^{-D}`. -/
noncomputable def envelope (bd : ℕ → ℝ) (r : ℝ) : ℝ := ⨅ D, bd D * ((1 + r) ^ D)⁻¹

section Envelope

variable {bd : ℕ → ℝ} (hbd : ∀ D, 0 ≤ bd D) {r : ℝ} (hr : 0 ≤ r)
include hbd hr

lemma envelope_le (D : ℕ) : envelope bd r ≤ bd D * ((1 + r) ^ D)⁻¹ :=
  ciInf_le (f := fun D => bd D * ((1 + r) ^ D)⁻¹)
    ⟨0, Set.forall_mem_range.mpr fun D => mul_nonneg (hbd D) (by positivity)⟩ D

lemma envelope_nonneg : 0 ≤ envelope bd r :=
  le_ciInf fun D => mul_nonneg (hbd D) (by positivity)

end Envelope

lemma measurable_envelope (bd : ℕ → ℝ) : Measurable (envelope bd) :=
  Measurable.iInf fun D => by fun_prop

namespace PairModel

variable {ι : Type*} [DecidableEq ι]

/-- The pair model with the largest coefficients that the bounds of `P₀` allow. -/
noncomputable def dominating (P₀ : PairModel ι 𝔅) : PairModel ι 𝔅 where
  pos := P₀.pos
  density := P₀.density
  card_le := P₀.card_le
  a := P₀.a
  car := P₀.car
  f z x := (envelope P₀.bd ‖z - P₀.pos x‖ : ℂ)
  g z x := (envelope P₀.bd ‖z - P₀.pos x‖ : ℂ)
  measurable_f x := Complex.measurable_ofReal.comp ((measurable_envelope _).comp (by fun_prop))
  measurable_g x := Complex.measurable_ofReal.comp ((measurable_envelope _).comp (by fun_prop))
  bd := P₀.bd
  bd_nonneg := P₀.bd_nonneg
  f_le D z x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (envelope_nonneg P₀.bd_nonneg (norm_nonneg _))]
    exact envelope_le P₀.bd_nonneg (norm_nonneg _) D
  g_le D z x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (envelope_nonneg P₀.bd_nonneg (norm_nonneg _))]
    exact envelope_le P₀.bd_nonneg (norm_nonneg _) D
  w₂ _ := P₀.wt
  w₁ _ := P₀.wt
  measurable_w₂ := measurable_const
  measurable_w₁ := measurable_const
  wt := P₀.wt
  w₂_le _ := (abs_of_nonneg P₀.wt_nonneg).le
  w₁_le _ := (abs_of_nonneg P₀.wt_nonneg).le

/-- The dominating lattice system of all pair models under `P₀`. -/
noncomputable def roof (P₀ : PairModel ι 𝔅) : LatticeSystem ι (Index ι) 𝔅 :=
  P₀.dominating.family.domLattice

/-- Coefficients and weights that obey the bounds of `P₀`. -/
structure Coeffs (P₀ : PairModel ι 𝔅) where
  f : ℂ → ι → ℂ
  g : ℂ → ι → ℂ
  measurable_f : ∀ x, Measurable fun z => f z x
  measurable_g : ∀ x, Measurable fun z => g z x
  f_le : ∀ D z x, ‖f z x‖ ≤ P₀.bd D * ((1 + ‖z - P₀.pos x‖) ^ D)⁻¹
  g_le : ∀ D z x, ‖g z x‖ ≤ P₀.bd D * ((1 + ‖z - P₀.pos x‖) ^ D)⁻¹
  w₂ : ℂ → ℝ
  w₁ : ℂ → ℝ
  measurable_w₂ : Measurable w₂
  measurable_w₁ : Measurable w₁
  w₂_le : ∀ z, |w₂ z| ≤ P₀.wt
  w₁_le : ∀ z, |w₁ z| ≤ P₀.wt

namespace Coeffs

variable {P₀ : PairModel ι 𝔅} (c : Coeffs P₀)

/-- The pair model with the coefficients `c` and the one-body weight multiplied by `s`. -/
noncomputable def model (s : ℝ) : PairModel ι 𝔅 where
  pos := P₀.pos
  density := P₀.density
  card_le := P₀.card_le
  a := P₀.a
  car := P₀.car
  f := c.f
  g := c.g
  measurable_f := c.measurable_f
  measurable_g := c.measurable_g
  bd := P₀.bd
  bd_nonneg := P₀.bd_nonneg
  f_le := c.f_le
  g_le := c.g_le
  w₂ := c.w₂
  w₁ z := clamp s * c.w₁ z
  measurable_w₂ := c.measurable_w₂
  measurable_w₁ := c.measurable_w₁.const_mul _
  wt := P₀.wt
  w₂_le := c.w₂_le
  w₁_le z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_clamp_le s)).trans (c.w₁_le z)

lemma norm_f_le (z : ℂ) (x : ι) : ‖c.f z x‖ ≤ ‖P₀.dominating.f z x‖ := by
  change _ ≤ ‖((envelope P₀.bd ‖z - P₀.pos x‖ : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_of_nonneg (envelope_nonneg P₀.bd_nonneg (norm_nonneg _))]
  exact le_ciInf fun D => c.f_le D z x

lemma norm_g_le (z : ℂ) (x : ι) : ‖c.g z x‖ ≤ ‖P₀.dominating.g z x‖ := by
  change _ ≤ ‖((envelope P₀.bd ‖z - P₀.pos x‖ : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_of_nonneg (envelope_nonneg P₀.bd_nonneg (norm_nonneg _))]
  exact le_ciInf fun D => c.g_le D z x

/-- The coefficients of the monomials are dominated. -/
lemma norm_coeff_le (s : ℝ) (z : ℂ) (X : Index ι) :
    ‖(c.model s).coeff z X‖ ≤ ‖P₀.dominating.coeff z X‖ := by
  have hw : ∀ u : ℝ, |u| ≤ P₀.wt → ‖(u : ℂ)‖ ≤ ‖((P₀.wt : ℝ) : ℂ)‖ := fun u hu => by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg P₀.wt_nonneg]
    exact hu
  have hf := c.norm_f_le z
  have hg := c.norm_g_le z
  rcases X with X | X
  · simp only [coeff, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hw _ (c.w₂_le z)) (mul_le_mul (mul_le_mul (hf _) (hg _) (norm_nonneg _)
      (norm_nonneg _)) (mul_le_mul (hf _) (hg _) (norm_nonneg _) (norm_nonneg _)) (by positivity)
      (by positivity)) (by positivity) (norm_nonneg _)
  · simp only [coeff, norm_mul (_ : ℂ) (_ * _), norm_mul (starRingEnd ℂ _), RCLike.norm_conj]
    exact mul_le_mul (hw _ ((c.model s).w₁_le z)) (mul_le_mul (hg _) (hg _) (norm_nonneg _)
      (norm_nonneg _)) (by positivity) (norm_nonneg _)

/-- The integrated coefficient `∫ c_X(z) d²z` at the parameter `s`. -/
noncomputable def tot (s : ℝ) (X : Index ι) : ℂ := (c.model s).family.total X

lemma norm_tot_le (s : ℝ) (X : Index ι) :
    ‖c.tot s X‖ ≤ ∫ z, ‖P₀.dominating.family.coeff z X‖ :=
  (norm_integral_le_integral_norm _).trans (integral_mono ((c.model s).family.integrable_coeff X).norm
    (P₀.dominating.family.integrable_coeff X).norm fun z => c.norm_coeff_le s z X)

lemma tot_inl (s : ℝ) (X : (ι × ι) × (ι × ι)) : c.tot s (Sum.inl X) = c.tot 1 (Sum.inl X) := rfl

lemma tot_inr (s : ℝ) (X : ι × ι) :
    c.tot s (Sum.inr X) = (clamp s : ℂ) * c.tot 1 (Sum.inr X) := by
  rw [tot, tot, DensityFamily.total, DensityFamily.total, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change ((clamp s * c.w₁ z : ℝ) : ℂ) * _ = (clamp s : ℂ) * (((clamp 1 * c.w₁ z : ℝ) : ℂ) * _)
  rw [clamp_one, one_mul, Complex.ofReal_mul, mul_assoc]
  rfl

/-- The term `X` at the parameter `s`. -/
noncomputable def tm (s : ℝ) (X : Index ι) : 𝔅 := (c.model s).family.lattice.term X

lemma tm_eq (s : ℝ) (X : Index ι) : c.tm s X = P₀.dominating.family.sym (c.tot s X) X := rfl

lemma tm_inl (s : ℝ) (X : (ι × ι) × (ι × ι)) : c.tm s (Sum.inl X) = c.tm 1 (Sum.inl X) := by
  rw [tm_eq, tm_eq, c.tot_inl s]

/-- The one-body part of the term `X` at the parameter one. -/
noncomputable def ob (X : Index ι) : 𝔅 := c.tm 1 X - c.tm 0 X

lemma tm_zero_inr (X : ι × ι) : c.tm 0 (Sum.inr X) = 0 := by
  rw [tm_eq, tot_inr, clamp_zero, DensityFamily.sym_real_mul, zero_smul]

lemma ob_inl (X : (ι × ι) × (ι × ι)) : c.ob (Sum.inl X) = 0 := by
  rw [ob, c.tm_inl 0, sub_self]

lemma ob_inr (X : ι × ι) : c.ob (Sum.inr X) = c.tm 1 (Sum.inr X) := by
  rw [ob, tm_zero_inr, sub_zero]

/-- The terms are affine in the parameter. -/
lemma tm_affine (s : ℝ) (X : Index ι) : c.tm s X = c.tm 0 X + clamp s • c.ob X := by
  rcases X with X | X
  · rw [ob_inl, smul_zero, add_zero, c.tm_inl s, c.tm_inl 0]
  · rw [ob_inr, tm_zero_inr, zero_add, tm_eq, tot_inr, DensityFamily.sym_real_mul, tm_eq]

lemma norm_tm_le (s : ℝ) (X : Index ι) : ‖c.tm s X‖ ≤ ‖P₀.roof.term X‖ :=
  DensityFamily.le_norm_smul_one ((P₀.dominating.family.norm_sym_le _ X).trans (c.norm_tot_le s X))

lemma norm_ob_le (X : Index ι) : ‖c.ob X‖ ≤ ‖P₀.roof.term X‖ := by
  rcases X with X | X
  · rw [ob_inl, norm_zero]
    exact norm_nonneg _
  · rw [ob_inr]
    exact c.norm_tm_le 1 _

/-- The pair model with the parameter `s` as a system under the roof. -/
noncomputable def sys : TimeSystem P₀.roof where
  term X s := c.tm s X
  continuous X := by
    have h1 : (fun s => c.tm s X) = fun s => c.tm 0 X + clamp s • c.ob X :=
      funext fun s => c.tm_affine s X
    change Continuous fun s => c.tm s X
    rw [h1]
    exact continuous_const.add (continuous_clamp.smul continuous_const)
  selfAdjoint X s := (c.model s).family.lattice.selfAdjoint X
  norm_le X s := c.norm_tm_le s X
  term_mem X s := (c.model s).family.lattice.term_mem X
  comm X s := (c.model s).family.lattice.comm X

/-- The one-body part as a system under the roof. -/
noncomputable def pot : TimeSystem P₀.roof where
  term X _ := c.ob X
  continuous X := continuous_const
  selfAdjoint X _ := (c.sys.selfAdjoint X 1).sub (c.sys.selfAdjoint X 0)
  norm_le X _ := c.norm_ob_le X
  term_mem X _ := sub_mem (c.sys.term_mem X 1) (c.sys.term_mem X 0)
  comm X _ Y hY A hA := (c.sys.comm X 1 Y hY A hA).sub_left (c.sys.comm X 0 Y hY A hA)

lemma sys_isLip : c.sys.IsLip := fun X s s' => by
  change ‖c.tm s X - c.tm s' X‖ ≤ _
  rw [c.tm_affine s, c.tm_affine s', add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul (abs_clamp_sub_le s s') (c.norm_ob_le X) (norm_nonneg _) (abs_nonneg _)

/-- The one-body part does not depend on the parameter. -/
lemma pot_isLip : c.pot.IsLip := fun X s s' => by
  change ‖c.ob X - c.ob X‖ ≤ _
  rw [sub_self, norm_zero]
  positivity

/-! ## 4. Derivations and dynamics -/

variable {A B : 𝔅} {p : ℂ} {C : ℝ}

lemma locBd_model (s : ℝ) {D : ℕ} :
    (c.model s).family.lattice.LocBd p D C B ↔ P₀.roof.LocBd p D C B :=
  ⟨fun h => ⟨h.pos, h.norm_le, h.far_le⟩, fun h => ⟨h.pos, h.norm_le, h.far_le⟩⟩

lemma flow_model (s t : ℝ) : (c.sys.slice s).flow t = (c.model s).family.lattice.flow t := rfl

/-- The derivation at the parameter `s` as an integral over the energy density. -/
lemma der_sys [Countable ι] (h : P₀.roof.LocBd p 4 C B) (s : ℝ) : (c.sys.slice s).der B =
    Complex.I • ∫ z, ((c.model s).energy z * B - B * (c.model s).energy z) := by
  have h1 := DensityFamily.der_eq_integral ((c.locBd_model s).mpr h)
  simp only [family_dens] at h1
  exact h1

/-- The derivation of the one-body part. -/
lemma der_pot [Nonempty ι] (h : P₀.roof.LocBd p 4 C B) (r : ℝ) :
    (c.pot.slice r).der B = (c.sys.slice 1).der B - (c.sys.slice 0).der B := by
  refine tendsto_nhds_unique ((c.pot.locBd_slice (s := r)).mpr h).tendsto_der
    ((((c.sys.locBd_slice (s := 1)).mpr h).tendsto_der.sub
      ((c.sys.locBd_slice (s := 0)).mpr h).tendsto_der).congr fun J => ?_)
  rw [← smul_sub]
  congr 1
  change (∑ X ∈ J, c.tm 1 X) * B - B * (∑ X ∈ J, c.tm 1 X) -
    ((∑ X ∈ J, c.tm 0 X) * B - B * ∑ X ∈ J, c.tm 0 X) =
      (∑ X ∈ J, c.ob X) * B - B * ∑ X ∈ J, c.ob X
  simp only [ob, Finset.sum_sub_distrib, sub_mul, mul_sub]
  abel

/-! ## 5. Convergence of the coefficients -/

/-- The coefficients of a sequence converge point by point. -/
structure Tends (cq : ℕ → Coeffs P₀) (c : Coeffs P₀) : Prop where
  f : ∀ z x, Tendsto (fun q => (cq q).f z x) atTop (𝓝 (c.f z x))
  g : ∀ z x, Tendsto (fun q => (cq q).g z x) atTop (𝓝 (c.g z x))
  w₂ : ∀ z, Tendsto (fun q => (cq q).w₂ z) atTop (𝓝 (c.w₂ z))
  w₁ : ∀ z, Tendsto (fun q => (cq q).w₁ z) atTop (𝓝 (c.w₁ z))

variable {c} {cq : ℕ → Coeffs P₀}

lemma Tends.tendsto_tot (h : Tends cq c) (X : Index ι) :
    Tendsto (fun q => (cq q).tot 1 X) atTop (𝓝 (c.tot 1 X)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖P₀.dominating.family.coeff z X‖)
    (fun q => ((cq q).model 1).family.integrable_coeff X |>.aestronglyMeasurable)
    (P₀.dominating.family.integrable_coeff X).norm
    (fun q => Eventually.of_forall fun z => (cq q).norm_coeff_le 1 z X)
    (Eventually.of_forall fun z => ?_)
  have hc : ∀ {u : ℕ → ℂ} {v : ℂ}, Tendsto u atTop (𝓝 v) →
      Tendsto (fun q => conj (u q)) atTop (𝓝 (conj v)) := fun hu =>
    (Complex.continuous_conj.tendsto _).comp hu
  rcases X with X | X
  · exact ((Complex.continuous_ofReal.tendsto _).comp (h.w₂ z)).mul
      ((hc ((h.f z _).mul (h.g z _))).mul ((h.f z _).mul (h.g z _)))
  · exact ((Complex.continuous_ofReal.tendsto _).comp ((h.w₁ z).const_mul (clamp 1))).mul
      ((hc (h.g z _)).mul (h.g z _))

/-- **Pointwise convergence of the coefficients gives convergence of the systems.** -/
theorem Tends.converges [Nontrivial 𝔅] (h : Tends cq c) :
    TimeSystem.Converges (fun q => (cq q).sys) c.sys ∧
      TimeSystem.Converges (fun q => (cq q).pot) c.pot := by
  have hnorm : ∀ X, ‖P₀.roof.term X‖ = ∫ z, ‖P₀.dominating.family.coeff z X‖ := fun X => by
    change ‖(∫ z, ‖P₀.dominating.family.coeff z X‖) • (1 : 𝔅)‖ = _
    rw [norm_smul, CStarRing.norm_one, mul_one,
      Real.norm_of_nonneg (P₀.dominating.family.integral_coeff_nonneg X)]
  have hb : ∀ q X, ‖(cq q).tot 1 X - c.tot 1 X‖ ≤ 2 * ‖P₀.roof.term X‖ := fun q X => by
    rw [hnorm]
    exact (norm_sub_le _ _).trans (by linarith [(cq q).norm_tot_le 1 X, c.norm_tot_le 1 X])
  have h0 : ∀ X, Tendsto (fun q => ‖(cq q).tot 1 X - c.tot 1 X‖) atTop (𝓝 0) := fun X =>
    tendsto_iff_norm_sub_tendsto_zero.mp (h.tendsto_tot X)
  have h1 : ∀ q X, ‖(cq q).tm 1 X - c.tm 1 X‖ ≤ ‖(cq q).tot 1 X - c.tot 1 X‖ := fun q X => by
    rw [tm_eq, tm_eq, DensityFamily.sym_sub]
    exact P₀.dominating.family.norm_sym_le _ X
  refine ⟨⟨fun q X => ‖(cq q).tot 1 X - c.tot 1 X‖, fun q => ⟨fun X => norm_nonneg _,
    fun X s => ?_, hb q⟩, h0⟩, ⟨fun q X => ‖(cq q).tot 1 X - c.tot 1 X‖, fun q =>
      ⟨fun X => norm_nonneg _, fun X s => ?_, hb q⟩, h0⟩⟩
  · change ‖(cq q).tm s X - c.tm s X‖ ≤ _
    rcases X with X | X
    · rw [(cq q).tm_inl s, c.tm_inl s]
      exact h1 q _
    · rw [tm_affine, tm_affine c, ob_inr, ob_inr, tm_zero_inr, tm_zero_inr, zero_add, zero_add,
        ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_clamp_le s)).trans (h1 q _)
  · change ‖(cq q).ob X - c.ob X‖ ≤ _
    rcases X with X | X
    · rw [ob_inl, ob_inl, sub_self, norm_zero]
      exact norm_nonneg _
    · rw [ob_inr, ob_inr]
      exact h1 q _

end Coeffs

end PairModel

end LaughlinFQHE.Abstract
