/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FilteredTerms

/-!
# The derivation of the filtered generator

For an observable `B` localized to order four, the sum of the commutators of all pieces with `B` is
the time integral `∫ W(t) τ_t^{(s)}(δ_V(τ_{-t}^{(s)}(B))) dt`, where `δ_V` is the derivation of the terms
`V_n(s)`. No piece appears on the right-hand side.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology
open Filter MeasureTheory

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι]

namespace LatticeSystem

variable (Λ : LatticeSystem ι I 𝔅) [Nonempty I]

lemma flow_sum {κ : Type*} (J : Finset κ) {f : κ → 𝔅} (hf : ∀ n, f n ∈ Λ.quasi) (t : ℝ) :
    Λ.flow t (∑ n ∈ J, f n) = ∑ n ∈ J, Λ.flow t (f n) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h1 := Λ.norm_flow (zero_mem _) t
    rw [norm_zero] at h1
    exact norm_eq_zero.mp h1
  | insert n J hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn, Λ.flow_add (hf n) (sum_mem fun m _ => hf m), ih]

/-- The dynamics maps convergent sums to convergent sums. -/
lemma hasSum_flow {κ : Type*} {f : κ → 𝔅} {a : 𝔅} (hf : ∀ n, f n ∈ Λ.quasi) (h : HasSum f a)
    (t : ℝ) : HasSum (fun n => Λ.flow t (f n)) (Λ.flow t a) := by
  have ha : a ∈ Λ.quasi := Λ.quasi_closed.mem_of_tendsto h
    (Eventually.of_forall fun J => sum_mem fun n _ => hf n)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine (tendsto_iff_norm_sub_tendsto_zero.mp h).congr fun J => ?_
  have hJ : ∑ n ∈ J, f n ∈ Λ.quasi := sum_mem fun n _ => hf n
  rw [← Λ.flow_sum J hf, ← Λ.flow_sub hJ ha, Λ.norm_flow (sub_mem hJ ha)]

variable {Λ} in
/-- Localization at the time `t`, with the constant for the time `t`. -/
lemma LocBd.flow_tgrowth {A : 𝔅} {p : ℂ} {D : ℕ} (hD : 1 ≤ D) {C : ℝ} (h : Λ.LocBd p D C A)
    {t u : ℝ} (hu : |u| ≤ |t|) : Λ.LocBd p D (Λ.tgrowth D t * C) (Λ.flow u A) :=
  h.flow hD (Nat.le_add_left 1 _) (abs_le_ceil t hu)

end LatticeSystem

namespace TimeSystem

variable {Λ : LatticeSystem ι I 𝔅} (S V : TimeSystem Λ) {W : ℝ → ℝ} [Nonempty I]
  {p : ℂ} {C : ℝ} {B : 𝔅}

/-- The commutator with an evolved term is the evolved commutator with the term. -/
lemma flow_comm (n : I) (s t : ℝ) (hB : B ∈ Λ.quasi) :
    Complex.I • ((S.slice s).flow t (V.term n s) * B - B * (S.slice s).flow t (V.term n s)) =
      (S.slice s).flow t (Complex.I • (V.term n s * (S.slice s).flow (-t) B -
        (S.slice s).flow (-t) B * V.term n s)) := by
  have hV : V.term n s ∈ (S.slice s).quasi := V.term_mem_quasi n s
  have hB' : (S.slice s).flow (-t) B ∈ (S.slice s).quasi := (S.slice s).flow_mem_quasi hB (-t)
  have h1 : (S.slice s).flow t ((S.slice s).flow (-t) B) = B := by
    rw [← (S.slice s).flow_time_add hB, add_neg_cancel, (S.slice s).flow_zero hB]
  rw [(S.slice s).flow_smul (sub_mem (mul_mem hV hB') (mul_mem hB' hV)),
    (S.slice s).flow_sub (mul_mem hV hB') (mul_mem hB' hV), (S.slice s).flow_mul hV hB',
    (S.slice s).flow_mul hB' hV, h1]

/-- The commutators of all evolved terms with a localized observable. -/
lemma sum_flow_comm_le (h : Λ.LocBd p 4 C B) (s t : ℝ) (J : Finset I) :
    ∑ n ∈ J, ‖Complex.I • ((S.slice s).flow t (V.term n s) * B -
      B * (S.slice s).flow t (V.term n s))‖ ≤
        Λ.commConst * (Λ.growthConst 4 * C) * (1 + |t|) ^ 7 := by
  have hB : B ∈ Λ.quasi := h.mem_quasi (by norm_num)
  have hC := h.pos
  have hB' : Λ.LocBd p 4 (Λ.tgrowth 4 t * C) ((S.slice s).flow (-t) B) :=
    (S.locBd_slice (s := s)).mp (LatticeSystem.LocBd.flow_tgrowth (by norm_num)
      ((S.locBd_slice (s := s)).mpr h) (abs_neg t).le)
  have h1 : ∀ n ∈ J, ‖Complex.I • ((S.slice s).flow t (V.term n s) * B -
      B * (S.slice s).flow t (V.term n s))‖ = ‖(V.slice s).term n * (S.slice s).flow (-t) B -
        (S.slice s).flow (-t) B * (V.slice s).term n‖ := fun n _ => by
    have hV : V.term n s ∈ (S.slice s).quasi := V.term_mem_quasi n s
    have hm : (S.slice s).flow (-t) B ∈ (S.slice s).quasi := (S.slice s).flow_mem_quasi hB (-t)
    rw [S.flow_comm V n s t hB, (S.slice s).norm_flow, norm_smul, Complex.norm_I, one_mul]
    · rfl
    · exact (S.slice s).quasi.smul_mem (sub_mem (mul_mem hV hm) (mul_mem hm hV)) _
  rw [Finset.sum_congr rfl h1]
  refine (((V.locBd_slice (s := s)).mpr hB').sum_comm_le J).trans ?_
  have h2 := Λ.commConst_nonneg
  have h3 := Λ.tgrowth_le 4 t
  calc 64 * (Λ.moment 4 * Λ.latticeConst) * (Λ.tgrowth 4 t * C)
      = Λ.commConst * C * Λ.tgrowth 4 t := by rw [LatticeSystem.commConst]; ring
    _ ≤ Λ.commConst * C * (Λ.growthConst 4 * (1 + |t|) ^ 7) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `t ↦ W(t) i[τ_t(V_n), B]` is integrable, with integral `i[∫ W(t) τ_t(V_n) dt, B]`. -/
lemma integral_flow_comm (hW : HasMoments W) (n : I) (s : ℝ) (B : 𝔅) :
    Integrable (fun t => W t • (Complex.I • ((S.slice s).flow t (V.term n s) * B -
      B * (S.slice s).flow t (V.term n s)))) ∧
    ∫ t, W t • (Complex.I • ((S.slice s).flow t (V.term n s) * B -
      B * (S.slice s).flow t (V.term n s))) =
        Complex.I • (S.full V W n s * B - B * S.full V W n s) := by
  have h0 := S.integrable_full V hW n s
  have h1 := (commL B).integrable_comp h0
  have h2 := (commL B).integral_comp_comm h0
  have h3 : ∀ t, Complex.I • commL B (W t • (S.slice s).flow t (V.term n s)) =
      W t • (Complex.I • ((S.slice s).flow t (V.term n s) * B -
        B * (S.slice s).flow t (V.term n s))) := fun t => by
    rw [map_smul, commL_apply, smul_comm]
  refine ⟨(h1.smul Complex.I).congr (Eventually.of_forall h3), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall h3), integral_smul, h2, commL_apply]
  rfl

/-- The pieces of one term add up to the full time integral. -/
lemma tendsto_part (hW : HasMoments W) (n : I) (s : ℝ) :
    Tendsto (fun j => S.part V W n j s) atTop (𝓝 (S.full V W n s)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun j : ℕ => pieceConst Λ W 1 / 2 * size Λ (1 + 4) n *
      ((1 + (j : ℝ)) ^ 1)⁻¹) atTop (𝓝 (pieceConst Λ W 1 / 2 * size Λ (1 + 4) n * 0)) := by
    refine Tendsto.const_mul _ ?_
    simp only [pow_one]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h1
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h1
  rw [norm_sub_rev]
  exact S.norm_full_sub_part_le V hW 1 n j s

variable {S}

/-- **The derivation of the filtered generator:** for localized `B`,
`i ∑_{n,r} [K_{n,r}(s), B] = ∫ W(t) τ_t(δ_V(τ_{-t}(B))) dt`. -/
theorem filtered_der [Countable I] (hW : HasMoments W) (hS : S.IsLip) (hV : V.IsLip) (h : Λ.LocBd p 4 C B)
    (s : ℝ) : ((filtered V hW hS hV).slice s).der B =
      ∫ t, W t • (S.slice s).flow t ((V.slice s).der ((S.slice s).flow (-t) B)) := by
  have hB : B ∈ Λ.quasi := h.mem_quasi (by norm_num)
  have h' : ((filtered V hW hS hV).slice s).LocBd p 4 C B :=
    ((filtered V hW hS hV).locBd_slice (s := s)).mpr ((S.locBd_pieceLattice V).mpr h)
  have hs : Summable fun e : I × ℕ => Complex.I • (S.piece V W e s * B - B * S.piece V W e s) :=
    h'.summable_comm
  have h1 : HasSum (fun e : I × ℕ => Complex.I • (S.piece V W e s * B - B * S.piece V W e s))
      (((filtered V hW hS hV).slice s).der B) := hs.hasSum
  -- the sum over the radii
  have h2 : ∀ n, HasSum (fun r : ℕ => Complex.I • (S.piece V W (n, r) s * B -
      B * S.piece V W (n, r) s)) (Complex.I • (S.full V W n s * B - B * S.full V W n s)) := by
    intro n
    refine ((hs.prod_factor n).hasSum_iff_tendsto_nat).mpr ?_
    have h3 : ∀ R : ℕ, ∑ r ∈ Finset.range R, Complex.I • (S.piece V W (n, r) s * B -
        B * S.piece V W (n, r) s) =
          Complex.I • (S.part V W n R s * B - B * S.part V W n R s) := fun R => by
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        S.sum_piece V W n R s]
    simp only [h3]
    have h4 := S.tendsto_part V hW n s
    exact ((h4.mul_const B).sub (h4.const_mul B)).const_smul Complex.I
  have h3 := h1.prod_fiberwise h2
  -- the sum over the terms under the time integral
  have hint := fun n => S.integral_flow_comm V hW n s B
  have hsum : Summable fun n => ∫ t, ‖W t • (Complex.I • ((S.slice s).flow t (V.term n s) * B -
      B * (S.slice s).flow t (V.term n s)))‖ := by
    refine summable_of_sum_le
      (c := ∫ t, Λ.commConst * (Λ.growthConst 4 * C) * (|W t| * (1 + |t|) ^ 7))
      (fun n => integral_nonneg fun t => norm_nonneg _) fun J => ?_
    rw [← integral_finsetSum _ fun n _ => (hint n).1.norm]
    refine integral_mono (integrable_finsetSum _ fun n _ => (hint n).1.norm)
      ((hW.integrable_abs_mul 7).const_mul _) fun t => ?_
    simp only [norm_smul (W t), Real.norm_eq_abs]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (S.sum_flow_comm_le V h s t J) (abs_nonneg _)).trans
      (le_of_eq (by ring))
  have h4 := hasSum_integral_of_summable_integral_norm (fun n => (hint n).1) hsum
  simp only [(hint _).2] at h4
  rw [h3.unique h4]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hB' : Λ.LocBd p 4 (Λ.tgrowth 4 t * C) ((S.slice s).flow (-t) B) :=
    (S.locBd_slice (s := s)).mp (LatticeSystem.LocBd.flow_tgrowth (by norm_num)
      ((S.locBd_slice (s := s)).mpr h) (abs_neg t).le)
  have h5 := ((V.locBd_slice (s := s)).mpr hB').summable_comm.hasSum
  have hm : (S.slice s).flow (-t) B ∈ Λ.quasi := (S.slice s).flow_mem_quasi hB (-t)
  have h6 := (S.slice s).hasSum_flow (fun n => (S.slice s).quasi.smul_mem
    (sub_mem (mul_mem (V.term_mem_quasi n s) hm) (mul_mem hm (V.term_mem_quasi n s))) _) h5 t
  have h7 : HasSum (fun n => W t • (Complex.I • ((S.slice s).flow t (V.term n s) * B -
      B * (S.slice s).flow t (V.term n s))))
      (W t • (S.slice s).flow t ((V.slice s).der ((S.slice s).flow (-t) B))) := by
    refine HasSum.const_smul (W t) (h6.congr_fun fun n => ?_)
    exact S.flow_comm V n s t hB
  exact h7.tsum_eq

end TimeSystem

end LaughlinFQHE.Abstract
