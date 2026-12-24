/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FilteredDer

/-!
# Convergent families of systems

Systems `S_q` with the sites and the dominating terms of one lattice system `Λ` whose terms converge
one by one to those of `S`. Then the dynamics converge strongly, and the derivations converge on
observables that are localized uniformly and converge in norm.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology
open Filter MeasureTheory

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι]

/-! ## 1. Rules for localized observables -/

namespace LatticeSystem

variable {Λ : LatticeSystem ι I 𝔅} {p : ℂ} {D : ℕ} {C K : ℝ} {A B : 𝔅}

/-- Lower order, larger constant. -/
lemma LocBd.mono (h : Λ.LocBd p D C A) {D' : ℕ} (hD : D' ≤ D) {C' : ℝ} (hC : C ≤ C') :
    Λ.LocBd p D' C' A := by
  refine ⟨h.pos.trans_le hC, h.norm_le.trans hC, fun r hr => (h.far_le r hr).trans ?_⟩
  have h1 : ((1 + r) ^ D)⁻¹ ≤ ((1 + r) ^ D')⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hD)
  exact mul_le_mul hC h1 (by positivity) (h.pos.le.trans hC)

lemma LocBd.sub (h : Λ.LocBd p D C A) (h' : Λ.LocBd p D K B) :
    Λ.LocBd p D (2 * (C + K)) (A - B) := by
  have hC := h.pos
  have hK := h'.pos
  refine ⟨by positivity, (norm_sub_le _ _).trans (by linarith [h.norm_le, h'.norm_le]),
    fun r hr => ?_⟩
  obtain ⟨A', hA', h1⟩ := h.exists_near hr
  obtain ⟨B', hB', h2⟩ := h'.exists_near hr
  refine (Λ.far_le_of_mem (sub_mem hA' hB')).trans ?_
  have h3 : A - B - (A' - B') = (A - A') - (B - B') := by abel
  rw [h3]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

/-- **Interpolation:** a small norm and localization to order `2D` give localization to order `D` with
a small constant. -/
lemma LocBd.interpolate {ε : ℝ} (hε : 0 < ε) (hA : ‖A‖ ≤ ε) (h : Λ.LocBd p (2 * D) K A) :
    Λ.LocBd p D (Real.sqrt (ε * K)) A := by
  have hK := h.pos
  refine ⟨Real.sqrt_pos.mpr (mul_pos hε hK), Real.le_sqrt_of_sq_le ?_, fun r hr => ?_⟩
  · rw [pow_two]
    exact mul_le_mul hA h.norm_le (norm_nonneg _) hε.le
  · have h1 : Λ.far p r A ≤ ε := by
      have h3 := Λ.far_le_of_mem (p := p) (r := r) (A := A) (zero_mem _)
      rw [sub_zero] at h3
      exact h3.trans hA
    have h2 := h.far_le r hr
    have h0 : 0 ≤ Λ.far p r A := Metric.infDist_nonneg
    have hv : ((1 + r) ^ (2 * D))⁻¹ = (((1 + r) ^ D)⁻¹) ^ 2 := by
      rw [mul_comm 2 D, pow_mul, inv_pow]
    rw [hv] at h2
    refine (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc Λ.far p r A ^ 2 = Λ.far p r A * Λ.far p r A := pow_two _
      _ ≤ ε * (K * (((1 + r) ^ D)⁻¹) ^ 2) := mul_le_mul h1 h2 h0 hε.le
      _ = _ := by ring

/-- Uniform localization passes to limits. -/
lemma LocBd.of_tendsto {κ : Type*} {l : Filter κ} [l.NeBot] {f : κ → 𝔅}
    (h : ∀ j, Λ.LocBd p D C (f j)) (hf : Tendsto f l (𝓝 A)) : Λ.LocBd p D C A := by
  obtain ⟨j⟩ := l.nonempty_of_neBot
  refine ⟨(h j).pos, le_of_tendsto' hf.norm fun j => (h j).norm_le, fun r hr => ?_⟩
  have h1 : Tendsto (fun j => Λ.far p r (f j)) l (𝓝 (Λ.far p r A)) :=
    ((Metric.continuous_infDist_pt _).tendsto A).comp hf
  exact le_of_tendsto' h1 fun j => (h j).far_le r hr

variable (Λ) in
/-- Strong convergence of contractions follows from convergence on local observables. -/
lemma tendsto_of_local {f : ℕ → 𝔅 → 𝔅} {g : 𝔅 → 𝔅}
    (hf : ∀ q, ∀ A ∈ Λ.quasi, ∀ B ∈ Λ.quasi, ‖f q A - f q B‖ ≤ ‖A - B‖)
    (hg : ∀ A ∈ Λ.quasi, ∀ B ∈ Λ.quasi, ‖g A - g B‖ ≤ ‖A - B‖)
    (hloc : ∀ X, ∀ B ∈ Λ.loc X, Tendsto (fun q => f q B) atTop (𝓝 (g B)))
    (hA : A ∈ Λ.quasi) : Tendsto (fun q => f q A) atTop (𝓝 (g A)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨X, B, hB, hAB⟩ := Λ.exists_local hA (ε := ε / 3) (by positivity)
  have hBq := Λ.mem_quasi_of_mem_loc hB
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hloc X B hB) (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h1 := hf q A hA B hBq
  have h2 := hg A hA B hBq
  have h3 := hN q hq
  rw [dist_eq_norm] at h3 ⊢
  have h4 : f q A - g A = (f q A - f q B) + (f q B - g B) - (g A - g B) := by abel
  rw [h4]
  have h5 := norm_sub_le ((f q A - f q B) + (f q B - g B)) (g A - g B)
  have h6 := norm_add_le (f q A - f q B) (f q B - g B)
  linarith

variable (Λ) in
lemma wt_summable [Nonempty I] (p : ℂ) : Summable fun n => ‖Λ.term n‖ * Λ.wt 4 n p :=
  summable_of_sum_le (fun n => mul_nonneg (norm_nonneg _) (Λ.wt_nonneg 4 n p))
    fun J => Λ.sum_wt_near J p

lemma LocBd.der_sub [Nonempty I] (h : Λ.LocBd p 4 C A) (h' : Λ.LocBd p 4 K B) :
    Λ.der (A - B) = Λ.der A - Λ.der B := by
  refine tendsto_nhds_unique (h.sub h').tendsto_der ((h.tendsto_der.sub h'.tendsto_der).congr
    fun J => ?_)
  rw [← smul_sub]
  congr 1
  simp only [mul_sub, sub_mul]
  abel

end LatticeSystem

/-! ## 2. The distance of two systems -/

namespace TimeSystem

variable {Λ : LatticeSystem ι I 𝔅} {S S' : TimeSystem Λ} {e : I → ℝ} {p : ℂ} {C K : ℝ} {A B : 𝔅}

/-- `e` bounds the differences of the terms of `S` and `S'`. -/
structure Defect (S S' : TimeSystem Λ) (e : I → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ e n
  le : ∀ n s, ‖S.term n s - S'.term n s‖ ≤ e n
  bound : ∀ n, e n ≤ 2 * ‖Λ.term n‖

/-- The weighted sum of the differences. -/
noncomputable def defect (Λ : LatticeSystem ι I 𝔅) (e : I → ℝ) (p : ℂ) : ℝ :=
  ∑' n, e n * Λ.wt 4 n p

variable [Nonempty I]

lemma Defect.summable (h : Defect S S' e) (p : ℂ) : Summable fun n => e n * Λ.wt 4 n p := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (h.nonneg n) (Λ.wt_nonneg 4 n p))
    (fun n => ?_) ((Λ.wt_summable p).mul_left 2)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound n) (Λ.wt_nonneg 4 n p)

lemma Defect.defect_nonneg (h : Defect S S' e) (p : ℂ) : 0 ≤ defect Λ e p :=
  tsum_nonneg fun n => mul_nonneg (h.nonneg n) (Λ.wt_nonneg 4 n p)

lemma Defect.sum_comm_le (h : Defect S S' e) (hB : Λ.LocBd p 4 C B) (s : ℝ) (J : Finset I) :
    ∑ n ∈ J, ‖(S.term n s - S'.term n s) * B - B * (S.term n s - S'.term n s)‖ ≤
      64 * C * defect Λ e p := by
  have hC := hB.pos
  have h1 : ∀ n ∈ J, ‖(S.term n s - S'.term n s) * B - B * (S.term n s - S'.term n s)‖ ≤
      64 * C * (e n * Λ.wt 4 n p) := fun n _ => by
    obtain ⟨z, hz, hle⟩ := hB.exists_norm_comm_le (Λ.supp_nonempty n) (S.comm_sub S' n s s)
    have hw : ((1 + ‖p - Λ.pos z‖) ^ 4)⁻¹ ≤ Λ.wt 4 n p :=
      Finset.single_le_sum (f := fun z => ((1 + ‖p - Λ.pos z‖) ^ 4)⁻¹)
        (fun _ _ => by positivity) hz
    refine hle.trans ?_
    have h2 : ‖S.term n s - S'.term n s‖ * ((1 + ‖p - Λ.pos z‖) ^ 4)⁻¹ ≤ e n * Λ.wt 4 n p :=
      mul_le_mul (h.le n s) hw (by positivity) (h.nonneg n)
    calc 4 * 2 ^ 4 * C * (‖S.term n s - S'.term n s‖ * ((1 + ‖p - Λ.pos z‖) ^ 4)⁻¹)
        ≤ 4 * 2 ^ 4 * C * (e n * Λ.wt 4 n p) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((h.summable p).sum_le_tsum J fun n _ =>
    mul_nonneg (h.nonneg n) (Λ.wt_nonneg 4 n p)) (by positivity)

/-- The dynamics of two systems on a localized observable. -/
lemma Defect.norm_flow_sub_le (h : Defect S S' e) (hA : Λ.LocBd p 4 C A) (s t : ℝ) :
    ‖(S.slice s).flow t A - (S'.slice s).flow t A‖ ≤
      64 * (Λ.tgrowth 4 t * C) * defect Λ e p * |t| :=
  S.norm_flow_sub_le S' (by norm_num) hA t fun J _ hB => h.sum_comm_le hB s J

/-- The derivations of two systems on a localized observable. -/
lemma Defect.norm_der_sub_le (h : Defect S S' e) (hB : Λ.LocBd p 4 C B) (s : ℝ) :
    ‖(S.slice s).der B - (S'.slice s).der B‖ ≤ 64 * C * defect Λ e p := by
  have h1 := ((S.locBd_slice (s := s)).mpr hB).tendsto_der
  have h2 := ((S'.locBd_slice (s := s)).mpr hB).tendsto_der
  refine le_of_tendsto' (h1.sub h2).norm fun J => ?_
  refine le_trans (le_of_eq ?_) ((norm_sum_le J _).trans (h.sum_comm_le hB s J))
  rw [← smul_sub, norm_smul, Complex.norm_I, one_mul, LatticeSystem.gen_comm,
    LatticeSystem.gen_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  change S.term n s * B - B * S.term n s - (S'.term n s * B - B * S'.term n s) = _
  simp only [mul_sub, sub_mul]
  abel

/-! ## 3. Convergence -/

/-- The terms of `S_q` converge to those of `S`, one by one and uniformly in the parameter. -/
def Converges (Sq : ℕ → TimeSystem Λ) (S : TimeSystem Λ) : Prop :=
  ∃ e : ℕ → I → ℝ, (∀ q, Defect (Sq q) S (e q)) ∧ ∀ n, Tendsto (fun q => e q n) atTop (𝓝 0)

variable {Sq : ℕ → TimeSystem Λ}

omit [Nonempty I] in
lemma tendsto_defect [Nonempty I] {e : ℕ → I → ℝ} (h : ∀ q, Defect (Sq q) S (e q))
    (h0 : ∀ n, Tendsto (fun q => e q n) atTop (𝓝 0)) (p : ℂ) :
    Tendsto (fun q => defect Λ (e q) p) atTop (𝓝 0) := by
  have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun q n => e q n * Λ.wt 4 n p) (g := fun n => 0 * Λ.wt 4 n p)
    (bound := fun n => 2 * (‖Λ.term n‖ * Λ.wt 4 n p)) ((Λ.wt_summable p).mul_left 2)
    (fun n => (h0 n).mul_const _) (Eventually.of_forall fun q n => ?_)
  · simp only [zero_mul, tsum_zero] at h1
    exact h1
  · rw [Real.norm_of_nonneg (mul_nonneg ((h q).nonneg n) (Λ.wt_nonneg 4 n p)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((h q).bound n) (Λ.wt_nonneg 4 n p)

/-- **The dynamics converge strongly** on the quasi-local algebra. -/
theorem Converges.tendsto_flow (h : Converges Sq S) (hA : A ∈ Λ.quasi) (s t : ℝ) :
    Tendsto (fun q => ((Sq q).slice s).flow t A) atTop (𝓝 ((S.slice s).flow t A)) := by
  obtain ⟨e, he, h0⟩ := h
  have hiso : ∀ T : TimeSystem Λ, ∀ A ∈ Λ.quasi, ∀ B ∈ Λ.quasi,
      ‖(T.slice s).flow t A - (T.slice s).flow t B‖ ≤ ‖A - B‖ := fun T A hA B hB => by
    rw [← (T.slice s).flow_sub hA hB, (T.slice s).norm_flow (sub_mem hA hB)]
  refine Λ.tendsto_of_local (f := fun q => ((Sq q).slice s).flow t) (g := (S.slice s).flow t)
    (fun q => hiso (Sq q)) (hiso S) (fun X B hB => ?_) hA
  obtain ⟨C, hC⟩ := Λ.exists_locBd_of_mem_loc hB 0 4
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun q => norm_nonneg _)
    (fun q => (he q).norm_flow_sub_le hC s t) ?_)
  have h1 := ((tendsto_defect he h0 0).const_mul (64 * (Λ.tgrowth 4 t * C))).mul_const |t|
  simpa only [mul_zero, zero_mul] using h1

/-- **The derivations converge** along observables that converge in norm and are localized
uniformly. -/
theorem Converges.tendsto_der (h : Converges Sq S) {Bq : ℕ → 𝔅}
    (hBq : ∀ᶠ q in atTop, Λ.LocBd p 8 K (Bq q)) (hB : Λ.LocBd p 8 K B)
    (hlim : Tendsto Bq atTop (𝓝 B)) (s : ℝ) :
    Tendsto (fun q => ((Sq q).slice s).der (Bq q)) atTop (𝓝 ((S.slice s).der B)) := by
  obtain ⟨e, he, h0⟩ := h
  have hK := hB.pos
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun q : ℕ => Λ.commConst * Real.sqrt ((‖Bq q - B‖ + 1 / ((q : ℝ) + 1)) *
      (2 * (K + K))) + 64 * K * defect Λ (e q) p) atTop
      (𝓝 (Λ.commConst * Real.sqrt ((0 + 0) * (2 * (K + K))) + 64 * K * 0)) := by
    refine (Tendsto.const_mul _ ((Real.continuous_sqrt.tendsto _).comp (Tendsto.mul_const _
      ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).add ?_)))).add
      ((tendsto_defect he h0 p).const_mul _)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero, zero_mul, Real.sqrt_zero, mul_zero, mul_zero, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) (hBq.mono fun q hq => ?_) h1
  have hq4 : ((Sq q).slice s).LocBd p 4 K (Bq q) :=
    ((Sq q).locBd_slice (s := s)).mpr (hq.mono (by norm_num) le_rfl)
  have hB4 : Λ.LocBd p 4 K B := hB.mono (by norm_num) le_rfl
  have hB4' : ((Sq q).slice s).LocBd p 4 K B := ((Sq q).locBd_slice (s := s)).mpr hB4
  have h2 : Λ.LocBd p 4 (Real.sqrt ((‖Bq q - B‖ + 1 / ((q : ℝ) + 1)) * (2 * (K + K)))) (Bq q - B) :=
    LatticeSystem.LocBd.interpolate (by positivity)
      (le_add_of_nonneg_right (by positivity)) (hq.sub hB)
  have h3 : ‖((Sq q).slice s).der (Bq q - B)‖ ≤ Λ.commConst *
      Real.sqrt ((‖Bq q - B‖ + 1 / ((q : ℝ) + 1)) * (2 * (K + K))) :=
    (((Sq q).locBd_slice (s := s)).mpr h2).norm_der_le
  rw [hq4.der_sub hB4'] at h3
  have h4 := (he q).norm_der_sub_le hB4 s
  have h5 : ((Sq q).slice s).der (Bq q) - (S.slice s).der B =
      (((Sq q).slice s).der (Bq q) - ((Sq q).slice s).der B) +
        (((Sq q).slice s).der B - (S.slice s).der B) := by abel
  rw [h5]
  exact (norm_add_le _ _).trans (add_le_add h3 h4)

end TimeSystem

end LaughlinFQHE.Abstract
