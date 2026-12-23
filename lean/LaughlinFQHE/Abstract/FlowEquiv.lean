/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FlowLimit

/-!
# The limit flow of approximating finite systems

The strong limits `α_s` of the flows of approximating finite systems, on all quasi-local observables: locality
around every point, the distance of `α_s(A)` from `A`, and the restriction to an invariant subalgebra.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology
open Filter MeasureTheory

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι]

/-- The derivation of the filtered generator, `∫ W(t) τ_t^{(s)}(δ_{V(s)}(τ_{-t}^{(s)}(A))) dt`. -/
noncomputable def filteredDer {Λ : LatticeSystem ι I 𝔅} (S V : TimeSystem Λ) (W : ℝ → ℝ) (s : ℝ)
    (A : 𝔅) : 𝔅 :=
  ∫ t, W t • (S.slice s).flow t ((V.slice s).der ((S.slice s).flow (-t) A))

/-- `α_s` is the limit of the flows `A ↦ w_q(s) A w_q(s)*`, with the properties that follow from the locality of
the systems `S`, `V` and the moments of the kernel `W`. -/
structure IsLimitFlow {Λ : LatticeSystem ι I 𝔅} (S V : TimeSystem Λ) (W : ℝ → ℝ) (w : ℕ → ℝ → 𝔅)
    (α : ℝ → 𝔅 → 𝔅) : Prop where
  mem : ∀ s, |s| ≤ 1 → ∀ A ∈ Λ.quasi, α s A ∈ Λ.quasi
  tendsto : ∀ s, |s| ≤ 1 → ∀ A ∈ Λ.quasi,
    Tendsto (fun q => w q s * A * star (w q s)) atTop (𝓝 (α s A))
  locBd : ∀ s, |s| ≤ 1 → ∀ (D : ℕ) (p : ℂ) (C : ℝ), ∀ A ∈ Λ.quasi, Λ.LocBd p D C A →
    Λ.LocBd p D (TimeSystem.pieceGrowth Λ W D * C) (α s A)
  near : ∀ s, |s| ≤ 1 → ∀ (p : ℂ) (C M : ℝ) (A : 𝔅), Λ.LocBd p 4 C A →
    (∀ r, |r| ≤ 1 → ‖filteredDer S V W r A‖ ≤ M) → ‖α s A - A‖ ≤ M
  functional : ∀ s, |s| ≤ 1 → ∀ (p : ℂ) (C M : ℝ) (A : 𝔅) (ξ : 𝔅 →L[ℂ] ℂ), Λ.LocBd p 4 C A →
    (∀ r, |r| ≤ 1 → ‖ξ (α r (filteredDer S V W r A))‖ ≤ M) → ‖ξ (α s A - A)‖ ≤ M

namespace TimeSystem

variable {Λ : LatticeSystem ι I 𝔅} {S V : TimeSystem Λ} [Nonempty I] {W : ℝ → ℝ}
  {Wp : Finset (I × ℕ) → ℝ → 𝔅}

/-- Any countable nonempty type admits a sequence of finite sets cofinal in `Finset`. -/
private lemma exists_tendsto_finset_atTop (α : Type*) [Countable α] [Nonempty α] :
    ∃ seq : ℕ → Finset α, Tendsto seq atTop atTop := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat α
  choose idx hidx using henum
  have hbdd : ∀ J : Finset α, ∃ N : ℕ, ∀ x ∈ J, idx x < N := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert y s _ ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨max (idx y + 1) N, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      · exact lt_of_lt_of_le (hN x hxs) (le_max_right _ _)
  refine ⟨fun n => (Finset.range n).image enum, Filter.tendsto_atTop_atTop.mpr fun J => ?_⟩
  obtain ⟨N, hN⟩ := hbdd J
  refine ⟨N, fun n hn => ?_⟩
  intro x hx
  exact Finset.mem_image.mpr ⟨idx x, Finset.mem_range.mpr (lt_of_lt_of_le (hN x hx) hn), hidx x⟩

/-- Dominated convergence for an interval integral of continuous complex functions when `a ≤ b`. -/
private lemma tendsto_intervalIntegral_of_le {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {a b B : ℝ} (hab : a ≤ b)
    (hcont : ∀ n, Continuous (F n))
    (hbound : ∀ n r, r ∈ Set.Ioc a b → ‖F n r‖ ≤ B)
    (hlim : ∀ r, r ∈ Set.Ioc a b → Tendsto (fun n => F n r) atTop (𝓝 (f r))) :
    Tendsto (fun n => ∫ r in a..b, F n r) atTop (𝓝 (∫ r in a..b, f r)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
  · exact fun n => (hcont n).aestronglyMeasurable
  · have hconst : ContinuousOn (fun _ : ℝ => B) (Set.Icc a b) := continuousOn_const
    exact (hconst.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  · exact fun n => (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun r hr => hbound n r hr)
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun r hr => hlim r hr)

/-- Dominated convergence for an interval integral of continuous complex functions. -/
private lemma tendsto_intervalIntegral_of_dominated {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {a b B : ℝ}
    (hcont : ∀ n, Continuous (F n))
    (hbound : ∀ n r, r ∈ Set.uIoc a b → ‖F n r‖ ≤ B)
    (hlim : ∀ r, r ∈ Set.uIoc a b → Tendsto (fun n => F n r) atTop (𝓝 (f r))) :
    Tendsto (fun n => ∫ r in a..b, F n r) atTop (𝓝 (∫ r in a..b, f r)) := by
  rcases le_total a b with hab | hba
  · rw [Set.uIoc_of_le hab] at hbound hlim
    exact tendsto_intervalIntegral_of_le hab hcont hbound hlim
  · rw [Set.uIoc_of_ge hba] at hbound hlim
    have h := tendsto_intervalIntegral_of_le hba hcont hbound hlim
    simp_rw [intervalIntegral.integral_of_le hba] at h
    simp_rw [intervalIntegral.integral_of_ge hba]
    exact h.neg

/-- Any point in the unordered interval between `0` and `s` has absolute value at most `|s|`. -/
private lemma abs_le_of_mem_uIoc {s r : ℝ} (hr : r ∈ Set.uIoc (0 : ℝ) s) : |r| ≤ |s| := by
  rcases le_total 0 s with h0s | hs0
  · rw [Set.uIoc_of_le h0s] at hr
    rw [abs_of_pos hr.1, abs_of_nonneg h0s]
    exact hr.2
  · rw [Set.uIoc_of_ge hs0] at hr
    rw [abs_of_nonpos hr.2, abs_of_nonpos hs0]
    exact neg_le_neg hr.1.le

/-- For each finite set of pieces, the functional of the evolved commutator is continuous in time. -/
private lemma continuous_functional_comm {A : 𝔅} (hW : HasMoments W) (hS : S.IsLip)
    (hV : V.IsLip) (hWp : ∀ J, IsPropagator ((filtered V hW hS hV).gen J) (Wp J))
    (ξ : 𝔅 →L[ℂ] ℂ) (J : Finset (I × ℕ)) :
    Continuous fun r =>
      ξ (Wp J r * (Complex.I • ((filtered V hW hS hV).gen J r * A -
        A * (filtered V hW hS hV).gen J r)) * star (Wp J r)) := by
  refine ξ.continuous.comp ?_
  have h1 := (hWp J).continuous
  have h2 := (filtered V hW hS hV).continuous_gen J
  exact (h1.mul (((h2.mul continuous_const).sub
    (continuous_const.mul h2)).const_smul Complex.I)).mul h1.star

/-- For each finite set of pieces, `ξ (α_s^J(A) - A)` equals the integral of its derivative. -/
private lemma functional_dress_sub_eq_integral {A : 𝔅} (hW : HasMoments W) (hS : S.IsLip)
    (hV : V.IsLip) (hWp : ∀ J, IsPropagator ((filtered V hW hS hV).gen J) (Wp J))
    (ξ : 𝔅 →L[ℂ] ℂ) (J : Finset (I × ℕ)) (s : ℝ) :
    ξ (Wp J s * A * star (Wp J s) - A) =
      ∫ r in (0 : ℝ)..s,
        ξ (Wp J r * (Complex.I • ((filtered V hW hS hV).gen J r * A -
          A * (filtered V hW hS hV).gen J r)) * star (Wp J r)) := by
  set T := filtered V hW hS hV
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun t => ξ (Wp J t * A * star (Wp J t)))
        (ξ (Wp J r * (Complex.I • (T.gen J r * A - A * T.gen J r)) * star (Wp J r))) r := by
    intro r _
    have hd := (hWp J).hasDerivAt_dress (T.gen_selfAdjoint J) A r
    have hcomm : Wp J r * (Complex.I • (T.gen J r * A - A * T.gen J r)) * star (Wp J r) =
        Complex.I • (Wp J r * (T.gen J r * A - A * T.gen J r) * star (Wp J r)) := by
      rw [mul_smul_comm, smul_mul_assoc]
    rw [hcomm]
    exact (ξ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hd
  have hcont : Continuous fun r =>
      ξ (Wp J r * (Complex.I • (T.gen J r * A - A * T.gen J r)) * star (Wp J r)) :=
    continuous_functional_comm (A := A) hW hS hV hWp ξ J
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 s)
  rw [hint, (hWp J).zero, star_one, one_mul, mul_one, map_sub]

/-- The functional of the evolved commutator is bounded uniformly in the finite set and time. -/
private lemma norm_functional_comm_le {p : ℂ} {C : ℝ} {A : 𝔅} (hW : HasMoments W)
    (hS : S.IsLip) (hV : V.IsLip)
    (hWp : ∀ J, IsPropagator ((filtered V hW hS hV).gen J) (Wp J))
    (ξ : 𝔅 →L[ℂ] ℂ) (hA : Λ.LocBd p 4 C A) (J : Finset (I × ℕ)) (r : ℝ) :
    ‖ξ (Wp J r * (Complex.I • ((filtered V hW hS hV).gen J r * A -
      A * (filtered V hW hS hV).gen J r)) * star (Wp J r))‖ ≤
        ‖ξ‖ * ((S.pieceLattice V hW).commConst * C) := by
  set T := filtered V hW hS hV
  have hAr : (T.slice r).LocBd p 4 C A :=
    (T.locBd_slice (s := r)).mpr ((S.locBd_pieceLattice V).mpr hA)
  refine (ξ.le_opNorm _).trans ?_
  rw [(hWp J).norm_dress, norm_smul, Complex.norm_I, one_mul, ← T.slice_gen r J]
  exact mul_le_mul_of_nonneg_left (hAr.norm_gen_comm_le J) (norm_nonneg ξ)

/-- For each `|r| ≤ 1`, the functional of the evolved commutator converges to the limit integrand. -/
private lemma tendsto_functional_comm [Countable I] {p : ℂ} {C : ℝ} {A : 𝔅} (hW : HasMoments W)
    (hS : S.IsLip) (hV : V.IsLip)
    (hWp : ∀ J, IsPropagator ((filtered V hW hS hV).gen J) (Wp J))
    (ξ : 𝔅 →L[ℂ] ℂ) (hA : Λ.LocBd p 4 C A) {r : ℝ} (hr : |r| ≤ 1) :
    Tendsto (fun J => ξ (Wp J r * (Complex.I • ((filtered V hW hS hV).gen J r * A -
      A * (filtered V hW hS hV).gen J r)) * star (Wp J r))) atTop
        (𝓝 (ξ (conjLim atTop (fun J => Wp J r) (filteredDer S V W r A)))) := by
  set T := filtered V hW hS hV
  set X := filteredDer S V W r A
  set L := conjLim atTop (fun J => Wp J r) X
  set D : Finset (I × ℕ) → 𝔅 := fun J => Complex.I • (T.gen J r * A - A * T.gen J r)
  have hAr : (T.slice r).LocBd p 4 C A :=
    (T.locBd_slice (s := r)).mpr ((S.locBd_pieceLattice V).mpr hA)
  have hXeq : (T.slice r).der A = X := filtered_der V hW hS hV hA r
  have hXq : X ∈ Λ.quasi := by
    rw [← hXeq]
    exact hAr.der_mem_quasi
  have hcomm : Tendsto D atTop (𝓝 X) := by
    have h1 := hAr.tendsto_der
    simp_rw [T.slice_gen r, hXeq] at h1
    exact h1
  have hconj : Tendsto (fun J => Wp J r * X * star (Wp J r)) atTop (𝓝 L) :=
    ((filtered_conjConverges hW hS hV hWp hr).1).1.tendsto hXq
  have htri : ∀ J, ‖Wp J r * D J * star (Wp J r) - L‖ ≤
      ‖D J - X‖ + ‖Wp J r * X * star (Wp J r) - L‖ := fun J => by
    have hsplit : Wp J r * D J * star (Wp J r) - L =
        Wp J r * (D J - X) * star (Wp J r) + (Wp J r * X * star (Wp J r) - L) := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
    rw [hsplit]
    exact (norm_add_le _ _).trans_eq (by rw [(hWp J).norm_dress])
  have hsum : Tendsto (fun J => ‖D J - X‖ + ‖Wp J r * X * star (Wp J r) - L‖) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hcomm).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hconj)
  have hlim : Tendsto (fun J => Wp J r * D J * star (Wp J r)) atTop (𝓝 L) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) htri hsum)
  exact (ξ.continuous.tendsto L).comp hlim

/-- A functional of `α_s(A) - A` is the integral of its values on the evolved derivations. -/
theorem functional_conjLim_sub_le [Countable I] {p : ℂ} {C : ℝ} {A : 𝔅} (hW : HasMoments W)
    (hS : S.IsLip) (hV : V.IsLip)
    (hWp : ∀ J, IsPropagator ((filtered V hW hS hV).gen J) (Wp J)) {s : ℝ} (hs : |s| ≤ 1) {M : ℝ}
    (ξ : 𝔅 →L[ℂ] ℂ) (hA : Λ.LocBd p 4 C A)
    (h : ∀ r, |r| ≤ 1 → ‖ξ (conjLim atTop (fun J => Wp J r) (filteredDer S V W r A))‖ ≤ M) :
    ‖ξ (conjLim atTop (fun J => Wp J s) A - A)‖ ≤ M := by
  obtain ⟨seq, hseq⟩ := exists_tendsto_finset_atTop (I × ℕ)
  have hr_abs : ∀ r ∈ Set.uIoc (0 : ℝ) s, |r| ≤ 1 := fun _ hr => (abs_le_of_mem_uIoc hr).trans hs
  have hlim_int : Tendsto
      (fun n => ∫ r in (0 : ℝ)..s,
        ξ (Wp (seq n) r * (Complex.I • ((filtered V hW hS hV).gen (seq n) r * A -
          A * (filtered V hW hS hV).gen (seq n) r)) * star (Wp (seq n) r)))
      atTop
      (𝓝 (∫ r in (0 : ℝ)..s,
        ξ (conjLim atTop (fun J => Wp J r) (filteredDer S V W r A)))) :=
    tendsto_intervalIntegral_of_dominated
      (fun n => continuous_functional_comm hW hS hV hWp ξ (seq n))
      (fun n r _ => norm_functional_comm_le hW hS hV hWp ξ hA (seq n) r)
      (fun r hr => (tendsto_functional_comm hW hS hV hWp ξ hA (hr_abs r hr)).comp hseq)
  have hAq : A ∈ Λ.quasi := hA.mem_quasi (by omega)
  have hcs := ((filtered_conjConverges hW hS hV hWp hs).1).1
  have hlim_lhs : Tendsto (fun n => ξ (Wp (seq n) s * A * star (Wp (seq n) s) - A)) atTop
      (𝓝 (ξ (conjLim atTop (fun J => Wp J s) A - A))) :=
    (ξ.continuous.tendsto _).comp (((hcs.tendsto hAq).comp hseq).sub tendsto_const_nhds)
  have heq : ξ (conjLim atTop (fun J => Wp J s) A - A) =
      ∫ r in (0 : ℝ)..s, ξ (conjLim atTop (fun J => Wp J r) (filteredDer S V W r A)) :=
    tendsto_nhds_unique
      (hlim_lhs.congr fun n => functional_dress_sub_eq_integral hW hS hV hWp ξ (seq n) s) hlim_int
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 (by simp))
  rw [heq]
  have hbd : ‖∫ r in (0 : ℝ)..s,
      ξ (conjLim atTop (fun J => Wp J r) (filteredDer S V W r A))‖ ≤ M * |s - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => h r (hr_abs r hr)
  rw [sub_zero] at hbd
  exact hbd.trans (mul_le_of_le_one_right hM hs)

/-- The distance of `α_s(A)` from `A` in terms of the derivation of the filtered generator. -/
theorem norm_conjLim_sub_le_of [Countable I] {p : ℂ} {C : ℝ} {A : 𝔅} (hW : HasMoments W)
    (hS : S.IsLip) (hV : V.IsLip)
    (hWp : ∀ J, IsPropagator ((filtered V hW hS hV).gen J) (Wp J)) {s : ℝ} (hs : |s| ≤ 1) {M : ℝ}
    (hA : Λ.LocBd p 4 C A) (h : ∀ r, |r| ≤ 1 → ‖filteredDer S V W r A‖ ≤ M) :
    ‖conjLim atTop (fun J => Wp J s) A - A‖ ≤ M := by
  have hmem : ∀ r, filteredDer S V W r A ∈ Λ.quasi := fun r => by
    have h1 : Λ.LocBd p 4 C A := hA
    have h2 := filtered_der V hW hS hV h1 r
    rw [filteredDer, ← h2]
    exact (((filtered V hW hS hV).locBd_slice (s := r)).mpr
      ((S.locBd_pieceLattice V).mpr h1)).der_mem_quasi
  refine norm_le_of_forall_functional_le fun ξ hξ => ?_
  refine functional_conjLim_sub_le hW hS hV hWp hs ξ hA fun r hr => ?_
  have hc := ((filtered_conjConverges hW hS hV hWp hr).1).1
  refine (ξ.le_opNorm _).trans ?_
  rw [hc.norm_eq (hmem r)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hξ).trans (h r hr)
where
  norm_le_of_forall_functional_le {B : 𝔅} {M : ℝ}
      (h : ∀ ξ : 𝔅 →L[ℂ] ℂ, ‖ξ‖ ≤ 1 → ‖ξ B‖ ≤ M) : ‖B‖ ≤ M := by
    obtain ⟨ξ, h1, h2⟩ := exists_dual_vector'' ℂ B
    have h3 := h ξ h1
    rwa [h2, RCLike.norm_ofReal, abs_norm] at h3

end TimeSystem

namespace Approximant

variable {Λ : LatticeSystem ι I 𝔅} {S V : TimeSystem Λ} {Sq Vq : ℕ → TimeSystem Λ}
  {H P : ℕ → ℝ → 𝔅} [Nonempty I] {W : ℝ → ℝ} {w : ℕ → ℝ → 𝔅}

/-- **The limit flow exists,** and restricts to automorphisms of every closed subalgebra that contains the
propagators of the finite systems. -/
theorem exists_limitFlow [Countable I] (h : Approximant Λ S V Sq Vq H P) (hW : HasMoments W)
    (hS : S.IsLip) (hV : V.IsLip) (hG : ∀ q, Continuous (filt H P W q))
    (hGs : ∀ q s, IsSelfAdjoint (filt H P W q s)) (hw : ∀ q, IsPropagator (filt H P W q) (w q)) :
    ∃ α : ℝ → 𝔅 → 𝔅, IsLimitFlow S V W w α ∧
      ∀ 𝔄 : StarSubalgebra ℂ 𝔅, IsClosed (𝔄 : Set 𝔅) → 𝔄 ≤ Λ.quasi → ∀ s, |s| ≤ 1 →
        (∀ q, w q s ∈ 𝔄) → ∃ β : 𝔄 ≃⋆ₐ[ℂ] 𝔄, ∀ A : 𝔄, (β A : 𝔅) = α s A := by
  set T := TimeSystem.filtered V hW hS hV with hT
  choose Wp hWp0 hWpu hWpd hWpm using fun J =>
    exists_propagator (T.continuous_gen J) (T.gen_selfAdjoint J)
  have hWp : ∀ J, IsPropagator (T.gen J) (Wp J) := fun J => ⟨hWp0 J, hWpu J, hWpd J⟩
  have hlim : ∀ s, |s| ≤ 1 → ∀ A ∈ Λ.quasi, Tendsto (fun q => w q s * A * star (w q s)) atTop
      (𝓝 (conjLim atTop (fun J => Wp J s) A)) := fun s hs A hA =>
    h.tendsto_dress hW hS hV hG hGs hw hWp hs hA
  refine ⟨fun s => conjLim atTop fun J => Wp J s, ⟨fun s hs A hA => ?_, hlim, fun s hs D p C A hq hA => ?_,
    fun s hs p C M A hA hM => TimeSystem.norm_conjLim_sub_le_of hW hS hV hWp hs hA hM,
    fun s hs p C M A ξ hA hM => TimeSystem.functional_conjLim_sub_le hW hS hV hWp hs ξ hA hM⟩,
    fun 𝔄 hclosed hle s hs hwm => ?_⟩
  · exact ((TimeSystem.filtered_conjConverges hW hS hV hWp hs).1).1.mem hA
  · obtain ⟨⟨hc1, _⟩, hbd⟩ := TimeSystem.filtered_conjConverges hW hS hV hWp hs
    exact LatticeSystem.LocBd.of_tendsto (fun J => (hbd J D p C A hA).1) (hc1.tendsto hq)
  · obtain ⟨⟨hc1, hc2⟩, _⟩ := TimeSystem.filtered_conjConverges hW hS hV hWp hs
    have hinv : ∀ A ∈ 𝔄, conjLim atTop (fun J => Wp J s) A ∈ 𝔄 := fun A hA =>
      hclosed.mem_of_tendsto (hlim s hs A (hle hA)) (Eventually.of_forall fun q =>
        mul_mem (mul_mem (hwm q) hA) (star_mem (hwm q)))
    have hinv' : ∀ A ∈ 𝔄, conjLim atTop (fun J => star (Wp J s)) A ∈ 𝔄 := fun A hA => by
      set B := conjLim atTop (fun J => star (Wp J s)) A with hB
      have hBq : B ∈ Λ.quasi := hc2.mem (hle hA)
      have hBA : conjLim atTop (fun J => Wp J s) B = A := by
        have h2 : ConjConverges atTop (fun J => star (star (Wp J s))) Λ.quasi := by
          simp only [star_star]
          exact hc1
        have h3 := hc2.left_inv h2 (hle hA)
        simpa only [star_star] using h3
      have h1 := hlim s hs B hBq
      rw [hBA] at h1
      have h2 : Tendsto (fun q => star (w q s) * A * w q s) atTop (𝓝 B) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr
          ((tendsto_iff_norm_sub_tendsto_zero.mp h1).congr fun q => ?_)
        have h3 : w q s * B * star (w q s) - A =
            -(w q s * (star (w q s) * A * w q s - B) * star (w q s)) := by
          have h4 : w q s * (star (w q s) * A * w q s) * star (w q s) = A := by
            calc _ = (w q s * star (w q s)) * A * (w q s * star (w q s)) := by
                  simp only [mul_assoc]
              _ = A := by rw [(hw q).mul_star_self, one_mul, mul_one]
          rw [mul_sub, sub_mul, h4, neg_sub]
        rw [h3, norm_neg, (hw q).norm_dress]
      exact hclosed.mem_of_tendsto h2 (Eventually.of_forall fun q =>
        mul_mem (mul_mem (star_mem (hwm q)) hA) (hwm q))
    exact ⟨hc1.equiv hc2 𝔄 hle hinv hinv', fun A => rfl⟩

end Approximant

end LaughlinFQHE.Abstract
