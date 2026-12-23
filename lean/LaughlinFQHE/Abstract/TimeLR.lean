/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Dynamics
public import LaughlinFQHE.Abstract.Propagator

/-!
# Lieb-Robinson bounds for time-dependent generators

A `TimeSystem` has terms `K_n(s)` that depend continuously on time and are dominated in norm by the
terms of a fixed lattice system `Λ` with the same sites and supports. For the solution of
`W' = i W K`, `W(0) = 1`, the automorphism `A ↦ W(t) A W(t)*` satisfies for `0 ≤ t ≤ 1` the same
short-time bound as the evolution of a time-independent system.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology
open Filter

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-! ## 1. Propagators -/

/-- `W` is the propagator of `K`: unitary, `W(0) = 1`, `W'(s) = i W(s) K(s)`. -/
structure IsPropagator (K W : ℝ → 𝔅) : Prop where
  zero : W 0 = 1
  unit : ∀ s, W s ∈ unitary 𝔅
  deriv : ∀ s, HasDerivAt W (Complex.I • (W s * K s)) s

namespace IsPropagator

variable {K L V W : ℝ → 𝔅} {A B : 𝔅}

lemma star_mul_self (hW : IsPropagator K W) (s : ℝ) : star (W s) * W s = 1 :=
  (Unitary.mem_iff.mp (hW.unit s)).1

lemma mul_star_self (hW : IsPropagator K W) (s : ℝ) : W s * star (W s) = 1 :=
  (Unitary.mem_iff.mp (hW.unit s)).2

lemma norm_dress (hW : IsPropagator K W) (s : ℝ) (A : 𝔅) : ‖W s * A * star (W s)‖ = ‖A‖ :=
  norm_conj_unitary (hW.unit s) A

lemma hasDerivAt_star (hW : IsPropagator K W) (hK : ∀ s, IsSelfAdjoint (K s)) (s : ℝ) :
    HasDerivAt (fun r => star (W r)) (-(Complex.I • (K s * star (W s)))) s := by
  refine (hW.deriv s).star.congr_deriv ?_
  rw [star_smul, star_mul, (hK s).star_eq, Complex.star_def, Complex.conj_I, neg_smul]

/-- `d/ds (W A W*) = i W [K, A] W*`. -/
lemma hasDerivAt_dress (hW : IsPropagator K W) (hK : ∀ s, IsSelfAdjoint (K s)) (A : 𝔅) (s : ℝ) :
    HasDerivAt (fun r => W r * A * star (W r))
      (Complex.I • (W s * (K s * A - A * K s) * star (W s))) s := by
  refine (((hW.deriv s).mul_const A).mul (hW.hasDerivAt_star hK s)).congr_deriv ?_
  simp only [smul_mul_assoc, mul_smul_comm, mul_neg, mul_sub, sub_mul, smul_sub, mul_assoc]
  abel

/-- `W A W* = A` if `A` commutes with the generator at all times. -/
lemma dress_eq_self (hW : IsPropagator K W) (hK : ∀ s, IsSelfAdjoint (K s))
    (h : ∀ s, Commute (K s) A) (t : ℝ) : W t * A * star (W t) = A := by
  have h1 : ∀ s, HasDerivAt (fun r => W r * A * star (W r)) 0 s := fun s => by
    refine (hW.hasDerivAt_dress hK A s).congr_deriv ?_
    rw [(h s).eq, sub_self, mul_zero, zero_mul, smul_zero]
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  simp only [hW.zero, one_mul, star_one, mul_one] at h2
  exact h2

/-- **Change of the starting point and of the direction of time:** `r ↦ W(T)* W(T + σ r)` is the
propagator of `r ↦ σ K(T + σ r)`. -/
lemma reparam (hW : IsPropagator K W) (T σ : ℝ) :
    IsPropagator (fun r => σ • K (T + σ * r)) (fun r => star (W T) * W (T + σ * r)) where
  zero := by rw [mul_zero, add_zero, hW.star_mul_self]
  unit s := mul_mem (Unitary.star_mem (hW.unit T)) (hW.unit _)
  deriv s := by
    have h1 : HasDerivAt (fun r : ℝ => T + σ * r) σ s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul σ).const_add T
    refine (((hW.deriv (T + σ * s)).scomp s h1).const_mul (star (W T))).congr_deriv ?_
    simp only [mul_smul_comm, mul_assoc]
    rw [smul_comm]

/-- **Dressing.** If `K - L` commutes with `A` and the evolved `L` has commutators
`‖[W L W*, B]‖ ≤ P'` on `[0, t]`, then `W(t) A W(t)* = w A w*` for a unitary `w` with
`‖w* B w - B‖ ≤ P(t) - P(0)`. -/
lemma dressing (hW : IsPropagator K W) (hV : IsPropagator (fun s => K s - L s) V)
    (hK : ∀ s, IsSelfAdjoint (K s)) (hL : ∀ s, IsSelfAdjoint (L s))
    (hA : ∀ s, Commute (K s - L s) A) {P P' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ s, HasDerivAt P (P' s) s)
    (hb : ∀ s, 0 ≤ s → s ≤ t →
      ‖W s * L s * star (W s) * B - B * (W s * L s * star (W s))‖ ≤ P' s) :
    ∃ w ∈ unitary 𝔅, W t * A * star (W t) = w * A * star w ∧
      ‖star w * B * w - B‖ ≤ P t - P 0 := by
  have hKL : ∀ s, IsSelfAdjoint (K s - L s) := fun s => (hK s).sub (hL s)
  let w : ℝ → 𝔅 := fun s => W s * star (V s)
  have hwmem : ∀ s, w s ∈ unitary 𝔅 := fun s => mul_mem (hW.unit s) (Unitary.star_mem (hV.unit s))
  have hwstar : ∀ s, star (w s) = V s * star (W s) := fun s => by
    simp only [w, star_mul, star_star]
  have hwA : W t * A * star (W t) = w t * A * star (w t) := by
    have h1 := hV.dress_eq_self hKL hA t
    have h2 : star (V t) * A * V t = A := by
      calc star (V t) * A * V t = star (V t) * (V t * A * star (V t)) * V t := by rw [h1]
        _ = (star (V t) * V t) * A * (star (V t) * V t) := by simp only [mul_assoc]
        _ = A := by rw [hV.star_mul_self, one_mul, mul_one]
    rw [hwstar]
    simp only [w]
    calc W t * A * star (W t) = W t * (star (V t) * A * V t) * star (W t) := by rw [h2]
      _ = _ := by simp only [mul_assoc]
  have hw : ∀ s, HasDerivAt w (Complex.I • (W s * L s * star (V s))) s := fun s => by
    refine ((hW.deriv s).mul (hV.hasDerivAt_star hKL s)).congr_deriv ?_
    simp only [smul_mul_assoc, mul_smul_comm, mul_neg, mul_sub, sub_mul, smul_sub, mul_assoc]
    abel
  have hws : ∀ s, HasDerivAt (fun r => star (w r)) (-(Complex.I • (V s * L s * star (W s)))) s :=
    fun s => by
      have h2 : (fun r => star (w r)) = fun r => V r * star (W r) := funext hwstar
      rw [h2]
      refine ((hV.deriv s).mul (hW.hasDerivAt_star hK s)).congr_deriv ?_
      simp only [smul_mul_assoc, mul_smul_comm, mul_neg, mul_sub, sub_mul, smul_sub, mul_assoc]
      abel
  let f : ℝ → 𝔅 := fun s => star (w s) * B * w s
  have hf : ∀ s, HasDerivAt f (-(Complex.I • (star (w s) *
      (W s * L s * star (W s) * B - B * (W s * L s * star (W s))) * w s))) s := fun s => by
    refine (((hws s).mul_const B).mul (hw s)).congr_deriv ?_
    have e1 : star (w s) * (W s * L s * star (W s)) = V s * L s * star (W s) := by
      rw [hwstar]
      calc V s * star (W s) * (W s * L s * star (W s))
          = V s * (star (W s) * W s) * L s * star (W s) := by simp only [mul_assoc]
        _ = _ := by rw [hW.star_mul_self, mul_one]
    have e2 : W s * L s * star (W s) * w s = W s * L s * star (V s) := by
      simp only [w]
      calc W s * L s * star (W s) * (W s * star (V s))
          = W s * L s * (star (W s) * W s) * star (V s) := by simp only [mul_assoc]
        _ = _ := by rw [hW.star_mul_self, mul_one]
    have e3 : star (w s) * (W s * L s * star (W s) * B - B * (W s * L s * star (W s))) * w s =
        (star (w s) * (W s * L s * star (W s))) * B * w s -
          star (w s) * B * (W s * L s * star (W s) * w s) := by
      noncomm_ring
    rw [e3, e1, e2, smul_sub, neg_sub]
    simp only [mul_smul_comm, smul_mul_assoc, neg_mul]
    abel
  have hbound : ∀ s, 0 ≤ s → s ≤ t → ‖-(Complex.I • (star (w s) *
      (W s * L s * star (W s) * B - B * (W s * L s * star (W s))) * w s))‖ ≤ P' s :=
    fun s hs hst => by
      rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
      have h1 := norm_conj_unitary (Unitary.star_mem (hwmem s))
        (W s * L s * star (W s) * B - B * (W s * L s * star (W s)))
      rw [star_star] at h1
      rw [h1]
      exact hb s hs hst
  refine ⟨w t, hwmem t, hwA, ?_⟩
  have hw0 : w 0 = 1 := by simp only [w, hW.zero, hV.zero, star_one, mul_one]
  have hf0 : f 0 = B := by simp only [f, hw0, star_one, one_mul, mul_one]
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun s => f s - B)
    (f' := fun s => -(Complex.I • (star (w s) *
      (W s * L s * star (W s) * B - B * (W s * L s * star (W s))) * w s)))
    (B := fun s => P s - P 0) (B' := P')
    (fun s _ => ((hf s).sub_const B).continuousAt.continuousWithinAt)
    (fun s _ => ((hf s).sub_const B).hasDerivWithinAt)
    (by simp [hf0])
    (fun s => (hP s).sub_const (P 0))
    (fun s hs => hbound s hs.1 hs.2.le)
  exact key ⟨ht, le_refl t⟩

end IsPropagator

/-! ## 2. Time-dependent systems -/

/-- Terms `K_n(s)` that depend continuously on time, with the sites, supports and local algebras of a
lattice system `Λ` and norms at most those of the terms of `Λ`. -/
structure TimeSystem {ι I : Type*} [DecidableEq ι] (Λ : LatticeSystem ι I 𝔅) where
  term : I → ℝ → 𝔅
  continuous : ∀ n, Continuous (term n)
  selfAdjoint : ∀ n s, IsSelfAdjoint (term n s)
  norm_le : ∀ n s, ‖term n s‖ ≤ ‖Λ.term n‖
  term_mem : ∀ n s, term n s ∈ Λ.loc (Λ.supp n)
  comm : ∀ n s X, Disjoint (Λ.supp n) X → ∀ A ∈ Λ.loc X, Commute (term n s) A

namespace TimeSystem

variable {ι I : Type*} [DecidableEq ι] {Λ : LatticeSystem ι I 𝔅} (S : TimeSystem Λ)

/-- The generator of a finite set of terms. -/
def gen (J : Finset I) (s : ℝ) : 𝔅 := ∑ n ∈ J, S.term n s

lemma gen_selfAdjoint (J : Finset I) (s : ℝ) : IsSelfAdjoint (S.gen J s) := by
  rw [IsSelfAdjoint, gen, star_sum]
  exact Finset.sum_congr rfl fun n _ => (S.selfAdjoint n s).star_eq

lemma continuous_gen (J : Finset I) : Continuous (S.gen J) :=
  continuous_finset_sum _ fun n _ => S.continuous n

lemma gen_mem (J : Finset I) {X : Finset ι} (h : ∀ n ∈ J, Λ.supp n ⊆ X) (s : ℝ) :
    S.gen J s ∈ Λ.loc X :=
  sum_mem fun n hn => Λ.loc_mono _ _ (h n hn) (S.term_mem n s)

/-- The system with the terms `r ↦ σ K_n(T + σ r)`, `|σ| ≤ 1`. -/
noncomputable def reparam (T : ℝ) {σ : ℝ} (hσ : |σ| ≤ 1) : TimeSystem Λ where
  term n r := σ • S.term n (T + σ * r)
  continuous n := ((S.continuous n).comp (by fun_prop)).const_smul σ
  selfAdjoint n s := (IsSelfAdjoint.all σ).smul (S.selfAdjoint n _)
  norm_le n s := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ).trans (S.norm_le n _)
  term_mem n s := by
    rw [← Complex.coe_smul]
    exact (Λ.loc _).smul_mem (S.term_mem n _) _
  comm n s X h A hA := (S.comm n _ X h A hA).smul_left σ

lemma reparam_gen (J : Finset I) (T : ℝ) {σ : ℝ} (hσ : |σ| ≤ 1) :
    (S.reparam T hσ).gen J = fun r => σ • S.gen J (T + σ * r) := by
  funext r
  rw [gen, gen, Finset.smul_sum]
  rfl

/-- The commutators with `B` of the evolved terms at the site `y`. -/
noncomputable def siteComm (J : Finset I) (W : ℝ → 𝔅) (B : 𝔅) (t : ℝ) (y : ι) : ℝ :=
  ∑ n ∈ J with y ∈ Λ.supp n,
    ‖W t * S.term n t * star (W t) * B - B * (W t * S.term n t * star (W t))‖

/-- One step, as for time-independent systems. -/
lemma step (J : Finset I) {W : ℝ → 𝔅} (hW : IsPropagator (S.gen J) W) {A B : 𝔅} {X : Finset ι}
    (hA : ∀ n s, Disjoint (Λ.supp n) X → Commute (S.term n s) A) (c : ℂ) (hc : ‖c‖ ≤ 1)
    {P P' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hP : ∀ s, HasDerivAt P (P' s) s)
    (hb : ∀ s, 0 ≤ s → s ≤ t → ∑ x ∈ X, S.siteComm J W B s x ≤ P' s) :
    ‖W t * A * star (W t) * B - c • (B * (W t * A * star (W t)))‖ ≤
      ‖A * B - c • (B * A)‖ + 2 * ‖A‖ * (P t - P 0) := by
  classical
  set L : ℝ → 𝔅 := fun s => ∑ n ∈ J with ¬ Disjoint (Λ.supp n) X, S.term n s with hL
  have hLs : ∀ s, IsSelfAdjoint (L s) := fun s => by
    rw [IsSelfAdjoint, hL, star_sum]
    exact Finset.sum_congr rfl fun n _ => (S.selfAdjoint n s).star_eq
  have hdiff : ∀ s, S.gen J s - L s = ∑ n ∈ J with Disjoint (Λ.supp n) X, S.term n s := fun s => by
    rw [gen, hL, ← Finset.sum_filter_add_sum_filter_not J (fun n => Disjoint (Λ.supp n) X),
      add_sub_cancel_right]
  have hcomm : ∀ s, Commute (S.gen J s - L s) A := fun s => by
    rw [hdiff]
    exact Finset.sum_induction _ (fun a => Commute a A) (fun _ _ => Commute.add_left)
      (Commute.zero_left A) fun n hn => hA n s (Finset.mem_filter.mp hn).2
  have hLc : Continuous L := continuous_finset_sum _ fun n _ => S.continuous n
  obtain ⟨V, hV0, hVu, hVd, -⟩ := exists_propagator (K := fun s => S.gen J s - L s)
    ((S.continuous_gen J).sub hLc) fun s => (S.gen_selfAdjoint J s).sub (hLs s)
  have hbound : ∀ s, 0 ≤ s → s ≤ t →
      ‖W s * L s * star (W s) * B - B * (W s * L s * star (W s))‖ ≤ P' s := by
    intro s hs hst
    refine le_trans ?_ (hb s hs hst)
    rw [hL]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    unfold siteComm
    rw [Finset.sum_comm' (s := X) (t := fun x => J.filter fun n => x ∈ Λ.supp n)
      (t' := J) (s' := fun n => X.filter fun x => x ∈ Λ.supp n)
      (by intro x n; simp only [Finset.mem_filter]; tauto)]
    rw [← Finset.sum_filter_add_sum_filter_not J (fun n => ¬ Disjoint (Λ.supp n) X)
      (fun n => ∑ x ∈ X with x ∈ Λ.supp n,
        ‖W s * S.term n s * star (W s) * B - B * (W s * S.term n s * star (W s))‖)]
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun n _ =>
      Finset.sum_nonneg fun x _ => norm_nonneg _))
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hn).2
    exact Finset.single_le_sum (f := fun _ =>
      ‖W s * S.term n s * star (W s) * B - B * (W s * S.term n s * star (W s))‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_filter.mpr ⟨hx2, hx1⟩)
  obtain ⟨w, hw, hwA, hwB⟩ := hW.dressing (L := L) ⟨hV0, hVu, hVd⟩ (S.gen_selfAdjoint J) hLs hcomm
    ht hP hbound
  rw [hwA]
  refine (norm_conj_comm_le hw c hc).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left hwB (by positivity)

/-- **Site form of the bound** for time-dependent systems. -/
theorem siteComm_le (J : Finset I) {W : ℝ → 𝔅} (hW : IsPropagator (S.gen J) W) {B : 𝔅}
    {Y : Finset ι} (hB : ∀ n s, Disjoint (Λ.supp n) Y → Commute (S.term n s) B) {ρ : ι → ℝ}
    (hρ : ∀ y, 0 < ρ y) {κ M : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M)
    (h1 : ∀ y, ∑ n ∈ J with y ∈ Λ.supp n, 2 * ‖Λ.term n‖ * ∑ x ∈ Λ.supp n, ρ x ≤ κ * ρ y)
    (h2 : ∀ y, ∑ n ∈ J with y ∈ Λ.supp n ∧ ¬ Disjoint (Λ.supp n) Y,
      2 * ‖Λ.term n‖ * ‖B‖ ≤ M * ρ y)
    {t : ℝ} (ht : 0 ≤ t) (y : ι) : S.siteComm J W B t y ≤ M * ρ y * Real.exp (κ * t) := by
  classical
  have hdom : ∀ n s, ‖W s * S.term n s * star (W s) * B - B * (W s * S.term n s * star (W s))‖ ≤
      2 * ‖Λ.term n‖ * ‖B‖ := fun n s => by
    refine (norm_sub_le _ _).trans ?_
    have e4 := norm_mul_le (W s * S.term n s * star (W s)) B
    have e5 := norm_mul_le B (W s * S.term n s * star (W s))
    rw [hW.norm_dress] at e4 e5
    have e6 := mul_le_mul_of_nonneg_right (S.norm_le n s) (norm_nonneg B)
    nlinarith
  -- a crude bound that starts the iteration
  set c₀ : ℝ := ∑ n ∈ J, ∑ x ∈ Λ.supp n, 2 * ‖Λ.term n‖ * ‖B‖ / ρ x with hc₀
  have hc₀0 : 0 ≤ c₀ := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun x _ => by
    have := hρ x; positivity
  have hcrude : ∀ s y, S.siteComm J W B s y ≤ c₀ * ρ y := by
    intro s y
    unfold siteComm
    have e1 : ∀ n ∈ J.filter (fun n => y ∈ Λ.supp n),
        ‖W s * S.term n s * star (W s) * B - B * (W s * S.term n s * star (W s))‖ ≤
          (∑ x ∈ Λ.supp n, 2 * ‖Λ.term n‖ * ‖B‖ / ρ x) * ρ y := by
      intro n hn
      have hy := (Finset.mem_filter.mp hn).2
      have e2 : 2 * ‖Λ.term n‖ * ‖B‖ / ρ y ≤ ∑ x ∈ Λ.supp n, 2 * ‖Λ.term n‖ * ‖B‖ / ρ x :=
        Finset.single_le_sum (f := fun x => 2 * ‖Λ.term n‖ * ‖B‖ / ρ x)
          (fun x _ => by have := hρ x; positivity) hy
      calc _ ≤ 2 * ‖Λ.term n‖ * ‖B‖ := hdom n s
        _ = 2 * ‖Λ.term n‖ * ‖B‖ / ρ y * ρ y := by rw [div_mul_cancel₀ _ (hρ y).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right e2 (hρ y).le
    refine (Finset.sum_le_sum e1).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hρ y).le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
      Finset.sum_nonneg fun x _ => by have := hρ x; positivity
  -- the iteration
  have hiter : ∀ N : ℕ, ∀ s, 0 ≤ s → ∀ y, S.siteComm J W B s y ≤
      ρ y * (M * ∑ j ∈ Finset.range N, (κ * s) ^ j / (j.factorial : ℝ) +
        c₀ * ((κ * s) ^ N / (N.factorial : ℝ))) := by
    intro N
    induction N with
    | zero =>
      intro s _ y
      simpa [mul_comm] using hcrude s y
    | succ N ih =>
      intro s hs y
      let Q : ℝ → ℝ := fun r => ∑ j ∈ Finset.range (N + 1), (κ * r) ^ j / (j.factorial : ℝ)
      let Q₁ : ℝ → ℝ := fun r => ∑ j ∈ Finset.range (N + 2), (κ * r) ^ j / (j.factorial : ℝ)
      let P : ℝ → ℝ := fun r => M * Q r + c₀ * (Q₁ r - Q r)
      let p : ℝ → ℝ := fun r => M * ∑ j ∈ Finset.range N, (κ * r) ^ j / (j.factorial : ℝ) +
        c₀ * ((κ * r) ^ N / (N.factorial : ℝ))
      have hPd : ∀ r, HasDerivAt P (κ * p r) r := fun r => by
        have d1 := hasDerivAt_expPartial κ N r
        have d2 := hasDerivAt_expPartial κ (N + 1) r
        refine ((d1.const_mul M).add ((d2.sub d1).const_mul c₀)).congr_deriv ?_
        simp only [p]
        rw [Finset.sum_range_succ]
        ring
      have hP0 : P 0 = M := by
        simp only [P, Q, Q₁, mul_zero]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp
      have hP1 : P s = M * ∑ j ∈ Finset.range (N + 1), (κ * s) ^ j / (j.factorial : ℝ) +
          c₀ * ((κ * s) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
        simp only [P, Q, Q₁]
        rw [Finset.sum_range_succ _ (N + 1)]
        ring
      have hinc : 0 ≤ (P s - P 0) / κ := by
        refine div_nonneg ?_ hκ.le
        rw [hP0, hP1, Finset.sum_range_succ']
        have e7 : 0 ≤ ∑ j ∈ Finset.range N, (κ * s) ^ (j + 1) / ((j + 1).factorial : ℝ) :=
          Finset.sum_nonneg fun j _ => by positivity
        have e8 : 0 ≤ c₀ * ((κ * s) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by positivity
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        nlinarith [mul_nonneg hM e7]
      rw [← hP1]
      -- one step for each term at `y`
      have hterm : ∀ n, ‖W s * S.term n s * star (W s) * B - B * (W s * S.term n s * star (W s))‖ ≤
            (if ¬ Disjoint (Λ.supp n) Y then 2 * ‖Λ.term n‖ * ‖B‖ else 0) +
              2 * ‖Λ.term n‖ * (∑ x ∈ Λ.supp n, ρ x) * ((P s - P 0) / κ) := by
        intro n
        have hρs : 0 ≤ ∑ x ∈ Λ.supp n, ρ x := Finset.sum_nonneg fun x _ => (hρ x).le
        have hst := S.step J hW (A := S.term n s) (B := B) (X := Λ.supp n)
          (fun m r hm => S.comm m r _ hm _ (S.term_mem n s)) 1 (by simp)
          (P := fun r => (∑ x ∈ Λ.supp n, ρ x) * (P r / κ))
          (P' := fun r => (∑ x ∈ Λ.supp n, ρ x) * p r) hs
          (fun r => (((hPd r).div_const κ).const_mul _).congr_deriv (by field_simp))
          (fun r hr _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun x _ => ih r hr x)
        rw [one_smul, one_smul] at hst
        refine hst.trans (add_le_add ?_ ?_)
        · by_cases h3 : Disjoint (Λ.supp n) Y
          · rw [if_neg (not_not.mpr h3), (hB n s h3).eq, sub_self, norm_zero]
          · rw [if_pos h3]
            refine (norm_sub_le _ _).trans ?_
            have e4 := norm_mul_le (S.term n s) B
            have e5 := norm_mul_le B (S.term n s)
            have e6 := mul_le_mul_of_nonneg_right (S.norm_le n s) (norm_nonneg B)
            nlinarith
        · have e1 : (∑ x ∈ Λ.supp n, ρ x) * (P s / κ) - (∑ x ∈ Λ.supp n, ρ x) * (P 0 / κ) =
              (∑ x ∈ Λ.supp n, ρ x) * ((P s - P 0) / κ) := by ring
          rw [e1, mul_assoc (2 * ‖Λ.term n‖)]
          exact mul_le_mul_of_nonneg_right (by linarith [S.norm_le n s]) (mul_nonneg hρs hinc)
      unfold siteComm
      refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter, Finset.filter_filter]
      have e6 := h2 y
      have e9 := mul_le_mul_of_nonneg_right (h1 y) hinc
      have e10 : κ * ρ y * ((P s - P 0) / κ) = ρ y * (P s - P 0) := by field_simp
      rw [hP0] at e9 e10 hinc ⊢
      nlinarith
  -- the limit
  have hlim : Filter.Tendsto (fun N : ℕ => ρ y * (M * ∑ j ∈ Finset.range N,
      (κ * t) ^ j / (j.factorial : ℝ) + c₀ * ((κ * t) ^ N / (N.factorial : ℝ)))) Filter.atTop
      (nhds (ρ y * (M * Real.exp (κ * t) + c₀ * 0))) := by
    refine Filter.Tendsto.const_mul _ (Filter.Tendsto.add (Filter.Tendsto.const_mul _ ?_)
      (Filter.Tendsto.const_mul _ (FloorSemiring.tendsto_pow_div_factorial_atTop (κ * t))))
    have := (NormedSpace.expSeries_div_hasSum_exp (κ * t)).tendsto_sum_nat
    rwa [← Real.exp_eq_exp_ℝ] at this
  have := ge_of_tendsto' hlim fun N => hiter N t ht y
  rw [mul_zero, add_zero] at this
  linarith

/-- **Short-time bound.** For `0 ≤ t ≤ 1`, `A` in the local algebra of `X` and every term `K_n(r)`,
`‖[K_n(r), W(t) A W(t)*]‖ ≤ C_D ‖A‖ ‖K_n‖ ∑_{x ∈ X} ρ_n(x)`. -/
theorem short_time (D : ℕ) (J : Finset I) {W : ℝ → 𝔅} (hW : IsPropagator (S.gen J) W)
    {X : Finset ι} {A : 𝔅} (hA : A ∈ Λ.loc X) (n : I) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖S.term n r * (W t * A * star (W t)) - W t * A * star (W t) * S.term n r‖ ≤
      Λ.shortConst D * ‖A‖ * (‖Λ.term n‖ * ∑ x ∈ X, Λ.weight D n x) := by
  classical
  have hm0 := Λ.moment_nonneg D n
  have hBn := S.norm_le n r
  set κ : ℝ := 2 * Λ.moment D + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set M : ℝ := 2 * ‖Λ.term n‖ * Λ.moment D with hM
  have hM0 : 0 ≤ M := by positivity
  have h1 : ∀ y, ∑ m ∈ J with y ∈ Λ.supp m, 2 * ‖Λ.term m‖ * ∑ x ∈ Λ.supp m, Λ.weight D n x ≤
      κ * Λ.weight D n y := by
    intro y
    have hw := Λ.weight_pos D n y
    calc ∑ m ∈ J with y ∈ Λ.supp m, 2 * ‖Λ.term m‖ * ∑ x ∈ Λ.supp m, Λ.weight D n x
        ≤ ∑ m ∈ J with y ∈ Λ.supp m,
          2 * (‖Λ.term m‖ * (Λ.supp m).card * (1 + Λ.diam m) ^ D) * Λ.weight D n y := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hy := (Finset.mem_filter.mp hm).2
          have h2 : ∑ x ∈ Λ.supp m, Λ.weight D n x ≤
              (Λ.supp m).card * ((1 + Λ.diam m) ^ D * Λ.weight D n y) := by
            rw [← nsmul_eq_mul]
            exact Finset.sum_le_card_nsmul _ _ _ fun x hx => Λ.weight_le D n m hy hx
          calc 2 * ‖Λ.term m‖ * ∑ x ∈ Λ.supp m, Λ.weight D n x
              ≤ 2 * ‖Λ.term m‖ * ((Λ.supp m).card * ((1 + Λ.diam m) ^ D * Λ.weight D n y)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
      _ = 2 * (∑ m ∈ J with y ∈ Λ.supp m, ‖Λ.term m‖ * (Λ.supp m).card * (1 + Λ.diam m) ^ D) *
          Λ.weight D n y := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * Λ.moment D * Λ.weight D n y := by
          have := Λ.moment_le D y J
          gcongr
      _ ≤ _ := by rw [hκ]; nlinarith
  have h2 : ∀ y, ∑ m ∈ J with y ∈ Λ.supp m ∧ ¬ Disjoint (Λ.supp m) (Λ.supp n),
      2 * ‖Λ.term m‖ * ‖S.term n r‖ ≤ M * Λ.weight D n y := by
    intro y
    have hw := Λ.weight_pos D n y
    rw [← Finset.filter_filter, Finset.sum_filter]
    calc _ ≤ ∑ m ∈ J with y ∈ Λ.supp m, 2 * ‖Λ.term n‖ *
          (‖Λ.term m‖ * (Λ.supp m).card * (1 + Λ.diam m) ^ D) * Λ.weight D n y := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hd := Λ.diam_nonneg m
          by_cases h3 : Disjoint (Λ.supp m) (Λ.supp n)
          · rw [if_neg (not_not.mpr h3)]
            positivity
          · rw [if_pos h3]
            have h4 := Λ.one_le_weight D n m (Finset.mem_filter.mp hm).2 h3
            have h5 : (1 : ℝ) ≤ (Λ.supp m).card := by
              exact_mod_cast Finset.card_pos.mpr (Λ.supp_nonempty m)
            have h6 : 1 ≤ (Λ.supp m).card * ((1 + Λ.diam m) ^ D * Λ.weight D n y) := by
              nlinarith
            calc 2 * ‖Λ.term m‖ * ‖S.term n r‖ ≤ 2 * ‖Λ.term m‖ * ‖Λ.term n‖ * 1 := by
                  rw [mul_one]
                  gcongr
              _ ≤ 2 * ‖Λ.term m‖ * ‖Λ.term n‖ *
                  ((Λ.supp m).card * ((1 + Λ.diam m) ^ D * Λ.weight D n y)) :=
                mul_le_mul_of_nonneg_left h6 (by positivity)
              _ = _ := by ring
      _ = 2 * ‖Λ.term n‖ * (∑ m ∈ J with y ∈ Λ.supp m,
          ‖Λ.term m‖ * (Λ.supp m).card * (1 + Λ.diam m) ^ D) * Λ.weight D n y := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * ‖Λ.term n‖ * Λ.moment D * Λ.weight D n y := by
          have := Λ.moment_le D y J
          gcongr
      _ = _ := by rw [hM]
  have hsite : ∀ s, 0 ≤ s → ∀ y, S.siteComm J W (S.term n r) s y ≤
      M * Λ.weight D n y * Real.exp (κ * s) := fun s hs y =>
    S.siteComm_le J hW (B := S.term n r) (Y := Λ.supp n)
      (fun m u hm => S.comm m u _ hm _ (S.term_mem n r)) (Λ.weight_pos D n) hκ0 hM0 h1 h2 hs y
  have hstep := S.step J hW (A := A) (B := S.term n r) (X := X)
    (fun m u hm => S.comm m u _ hm _ hA) 1 (by simp)
    (P := fun s => (∑ x ∈ X, Λ.weight D n x) * M * (Real.exp (κ * s) / κ))
    (P' := fun s => (∑ x ∈ X, Λ.weight D n x) * M * Real.exp (κ * s)) ht
    (fun s => by
      have e1 : HasDerivAt (fun s : ℝ => κ * s) κ s := by
        simpa using (hasDerivAt_id s).const_mul κ
      refine ((e1.exp.div_const κ).const_mul _).congr_deriv ?_
      field_simp)
    (fun s hs _ => by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => (hsite s hs x).trans (le_of_eq (by ring)))
  rw [one_smul, one_smul] at hstep
  rw [norm_sub_rev]
  refine hstep.trans ?_
  have hWt : 0 ≤ ∑ x ∈ X, Λ.weight D n x := Finset.sum_nonneg fun x _ => (Λ.weight_pos D n x).le
  -- the commutator at time zero
  have h3 : ‖A * S.term n r - S.term n r * A‖ ≤
      2 * ‖A‖ * (‖Λ.term n‖ * ∑ x ∈ X, Λ.weight D n x) := by
    by_cases hd : Disjoint (Λ.supp n) X
    · rw [(S.comm n r X hd A hA).eq, sub_self, norm_zero]
      positivity
    · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hd
      have h4 : 1 ≤ Λ.weight D n x := by
        have h5 : ((1 + ‖Λ.pos x - Λ.pos x‖) ^ D)⁻¹ ≤ Λ.weight D n x :=
          Finset.single_le_sum (f := fun z => ((1 + ‖Λ.pos x - Λ.pos z‖) ^ D)⁻¹)
            (fun _ _ => by positivity) hx1
        simpa using h5
      have h6 : 1 ≤ ∑ x ∈ X, Λ.weight D n x :=
        h4.trans (Finset.single_le_sum (f := fun x => Λ.weight D n x)
          (fun x _ => (Λ.weight_pos D n x).le) hx2)
      calc ‖A * S.term n r - S.term n r * A‖ ≤ ‖A‖ * ‖S.term n r‖ + ‖S.term n r‖ * ‖A‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ = 2 * ‖A‖ * (‖S.term n r‖ * 1) := by ring
        _ ≤ _ := by gcongr
  have h4 : Real.exp (κ * t) / κ - Real.exp (κ * 0) / κ ≤ Real.exp κ := by
    have e1 : Real.exp (κ * t) ≤ Real.exp κ := Real.exp_le_exp.mpr (by nlinarith)
    have e2 : Real.exp (κ * t) / κ ≤ Real.exp κ := by
      rw [div_le_iff₀ hκ0]
      have := Real.exp_pos κ
      have : (1 : ℝ) ≤ κ := by rw [hκ]; linarith
      nlinarith
    have e3 : 0 ≤ Real.exp (κ * 0) / κ := by positivity
    linarith
  have h5 : 2 * ‖A‖ * ((∑ x ∈ X, Λ.weight D n x) * M * (Real.exp (κ * t) / κ) -
      (∑ x ∈ X, Λ.weight D n x) * M * (Real.exp (κ * 0) / κ)) ≤
      2 * ‖A‖ * ((∑ x ∈ X, Λ.weight D n x) * M * Real.exp κ) := by
    rw [← mul_sub]
    gcongr
  calc _ ≤ 2 * ‖A‖ * (‖Λ.term n‖ * ∑ x ∈ X, Λ.weight D n x) +
        2 * ‖A‖ * ((∑ x ∈ X, Λ.weight D n x) * M * Real.exp κ) := add_le_add h3 h5
    _ = _ := by rw [LatticeSystem.shortConst, hM, hκ]; ring

end TimeSystem

end LaughlinFQHE.Abstract
