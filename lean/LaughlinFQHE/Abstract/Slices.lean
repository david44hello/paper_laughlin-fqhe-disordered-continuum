/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.TimeFlow

/-!
# Families of lattice systems with common bounds

The members `K_n(s)` of a `TimeSystem` at a fixed parameter `s` form a lattice system with the
constants of the dominating system. Its dynamics depends continuously on `s`, and leaving out the
terms outside a large disk changes it on observables inside the disk only a little. All constants
grow polynomially in time.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology
open Filter

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι]

/-! ## 1. Polynomial growth -/

namespace LatticeSystem

variable (Λ : LatticeSystem ι I 𝔅)

/-- The growth of the localization constants of order `D` up to the time `t`. -/
noncomputable def tgrowth (D : ℕ) (t : ℝ) : ℝ := Λ.growth D (⌈|t|⌉₊ + 1)

/-- The constant in the polynomial bound of the growth. -/
noncomputable def growthConst (D : ℕ) : ℝ := 2 * 2 ^ D + 3 * Λ.cutConst (D + 2) * 4 ^ (D + 3)

variable [Nonempty I]

lemma growth_nonneg (D N : ℕ) : 0 ≤ Λ.growth D N := by
  have h2 := Λ.cutConst_nonneg (D + 2)
  unfold growth
  positivity

lemma tgrowth_nonneg (D : ℕ) (t : ℝ) : 0 ≤ Λ.tgrowth D t := Λ.growth_nonneg D _

lemma growthConst_nonneg (D : ℕ) : 0 ≤ Λ.growthConst D := by
  have h2 := Λ.cutConst_nonneg (D + 2)
  unfold growthConst
  positivity

/-- The growth is at most polynomial in time. -/
lemma tgrowth_le (D : ℕ) (t : ℝ) : Λ.tgrowth D t ≤ Λ.growthConst D * (1 + |t|) ^ (D + 3) := by
  have hc := Λ.cutConst_nonneg (D + 2)
  have ht := abs_nonneg t
  have hN : ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + |t|) := by
    have h1 := (Nat.ceil_lt_add_one ht).le
    push_cast
    linarith
  have hN0 : (0 : ℝ) ≤ ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ (1 + |t|) ^ (D + 3) := one_le_pow₀ (by linarith)
  have h2 : ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) * (2 * ((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) ^ (D + 2) ≤
      4 ^ (D + 3) * (1 + |t|) ^ (D + 3) := by
    calc ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) * (2 * ((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) ^ (D + 2)
        ≤ (4 * (1 + |t|)) * (4 * (1 + |t|)) ^ (D + 2) := by
          refine mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (by positivity) (by positivity)
      _ = _ := by rw [← pow_succ', mul_pow]
  rw [tgrowth, growth, growthConst, add_mul]
  refine add_le_add (le_mul_of_one_le_right (by positivity) h1) ?_
  calc 3 * Λ.cutConst (D + 2) * ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) *
        (2 * ((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) ^ (D + 2)
      = 3 * Λ.cutConst (D + 2) * (((⌈|t|⌉₊ + 1 : ℕ) : ℝ) *
        (2 * ((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) ^ (D + 2)) := by ring
    _ ≤ 3 * Λ.cutConst (D + 2) * (4 ^ (D + 3) * (1 + |t|) ^ (D + 3)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

omit [Nonempty I] in
lemma abs_le_ceil (t : ℝ) {u : ℝ} (hu : |u| ≤ |t|) : |u| ≤ ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) := by
  have h1 := Nat.le_ceil |t|
  push_cast
  linarith

/-- The finite evolutions keep localized observables, with the constant for the time `t`. -/
lemma locBd_evolve_tgrowth {D : ℕ} (J : Finset I) {p : ℂ} {C : ℝ} {A : 𝔅} (h : Λ.LocBd p D C A)
    {t u : ℝ} (hu : |u| ≤ |t|) : Λ.LocBd p D (Λ.tgrowth D t * C) (evolve (Λ.gen J) u A) :=
  Λ.locBd_evolve_gen J h (Nat.le_add_left 1 _) (abs_le_ceil t hu)

end LatticeSystem

/-! ## 2. Members of a family -/

namespace TimeSystem

variable {Λ : LatticeSystem ι I 𝔅} (S S' : TimeSystem Λ)

/-- The lattice system with the terms `K_n(s)` at a fixed parameter `s`. -/
def slice (s : ℝ) : LatticeSystem ι I 𝔅 where
  pos := Λ.pos
  density := Λ.density
  card_le := Λ.card_le
  loc := Λ.loc
  loc_closed := Λ.loc_closed
  loc_mono := Λ.loc_mono
  term n := S.term n s
  supp := Λ.supp
  diam := Λ.diam
  selfAdjoint n := S.selfAdjoint n s
  supp_nonempty := Λ.supp_nonempty
  dist_le := Λ.dist_le
  term_mem n := S.term_mem n s
  comm n := S.comm n s
  moment := Λ.moment
  moment_le D y J := by
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (Λ.moment_le D y J)
    have := Λ.diam_nonneg n
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (S.norm_le n s) (Nat.cast_nonneg _))
      (by positivity)

lemma locBd_slice {s : ℝ} {p : ℂ} {D : ℕ} {C : ℝ} {A : 𝔅} :
    (S.slice s).LocBd p D C A ↔ Λ.LocBd p D C A :=
  ⟨fun h => ⟨h.pos, h.norm_le, h.far_le⟩, fun h => ⟨h.pos, h.norm_le, h.far_le⟩⟩

lemma slice_quasi (s : ℝ) : (S.slice s).quasi = Λ.quasi := rfl

lemma slice_gen (s : ℝ) (J : Finset I) : (S.slice s).gen J = S.gen J s := rfl

open Classical in
/-- The system with only the terms that satisfy `P`. -/
noncomputable def restrict (P : I → Prop) : TimeSystem Λ where
  term n s := if P n then S.term n s else 0
  continuous n := by
    by_cases h : P n
    · simpa only [h, if_true] using S.continuous n
    · simpa only [h, if_false] using continuous_const
  selfAdjoint n s := by
    by_cases h : P n
    · simpa only [h, if_true] using S.selfAdjoint n s
    · simpa only [h, if_false] using IsSelfAdjoint.zero 𝔅
  norm_le n s := by
    by_cases h : P n
    · simpa only [h, if_true] using S.norm_le n s
    · simp only [h, if_false, norm_zero, norm_nonneg]
  term_mem n s := by
    by_cases h : P n
    · simpa only [h, if_true] using S.term_mem n s
    · simpa only [h, if_false] using zero_mem _
  comm n s X hX A hA := by
    by_cases h : P n
    · simpa only [h, if_true] using S.comm n s X hX A hA
    · simpa only [h, if_false] using Commute.zero_left A

lemma restrict_pos {P : I → Prop} {n : I} (h : P n) (s : ℝ) :
    (S.restrict P).term n s = S.term n s := if_pos h

lemma restrict_neg {P : I → Prop} {n : I} (h : ¬ P n) (s : ℝ) : (S.restrict P).term n s = 0 :=
  if_neg h

variable [Nonempty I]

/-- **Comparison of two members.** If the commutators of the differences of the terms with every
observable localized to order `D` with constant `g_D(t) C` have finite sums at most `c`, the two
dynamics differ on `A` by at most `c |t|`. -/
theorem norm_flow_sub_le {s s' : ℝ} {p : ℂ} {D : ℕ} (hD : 1 ≤ D) {C c : ℝ} {A : 𝔅}
    (h : Λ.LocBd p D C A) (t : ℝ)
    (hc : ∀ (J : Finset I) (B : 𝔅), Λ.LocBd p D (Λ.tgrowth D t * C) B →
      ∑ n ∈ J, ‖(S.term n s - S'.term n s') * B - B * (S.term n s - S'.term n s')‖ ≤ c) :
    ‖(S.slice s).flow t A - (S'.slice s').flow t A‖ ≤ c * |t| := by
  have hA : A ∈ Λ.quasi := h.mem_quasi hD
  have h1 := (S.slice s).tendsto_flow (A := A) hA t
  have h2 := (S'.slice s').tendsto_flow (A := A) hA t
  refine le_of_tendsto' (h1.sub h2).norm fun J => ?_
  have h3 := norm_evolve_sub_curve_le' (M := (S.slice s).gen J)
    (g := fun u => evolve ((S'.slice s').gen J) u A)
    (g' := fun u => Complex.I • ((S'.slice s').gen J * evolve ((S'.slice s').gen J) u A -
      evolve ((S'.slice s').gen J) u A * (S'.slice s').gen J)) (c := c) (t := t)
    ((S.slice s).gen_selfAdjoint J) (fun u => hasDerivAt_evolve _ u A) (fun u hu => ?_)
  · rwa [evolve_zero] at h3
  · have hB : Λ.LocBd p D (Λ.tgrowth D t * C) (evolve ((S'.slice s').gen J) u A) :=
      (S'.locBd_slice (s := s')).mp
        ((S'.slice s').locBd_evolve_tgrowth J ((S'.locBd_slice (s := s')).mpr h) hu)
    generalize evolve ((S'.slice s').gen J) u A = B at hB
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
    refine le_trans (le_of_eq_of_le (congrArg norm ?_) (norm_sum_le J fun n =>
      (S.term n s - S'.term n s') * B - B * (S.term n s - S'.term n s'))) (hc J B hB)
    rw [LatticeSystem.gen, LatticeSystem.gen, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, sub_mul, mul_sub]
    change _ = (∑ n ∈ J, (S.slice s).term n) * B - (∑ n ∈ J, (S'.slice s').term n) * B -
      (B * (∑ n ∈ J, (S.slice s).term n) - B * ∑ n ∈ J, (S'.slice s').term n)
    abel

omit [Nonempty I] in
/-- The difference of two terms commutes with the algebras of disjoint sets. -/
lemma comm_sub (n : I) (s s' : ℝ) (X : Finset ι) (h : Disjoint (Λ.supp n) X) (A : 𝔅)
    (hA : A ∈ Λ.loc X) : Commute (S.term n s - S'.term n s') A :=
  (S.comm n s X h A hA).sub_left (S'.comm n s' X h A hA)

/-- **Dependence on the parameter:** if the terms are Lipschitz in `s`, relative to the dominating
system, so is the dynamics on localized observables. -/
theorem norm_flow_param_le (hlip : ∀ n s s', ‖S.term n s - S.term n s'‖ ≤ |s - s'| * ‖Λ.term n‖)
    {p : ℂ} {C : ℝ} {A : 𝔅} (h : Λ.LocBd p 4 C A) (s s' t : ℝ) :
    ‖(S.slice s).flow t A - (S.slice s').flow t A‖ ≤
      64 * (Λ.moment 4 * Λ.latticeConst) * (Λ.tgrowth 4 t * C) * |s - s'| * |t| := by
  refine S.norm_flow_sub_le S (by norm_num) h t fun J B hB => ?_
  have hC := hB.pos
  have h1 : ∀ n ∈ J, ‖(S.term n s - S.term n s') * B - B * (S.term n s - S.term n s')‖ ≤
      4 * 2 ^ 4 * (Λ.tgrowth 4 t * C) * |s - s'| * (‖Λ.term n‖ * Λ.wt 4 n p) := fun n _ => by
    obtain ⟨z, hz, hle⟩ := hB.exists_norm_comm_le (Λ.supp_nonempty n) (S.comm_sub S n s s')
    have hw : ((1 + ‖p - Λ.pos z‖) ^ 4)⁻¹ ≤ Λ.wt 4 n p :=
      Finset.single_le_sum (f := fun z => ((1 + ‖p - Λ.pos z‖) ^ 4)⁻¹)
        (fun _ _ => by positivity) hz
    refine hle.trans ?_
    calc 4 * 2 ^ 4 * (Λ.tgrowth 4 t * C) *
          (‖S.term n s - S.term n s'‖ * ((1 + ‖p - Λ.pos z‖) ^ 4)⁻¹)
        ≤ 4 * 2 ^ 4 * (Λ.tgrowth 4 t * C) * ((|s - s'| * ‖Λ.term n‖) * Λ.wt 4 n p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (hlip n s s') hw (by positivity) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Λ.sum_wt_near J p) (by positivity)).trans (le_of_eq ?_)
  ring

/-- **Leaving out the terms outside a disk:** the dynamics changes on observables localized around the
center by `O((1+R)^{-k})`. -/
theorem norm_flow_restrict_le (k : ℕ) {p : ℂ} {R : ℝ} (hR : 0 ≤ R) {C : ℝ} {A : 𝔅}
    (h : Λ.LocBd p (k + 4) C A) (s t : ℝ) :
    ‖(S.slice s).flow t A - ((S.restrict fun n => Λ.supp n ⊆ Λ.sites p R).slice s).flow t A‖ ≤
      4 * 2 ^ (k + 4) * (Λ.moment (k + 4) * Λ.latticeConst) * (Λ.tgrowth (k + 4) t * C) *
        ((1 + R) ^ k)⁻¹ * |t| := by
  classical
  refine S.norm_flow_sub_le _ (by omega) h t fun J B hB => ?_
  have hC := hB.pos
  set S' := S.restrict fun n => Λ.supp n ⊆ Λ.sites p R with hS'
  have hin : ∀ n, Λ.supp n ⊆ Λ.sites p R → S'.term n s = S.term n s := fun n hn =>
    S.restrict_pos (P := fun n => Λ.supp n ⊆ Λ.sites p R) hn s
  have hout : ∀ n, ¬ Λ.supp n ⊆ Λ.sites p R → S'.term n s = 0 := fun n hn =>
    S.restrict_neg (P := fun n => Λ.supp n ⊆ Λ.sites p R) hn s
  rw [← Finset.sum_filter_add_sum_filter_not J fun n => Λ.supp n ⊆ Λ.sites p R]
  have h0 : ∑ n ∈ J with Λ.supp n ⊆ Λ.sites p R,
      ‖(S.term n s - S'.term n s) * B - B * (S.term n s - S'.term n s)‖ = 0 :=
    Finset.sum_eq_zero fun n hn => by
      rw [hin n (Finset.mem_filter.mp hn).2, sub_self, zero_mul, mul_zero, sub_self, norm_zero]
  rw [h0, zero_add]
  have h1 : ∀ n ∈ J.filter (fun n => ¬ Λ.supp n ⊆ Λ.sites p R),
      ‖(S.term n s - S'.term n s) * B - B * (S.term n s - S'.term n s)‖ ≤
      4 * 2 ^ (k + 4) * (Λ.tgrowth (k + 4) t * C) * (‖Λ.term n‖ * Λ.wt (k + 4) n p) := by
    intro n hn
    obtain ⟨z, hz, hle⟩ := hB.exists_norm_comm_le (Λ.supp_nonempty n) (S.comm_sub S' n s s)
    have hw : ((1 + ‖p - Λ.pos z‖) ^ (k + 4))⁻¹ ≤ Λ.wt (k + 4) n p :=
      Finset.single_le_sum (f := fun z => ((1 + ‖p - Λ.pos z‖) ^ (k + 4))⁻¹)
        (fun _ _ => by positivity) hz
    have h2 : ‖S.term n s - S'.term n s‖ ≤ ‖Λ.term n‖ := by
      rw [hout n (Finset.mem_filter.mp hn).2, sub_zero]
      exact S.norm_le n s
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul h2 hw (by positivity) (norm_nonneg _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Λ.sum_wt_far k _ p hR fun n hn => ?_)
    (by positivity)).trans (le_of_eq (by ring))
  obtain ⟨y, hy1, hy2⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hn).2
  refine ⟨y, hy1, ?_⟩
  rw [LatticeSystem.mem_sites, not_le, norm_sub_rev] at hy2
  exact hy2.le

/-- The dynamics of the terms inside a disk keeps the algebra of the disk. -/
lemma flow_restrict_mem {p : ℂ} {R : ℝ} {Z : Finset ι} (hZ : Λ.sites p R ⊆ Z) {A : 𝔅}
    (hA : A ∈ Λ.loc Z) (s t : ℝ) :
    ((S.restrict fun n => Λ.supp n ⊆ Λ.sites p R).slice s).flow t A ∈ Λ.loc Z := by
  classical
  set S' := S.restrict fun n => Λ.supp n ⊆ Λ.sites p R with hS'
  have hq : A ∈ (S'.slice s).quasi := Λ.mem_quasi_of_mem_loc hA
  refine (Λ.loc_closed Z).mem_of_tendsto ((S'.slice s).tendsto_flow hq t)
    (Eventually.of_forall fun J => evolve_mem (Λ.loc_closed Z) (sum_mem fun n _ => ?_) hA t)
  change S'.term n s ∈ Λ.loc Z
  by_cases h : Λ.supp n ⊆ Λ.sites p R
  · rw [S.restrict_pos (P := fun n => Λ.supp n ⊆ Λ.sites p R) h s]
    exact Λ.loc_mono _ _ (h.trans hZ) (S.term_mem n s)
  · rw [S.restrict_neg (P := fun n => Λ.supp n ⊆ Λ.sites p R) h s]
    exact zero_mem _

end TimeSystem

end LaughlinFQHE.Abstract
