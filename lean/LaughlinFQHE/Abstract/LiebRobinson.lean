/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# A Lieb-Robinson bound in an abstract C*-algebra

A finite family of self-adjoint terms `K n` with finite supports `Z n`, two terms commuting when
their supports are disjoint, generates `τ_t(A) = e^{itK} A e^{-itK}`, `K = ∑ K n`. For a weight
`ρ > 0` on the sites that varies little over each support, commutators of `τ_t(A)` with an element
`B` that commutes with all terms away from a set `Y` stay small away from `Y`. No grading is used:
the same argument covers commutators and anticommutators of `τ_t(A)` with `B`.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-! ## 1. The evolution -/

/-- `e^{itK}`. -/
noncomputable def expI (K : 𝔅) (t : ℝ) : 𝔅 := NormedSpace.exp (t • (Complex.I • K))

/-- `τ_t(A) = e^{itK} A e^{-itK}`. -/
noncomputable def evolve (K : 𝔅) (t : ℝ) (A : 𝔅) : 𝔅 := expI K t * A * expI K (-t)

lemma expI_zero (K : 𝔅) : expI K 0 = 1 := by
  rw [expI, zero_smul, NormedSpace.exp_zero]

lemma expI_add (K : 𝔅) (s t : ℝ) : expI K (s + t) = expI K s * expI K t := by
  letI : NormedAlgebra ℚ 𝔅 := NormedAlgebra.restrictScalars ℚ ℝ 𝔅
  rw [expI, add_smul, NormedSpace.exp_add_of_commute]
  · rfl
  · exact ((Commute.refl (Complex.I • K)).smul_left s).smul_right t

lemma expI_neg_mul (K : 𝔅) (t : ℝ) : expI K (-t) * expI K t = 1 := by
  rw [← expI_add, neg_add_cancel, expI_zero]

lemma expI_mul_neg (K : 𝔅) (t : ℝ) : expI K t * expI K (-t) = 1 := by
  rw [← expI_add, add_neg_cancel, expI_zero]

lemma star_expI {K : 𝔅} (hK : IsSelfAdjoint K) (t : ℝ) : star (expI K t) = expI K (-t) := by
  rw [expI, expI, NormedSpace.star_exp]
  congr 1
  rw [star_smul, star_smul, hK.star_eq, star_trivial, Complex.star_def, Complex.conj_I, neg_smul,
    smul_neg, neg_smul]

lemma expI_mem_unitary {K : 𝔅} (hK : IsSelfAdjoint K) (t : ℝ) : expI K t ∈ unitary 𝔅 := by
  rw [Unitary.mem_iff, star_expI hK]
  exact ⟨expI_neg_mul K t, expI_mul_neg K t⟩

lemma hasDerivAt_expI (K : 𝔅) (t : ℝ) :
    HasDerivAt (expI K) (expI K t * (Complex.I • K)) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • K) t

lemma hasDerivAt_expI' (K : 𝔅) (t : ℝ) :
    HasDerivAt (expI K) ((Complex.I • K) * expI K t) t :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • K) t

lemma commute_expI {K A : 𝔅} (h : Commute K A) (t : ℝ) : Commute (expI K t) A :=
  ((h.smul_left Complex.I).smul_left t).exp_left

lemma evolve_zero (K A : 𝔅) : evolve K 0 A = A := by
  rw [evolve, neg_zero, expI_zero, one_mul, mul_one]

lemma norm_conj_unitary {u : 𝔅} (hu : u ∈ unitary 𝔅) (A : 𝔅) : ‖u * A * star u‖ = ‖A‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu), CStarRing.norm_mem_unitary_mul _ hu]

lemma norm_evolve {K : 𝔅} (hK : IsSelfAdjoint K) (t : ℝ) (A : 𝔅) : ‖evolve K t A‖ = ‖A‖ := by
  rw [evolve, ← star_expI hK]
  exact norm_conj_unitary (expI_mem_unitary hK t) A

lemma evolve_sum {ι : Type*} (s : Finset ι) (K : 𝔅) (t : ℝ) (A : ι → 𝔅) :
    evolve K t (∑ i ∈ s, A i) = ∑ i ∈ s, evolve K t (A i) := by
  simp only [evolve, Finset.mul_sum, Finset.sum_mul]

/-! ## 2. Removing the terms that commute with `A` -/

/-- If `K - L` commutes with `A` and `L` generates commutators `[τ_s(L), B]` of norm at most
`P'(s)` for `0 ≤ s ≤ t`, then `τ_t(A) = w A w*` for a unitary `w` with
`‖w* B w - B‖ ≤ P(t) - P(0)`. -/
lemma dressing {K L A B : 𝔅} (hK : IsSelfAdjoint K) (hL : IsSelfAdjoint L)
    (hA : Commute (K - L) A) {P P' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ s, HasDerivAt P (P' s) s)
    (hb : ∀ s, 0 ≤ s → s ≤ t → ‖evolve K s L * B - B * evolve K s L‖ ≤ P' s) :
    ∃ w ∈ unitary 𝔅, evolve K t A = w * A * star w ∧ ‖star w * B * w - B‖ ≤ P t - P 0 := by
  have hKL : IsSelfAdjoint (K - L) := hK.sub hL
  let w : ℝ → 𝔅 := fun s => expI K s * expI (K - L) (-s)
  have hwmem : ∀ s, w s ∈ unitary 𝔅 := fun s =>
    mul_mem (expI_mem_unitary hK s) (expI_mem_unitary hKL (-s))
  have hwstar : ∀ s, star (w s) = expI (K - L) s * expI K (-s) := fun s => by
    simp only [w, star_mul, star_expI hK, star_expI hKL, neg_neg]
  have hwA : evolve K t A = w t * A * star (w t) := by
    rw [hwstar]
    simp only [w, evolve]
    have h1 : expI (K - L) (-t) * A = A * expI (K - L) (-t) := (commute_expI hA (-t)).eq
    calc expI K t * A * expI K (-t)
        = expI K t * (A * (expI (K - L) (-t) * expI (K - L) t)) * expI K (-t) := by
          rw [expI_neg_mul, mul_one]
      _ = expI K t * (expI (K - L) (-t) * A) * expI (K - L) t * expI K (-t) := by
          rw [h1]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  -- derivative of `w` and of its adjoint
  have hneg : ∀ (M : 𝔅) (s : ℝ), HasDerivAt (fun r => expI M (-r))
      (-(expI M (-s) * (Complex.I • M))) s := fun M s => by
    refine ((hasDerivAt_expI M (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
    simp
  have hneg' : ∀ (M : 𝔅) (s : ℝ), HasDerivAt (fun r => expI M (-r))
      (-((Complex.I • M) * expI M (-s))) s := fun M s => by
    refine ((hasDerivAt_expI' M (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
    simp
  have hw : ∀ s, HasDerivAt w (expI K s * (Complex.I • L) * expI (K - L) (-s)) s := fun s => by
    have h1 := (hasDerivAt_expI K s).mul (hneg' (K - L) s)
    refine h1.congr_deriv ?_
    rw [smul_sub]
    noncomm_ring
  have hws : ∀ s, HasDerivAt (fun r => star (w r))
      (-(expI (K - L) s * (Complex.I • L) * expI K (-s))) s := fun s => by
    have h1 := (hasDerivAt_expI (K - L) s).mul (hneg' K s)
    have h2 : (fun r => star (w r)) = fun r => expI (K - L) r * expI K (-r) := funext hwstar
    rw [h2]
    refine h1.congr_deriv ?_
    rw [smul_sub]
    noncomm_ring
  let f : ℝ → 𝔅 := fun s => star (w s) * B * w s
  have hf : ∀ s, HasDerivAt f
      (-(Complex.I • (star (w s) * (evolve K s L * B - B * evolve K s L) * w s))) s := fun s => by
    have h1 := ((hws s).mul_const B).mul (hw s)
    refine h1.congr_deriv ?_
    have e1 : star (w s) * evolve K s L = expI (K - L) s * L * expI K (-s) := by
      rw [hwstar, evolve]
      calc expI (K - L) s * expI K (-s) * (expI K s * L * expI K (-s))
          = expI (K - L) s * (expI K (-s) * expI K s) * L * expI K (-s) := by
            simp only [mul_assoc]
        _ = _ := by rw [expI_neg_mul, mul_one]
    have e2 : evolve K s L * w s = expI K s * L * expI (K - L) (-s) := by
      simp only [w, evolve]
      calc expI K s * L * expI K (-s) * (expI K s * expI (K - L) (-s))
          = expI K s * L * (expI K (-s) * expI K s) * expI (K - L) (-s) := by
            simp only [mul_assoc]
        _ = _ := by rw [expI_neg_mul, mul_one]
    have e3 : star (w s) * (evolve K s L * B - B * evolve K s L) * w s =
        (star (w s) * evolve K s L) * B * w s - star (w s) * B * (evolve K s L * w s) := by
      noncomm_ring
    rw [e3, e1, e2, smul_sub, neg_sub]
    simp only [mul_smul_comm, smul_mul_assoc, neg_mul]
    abel
  have hbound : ∀ s, 0 ≤ s → s ≤ t → ‖-(Complex.I •
      (star (w s) * (evolve K s L * B - B * evolve K s L) * w s))‖ ≤ P' s := fun s hs hst => by
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    have h1 := norm_conj_unitary (Unitary.star_mem (hwmem s))
      (evolve K s L * B - B * evolve K s L)
    rw [star_star] at h1
    rw [h1]
    exact hb s hs hst
  refine ⟨w t, hwmem t, hwA, ?_⟩
  have hw0 : w 0 = 1 := by simp only [w, neg_zero, expI_zero, mul_one]
  have hf0 : f 0 = B := by simp only [f, hw0, star_one, one_mul, mul_one]
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun s => f s - B)
    (f' := fun s => -(Complex.I • (star (w s) * (evolve K s L * B - B * evolve K s L) * w s)))
    (B := fun s => P s - P 0) (B' := P')
    (fun s _ => ((hf s).sub_const B).continuousAt.continuousWithinAt)
    (fun s _ => ((hf s).sub_const B).hasDerivWithinAt)
    (by simp [hf0])
    (fun s => (hP s).sub_const (P 0))
    (fun s hs => hbound s hs.1 hs.2.le)
  exact key ⟨ht, le_refl t⟩

/-- Commutators and anticommutators of `w A w*` with `B`, compared with those of `A`. -/
lemma norm_conj_comm_le {w A B : 𝔅} (hw : w ∈ unitary 𝔅) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    ‖w * A * star w * B - c • (B * (w * A * star w))‖ ≤
      ‖A * B - c • (B * A)‖ + 2 * ‖A‖ * ‖star w * B * w - B‖ := by
  have hw1 : star w * w = 1 := (Unitary.mem_iff.mp hw).1
  have hw2 : w * star w = 1 := (Unitary.mem_iff.mp hw).2
  set F := star w * B * w with hF
  have h1 : w * A * star w * B - c • (B * (w * A * star w)) =
      w * (A * F - c • (F * A)) * star w := by
    have e1 : w * (A * F) * star w = w * A * star w * B := by
      rw [hF]
      calc w * (A * (star w * B * w)) * star w = w * A * star w * B * (w * star w) := by
            simp only [mul_assoc]
        _ = _ := by rw [hw2, mul_one]
    have e2 : w * (F * A) * star w = B * (w * A * star w) := by
      rw [hF]
      calc w * (star w * B * w * A) * star w = (w * star w) * B * (w * A * star w) := by
            simp only [mul_assoc]
        _ = _ := by rw [hw2, one_mul]
    rw [mul_sub, sub_mul, e1, mul_smul_comm, smul_mul_assoc, e2]
  rw [h1, norm_conj_unitary hw]
  have h2 : A * F - c • (F * A) = (A * B - c • (B * A)) + (A * (F - B) - c • ((F - B) * A)) := by
    rw [mul_sub, sub_mul, smul_sub]
    abel
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sub_le _ _).trans ?_
  have h3 : ‖A * (F - B)‖ ≤ ‖A‖ * ‖F - B‖ := norm_mul_le _ _
  have h4 : ‖c • ((F - B) * A)‖ ≤ ‖A‖ * ‖F - B‖ := by
    rw [norm_smul]
    calc ‖c‖ * ‖(F - B) * A‖ ≤ 1 * (‖F - B‖ * ‖A‖) :=
          mul_le_mul hc (norm_mul_le _ _) (norm_nonneg _) zero_le_one
      _ = _ := by ring
  linarith

/-! ## 3. The bound -/

section Bound

variable {ι I : Type*} [DecidableEq ι] [Fintype I]

/-- A finite family of self-adjoint terms with finite supports; terms with disjoint supports
commute. -/
structure Interaction (ι I 𝔅 : Type*) [CStarAlgebra 𝔅] where
  term : I → 𝔅
  supp : I → Finset ι
  selfAdjoint : ∀ n, IsSelfAdjoint (term n)
  comm : ∀ n m, Disjoint (supp n) (supp m) → Commute (term n) (term m)

/-- The total generator. -/
def Interaction.total (Φ : Interaction ι I 𝔅) : 𝔅 := ∑ n, Φ.term n

omit [DecidableEq ι] in
lemma Interaction.total_selfAdjoint (Φ : Interaction ι I 𝔅) : IsSelfAdjoint Φ.total := by
  rw [IsSelfAdjoint, Interaction.total, star_sum]
  exact Finset.sum_congr rfl fun n _ => (Φ.selfAdjoint n).star_eq

/-- The commutators with `B` of the evolved terms that touch the site `y`. -/
noncomputable def Interaction.siteComm (Φ : Interaction ι I 𝔅) (B : 𝔅) (t : ℝ) (y : ι) : ℝ :=
  ∑ n with y ∈ Φ.supp n,
    ‖evolve Φ.total t (Φ.term n) * B - B * evolve Φ.total t (Φ.term n)‖

/-- One step: from a bound `P'` for the site commutators around the support `X` of `A` to a bound for
commutators (`c = 1`) and anticommutators (`c = -1`) of `τ_t(A)` with `B`. -/
lemma Interaction.step (Φ : Interaction ι I 𝔅) {A B : 𝔅} {X : Finset ι}
    (hA : ∀ n, Disjoint (Φ.supp n) X → Commute (Φ.term n) A) (c : ℂ) (hc : ‖c‖ ≤ 1)
    {P P' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hP : ∀ s, HasDerivAt P (P' s) s)
    (hb : ∀ s, 0 ≤ s → s ≤ t → ∑ x ∈ X, Φ.siteComm B s x ≤ P' s) :
    ‖evolve Φ.total t A * B - c • (B * evolve Φ.total t A)‖ ≤
      ‖A * B - c • (B * A)‖ + 2 * ‖A‖ * (P t - P 0) := by
  classical
  set L : 𝔅 := ∑ n with ¬ Disjoint (Φ.supp n) X, Φ.term n with hL
  have hLs : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, hL, star_sum]
    exact Finset.sum_congr rfl fun n _ => (Φ.selfAdjoint n).star_eq
  have hdiff : Φ.total - L = ∑ n with Disjoint (Φ.supp n) X, Φ.term n := by
    rw [Interaction.total, hL,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n => Disjoint (Φ.supp n) X),
      add_sub_cancel_right]
  have hcomm : Commute (Φ.total - L) A := by
    rw [hdiff]
    exact Finset.sum_induction _ (fun a => Commute a A) (fun _ _ => Commute.add_left)
      (Commute.zero_left A) fun n hn => hA n (Finset.mem_filter.mp hn).2
  have hbound : ∀ s, 0 ≤ s → s ≤ t →
      ‖evolve Φ.total s L * B - B * evolve Φ.total s L‖ ≤ P' s := by
    intro s hs hst
    refine le_trans ?_ (hb s hs hst)
    rw [hL, evolve_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    unfold Interaction.siteComm
    rw [Finset.sum_comm' (s := X) (t := fun x => Finset.univ.filter fun n => x ∈ Φ.supp n)
      (t' := Finset.univ) (s' := fun n => X.filter fun x => x ∈ Φ.supp n) (by simp)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n => ¬ Disjoint (Φ.supp n) X)
      (fun n => ∑ x ∈ X with x ∈ Φ.supp n,
        ‖evolve Φ.total s (Φ.term n) * B - B * evolve Φ.total s (Φ.term n)‖)]
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun n _ =>
      Finset.sum_nonneg fun x _ => norm_nonneg _))
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hn).2
    exact Finset.single_le_sum (f := fun _ =>
      ‖evolve Φ.total s (Φ.term n) * B - B * evolve Φ.total s (Φ.term n)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_filter.mpr ⟨hx2, hx1⟩)
  obtain ⟨w, hw, hwA, hwB⟩ := dressing Φ.total_selfAdjoint hLs hcomm ht hP hbound
  rw [hwA]
  refine (norm_conj_comm_le hw c hc).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left hwB (by positivity)

/-- The partial sums of the exponential series and their derivatives. -/
lemma hasDerivAt_expPartial (κ : ℝ) (N : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ∑ j ∈ Finset.range (N + 1), (κ * r) ^ j / (j.factorial : ℝ))
      (κ * ∑ j ∈ Finset.range N, (κ * s) ^ j / (j.factorial : ℝ)) s := by
  have h1 : ∀ j ∈ Finset.range (N + 1), HasDerivAt (fun r : ℝ => (κ * r) ^ j / (j.factorial : ℝ))
      ((j : ℝ) * (κ * s) ^ (j - 1) * κ / (j.factorial : ℝ)) s := fun j _ => by
    have h2 : HasDerivAt (fun r : ℝ => κ * r) κ s := by
      simpa using (hasDerivAt_id s).const_mul κ
    exact (h2.pow j).div_const _
  refine (HasDerivAt.fun_sum h1).congr_deriv ?_
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.factorial_succ]
  push_cast
  have h3 : (j.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Site form of the Lieb-Robinson bound.** If `ρ > 0` satisfies
`∑_{n ∋ y} 2 ‖K n‖ ∑_{y' ∈ Z n} ρ(y') ≤ κ ρ(y)` and the terms at `y` that touch the support `Y` of `B`
have `∑ 2 ‖K n‖ ‖B‖ ≤ M ρ(y)`, then the site commutators are at most `M ρ(y) e^{κ t}`. -/
theorem Interaction.siteComm_le (Φ : Interaction ι I 𝔅) {B : 𝔅} {Y : Finset ι}
    (hB : ∀ n, Disjoint (Φ.supp n) Y → Commute (Φ.term n) B) {ρ : ι → ℝ} (hρ : ∀ y, 0 < ρ y)
    {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (h1 : ∀ y, ∑ n with y ∈ Φ.supp n, 2 * ‖Φ.term n‖ * ∑ x ∈ Φ.supp n, ρ x ≤ κ * ρ y)
    (h2 : ∀ y, ∑ n with y ∈ Φ.supp n ∧ ¬ Disjoint (Φ.supp n) Y, 2 * ‖Φ.term n‖ * ‖B‖ ≤ M * ρ y)
    {t : ℝ} (ht : 0 ≤ t) (y : ι) : Φ.siteComm B t y ≤ M * ρ y * Real.exp (κ * t) := by
  classical
  -- a crude bound that starts the iteration
  set c₀ : ℝ := ∑ n, ∑ x ∈ Φ.supp n, 2 * ‖Φ.term n‖ * ‖B‖ / ρ x with hc₀
  have hc₀0 : 0 ≤ c₀ := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun x _ => by
    have := hρ x; positivity
  have hcrude : ∀ s y, Φ.siteComm B s y ≤ c₀ * ρ y := by
    intro s y
    unfold Interaction.siteComm
    have e1 : ∀ n ∈ Finset.univ.filter (fun n => y ∈ Φ.supp n),
        ‖evolve Φ.total s (Φ.term n) * B - B * evolve Φ.total s (Φ.term n)‖ ≤
          (∑ x ∈ Φ.supp n, 2 * ‖Φ.term n‖ * ‖B‖ / ρ x) * ρ y := by
      intro n hn
      have hy := (Finset.mem_filter.mp hn).2
      have e2 : 2 * ‖Φ.term n‖ * ‖B‖ / ρ y ≤ ∑ x ∈ Φ.supp n, 2 * ‖Φ.term n‖ * ‖B‖ / ρ x :=
        Finset.single_le_sum (f := fun x => 2 * ‖Φ.term n‖ * ‖B‖ / ρ x)
          (fun x _ => by have := hρ x; positivity) hy
      have e3 : ‖evolve Φ.total s (Φ.term n) * B - B * evolve Φ.total s (Φ.term n)‖ ≤
          2 * ‖Φ.term n‖ * ‖B‖ := by
        refine (norm_sub_le _ _).trans ?_
        have e4 := norm_mul_le (evolve Φ.total s (Φ.term n)) B
        have e5 := norm_mul_le B (evolve Φ.total s (Φ.term n))
        rw [norm_evolve Φ.total_selfAdjoint] at e4 e5
        linarith
      calc _ ≤ 2 * ‖Φ.term n‖ * ‖B‖ := e3
        _ = 2 * ‖Φ.term n‖ * ‖B‖ / ρ y * ρ y := by rw [div_mul_cancel₀ _ (hρ y).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right e2 (hρ y).le
    refine (Finset.sum_le_sum e1).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hρ y).le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
      Finset.sum_nonneg fun x _ => by have := hρ x; positivity
  -- the iteration
  have hiter : ∀ N : ℕ, ∀ s, 0 ≤ s → ∀ y, Φ.siteComm B s y ≤
      ρ y * (M * ∑ j ∈ Finset.range N, (κ * s) ^ j / (j.factorial : ℝ) +
        c₀ * ((κ * s) ^ N / (N.factorial : ℝ))) := by
    intro N
    induction N with
    | zero =>
      intro s _ y
      simpa [mul_comm] using hcrude s y
    | succ N ih =>
      intro s hs y
      -- the primitive of the previous bound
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
      rw [← hP1]
      -- one step for each term at `y`
      have hterm : ∀ n, y ∈ Φ.supp n →
          ‖evolve Φ.total s (Φ.term n) * B - B * evolve Φ.total s (Φ.term n)‖ ≤
            (if ¬ Disjoint (Φ.supp n) Y then 2 * ‖Φ.term n‖ * ‖B‖ else 0) +
              2 * ‖Φ.term n‖ * (∑ x ∈ Φ.supp n, ρ x) * ((P s - P 0) / κ) := by
        intro n _
        by_cases hκ0 : κ = 0
        · -- without interaction strength every term at a site vanishes
          have h3 : ‖Φ.term n‖ = 0 ∨ Φ.supp n = ∅ := by
            rcases (Φ.supp n).eq_empty_or_nonempty with h4 | ⟨x, hx⟩
            · exact Or.inr h4
            · left
              have h5 := h1 x
              rw [hκ0, zero_mul] at h5
              have h6 : 2 * ‖Φ.term n‖ * ∑ z ∈ Φ.supp n, ρ z ≤ 0 :=
                (Finset.single_le_sum (f := fun n => 2 * ‖Φ.term n‖ * ∑ z ∈ Φ.supp n, ρ z)
                  (fun m _ => mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun z _ => (hρ z).le))
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hx⟩)).trans h5
              have h7 : 0 < ∑ z ∈ Φ.supp n, ρ z := Finset.sum_pos (fun z _ => hρ z) ⟨x, hx⟩
              have h8 := norm_nonneg (Φ.term n)
              nlinarith
          rcases h3 with h3 | h3
          · have h4 : Φ.term n = 0 := norm_eq_zero.mp h3
            simp [h4, evolve]
          · exact absurd ‹y ∈ Φ.supp n› (by rw [h3]; exact Finset.notMem_empty y)
        · have hκ' : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
          have hst := Φ.step (A := Φ.term n) (B := B) (X := Φ.supp n)
            (fun m hm => Φ.comm m n hm) 1 (by simp) (P := fun r => (∑ x ∈ Φ.supp n, ρ x) * (P r / κ))
            (P' := fun r => (∑ x ∈ Φ.supp n, ρ x) * p r) hs
            (fun r => (((hPd r).div_const κ).const_mul _).congr_deriv (by field_simp))
            (fun r hr _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun x _ => ih r hr x)
          rw [one_smul, one_smul] at hst
          refine hst.trans (add_le_add ?_ (le_of_eq (by field_simp)))
          by_cases h3 : Disjoint (Φ.supp n) Y
          · rw [if_neg (not_not.mpr h3), (hB n h3).eq, sub_self, norm_zero]
          · rw [if_pos h3]
            refine (norm_sub_le _ _).trans ?_
            have e4 := norm_mul_le (Φ.term n) B
            have e5 := norm_mul_le B (Φ.term n)
            linarith
      unfold Interaction.siteComm
      refine (Finset.sum_le_sum fun n hn => hterm n (Finset.mem_filter.mp hn).2).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter, Finset.filter_filter]
      have e6 := h2 y
      have hinc : 0 ≤ (P s - P 0) / κ := by
        refine div_nonneg ?_ hκ
        rw [hP0, hP1]
        rw [Finset.sum_range_succ']
        have e7 : 0 ≤ ∑ j ∈ Finset.range N, (κ * s) ^ (j + 1) / ((j + 1).factorial : ℝ) :=
          Finset.sum_nonneg fun j _ => by positivity
        have e8 : 0 ≤ c₀ * ((κ * s) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by positivity
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        nlinarith [mul_nonneg hM e7]
      have e9 := mul_le_mul_of_nonneg_right (h1 y) hinc
      have e10 : κ * ρ y * ((P s - P 0) / κ) ≤ ρ y * (P s - P 0) := by
        by_cases hκ0 : κ = 0
        · have : P s - P 0 = 0 := by
            rw [hP0, hP1, hκ0, Finset.sum_range_succ']
            simp
          rw [this]; simp
        · exact le_of_eq (by field_simp)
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

end Bound

end LaughlinFQHE.Abstract
