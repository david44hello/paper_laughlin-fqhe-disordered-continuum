/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.PairModel

/-!
# Two pair energies compared

The energy `w₂ (A B)* (A B) + w₁ B* B` of two smeared fermion operators changes little if the
coefficients change little in square sum. Its commutator with an observable of a finite set `X` is
bounded by the weight of the coefficients on `X`.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators ComplexConjugate
open Filter

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-- `w₂ (A B)* (A B) + w₁ B* B`. -/
noncomputable def pairEnergy (w₂ w₁ : ℝ) (A B : 𝔅) : 𝔅 :=
  (w₂ : ℂ) • (star (A * B) * (A * B)) + (w₁ : ℂ) • (star B * B)

lemma norm_mul_sub_mul_le {A B A' B' : 𝔅} {δ ε : ℝ} (hB : ‖B‖ ≤ 1) (hA' : ‖A'‖ ≤ 1)
    (h : ‖A - A'‖ ≤ δ) (h' : ‖B - B'‖ ≤ ε) : ‖A * B - A' * B'‖ ≤ δ + ε := by
  have h1 : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
    rw [sub_mul, mul_sub]
    abel
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
    ((norm_mul_le _ _).trans ?_))
  · exact (mul_le_of_le_one_right (norm_nonneg _) hB).trans h
  · exact (mul_le_of_le_one_left (norm_nonneg _) hA').trans h'

lemma norm_smul_le_of_abs_le {w : ℝ} (hw : |w| ≤ 1) (A : 𝔅) : ‖(w : ℂ) • A‖ ≤ ‖A‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hw

variable {w₂ w₁ : ℝ} (h₂ : |w₂| ≤ 1) (h₁ : |w₁| ≤ 1) {A B A' B' : 𝔅}
include h₂ h₁

lemma norm_pairEnergy_le (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖pairEnergy w₂ w₁ A B‖ ≤ 2 := by
  have h3 : ‖A * B‖ ≤ 1 := PairModel.norm_mul_le_one hA hB
  have h4 : ‖star (A * B) * (A * B)‖ ≤ 1 := PairModel.norm_mul_le_one (by rwa [norm_star]) h3
  have h5 : ‖star B * B‖ ≤ 1 := PairModel.norm_mul_le_one (by rwa [norm_star]) hB
  refine (norm_add_le _ _).trans ?_
  linarith [(norm_smul_le_of_abs_le h₂ (star (A * B) * (A * B))).trans h4,
    (norm_smul_le_of_abs_le h₁ (star B * B)).trans h5]

/-- The energy is Lipschitz in the two fields. -/
lemma norm_pairEnergy_sub_le (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hA' : ‖A'‖ ≤ 1) (hB' : ‖B'‖ ≤ 1) {δ : ℝ}
    (h : ‖A - A'‖ ≤ δ) (h' : ‖B - B'‖ ≤ δ) :
    ‖pairEnergy w₂ w₁ A B - pairEnergy w₂ w₁ A' B'‖ ≤ 6 * δ := by
  have hs : ∀ X Y : 𝔅, ‖star X - star Y‖ = ‖X - Y‖ := fun X Y => by rw [← star_sub, norm_star]
  have i1 : ‖A * B - A' * B'‖ ≤ δ + δ := norm_mul_sub_mul_le hB hA' h h'
  have i2 : ‖star (A * B) * (A * B) - star (A' * B') * (A' * B')‖ ≤ (δ + δ) + (δ + δ) :=
    norm_mul_sub_mul_le (PairModel.norm_mul_le_one hA hB)
      (by rw [norm_star]; exact PairModel.norm_mul_le_one hA' hB') (by rwa [hs]) i1
  have i3 : ‖star B * B - star B' * B'‖ ≤ δ + δ :=
    norm_mul_sub_mul_le hB (by rwa [norm_star]) (by rwa [hs]) h'
  have h3 : pairEnergy w₂ w₁ A B - pairEnergy w₂ w₁ A' B' =
      (w₂ : ℂ) • (star (A * B) * (A * B) - star (A' * B') * (A' * B')) +
        (w₁ : ℂ) • (star B * B - star B' * B') := by
    rw [pairEnergy, pairEnergy, smul_sub, smul_sub]
    abel
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  linarith [(norm_smul_le_of_abs_le h₂ (star (A * B) * (A * B) - star (A' * B') * (A' * B'))).trans i2,
    (norm_smul_le_of_abs_le h₁ (star B * B - star B' * B')).trans i3]

omit h₂ h₁

/-! ## Smeared operators with square sum at most one -/

/-- `a(u) = ∑_x u_x a_x`. -/
noncomputable def smearOf {ι : Type*} (a : ι → 𝔅) (u : ι → ℂ) : 𝔅 := ∑' x, u x • a x

variable {ι : Type*} [DecidableEq ι] {a : ι → 𝔅} (hCAR : IsCAR a) [Nontrivial 𝔅] {u v u' v' : ι → ℂ}

omit [CStarAlgebra 𝔅] [DecidableEq ι] [Nontrivial 𝔅] in
lemma summable_of_sq_le {c : ℝ} (h : ∀ s : Finset ι, ∑ x ∈ s, ‖u x‖ ^ 2 ≤ c) :
    Summable fun x => ‖u x‖ ^ 2 := summable_of_sum_le (fun x => by positivity) h

include hCAR in
lemma norm_smearOf_le {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ s : Finset ι, ∑ x ∈ s, ‖u x‖ ^ 2 ≤ δ ^ 2) :
    ‖smearOf a u‖ ≤ δ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hδ two_ne_zero).mp ?_
  rw [smearOf, hCAR.norm_smear (summable_of_sq_le h)]
  exact (summable_of_sq_le h).tsum_le_of_sum_le h

include hCAR in
lemma norm_smearOf_sub_le {c c' δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ s : Finset ι, ∑ x ∈ s, ‖u x‖ ^ 2 ≤ c)
    (hu' : ∀ s : Finset ι, ∑ x ∈ s, ‖u' x‖ ^ 2 ≤ c')
    (h : ∀ s : Finset ι, ∑ x ∈ s, ‖u x - u' x‖ ^ 2 ≤ δ ^ 2) :
    ‖smearOf a u - smearOf a u'‖ ≤ δ := by
  have h1 : smearOf a u - smearOf a u' = smearOf a fun x => u x - u' x := by
    rw [smearOf, smearOf, smearOf, ← (hCAR.summable_smear (summable_of_sq_le hu)).tsum_sub
      (hCAR.summable_smear (summable_of_sq_le hu'))]
    simp only [sub_smul]
  rw [h1]
  exact norm_smearOf_le hCAR hδ h

omit [Nontrivial 𝔅] [DecidableEq ι] in
lemma anticomm_smearOf (hs : Summable fun x => u x • a x) {b : 𝔅}
    (h : ∀ x, u x ≠ 0 → a x * b + b * a x = 0) : smearOf a u * b + b * smearOf a u = 0 := by
  rw [smearOf, ← hs.tsum_mul_right, ← hs.tsum_mul_left, ← (hs.mul_right b).tsum_add (hs.mul_left b)]
  refine (tsum_congr fun x => ?_).trans tsum_zero
  by_cases hx : u x = 0
  · rw [hx, zero_smul, zero_mul, mul_zero, add_zero]
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_add, h x hx, smul_zero]

include hCAR in
/-- The energy of fields that vanish on `X` commutes with the algebra of `X`. -/
lemma commute_pairEnergy {c : ℝ} (hu : ∀ s : Finset ι, ∑ x ∈ s, ‖u x‖ ^ 2 ≤ c)
    (hv : ∀ s : Finset ι, ∑ x ∈ s, ‖v x‖ ^ 2 ≤ c) {X : Finset ι} (hu0 : ∀ x ∈ X, u x = 0)
    (hv0 : ∀ x ∈ X, v x = 0) {M : 𝔅} (hM : M ∈ modeAlgebra a X) :
    Commute (pairEnergy w₂ w₁ (smearOf a u) (smearOf a v)) M := by
  have key : ∀ {t : ι → ℂ}, (∀ s : Finset ι, ∑ x ∈ s, ‖t x‖ ^ 2 ≤ c) → (∀ x ∈ X, t x = 0) →
      ∀ y ∈ X, (smearOf a t * a y + a y * smearOf a t = 0 ∧
        star (smearOf a t) * a y + a y * star (smearOf a t) = 0) ∧
        (smearOf a t * star (a y) + star (a y) * smearOf a t = 0 ∧
        star (smearOf a t) * star (a y) + star (a y) * star (smearOf a t) = 0) := by
    intro t ht ht0 y hy
    have hs := hCAR.summable_smear (summable_of_sq_le ht)
    have hne : ∀ x, t x ≠ 0 → x ≠ y := fun x hx hxy => hx (ht0 x (hxy ▸ hy))
    have h3 := anticomm_smearOf hs (b := a y) fun x hx => (hCAR.anticomm (hne x hx)).1.1
    have h4 := anticomm_smearOf hs (b := star (a y)) fun x hx => (hCAR.anticomm (hne x hx)).2.1
    refine ⟨⟨h3, ?_⟩, ⟨h4, ?_⟩⟩
    · have h5 := congrArg star h4
      rwa [star_add, star_mul, star_mul, star_star, star_zero, add_comm] at h5
    · have h5 := congrArg star h3
      rwa [star_add, star_mul, star_mul, star_zero, add_comm] at h5
  have hcomm : ∀ {b : 𝔅}, smearOf a u * b + b * smearOf a u = 0 →
      star (smearOf a u) * b + b * star (smearOf a u) = 0 →
      smearOf a v * b + b * smearOf a v = 0 →
      star (smearOf a v) * b + b * star (smearOf a v) = 0 →
      Commute (pairEnergy w₂ w₁ (smearOf a u) (smearOf a v)) b := fun e1 e2 e3 e4 => by
    rw [pairEnergy, star_mul]
    exact (((commute_of_anticomm e4 e2).mul_left (commute_of_anticomm e1 e3)).smul_left _).add_left
      ((commute_of_anticomm e4 e3).smul_left _)
  refine commute_modeAlgebra (fun y hy => ?_) (fun y hy => ?_) hM
  · obtain ⟨⟨e1, e2⟩, _⟩ := key hu hu0 y hy
    obtain ⟨⟨e3, e4⟩, _⟩ := key hv hv0 y hy
    exact hcomm e1 e2 e3 e4
  · obtain ⟨_, ⟨e1, e2⟩⟩ := key hu hu0 y hy
    obtain ⟨_, ⟨e3, e4⟩⟩ := key hv hv0 y hy
    exact hcomm e1 e2 e3 e4

include hCAR h₂ h₁ in
/-- **Commutator with an observable of a finite set:** it is bounded by the weight of the coefficients
on the set. -/
theorem norm_comm_pairEnergy_le {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ s : Finset ι, ∑ x ∈ s, ‖u x‖ ^ 2 ≤ 1)
    (hv : ∀ s : Finset ι, ∑ x ∈ s, ‖v x‖ ^ 2 ≤ 1) {X : Finset ι} (huX : ∑ x ∈ X, ‖u x‖ ^ 2 ≤ δ ^ 2)
    (hvX : ∑ x ∈ X, ‖v x‖ ^ 2 ≤ δ ^ 2) {M : 𝔅} (hM : M ∈ modeAlgebra a X) :
    ‖pairEnergy w₂ w₁ (smearOf a u) (smearOf a v) * M -
      M * pairEnergy w₂ w₁ (smearOf a u) (smearOf a v)‖ ≤ 12 * δ * ‖M‖ := by
  have hone : (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
  -- the coefficients away from `X`
  have key : ∀ {t : ι → ℂ}, (∀ s : Finset ι, ∑ x ∈ s, ‖t x‖ ^ 2 ≤ 1) → ∑ x ∈ X, ‖t x‖ ^ 2 ≤ δ ^ 2 →
      (∀ s : Finset ι, ∑ x ∈ s, ‖if x ∈ X then 0 else t x‖ ^ 2 ≤ 1) ∧
      ∀ s : Finset ι, ∑ x ∈ s, ‖t x - if x ∈ X then 0 else t x‖ ^ 2 ≤ δ ^ 2 := by
    intro t ht htX
    refine ⟨fun s => (Finset.sum_le_sum fun x _ => ?_).trans (ht s), fun s => ?_⟩
    · split_ifs
      · rw [norm_zero, zero_pow two_ne_zero]
        positivity
      · exact le_rfl
    · have h3 : ∑ x ∈ s, ‖t x - if x ∈ X then 0 else t x‖ ^ 2 = ∑ x ∈ s with x ∈ X, ‖t x‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [sub_zero]
        · rw [sub_self, norm_zero, zero_pow two_ne_zero]
      rw [h3]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
        fun x _ _ => by positivity).trans htX
  obtain ⟨ku1, ku2⟩ := key hu huX
  obtain ⟨kv1, kv2⟩ := key hv hvX
  set E := pairEnergy w₂ w₁ (smearOf a u) (smearOf a v) with hE
  set E' := pairEnergy w₂ w₁ (smearOf a fun x => if x ∈ X then 0 else u x)
    (smearOf a fun x => if x ∈ X then 0 else v x) with hE'
  have h3 : Commute E' M := commute_pairEnergy hCAR ku1 kv1 (fun x hx => by simp only [hx, if_true])
    (fun x hx => by simp only [hx, if_true]) hM
  have h4 : ‖E - E'‖ ≤ 6 * δ := by
    refine norm_pairEnergy_sub_le h₂ h₁ ?_ ?_ ?_ ?_ (norm_smearOf_sub_le hCAR hδ hu ku1 ku2)
      (norm_smearOf_sub_le hCAR hδ hv kv1 kv2)
    all_goals refine norm_smearOf_le hCAR zero_le_one fun s => ?_
    all_goals rw [← hone]
    · exact hu s
    · exact hv s
    · exact ku1 s
    · exact kv1 s
  have h5 : E * M - M * E = (E - E') * M - M * (E - E') := by
    rw [sub_mul, mul_sub, h3.eq]
    abel
  rw [h5]
  refine (norm_sub_le _ _).trans ?_
  have h6 := (norm_mul_le (E - E') M).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg M))
  have h7 := (norm_mul_le M (E - E')).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg M))
  linarith

end LaughlinFQHE.Abstract
