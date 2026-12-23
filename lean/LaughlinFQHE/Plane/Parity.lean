/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CleanLimitState

/-!
# Parity of the fermions, and commutators at a distance

The parity automorphism `γ_π`, even and odd parts, and the commutator (even) and anticommutator (odd)
of observables of disjoint sets of slots.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped Topology
open Abstract

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅)

/-- The parity automorphism. -/
noncomputable def parity : 𝔅 ≃⋆ₐ[ℂ] 𝔅 := F.gauge Real.pi

lemma continuous_parity : Continuous F.parity := (StarAlgEquiv.isometry F.parity).continuous

lemma parity_a (x : Slot) : F.parity (F.a x) = -F.a x := by
  rw [parity, F.gauge_apply, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
    neg_one_smul]

lemma parity_star_a (x : Slot) : F.parity (star (F.a x)) = -star (F.a x) := by
  rw [map_star, F.parity_a, star_neg]

/-- An induction principle for the algebra of a set of modes. -/
lemma modeAlgebra_induction {X : Finset Slot} {P : 𝔅 → Prop} (hP : IsClosed {A | P A})
    (ann : ∀ x ∈ X, P (F.a x)) (cre : ∀ x ∈ X, P (star (F.a x))) (scalar : ∀ c : ℂ, P (algebraMap ℂ 𝔅 c))
    (add : ∀ A B, P A → P B → P (A + B)) (mul : ∀ A B, P A → P B → P (A * B)) {A : 𝔅}
    (hA : A ∈ modeAlgebra F.a X) : P A := by
  have h2 : ∀ A ∈ Algebra.adjoin ℂ ({A : 𝔅 | ∃ x ∈ X, A = F.a x} ∪ star {A : 𝔅 | ∃ x ∈ X, A = F.a x}),
      P A := fun A hA => by
    induction hA using Algebra.adjoin_induction with
    | mem A hA =>
      rcases hA with ⟨x, hx, rfl⟩ | hA
      · exact ann x hx
      · obtain ⟨x, hx, h3⟩ := Set.mem_star.mp hA
        rw [← star_star A, h3]
        exact cre x hx
    | algebraMap c => exact scalar c
    | add A B _ _ hA hB => exact add A B hA hB
    | mul A B _ _ hA hB => exact mul A B hA hB
  have h1 : (StarAlgebra.adjoin ℂ {A : 𝔅 | ∃ x ∈ X, A = F.a x} : Set 𝔅) ⊆ {A | P A} := by
    intro A hA
    refine h2 A ?_
    rw [← StarAlgebra.adjoin_toSubalgebra]
    exact hA
  exact closure_minimal h1 hP hA

/-- Parity keeps the algebra of a set of modes. -/
lemma parity_mem {X : Finset Slot} {A : 𝔅} (hA : A ∈ modeAlgebra F.a X) :
    F.parity A ∈ modeAlgebra F.a X := by
  have hc : IsClosed (modeAlgebra F.a X : Set 𝔅) := StarSubalgebra.isClosed_topologicalClosure _
  refine F.modeAlgebra_induction (P := fun A => F.parity A ∈ modeAlgebra F.a X)
    (hc.preimage F.continuous_parity) (fun x hx => ?_) (fun x hx => ?_) (fun c => ?_)
    (fun A B hA hB => ?_) (fun A B hA hB => ?_) hA
  · rw [F.parity_a]; exact neg_mem (mode_mem hx)
  · rw [F.parity_star_a]; exact neg_mem (star_mem (mode_mem hx))
  · rw [AlgHomClass.commutes]; exact algebraMap_mem _ c
  · rw [map_add]; exact add_mem hA hB
  · rw [map_mul]; exact mul_mem hA hB

/-- Parity is an involution on the algebra of all modes of a set. -/
lemma parity_parity {X : Finset Slot} {A : 𝔅} (hA : A ∈ modeAlgebra F.a X) :
    F.parity (F.parity A) = A := by
  refine F.modeAlgebra_induction (P := fun A => F.parity (F.parity A) = A)
    (isClosed_eq (F.continuous_parity.comp F.continuous_parity) continuous_id)
    (fun x _ => ?_) (fun x _ => ?_) (fun c => ?_) (fun A B hA hB => ?_) (fun A B hA hB => ?_) hA
  · rw [F.parity_a, map_neg, F.parity_a, neg_neg]
  · rw [F.parity_star_a, map_neg, F.parity_star_a, neg_neg]
  · rw [AlgHomClass.commutes, AlgHomClass.commutes]
  · rw [map_add, map_add, hA, hB]
  · rw [map_mul, map_mul, hA, hB]

/-- An element that anticommutes with the modes of `X` commutes with the algebra of `X` up to parity. -/
lemma twist {X : Finset Slot} {M : 𝔅} (h : ∀ x ∈ X, M * F.a x = -(F.a x * M))
    (h' : ∀ x ∈ X, M * star (F.a x) = -(star (F.a x) * M)) {A : 𝔅} (hA : A ∈ modeAlgebra F.a X) :
    M * A = F.parity A * M := by
  refine F.modeAlgebra_induction (P := fun A => M * A = F.parity A * M)
    (isClosed_eq (continuous_const.mul continuous_id) (F.continuous_parity.mul continuous_const))
    (fun x hx => ?_) (fun x hx => ?_) (fun c => ?_) (fun A B hA hB => ?_) (fun A B hA hB => ?_) hA
  · rw [h x hx, F.parity_a, neg_mul]
  · rw [h' x hx, F.parity_star_a, neg_mul]
  · rw [AlgHomClass.commutes]; exact (Algebra.commutes c M).symm
  · rw [mul_add, hA, hB, map_add, add_mul]
  · rw [← mul_assoc, hA, mul_assoc, hB, ← mul_assoc, map_mul]

variable {X Y : Finset Slot} {A B : 𝔅}

/-- The modes outside `Y` commute with the algebra of `Y` up to parity. -/
private lemma mode_twist (hB : B ∈ modeAlgebra F.a Y) {x : Slot} (hx : x ∉ Y) :
    F.a x * B = F.parity B * F.a x ∧ star (F.a x) * B = F.parity B * star (F.a x) := by
  have hne : ∀ y ∈ Y, x ≠ y := fun y hy h => hx (h ▸ hy)
  constructor
  · refine F.twist (fun y hy => ?_) (fun y hy => ?_) hB
    · exact eq_neg_of_add_eq_zero_left (F.isCAR.anticomm (hne y hy)).1.1
    · exact eq_neg_of_add_eq_zero_left (F.isCAR.anticomm (hne y hy)).2.1
  · refine F.twist (fun y hy => ?_) (fun y hy => ?_) hB
    · exact eq_neg_of_add_eq_zero_left (F.isCAR.anticomm (hne y hy)).1.2
    · exact eq_neg_of_add_eq_zero_left (F.isCAR.anticomm (hne y hy)).2.2

/-- An even observable of `Y` commutes with the observables of a disjoint set. -/
lemma commute_of_even (hXY : Disjoint X Y) (hA : A ∈ modeAlgebra F.a X) (hB : B ∈ modeAlgebra F.a Y)
    (h : F.parity B = B) : A * B - B * A = 0 := by
  have h1 : Commute B A := commute_modeAlgebra (fun x hx => ?_) (fun x hx => ?_) hA
  · rw [h1.eq, sub_self]
  · have h2 := (F.mode_twist hB (Finset.disjoint_left.mp hXY hx)).1
    rw [h] at h2
    exact h2.symm
  · have h2 := (F.mode_twist hB (Finset.disjoint_left.mp hXY hx)).2
    rw [h] at h2
    exact h2.symm

/-- Odd observables of disjoint sets anticommute. -/
lemma anticommute_of_odd (hXY : Disjoint X Y) (hA : A ∈ modeAlgebra F.a X)
    (hB : B ∈ modeAlgebra F.a Y) (hA' : F.parity A = -A) (hB' : F.parity B = -B) :
    A * B + B * A = 0 := by
  have h1 : B * A = F.parity A * B := F.twist (fun x hx => ?_) (fun x hx => ?_) hA
  · rw [h1, hA', neg_mul, add_neg_cancel]
  · have h2 := (F.mode_twist hB (Finset.disjoint_left.mp hXY hx)).1
    rw [h2, hB', neg_mul, neg_neg]
  · have h2 := (F.mode_twist hB (Finset.disjoint_left.mp hXY hx)).2
    rw [h2, hB', neg_mul, neg_neg]

/-! ## Even and odd parts -/

/-- The even part `(A + γ_π(A))/2`. -/
noncomputable def evenPart (A : 𝔅) : 𝔅 := (1 / 2 : ℂ) • (A + F.parity A)

/-- The odd part `(A - γ_π(A))/2`. -/
noncomputable def oddPart (A : 𝔅) : 𝔅 := (1 / 2 : ℂ) • (A - F.parity A)

lemma even_add_odd (A : 𝔅) : F.evenPart A + F.oddPart A = A := by
  rw [evenPart, oddPart]
  module

lemma parity_evenPart (hA : F.parity (F.parity A) = A) : F.parity (F.evenPart A) = F.evenPart A := by
  rw [evenPart, map_smul, map_add, hA, add_comm]

lemma parity_oddPart (hA : F.parity (F.parity A) = A) : F.parity (F.oddPart A) = -F.oddPart A := by
  rw [oddPart, map_smul, map_sub, hA, ← smul_neg, neg_sub]

private lemma norm_half (A : 𝔅) : ‖(1 / 2 : ℂ) • A‖ = ‖A‖ / 2 := by
  rw [norm_smul]
  norm_num
  ring

lemma norm_evenPart_le (A : 𝔅) : ‖F.evenPart A‖ ≤ ‖A‖ := by
  have h := norm_add_le A (F.parity A)
  rw [StarAlgEquiv.norm_map] at h
  rw [evenPart, norm_half]
  linarith

lemma norm_oddPart_le (A : 𝔅) : ‖F.oddPart A‖ ≤ ‖A‖ := by
  have h := norm_sub_le A (F.parity A)
  rw [StarAlgEquiv.norm_map] at h
  rw [oddPart, norm_half]
  linarith

lemma evenPart_sub (A B : 𝔅) : F.evenPart (A - B) = F.evenPart A - F.evenPart B := by
  simp only [evenPart, map_sub]
  module

lemma oddPart_sub (A B : 𝔅) : F.oddPart (A - B) = F.oddPart A - F.oddPart B := by
  simp only [oddPart, map_sub]
  module

lemma evenPart_mem {S : StarSubalgebra ℂ 𝔅} (hA : A ∈ S) (hA' : F.parity A ∈ S) :
    F.evenPart A ∈ S := SMulMemClass.smul_mem _ (add_mem hA hA')

lemma oddPart_mem {S : StarSubalgebra ℂ 𝔅} (hA : A ∈ S) (hA' : F.parity A ∈ S) :
    F.oddPart A ∈ S := SMulMemClass.smul_mem _ (sub_mem hA hA')

/-- Products of near pairs are near. -/
private lemma norm_mul_sub_mul_le' {A B A' B' : 𝔅} {δ ε a b : ℝ} (hA : ‖A - A'‖ ≤ δ)
    (hB : ‖B - B'‖ ≤ ε) (hb : ‖B‖ ≤ b) (ha : ‖A'‖ ≤ a) : ‖A * B - A' * B'‖ ≤ δ * b + a * ε := by
  have e : A * B - A' * B' = (A - A') * B + A' * (B - B') := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
  · exact mul_le_mul hA hb (norm_nonneg _) ((norm_nonneg _).trans hA)
  · exact mul_le_mul ha hB (norm_nonneg _) ((norm_nonneg _).trans ha)

/-- **Commutator of the even parts and anticommutator of the odd parts** of two observables that are
near to observables of disjoint sets of slots. -/
theorem parity_comm_le (hXY : Disjoint X Y) {A B A' B' : 𝔅} (hA' : A' ∈ modeAlgebra F.a X)
    (hB' : B' ∈ modeAlgebra F.a Y) {δ ε a b : ℝ} (hA : ‖A - A'‖ ≤ δ) (hB : ‖B - B'‖ ≤ ε)
    (ha : ‖A‖ ≤ a) (ha' : ‖A'‖ ≤ a) (hb : ‖B‖ ≤ b) (hb' : ‖B'‖ ≤ b) :
    ‖F.evenPart A * F.evenPart B - F.evenPart B * F.evenPart A‖ ≤ 2 * (δ * b + a * ε) ∧
      ‖F.oddPart A * F.oddPart B + F.oddPart B * F.oddPart A‖ ≤ 2 * (δ * b + a * ε) := by
  have pA := F.parity_parity hA'
  have pB := F.parity_parity hB'
  have h1 : F.evenPart A' * F.evenPart B' - F.evenPart B' * F.evenPart A' = 0 :=
    F.commute_of_even hXY (F.evenPart_mem hA' (F.parity_mem hA'))
      (F.evenPart_mem hB' (F.parity_mem hB')) (F.parity_evenPart pB)
  have h2 : F.oddPart A' * F.oddPart B' + F.oddPart B' * F.oddPart A' = 0 :=
    F.anticommute_of_odd hXY (F.oddPart_mem hA' (F.parity_mem hA'))
      (F.oddPart_mem hB' (F.parity_mem hB')) (F.parity_oddPart pA) (F.parity_oddPart pB)
  have eA : ‖F.evenPart A - F.evenPart A'‖ ≤ δ := by
    rw [← F.evenPart_sub]; exact (F.norm_evenPart_le _).trans hA
  have eB : ‖F.evenPart B - F.evenPart B'‖ ≤ ε := by
    rw [← F.evenPart_sub]; exact (F.norm_evenPart_le _).trans hB
  have oA : ‖F.oddPart A - F.oddPart A'‖ ≤ δ := by
    rw [← F.oddPart_sub]; exact (F.norm_oddPart_le _).trans hA
  have oB : ‖F.oddPart B - F.oddPart B'‖ ≤ ε := by
    rw [← F.oddPart_sub]; exact (F.norm_oddPart_le _).trans hB
  have k1 := norm_mul_sub_mul_le' eA eB ((F.norm_evenPart_le _).trans hb) ((F.norm_evenPart_le _).trans ha')
  have k2 := norm_mul_sub_mul_le' eB eA ((F.norm_evenPart_le _).trans ha) ((F.norm_evenPart_le _).trans hb')
  have k3 := norm_mul_sub_mul_le' oA oB ((F.norm_oddPart_le _).trans hb) ((F.norm_oddPart_le _).trans ha')
  have k4 := norm_mul_sub_mul_le' oB oA ((F.norm_oddPart_le _).trans ha) ((F.norm_oddPart_le _).trans hb')
  constructor
  · have e : F.evenPart A * F.evenPart B - F.evenPart B * F.evenPart A =
        (F.evenPart A * F.evenPart B - F.evenPart A' * F.evenPart B') -
          (F.evenPart B * F.evenPart A - F.evenPart B' * F.evenPart A') := by
      have h3 : F.evenPart A' * F.evenPart B' = F.evenPart B' * F.evenPart A' := sub_eq_zero.mp h1
      rw [h3]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  · have e : F.oddPart A * F.oddPart B + F.oddPart B * F.oddPart A =
        (F.oddPart A * F.oddPart B - F.oddPart A' * F.oddPart B') +
          (F.oddPart B * F.oddPart A - F.oddPart B' * F.oddPart A') := by
      have h3 : F.oddPart A' * F.oddPart B' = -(F.oddPart B' * F.oddPart A') :=
        eq_neg_of_add_eq_zero_left h2
      rw [h3]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith

end LaughlinFQHE.Plane.SlotFermions
