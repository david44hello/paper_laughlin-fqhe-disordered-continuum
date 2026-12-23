/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Compression
public import LaughlinFQHE.Plane.NumberPhase

/-! # States with an empty orbital `ϕ_0` and the shift of the orbitals -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Matrix Topology
open MeasureTheory Filter

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
include hη

-- Every orbital field belongs to the orbital algebra.
private lemma field_orbital_mem_orbitalAlgebra (j : ℕ) :
    F.field η (fockBargmann j) ∈ F.orbitalAlgebra η := by
  change F.field η (fockBargmann j) ∈ StarAlgebra.adjoin ℂ _
  apply StarAlgebra.subset_adjoin
  exact ⟨j, rfl⟩

-- `c_0` anticommutes with `c_{j+1}`.
private lemma c0_anti_succ (j : ℕ) :
    F.field η (fockBargmann 0) * F.field η (fockBargmann (j + 1)) +
      F.field η (fockBargmann (j + 1)) * F.field η (fockBargmann 0) = 0 :=
  F.field_anti hη (isLLL_fockBargmann 0) (isLLL_fockBargmann (j + 1))

-- `c_0` anticommutes with `c_{j+1}*`.
private lemma c0_car_succ (j : ℕ) :
    F.field η (fockBargmann 0) * star (F.field η (fockBargmann (j + 1))) +
      star (F.field η (fockBargmann (j + 1))) * F.field η (fockBargmann 0) = 0 := by
  rw [F.field_car hη (isLLL_fockBargmann 0) (isLLL_fockBargmann (j + 1)), braket_fockBargmann,
    if_neg (by omega), zero_smul]

-- `c_0^2 = 0`.
private lemma c0_mul_self :
    F.field η (fockBargmann 0) * F.field η (fockBargmann 0) = 0 := by
  have h := F.field_anti hη (isLLL_fockBargmann 0) (isLLL_fockBargmann 0)
  have h2 : (2 : ℂ) • (F.field η (fockBargmann 0) * F.field η (fockBargmann 0)) = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact h
  have h3 := congrArg ((2 : ℂ)⁻¹ • ·) h2
  rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_zero] at h3
  exact h3

-- `c_0 c_0* + c_0* c_0 = 1`.
private lemma c0_car_self :
    F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) +
      star (F.field η (fockBargmann 0)) * F.field η (fockBargmann 0) = 1 := by
  rw [F.field_car hη (isLLL_fockBargmann 0) (isLLL_fockBargmann 0), braket_fockBargmann,
    if_pos rfl, one_smul]

-- The vacuum annihilates `A c_0`.
private lemma vac_mul_c0 (A : 𝔅) : F.vac (A * F.field η (fockBargmann 0)) = 0 :=
  F.vac_field hη (isLLL_fockBargmann 0) A

-- The vacuum state is hermitian.
private lemma vac_star (A : 𝔅) : F.vac (star A) = conj (F.vac A) := by
  have h1 := (F.vac_nonneg (1 + A)).2
  have h2 := (F.vac_nonneg (1 + Complex.I • A)).2
  have h3 := (F.vac_nonneg A).2
  have e1 : star (1 + A) * (1 + A) = 1 + A + star A + star A * A := by
    rw [star_add, star_one]; noncomm_ring
  have e2 : star (1 + Complex.I • A) * (1 + Complex.I • A) =
      1 + Complex.I • A - Complex.I • star A + star A * A := by
    rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul, one_mul, mul_add,
      mul_one, smul_mul_smul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
    abel
  rw [e1, map_add, map_add, map_add, F.vac_one] at h1
  rw [e2, map_add, map_sub, map_add, map_smul, map_smul, F.vac_one] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.one_im, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, h3] at h1 h2
  refine Complex.ext ?_ ?_
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

-- `√(Re vac(U* U)) ≤ ‖U‖`.
private lemma sqrt_vac_star_mul_self_le (U : 𝔅) :
    Real.sqrt (F.vac (star U * U)).re ≤ ‖U‖ := by
  have h1 := F.norm_vac_le (star U * U) 1 1
  simp only [star_one, one_mul, mul_one, F.vac_one, Complex.one_re, Real.sqrt_one] at h1
  have hre : (F.vac (star U * U)).re = ‖F.vac (star U * U)‖ := by
    have hz : F.vac (star U * U) = (F.vac (star U * U)).re • (1 : ℂ) := by
      apply Complex.ext <;> simp [(F.vac_nonneg U).2]
    conv_rhs => rw [hz]
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (F.vac_nonneg U).1]
  have h2 : (F.vac (star U * U)).re ≤ ‖U‖ * ‖U‖ := by
    rw [hre]
    exact h1.trans ((norm_mul_le _ _).trans (by rw [norm_star]))
  calc Real.sqrt (F.vac (star U * U)).re ≤ Real.sqrt (‖U‖ * ‖U‖) := Real.sqrt_le_sqrt h2
    _ = ‖U‖ := Real.sqrt_mul_self (norm_nonneg U)

-- A real linear function `t ↦ t * r + d` that is everywhere nonnegative has slope zero.
omit hη in
private lemma eq_zero_of_forall_mul_add_nonneg {r d : ℝ} (h : ∀ t : ℝ, 0 ≤ t * r + d) : r = 0 := by
  by_contra hr
  have h1 := h (-(d + 1) / r)
  rw [div_mul_cancel₀ _ hr] at h1
  linarith

-- A state is nonnegative and real on every element `X* X`.
open scoped ComplexOrder in
private lemma state_nonneg {φ : F.lllAlgebra η →L[ℂ] ℂ} (hφ : IsState φ) (X : F.lllAlgebra η) :
    0 ≤ (φ (star X * X)).re ∧ (φ (star X * X)).im = 0 := by
  rcases hφ with ⟨h₁, h₂⟩
  first
  | exact h₂ X
  | exact ⟨(h₂ X).2, (h₂ X).1⟩
  | exact ⟨(h₂ X).1, (h₂ X).2.symm⟩
  | exact ⟨(h₂ X).2, (h₂ X).1.symm⟩
  | exact ⟨by simpa using (Complex.le_def.mp (h₂ X)).1,
      by simpa using (Complex.le_def.mp (h₂ X)).2.symm⟩
  | exact h₁ X
  | exact ⟨(h₁ X).2, (h₁ X).1⟩
  | exact ⟨(h₁ X).1, (h₁ X).2.symm⟩
  | exact ⟨(h₁ X).2, (h₁ X).1.symm⟩
  | exact ⟨by simpa using (Complex.le_def.mp (h₁ X)).1,
      by simpa using (Complex.le_def.mp (h₁ X)).2.symm⟩

-- If a state vanishes on `U* U`, then it vanishes on `U* V` and `V* U`.
private lemma state_star_mul_eq_zero {φ : F.lllAlgebra η →L[ℂ] ℂ} (hφ : IsState φ)
    {U : F.lllAlgebra η} (hU : φ (star U * U) = 0) (V : F.lllAlgebra η) :
    φ (star U * V) = 0 ∧ φ (star V * U) = 0 := by
  set a : ℂ := φ (star U * V)
  set b : ℂ := φ (star V * U)
  set c : ℂ := φ (star V * V)
  have hval : ∀ z : ℂ, φ (star (z • U + V) * (z • U + V)) = conj z * a + z * b + c := by
    intro z
    have hmul : star (z • U + V) * (z • U + V) =
        (star z * z) • (star U * U) + star z • (star U * V) + z • (star V * U) + star V * V := by
      rw [star_add, star_smul, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc,
        mul_smul_comm]
      abel
    rw [hmul, map_add, map_add, map_add, map_smul, map_smul, map_smul, hU]
    simp [a, b, c, Complex.star_def]
  have hpos : ∀ z : ℂ, 0 ≤ (conj z * a + z * b + c).re ∧ (conj z * a + z * b + c).im = 0 := by
    intro z; rw [← hval z]; exact state_nonneg F hη hφ (z • U + V)
  have hc_im : c.im = 0 := (state_nonneg F hη hφ V).2
  have hconj : ∀ t : ℝ, conj (t : ℂ) = (t : ℂ) := fun t => by apply Complex.ext <;> simp
  have h1_im : a.im + b.im = 0 := by
    have h := (hpos 1).2; simp [hc_im] at h; linarith
  have hI_im : a.re = b.re := by
    have h := (hpos Complex.I).2; simp [Complex.conj_I, hc_im] at h; linarith
  have hre_sum : a.re + b.re = 0 := by
    refine eq_zero_of_forall_mul_add_nonneg (d := c.re) fun t => ?_
    have h := (hpos (t : ℂ)).1; simp [hconj] at h; rw [mul_add]; linarith
  have him_sub : a.im - b.im = 0 := by
    refine eq_zero_of_forall_mul_add_nonneg (d := c.re) fun t => ?_
    have h := (hpos ((t : ℂ) * Complex.I)).1
    simp [hconj, Complex.conj_I] at h; rw [mul_sub]; linarith
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp only [Complex.zero_re, Complex.zero_im] <;> linarith

-- A state vanishing on `U* U` vanishes on `U* V` and `V U`.
private lemma state_mul_eq_zero {φ : F.lllAlgebra η →L[ℂ] ℂ} (hφ : IsState φ)
    {U : F.lllAlgebra η} (hU : φ (star U * U) = 0) (V : F.lllAlgebra η) :
    φ (star U * V) = 0 ∧ φ (V * U) = 0 := by
  refine ⟨(state_star_mul_eq_zero F hη hφ hU V).1, ?_⟩
  have h := (state_star_mul_eq_zero F hη hφ hU (star V)).2
  simpa [star_star] using h

-- `A ∈ A_LLL` and its adjoint both have shifts that intertwine `c_0` and `c_0*`.
private def HasShiftComm (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) (A : 𝔅) : Prop :=
  ∃ hA : A ∈ F.lllAlgebra η,
    (∃ B : F.lllAlgebra η, (B : 𝔅) ∈ F.orbitalAlgebra η ∧
      F.field η (fockBargmann 0) * (σ ⟨A, hA⟩ : 𝔅) = (σ B : 𝔅) * F.field η (fockBargmann 0) ∧
      star (F.field η (fockBargmann 0)) * (σ ⟨A, hA⟩ : 𝔅) =
        (σ B : 𝔅) * star (F.field η (fockBargmann 0))) ∧
    (∃ C : F.lllAlgebra η, (C : 𝔅) ∈ F.orbitalAlgebra η ∧
      F.field η (fockBargmann 0) * (σ ⟨star A, star_mem hA⟩ : 𝔅) =
        (σ C : 𝔅) * F.field η (fockBargmann 0) ∧
      star (F.field η (fockBargmann 0)) * (σ ⟨star A, star_mem hA⟩ : 𝔅) =
        (σ C : 𝔅) * star (F.field η (fockBargmann 0)))

-- Scalar multiples intertwine `c_0` and `c_0*` under any endomorphism.
private lemma shiftComm_algebraMap {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (r : ℂ) :
    F.HasShiftComm σ (algebraMap ℂ 𝔅 r) := by
  have hA : algebraMap ℂ 𝔅 r ∈ F.lllAlgebra η := algebraMap_mem (F.lllAlgebra η) r
  have hmap : ∀ s : ℂ, ∀ hs : algebraMap ℂ 𝔅 s ∈ F.lllAlgebra η,
      (σ ⟨algebraMap ℂ 𝔅 s, hs⟩ : 𝔅) = algebraMap ℂ 𝔅 s := by
    intro s hs
    have heq : (⟨algebraMap ℂ 𝔅 s, hs⟩ : F.lllAlgebra η) = algebraMap ℂ (F.lllAlgebra η) s :=
      Subtype.ext rfl
    rw [heq, AlgHomClass.commutes]
    rfl
  have hstar : star (algebraMap ℂ 𝔅 r) = algebraMap ℂ 𝔅 (star r) := by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, Algebra.algebraMap_eq_smul_one]
  have hstareq : (⟨star (algebraMap ℂ 𝔅 r), star_mem hA⟩ : F.lllAlgebra η) =
      ⟨algebraMap ℂ 𝔅 (star r), algebraMap_mem (F.lllAlgebra η) (star r)⟩ :=
    Subtype.ext hstar
  refine ⟨hA, ⟨algebraMap ℂ (F.lllAlgebra η) r, algebraMap_mem (F.orbitalAlgebra η) r, ?_, ?_⟩,
    ⟨algebraMap ℂ (F.lllAlgebra η) (star r), algebraMap_mem (F.orbitalAlgebra η) (star r), ?_, ?_⟩⟩
  · rw [hmap r hA, AlgHomClass.commutes]; exact (Algebra.commutes r _).symm
  · rw [hmap r hA, AlgHomClass.commutes]; exact (Algebra.commutes r _).symm
  · rw [hstareq, hmap (star r) _, AlgHomClass.commutes]; exact (Algebra.commutes (star r) _).symm
  · rw [hstareq, hmap (star r) _, AlgHomClass.commutes]; exact (Algebra.commutes (star r) _).symm

-- Sums preserve `HasShiftComm`.
private lemma shiftComm_add {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {A₁ A₂ : 𝔅}
    (h₁ : F.HasShiftComm σ A₁) (h₂ : F.HasShiftComm σ A₂) :
    F.HasShiftComm σ (A₁ + A₂) := by
  rcases h₁ with ⟨hA₁, ⟨B₁, hB₁, h1c, h1s⟩, ⟨C₁, hC₁, k1c, k1s⟩⟩
  rcases h₂ with ⟨hA₂, ⟨B₂, hB₂, h2c, h2s⟩, ⟨C₂, hC₂, k2c, k2s⟩⟩
  have hA : A₁ + A₂ ∈ F.lllAlgebra η := add_mem hA₁ hA₂
  have heq : (⟨A₁ + A₂, hA⟩ : F.lllAlgebra η) = ⟨A₁, hA₁⟩ + ⟨A₂, hA₂⟩ := rfl
  have hseq : (⟨star (A₁ + A₂), star_mem hA⟩ : F.lllAlgebra η) =
      ⟨star A₁, star_mem hA₁⟩ + ⟨star A₂, star_mem hA₂⟩ := Subtype.ext (star_add A₁ A₂)
  refine ⟨hA, ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_, ?_⟩, ⟨C₁ + C₂, add_mem hC₁ hC₂, ?_, ?_⟩⟩
  · rw [heq, map_add, map_add]
    change F.field η (fockBargmann 0) * ((σ ⟨A₁, hA₁⟩ : 𝔅) + (σ ⟨A₂, hA₂⟩ : 𝔅)) =
      ((σ B₁ : 𝔅) + (σ B₂ : 𝔅)) * F.field η (fockBargmann 0)
    rw [mul_add, add_mul, h1c, h2c]
  · rw [heq, map_add, map_add]
    change star (F.field η (fockBargmann 0)) * ((σ ⟨A₁, hA₁⟩ : 𝔅) + (σ ⟨A₂, hA₂⟩ : 𝔅)) =
      ((σ B₁ : 𝔅) + (σ B₂ : 𝔅)) * star (F.field η (fockBargmann 0))
    rw [mul_add, add_mul, h1s, h2s]
  · rw [hseq, map_add, map_add]
    change F.field η (fockBargmann 0) *
        ((σ ⟨star A₁, star_mem hA₁⟩ : 𝔅) + (σ ⟨star A₂, star_mem hA₂⟩ : 𝔅)) =
      ((σ C₁ : 𝔅) + (σ C₂ : 𝔅)) * F.field η (fockBargmann 0)
    rw [mul_add, add_mul, k1c, k2c]
  · rw [hseq, map_add, map_add]
    change star (F.field η (fockBargmann 0)) *
        ((σ ⟨star A₁, star_mem hA₁⟩ : 𝔅) + (σ ⟨star A₂, star_mem hA₂⟩ : 𝔅)) =
      ((σ C₁ : 𝔅) + (σ C₂ : 𝔅)) * star (F.field η (fockBargmann 0))
    rw [mul_add, add_mul, k1s, k2s]

-- Products preserve `HasShiftComm`.
private lemma shiftComm_mul {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {A₁ A₂ : 𝔅}
    (h₁ : F.HasShiftComm σ A₁) (h₂ : F.HasShiftComm σ A₂) :
    F.HasShiftComm σ (A₁ * A₂) := by
  rcases h₁ with ⟨hA₁, ⟨B₁, hB₁, h1c, h1s⟩, ⟨C₁, hC₁, k1c, k1s⟩⟩
  rcases h₂ with ⟨hA₂, ⟨B₂, hB₂, h2c, h2s⟩, ⟨C₂, hC₂, k2c, k2s⟩⟩
  have hA : A₁ * A₂ ∈ F.lllAlgebra η := mul_mem hA₁ hA₂
  have heq : (⟨A₁ * A₂, hA⟩ : F.lllAlgebra η) = ⟨A₁, hA₁⟩ * ⟨A₂, hA₂⟩ := rfl
  have hseq : (⟨star (A₁ * A₂), star_mem hA⟩ : F.lllAlgebra η) =
      ⟨star A₂, star_mem hA₂⟩ * ⟨star A₁, star_mem hA₁⟩ := Subtype.ext (star_mul A₁ A₂)
  refine ⟨hA, ⟨B₁ * B₂, mul_mem hB₁ hB₂, ?_, ?_⟩, ⟨C₂ * C₁, mul_mem hC₂ hC₁, ?_, ?_⟩⟩
  · rw [heq]; simp only [map_mul, MulMemClass.coe_mul, ← mul_assoc, h1c]
    rw [mul_assoc (σ B₁ : 𝔅), h2c, ← mul_assoc]
  · rw [heq]; simp only [map_mul, MulMemClass.coe_mul, ← mul_assoc, h1s]
    rw [mul_assoc (σ B₁ : 𝔅), h2s, ← mul_assoc]
  · rw [hseq]; simp only [map_mul, MulMemClass.coe_mul, ← mul_assoc, k2c]
    rw [mul_assoc (σ C₂ : 𝔅), k1c, ← mul_assoc]
  · rw [hseq]; simp only [map_mul, MulMemClass.coe_mul, ← mul_assoc, k2s]
    rw [mul_assoc (σ C₂ : 𝔅), k1s, ← mul_assoc]

-- Adjoints preserve `HasShiftComm`.
private lemma shiftComm_star {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {A : 𝔅}
    (h : F.HasShiftComm σ A) : F.HasShiftComm σ (star A) := by
  rcases h with ⟨hA, hB, hC⟩
  have hss : (⟨star (star A), star_mem (star_mem hA)⟩ : F.lllAlgebra η) = ⟨A, hA⟩ :=
    Subtype.ext (star_star A)
  exact ⟨star_mem hA, hC, by simpa [hss] using hB⟩

-- The *-subalgebra of `A_LLL` whose shift and shifted adjoint intertwine `c_0` and `c_0*`.
private def shiftCommSubalgebra (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) : StarSubalgebra ℂ 𝔅 where
  carrier := {A : 𝔅 | F.HasShiftComm σ A}
  algebraMap_mem' r := shiftComm_algebraMap F hη r
  add_mem' h₁ h₂ := shiftComm_add F hη h₁ h₂
  mul_mem' h₁ h₂ := shiftComm_mul F hη h₁ h₂
  star_mem' h := shiftComm_star F hη h

-- Every element of the orbital algebra lies in `shiftCommSubalgebra`.
private lemma orbitalAlgebra_le_shiftComm {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) :
    F.orbitalAlgebra η ≤ shiftCommSubalgebra F hη σ := by
  change StarAlgebra.adjoin ℂ _ ≤ shiftCommSubalgebra F hη σ
  apply StarAlgebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  change F.HasShiftComm σ _
  have hA : F.field η (fockBargmann j) ∈ F.lllAlgebra η := F.field_mem (isLLL_fockBargmann j)
  let x : F.lllAlgebra η := ⟨F.field η (fockBargmann j), hA⟩
  have hxorb : (x : 𝔅) ∈ F.orbitalAlgebra η := field_orbital_mem_orbitalAlgebra F hη j
  have hmap : (σ x : 𝔅) = F.field η (fockBargmann (j + 1)) := hσ.map j x rfl
  have hmap_s : (σ ⟨star (F.field η (fockBargmann j)), star_mem hA⟩ : 𝔅) =
      star (F.field η (fockBargmann (j + 1))) := by
    have heq : (⟨star (F.field η (fockBargmann j)), star_mem hA⟩ : F.lllAlgebra η) = star x := rfl
    rw [heq, map_star]; change star (σ x : 𝔅) = _; rw [hmap]
  have hneg : (σ (-x) : 𝔅) = -F.field η (fockBargmann (j + 1)) := by
    rw [map_neg]; change -(σ x : 𝔅) = _; rw [hmap]
  have hnegs : (σ (-star x) : 𝔅) = -star (F.field η (fockBargmann (j + 1))) := by
    rw [map_neg, map_star]; change -star (σ x : 𝔅) = _; rw [hmap]
  refine ⟨hA, ⟨-x, by simpa using neg_mem hxorb, ?_, ?_⟩,
    ⟨-star x, by simpa using neg_mem (star_mem hxorb), ?_, ?_⟩⟩
  · rw [hmap, hneg, neg_mul]; exact eq_neg_of_add_eq_zero_left (c0_anti_succ F hη j)
  · rw [hmap, hneg, neg_mul]
    have h := congrArg star (c0_car_succ F hη j)
    simp only [star_add, star_mul, star_star, star_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  · rw [hmap_s, hnegs, neg_mul]; exact eq_neg_of_add_eq_zero_left (c0_car_succ F hη j)
  · rw [hmap_s, hnegs, neg_mul]
    have h := congrArg star (c0_anti_succ F hη j)
    simp only [star_add, star_mul, star_zero] at h
    exact eq_neg_of_add_eq_zero_right h

-- Moving `c_0` and `c_0*` to the right past `σ(X)` for `X` in the orbital algebra.
private lemma shift_comm_right {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {X : F.lllAlgebra η}
    (hX : (X : 𝔅) ∈ F.orbitalAlgebra η) :
    ∃ Y : F.lllAlgebra η, (Y : 𝔅) ∈ F.orbitalAlgebra η ∧
      F.field η (fockBargmann 0) * (σ X : 𝔅) = (σ Y : 𝔅) * F.field η (fockBargmann 0) ∧
      star (F.field η (fockBargmann 0)) * (σ X : 𝔅) =
        (σ Y : 𝔅) * star (F.field η (fockBargmann 0)) := by
  have hmem : F.HasShiftComm σ (X : 𝔅) := orbitalAlgebra_le_shiftComm F hη hσ hX
  obtain ⟨_, hB, _⟩ := hmem
  exact hB

-- Moving `c_0` and `c_0*` to the left past `σ(X)` for `X` in the orbital algebra.
private lemma shift_comm_left {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {X : F.lllAlgebra η}
    (hX : (X : 𝔅) ∈ F.orbitalAlgebra η) :
    ∃ Y : F.lllAlgebra η, (Y : 𝔅) ∈ F.orbitalAlgebra η ∧
      (σ X : 𝔅) * F.field η (fockBargmann 0) = F.field η (fockBargmann 0) * (σ Y : 𝔅) ∧
      (σ X : 𝔅) * star (F.field η (fockBargmann 0)) =
        star (F.field η (fockBargmann 0)) * (σ Y : 𝔅) := by
  have hsX : ((star X : F.lllAlgebra η) : 𝔅) ∈ F.orbitalAlgebra η := by simpa using star_mem hX
  obtain ⟨Z, hZ, h1, h2⟩ := shift_comm_right F hη hσ hsX
  refine ⟨star Z, by simpa using star_mem hZ, ?_, ?_⟩
  · have h := congrArg star h2
    simpa [star_mul, map_star] using h
  · have h := congrArg star h1
    simpa [star_mul, map_star] using h

-- `F.vac (Z * c_0 * σ W) = 0` for `W` in the orbital algebra.
private lemma vac_mul_c0_mul_shift_orbital {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) (Z : 𝔅) {W : F.lllAlgebra η}
    (hW : (W : 𝔅) ∈ F.orbitalAlgebra η) :
    F.vac (Z * F.field η (fockBargmann 0) * (σ W : 𝔅)) = 0 := by
  obtain ⟨W', _, hc, _⟩ := shift_comm_right F hη hσ hW
  rw [mul_assoc, hc, ← mul_assoc]
  exact vac_mul_c0 F hη (Z * (σ W' : 𝔅))

-- `F.vac (Z * c_0 * σ Y) = 0` for all `Z : 𝔅` and `Y : F.lllAlgebra η`.
private lemma vac_mul_c0_mul_shift {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) (Z : 𝔅) (Y : F.lllAlgebra η) :
    F.vac (Z * F.field η (fockBargmann 0) * (σ Y : 𝔅)) = 0 := by
  set c0 : 𝔅 := F.field η (fockBargmann 0)
  set A : 𝔅 := star (Z * c0) with hA_def
  set C : ℝ := ‖(1 : 𝔅)‖ * Real.sqrt (F.vac (star A * A)).re + 1
  have hC : 0 < C := by positivity
  have hle : ‖F.vac (Z * c0 * (σ Y : 𝔅))‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨W, hWball, hWorb⟩ :=
      Metric.dense_iff.mp (F.dense_orbitalAlgebra hη) Y (ε / C) (by positivity)
    have hYW : ‖((Y - W : F.lllAlgebra η) : 𝔅)‖ < ε / C := by
      have h1 : ‖W - Y‖ < ε / C := by simpa [Metric.mem_ball, dist_eq_norm] using hWball
      rw [norm_sub_rev] at h1
      exact h1
    have hsub : Z * c0 * (σ Y : 𝔅) = Z * c0 * (σ W : 𝔅) + star A * (1 : 𝔅) * (σ (Y - W) : 𝔅) := by
      have h1 : (σ (Y - W) : 𝔅) = (σ Y : 𝔅) - (σ W : 𝔅) := by rw [map_sub]; rfl
      rw [h1, hA_def, star_star, mul_one, mul_sub]; abel
    have hW0 : F.vac (Z * c0 * (σ W : 𝔅)) = 0 := vac_mul_c0_mul_shift_orbital F hη hσ Z hWorb
    have hvac_eq : F.vac (star (σ (Y - W) : 𝔅) * (σ (Y - W) : 𝔅)) =
        F.vac (star ((Y - W : F.lllAlgebra η) : 𝔅) * ((Y - W : F.lllAlgebra η) : 𝔅)) := by
      have h1 : (σ (star (Y - W) * (Y - W)) : 𝔅) = star (σ (Y - W) : 𝔅) * (σ (Y - W) : 𝔅) := by
        rw [map_mul, map_star]; rfl
      rw [← h1, IsFieldHom.vac_map F hη hσ (star (Y - W) * (Y - W))]; rfl
    rw [hsub, map_add, hW0, zero_add]
    calc ‖F.vac (star A * (1 : 𝔅) * (σ (Y - W) : 𝔅))‖
        ≤ ‖(1 : 𝔅)‖ * Real.sqrt (F.vac (star A * A)).re *
            Real.sqrt (F.vac (star (σ (Y - W) : 𝔅) * (σ (Y - W) : 𝔅))).re :=
          F.norm_vac_le 1 A (σ (Y - W) : 𝔅)
      _ = ‖(1 : 𝔅)‖ * Real.sqrt (F.vac (star A * A)).re *
            Real.sqrt (F.vac (star ((Y - W : F.lllAlgebra η) : 𝔅) *
              ((Y - W : F.lllAlgebra η) : 𝔅))).re := by rw [hvac_eq]
      _ ≤ C * ‖((Y - W : F.lllAlgebra η) : 𝔅)‖ :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) (sqrt_vac_star_mul_self_le F hη _)
            (Real.sqrt_nonneg _) hC.le
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hYW.le hC.le
      _ = ε := mul_div_cancel₀ ε hC.ne'
  exact norm_le_zero_iff.mp hle

/-- The compression of `σ(A)` along `σ` is `A`. -/
theorem isCompression_map {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (A : F.lllAlgebra η) : F.IsCompression η σ (σ A : 𝔅) A := by
  intro X Y
  have h := (IsFieldHom.vac_map F hη hσ (star X * A * Y)).symm
  simpa [map_mul, map_star] using h

/-- The compression of `c*(ϕ_0) c(ϕ_0)` along the shift is zero. -/
theorem isCompression_first {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) :
    F.IsCompression η σ (star (F.field η (fockBargmann 0)) * F.field η (fockBargmann 0)) 0 := by
  intro X Y
  have h0 : F.vac (star (X : 𝔅) * ((0 : F.lllAlgebra η) : 𝔅) * Y) = 0 := by simp
  rw [h0, ← mul_assoc]
  exact (vac_mul_c0_mul_shift F hη hσ
    (star (σ X : 𝔅) * star (F.field η (fockBargmann 0))) Y).symm

-- An operator decomposes into `σ(a) + σ(b) c_0 + c_0* σ(d) + c_0* σ(e) c_0` over the orbital algebra.
private def HasDecomp (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) (A : 𝔅) : Prop :=
  ∃ a b d e : F.lllAlgebra η,
    (a : 𝔅) ∈ F.orbitalAlgebra η ∧ (b : 𝔅) ∈ F.orbitalAlgebra η ∧
    (d : 𝔅) ∈ F.orbitalAlgebra η ∧ (e : 𝔅) ∈ F.orbitalAlgebra η ∧
    A = (σ a : 𝔅) + (σ b : 𝔅) * F.field η (fockBargmann 0) +
      star (F.field η (fockBargmann 0)) * (σ d : 𝔅) +
      star (F.field η (fockBargmann 0)) * (σ e : 𝔅) * F.field η (fockBargmann 0)

-- Scalar multiples have the `c_0`-decomposition.
private lemma hasDecomp_algebraMap {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (r : ℂ) :
    F.HasDecomp σ (algebraMap ℂ 𝔅 r) := by
  refine ⟨algebraMap ℂ (F.lllAlgebra η) r, 0, 0, 0, algebraMap_mem (F.orbitalAlgebra η) r,
    zero_mem _, zero_mem _, zero_mem _, ?_⟩
  rw [AlgHomClass.commutes, map_zero]
  change algebraMap ℂ 𝔅 r = algebraMap ℂ 𝔅 r + 0 * _ + _ * 0 + _ * 0 * _
  simp

-- Sums preserve the `c_0`-decomposition.
private lemma hasDecomp_add {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {A₁ A₂ : 𝔅}
    (h₁ : F.HasDecomp σ A₁) (h₂ : F.HasDecomp σ A₂) :
    F.HasDecomp σ (A₁ + A₂) := by
  rcases h₁ with ⟨a₁, b₁, d₁, e₁, ha₁, hb₁, hd₁, he₁, hEq₁⟩
  rcases h₂ with ⟨a₂, b₂, d₂, e₂, ha₂, hb₂, hd₂, he₂, hEq₂⟩
  refine ⟨a₁ + a₂, b₁ + b₂, d₁ + d₂, e₁ + e₂, add_mem ha₁ ha₂, add_mem hb₁ hb₂,
    add_mem hd₁ hd₂, add_mem he₁ he₂, ?_⟩
  rw [hEq₁, hEq₂, map_add, map_add, map_add, map_add]
  change _ = ((σ a₁ : 𝔅) + (σ a₂ : 𝔅)) + ((σ b₁ : 𝔅) + (σ b₂ : 𝔅)) * _ +
    _ * ((σ d₁ : 𝔅) + (σ d₂ : 𝔅)) + _ * ((σ e₁ : 𝔅) + (σ e₂ : 𝔅)) * _
  simp only [add_mul, mul_add]
  abel

-- Adjoints preserve the `c_0`-decomposition.
private lemma hasDecomp_star {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {A : 𝔅}
    (hA : F.HasDecomp σ A) : F.HasDecomp σ (star A) := by
  rcases hA with ⟨a, b, d, e, ha, hb, hd, he, hEq⟩
  refine ⟨star a, star d, star b, star e, star_mem ha, star_mem hd, star_mem hb, star_mem he, ?_⟩
  rw [hEq, map_star, map_star, map_star, map_star]
  change _ = star (σ a : 𝔅) + star (σ d : 𝔅) * _ + _ * star (σ b : 𝔅) + _ * star (σ e : 𝔅) * _
  simp only [star_add, star_mul, star_star, mul_assoc]
  abel

-- Left multiplication by `σ(x)` preserves `HasDecomp` for `x` in the orbital algebra.
private lemma hasDecomp_mul_left_shift {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {x : F.lllAlgebra η}
    (hx : (x : 𝔅) ∈ F.orbitalAlgebra η) {A : 𝔅} (hA : F.HasDecomp σ A) :
    F.HasDecomp σ ((σ x : 𝔅) * A) := by
  rcases hA with ⟨a, b, d, e, ha, hb, hd, he, hEq⟩
  obtain ⟨x', hx', _, hxc⟩ := shift_comm_left F hη hσ hx
  refine ⟨x * a, x * b, x' * d, x' * e, mul_mem hx ha, mul_mem hx hb, mul_mem hx' hd,
    mul_mem hx' he, ?_⟩
  rw [hEq, mul_add, mul_add, mul_add]
  have h1 : (σ x : 𝔅) * (σ a : 𝔅) = (σ (x * a) : 𝔅) := by rw [map_mul]; rfl
  have h2 : (σ x : 𝔅) * ((σ b : 𝔅) * F.field η (fockBargmann 0)) =
      (σ (x * b) : 𝔅) * F.field η (fockBargmann 0) := by rw [← mul_assoc, map_mul]; rfl
  have h3 : (σ x : 𝔅) * (star (F.field η (fockBargmann 0)) * (σ d : 𝔅)) =
      star (F.field η (fockBargmann 0)) * (σ (x' * d) : 𝔅) := by
    rw [← mul_assoc, hxc, mul_assoc, map_mul]; rfl
  have h4 : (σ x : 𝔅) * (star (F.field η (fockBargmann 0)) * (σ e : 𝔅) *
      F.field η (fockBargmann 0)) =
      star (F.field η (fockBargmann 0)) * (σ (x' * e) : 𝔅) * F.field η (fockBargmann 0) := by
    rw [← mul_assoc, ← mul_assoc, hxc, mul_assoc (star _), map_mul]; rfl
  rw [h1, h2, h3, h4]

-- Left multiplication by `c_0` preserves `HasDecomp`.
private lemma hasDecomp_mul_left_c0 {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {A : 𝔅}
    (hA : F.HasDecomp σ A) :
    F.HasDecomp σ (F.field η (fockBargmann 0) * A) := by
  rcases hA with ⟨a, b, d, e, ha, hb, hd, he, hEq⟩
  obtain ⟨a', ha', hca, _⟩ := shift_comm_right F hη hσ ha
  obtain ⟨b', _, hcb, _⟩ := shift_comm_right F hη hσ hb
  obtain ⟨d', hd', hcd, _⟩ := shift_comm_right F hη hσ hd
  obtain ⟨e', _, hce, _⟩ := shift_comm_right F hη hσ he
  have hcar : F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) =
      1 - star (F.field η (fockBargmann 0)) * F.field η (fockBargmann 0) :=
    eq_sub_of_add_eq (c0_car_self F hη)
  have hc02 : F.field η (fockBargmann 0) * F.field η (fockBargmann 0) = 0 := c0_mul_self F hη
  refine ⟨d, a' + e, 0, -d', hd, add_mem ha' he, zero_mem _, neg_mem hd', ?_⟩
  have ht2 : F.field η (fockBargmann 0) * ((σ b : 𝔅) * F.field η (fockBargmann 0)) = 0 := by
    rw [← mul_assoc, hcb, mul_assoc, hc02, mul_zero]
  have ht3 : F.field η (fockBargmann 0) * (star (F.field η (fockBargmann 0)) * (σ d : 𝔅)) =
      (σ d : 𝔅) - star (F.field η (fockBargmann 0)) * (σ d' : 𝔅) * F.field η (fockBargmann 0) := by
    rw [← mul_assoc, hcar, sub_mul, one_mul, mul_assoc, hcd, ← mul_assoc]
  have ht4 : F.field η (fockBargmann 0) *
      (star (F.field η (fockBargmann 0)) * (σ e : 𝔅) * F.field η (fockBargmann 0)) =
      (σ e : 𝔅) * F.field η (fockBargmann 0) := by
    rw [← mul_assoc, ← mul_assoc, hcar, sub_mul, one_mul, mul_assoc (star _), hce,
      sub_mul, mul_assoc (star _), mul_assoc (σ e' : 𝔅), hc02, mul_zero, mul_zero, sub_zero]
  rw [hEq, mul_add, mul_add, mul_add, hca, ht2, ht3, ht4]
  have hrhs : (σ (a' + e) : 𝔅) = (σ a' : 𝔅) + (σ e : 𝔅) := by rw [map_add]; rfl
  have h0 : (σ 0 : 𝔅) = 0 := by rw [map_zero]; rfl
  have hneg : (σ (-d') : 𝔅) = -(σ d' : 𝔅) := by rw [map_neg]; rfl
  rw [hrhs, h0, hneg, add_mul, mul_zero, mul_neg, neg_mul]
  abel

-- Left multiplication by `c_0*` preserves `HasDecomp`.
private lemma hasDecomp_mul_left_star_c0 {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {A : 𝔅}
    (hA : F.HasDecomp σ A) :
    F.HasDecomp σ (star (F.field η (fockBargmann 0)) * A) := by
  rcases hA with ⟨a, b, d, e, ha, hb, _, _, hEq⟩
  have hstar2 : star (F.field η (fockBargmann 0)) * star (F.field η (fockBargmann 0)) = 0 := by
    have h := congrArg star (c0_mul_self F hη)
    simpa [star_mul] using h
  refine ⟨0, 0, a, b, zero_mem _, zero_mem _, ha, hb, ?_⟩
  have ht3 : star (F.field η (fockBargmann 0)) * (star (F.field η (fockBargmann 0)) * (σ d : 𝔅)) =
      0 := by
    rw [← mul_assoc, hstar2, zero_mul]
  have ht4 : star (F.field η (fockBargmann 0)) *
      (star (F.field η (fockBargmann 0)) * (σ e : 𝔅) * F.field η (fockBargmann 0)) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hstar2, zero_mul, zero_mul]
  rw [hEq, mul_add, mul_add, mul_add, ht3, ht4]
  have h0 : (σ 0 : 𝔅) = 0 := by rw [map_zero]; rfl
  rw [h0, zero_mul, zero_add, zero_add, add_zero, add_zero, mul_assoc]

-- Products preserve `HasDecomp`.
private lemma hasDecomp_mul {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {A₁ A₂ : 𝔅}
    (h₁ : F.HasDecomp σ A₁) (h₂ : F.HasDecomp σ A₂) :
    F.HasDecomp σ (A₁ * A₂) := by
  rcases h₁ with ⟨a, b, d, e, ha, hb, hd, he, hEq⟩
  have hsplit : A₁ * A₂ = (σ a : 𝔅) * A₂ + (σ b : 𝔅) * (F.field η (fockBargmann 0) * A₂) +
      star (F.field η (fockBargmann 0)) * ((σ d : 𝔅) * A₂) +
      star (F.field η (fockBargmann 0)) * ((σ e : 𝔅) * (F.field η (fockBargmann 0) * A₂)) := by
    rw [hEq, add_mul, add_mul, add_mul]
    simp only [mul_assoc]
  rw [hsplit]
  refine hasDecomp_add F hη (hasDecomp_add F hη (hasDecomp_add F hη ?_ ?_) ?_) ?_
  · exact hasDecomp_mul_left_shift F hη hσ ha h₂
  · exact hasDecomp_mul_left_shift F hη hσ hb (hasDecomp_mul_left_c0 F hη hσ h₂)
  · exact hasDecomp_mul_left_star_c0 F hη (hasDecomp_mul_left_shift F hη hσ hd h₂)
  · exact hasDecomp_mul_left_star_c0 F hη
      (hasDecomp_mul_left_shift F hη hσ he (hasDecomp_mul_left_c0 F hη hσ h₂))

-- The *-subalgebra of elements admitting the `c_0`-decomposition.
private def decompSubalgebra {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) : StarSubalgebra ℂ 𝔅 where
  carrier := {A : 𝔅 | F.HasDecomp σ A}
  algebraMap_mem' r := hasDecomp_algebraMap F hη r
  add_mem' h₁ h₂ := hasDecomp_add F hη h₁ h₂
  mul_mem' h₁ h₂ := hasDecomp_mul F hη hσ h₁ h₂
  star_mem' h := hasDecomp_star F hη h

-- Every element of the orbital algebra admits the `c_0`-decomposition.
private lemma orbitalAlgebra_le_decomp {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) :
    F.orbitalAlgebra η ≤ decompSubalgebra F hη hσ := by
  change StarAlgebra.adjoin ℂ _ ≤ decompSubalgebra F hη hσ
  apply StarAlgebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  change F.HasDecomp σ _
  cases j with
  | zero =>
    refine ⟨0, 1, 0, 0, zero_mem _, one_mem _, zero_mem _, zero_mem _, ?_⟩
    have h0 : (σ 0 : 𝔅) = 0 := by rw [map_zero]; rfl
    have h1 : (σ 1 : 𝔅) = 1 := by rw [map_one]; rfl
    rw [h0, h1]; simp
  | succ k =>
    let a : F.lllAlgebra η := ⟨F.field η (fockBargmann k), F.field_mem (isLLL_fockBargmann k)⟩
    have ha : (a : 𝔅) ∈ F.orbitalAlgebra η := field_orbital_mem_orbitalAlgebra F hη k
    have hmap : (σ a : 𝔅) = F.field η (fockBargmann (k + 1)) := hσ.map k a rfl
    refine ⟨a, 0, 0, 0, ha, zero_mem _, zero_mem _, zero_mem _, ?_⟩
    have h0 : (σ 0 : 𝔅) = 0 := by rw [map_zero]; rfl
    rw [h0, hmap]; simp

-- Under `F.vac`, multiplying a decomposed element on the left by `p = c_0 c_0*` leaves only `σ(a)`.
private lemma vac_mul_proj_of_decomp {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) (Z : 𝔅) {Y : 𝔅}
    {a b d e : F.lllAlgebra η}
    (hY : Y = (σ a : 𝔅) + (σ b : 𝔅) * F.field η (fockBargmann 0) +
      star (F.field η (fockBargmann 0)) * (σ d : 𝔅) +
      star (F.field η (fockBargmann 0)) * (σ e : 𝔅) * F.field η (fockBargmann 0)) :
    F.vac (Z * (F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) * Y)) =
      F.vac (Z * (σ a : 𝔅)) := by
  set c0 : 𝔅 := F.field η (fockBargmann 0)
  set p : 𝔅 := c0 * star c0
  have hcar : p = 1 - star c0 * c0 := eq_sub_of_add_eq (c0_car_self F hη)
  have hstar2 : star c0 * star c0 = 0 := by
    have h := congrArg star (c0_mul_self F hη)
    simpa [star_mul] using h
  have hpstar : p * star c0 = 0 := by simp [p, mul_assoc, hstar2]
  have ht1 : F.vac (Z * (p * (σ a : 𝔅))) = F.vac (Z * (σ a : 𝔅)) := by
    rw [hcar, sub_mul, one_mul, mul_sub, map_sub]
    have h0 : F.vac (Z * (star c0 * c0 * (σ a : 𝔅))) = 0 := by
      rw [← mul_assoc Z, ← mul_assoc Z]
      exact vac_mul_c0_mul_shift F hη hσ (Z * star c0) a
    rw [h0, sub_zero]
  have ht2 : F.vac (Z * (p * ((σ b : 𝔅) * c0))) = 0 := by
    rw [← mul_assoc p, ← mul_assoc Z]
    exact vac_mul_c0 F hη _
  have ht3 : p * (star c0 * (σ d : 𝔅)) = 0 := by rw [← mul_assoc, hpstar, zero_mul]
  have ht4 : p * (star c0 * (σ e : 𝔅) * c0) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hpstar, zero_mul, zero_mul]
  have hpY : p * Y = p * (σ a : 𝔅) + p * ((σ b : 𝔅) * c0) := by
    rw [hY, mul_add, mul_add, mul_add, ht3, ht4, add_zero, add_zero]
  rw [hpY, mul_add, map_add, ht1, ht2, add_zero]

-- For decomposed `X, Y`, `F.vac (X* (p M p) Y) = F.vac (σ(a₁)* M σ(a₂))`.
private lemma vac_proj_sandwich_of_decomp {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) (M : 𝔅) {X Y : 𝔅}
    {a₁ b₁ d₁ e₁ a₂ b₂ d₂ e₂ : F.lllAlgebra η}
    (hX : X = (σ a₁ : 𝔅) + (σ b₁ : 𝔅) * F.field η (fockBargmann 0) +
      star (F.field η (fockBargmann 0)) * (σ d₁ : 𝔅) +
      star (F.field η (fockBargmann 0)) * (σ e₁ : 𝔅) * F.field η (fockBargmann 0))
    (hY : Y = (σ a₂ : 𝔅) + (σ b₂ : 𝔅) * F.field η (fockBargmann 0) +
      star (F.field η (fockBargmann 0)) * (σ d₂ : 𝔅) +
      star (F.field η (fockBargmann 0)) * (σ e₂ : 𝔅) * F.field η (fockBargmann 0)) :
    F.vac (star X * (F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) * M *
        (F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)))) * Y) =
      F.vac (star (σ a₁ : 𝔅) * M * (σ a₂ : 𝔅)) := by
  set p : 𝔅 := F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0))
  have hsp : star p = p := by simp [p, star_mul]
  have step1 : F.vac (star X * (p * M * p) * Y) = F.vac (star X * p * M * (σ a₂ : 𝔅)) := by
    have h1 : star X * (p * M * p) * Y = (star X * p * M) * (p * Y) := by simp [mul_assoc]
    rw [h1]
    exact vac_mul_proj_of_decomp F hη hσ (star X * p * M) hY
  have step2 : F.vac (star (σ a₂ : 𝔅) * star M * (p * X)) =
      F.vac (star (σ a₂ : 𝔅) * star M * (σ a₁ : 𝔅)) :=
    vac_mul_proj_of_decomp F hη hσ (star (σ a₂ : 𝔅) * star M) hX
  have hstarL : star (star X * p * M * (σ a₂ : 𝔅)) = star (σ a₂ : 𝔅) * star M * (p * X) := by
    simp [star_mul, hsp, mul_assoc]
  have hstarR : star (star (σ a₁ : 𝔅) * M * (σ a₂ : 𝔅)) =
      star (σ a₂ : 𝔅) * star M * (σ a₁ : 𝔅) := by
    simp [star_mul, mul_assoc]
  rw [step1]
  have h := congrArg conj step2
  rw [← hstarL, ← hstarR, vac_star F hη, vac_star F hη] at h
  simpa using h

-- An element of `A_LLL` whose vacuum matrix elements vanish on the orbital algebra is zero.
private lemma eq_zero_of_vac_orbital {D : F.lllAlgebra η}
    (hD : ∀ X Y : F.lllAlgebra η, (X : 𝔅) ∈ F.orbitalAlgebra η → (Y : 𝔅) ∈ F.orbitalAlgebra η →
      F.vac (star (X : 𝔅) * (D : 𝔅) * (Y : 𝔅)) = 0) : D = 0 := by
  have hY : ∀ X : F.lllAlgebra η, (X : 𝔅) ∈ F.orbitalAlgebra η → ∀ Y : F.lllAlgebra η,
      F.vac (star (X : 𝔅) * (D : 𝔅) * (Y : 𝔅)) = 0 := by
    intro X hX Y
    have hf : Continuous fun W : F.lllAlgebra η => F.vac (star (X : 𝔅) * (D : 𝔅) * (W : 𝔅)) :=
      F.vac.continuous.comp (continuous_const.mul continuous_subtype_val)
    have hclosed : IsClosed {W : F.lllAlgebra η | F.vac (star (X : 𝔅) * (D : 𝔅) * (W : 𝔅)) = 0} :=
      isClosed_eq hf continuous_const
    have huniv : ({W : F.lllAlgebra η | F.vac (star (X : 𝔅) * (D : 𝔅) * (W : 𝔅)) = 0} : Set _) =
        Set.univ := by
      rw [← Set.univ_subset_iff, ← (F.dense_orbitalAlgebra hη).closure_eq]
      exact closure_minimal (fun W hW => hD X W hX hW) hclosed
    exact Set.eq_univ_iff_forall.mp huniv Y
  have hXY : ∀ X Y : F.lllAlgebra η, F.vac (star (X : 𝔅) * (D : 𝔅) * (Y : 𝔅)) = 0 := by
    intro X Y
    have hf : Continuous fun W : F.lllAlgebra η => F.vac (star (W : 𝔅) * (D : 𝔅) * (Y : 𝔅)) :=
      F.vac.continuous.comp (((continuous_star.comp continuous_subtype_val).mul continuous_const).mul
        continuous_const)
    have hclosed : IsClosed {W : F.lllAlgebra η | F.vac (star (W : 𝔅) * (D : 𝔅) * (Y : 𝔅)) = 0} :=
      isClosed_eq hf continuous_const
    have huniv : ({W : F.lllAlgebra η | F.vac (star (W : 𝔅) * (D : 𝔅) * (Y : 𝔅)) = 0} : Set _) =
        Set.univ := by
      rw [← Set.univ_subset_iff, ← (F.dense_orbitalAlgebra hη).closure_eq]
      exact closure_minimal (fun W hW => hY W hW Y) hclosed
    exact Set.eq_univ_iff_forall.mp huniv X
  have hle : ‖D‖ ≤ 0 := by
    refine F.norm_le_of_vac hη le_rfl fun X Y => ?_
    rw [hXY X Y, norm_zero]
    simp
  exact norm_le_zero_iff.mp hle

-- On `A_LLL`, `p A p = p σ(O) p` where `p = c_0 c_0*` and `O` is the compression of `A`.
private lemma proj_mul_eq_of_isCompression {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {A O : F.lllAlgebra η}
    (hO : F.IsCompression η σ (A : 𝔅) O) :
    F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) * (A : 𝔅) *
        (F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0))) =
      F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) * (σ O : 𝔅) *
        (F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0))) := by
  let c0 : F.lllAlgebra η := ⟨F.field η (fockBargmann 0), F.field_mem (isLLL_fockBargmann 0)⟩
  let p0 : F.lllAlgebra η := c0 * star c0
  let D : F.lllAlgebra η := p0 * (A - σ O) * p0
  have hD0 : D = 0 := by
    refine eq_zero_of_vac_orbital F hη fun X Y hX hY => ?_
    have hXmem : F.HasDecomp σ (X : 𝔅) := orbitalAlgebra_le_decomp F hη hσ hX
    have hYmem : F.HasDecomp σ (Y : 𝔅) := orbitalAlgebra_le_decomp F hη hσ hY
    obtain ⟨a₁, b₁, d₁, e₁, _, _, _, _, hXdec⟩ := hXmem
    obtain ⟨a₂, b₂, d₂, e₂, _, _, _, _, hYdec⟩ := hYmem
    have hD_coe : (D : 𝔅) = F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) *
        ((A : 𝔅) - (σ O : 𝔅)) *
        (F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0))) := rfl
    rw [hD_coe, vac_proj_sandwich_of_decomp F hη hσ _ hXdec hYdec, mul_sub, sub_mul, map_sub]
    rw [← hO a₁ a₂, ← isCompression_map F hη hσ O a₁ a₂, sub_self]
  have hsub0 : (D : 𝔅) = 0 := congrArg Subtype.val hD0
  change F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) * ((A : 𝔅) - (σ O : 𝔅)) *
      (F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0))) = 0 at hsub0
  rw [mul_sub, sub_mul] at hsub0
  exact sub_eq_zero.mp hsub0

/-- A state in which the orbital `ϕ_0` is empty is determined by its values on the image of the shift: its value on
`A` is the value on `σ(O)`, `O` the compression of `A` along the shift. -/
theorem state_eq_of_empty {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {φ : F.lllAlgebra η →L[ℂ] ℂ} (hφ : IsState φ)
    (h0 : ∀ n : F.lllAlgebra η, (n : 𝔅) = star (F.field η (fockBargmann 0)) * F.field η (fockBargmann 0) →
      φ n = 0) {A O : F.lllAlgebra η} (hO : F.IsCompression η σ (A : 𝔅) O) : φ A = φ (σ O) := by
  let c0 : F.lllAlgebra η := ⟨F.field η (fockBargmann 0), F.field_mem (isLLL_fockBargmann 0)⟩
  let n0 : F.lllAlgebra η := star c0 * c0
  let p0 : F.lllAlgebra η := 1 - n0
  have hn0_coe : (n0 : 𝔅) = star (F.field η (fockBargmann 0)) * F.field η (fockBargmann 0) := by
    simp [n0, c0]
  have hφn0 : φ n0 = 0 := h0 n0 hn0_coe
  have hstar_n0 : star n0 = n0 := by simp [n0, star_mul]
  have hn0_sq : n0 * n0 = n0 := by
    apply Subtype.ext
    have hcar : F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) =
        1 - star (F.field η (fockBargmann 0)) * F.field η (fockBargmann 0) :=
      eq_sub_of_add_eq (c0_car_self F hη)
    have hc02 : F.field η (fockBargmann 0) * F.field η (fockBargmann 0) = 0 := c0_mul_self F hη
    change (n0 : 𝔅) * (n0 : 𝔅) = (n0 : 𝔅)
    rw [hn0_coe, mul_assoc, ← mul_assoc (F.field η (fockBargmann 0)), hcar, sub_mul, one_mul,
      mul_assoc (star _), hc02, mul_zero, sub_zero]
  have hkill : ∀ X : F.lllAlgebra η, φ (n0 * X) = 0 ∧ φ (X * n0) = 0 := fun X => by
    have h1 := state_mul_eq_zero F hη hφ (U := n0) (by rw [hstar_n0, hn0_sq, hφn0]) X
    simpa [hstar_n0] using h1
  have hφp : ∀ X : F.lllAlgebra η, φ (p0 * X * p0) = φ X := fun X => by
    have heq : p0 * X * p0 = X - n0 * X - p0 * X * n0 := by
      calc p0 * X * p0 = p0 * X * 1 - p0 * X * n0 := mul_sub (p0 * X) 1 n0
        _ = (1 - n0) * X - p0 * X * n0 := by rw [mul_one]
        _ = X - n0 * X - p0 * X * n0 := by rw [sub_mul, one_mul]
    rw [heq, map_sub, map_sub, (hkill X).1, (hkill (p0 * X)).2, sub_zero, sub_zero]
  have hp0_coe : (p0 : 𝔅) = F.field η (fockBargmann 0) * star (F.field η (fockBargmann 0)) := by
    have hcar := c0_car_self F hη
    have hp0 : (p0 : 𝔅) = 1 - (n0 : 𝔅) := by simp [p0]
    rw [hp0, hn0_coe]
    exact (eq_sub_of_add_eq hcar).symm
  have hp_eq : p0 * A * p0 = p0 * σ O * p0 := by
    apply Subtype.ext
    have h := proj_mul_eq_of_isCompression F hη hσ hO
    simpa [hp0_coe] using h
  rw [← hφp A, hp_eq, hφp (σ O)]

end SlotFermions

end LaughlinFQHE.Plane
