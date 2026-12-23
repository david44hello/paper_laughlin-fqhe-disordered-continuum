/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.FieldHom

/-! # Compressions exist, are unique and are contractions -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
include hη

/-- There is at most one compression. -/
theorem IsCompression.unique {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} {A : 𝔅} {O O' : F.lllAlgebra η}
    (h : F.IsCompression η σ A O) (h' : F.IsCompression η σ A O') : O = O' := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine F.norm_le_of_vac hη le_rfl fun X Y => ?_
  have hsub : star (X : 𝔅) * ((O - O' : F.lllAlgebra η) : 𝔅) * Y =
      star (X : 𝔅) * O * Y - star (X : 𝔅) * O' * Y := by
    change star (X : 𝔅) * ((O : 𝔅) - (O' : 𝔅)) * Y = _
    rw [mul_sub, sub_mul]
  rw [hsub, map_sub, h X Y, h' X Y, sub_self, norm_zero, zero_mul, zero_mul]

/-- A compression has at most the norm of the observable. -/
theorem IsCompression.norm_le {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) {A : 𝔅} {O : F.lllAlgebra η} (h : F.IsCompression η σ A O) : ‖O‖ ≤ ‖A‖ := by
  refine F.norm_le_of_vac hη (norm_nonneg A) fun X Y => ?_
  have hvac : ∀ Z : F.lllAlgebra η,
      F.vac (star (σ Z : 𝔅) * (σ Z : 𝔅)) = F.vac (star (Z : 𝔅) * (Z : 𝔅)) := fun Z => by
    have h1 : (σ (star Z * Z) : 𝔅) = star (σ Z : 𝔅) * (σ Z : 𝔅) := by
      rw [map_mul, map_star]
      rfl
    have h2 : ((star Z * Z : F.lllAlgebra η) : 𝔅) = star (Z : 𝔅) * (Z : 𝔅) := rfl
    rw [← h1, ← h2]
    exact IsFieldHom.vac_map F hη hσ (star Z * Z)
  rw [h X Y, ← hvac X, ← hvac Y]
  exact F.norm_vac_le A (σ X : 𝔅) (σ Y : 𝔅)

omit hη in
-- Zero compresses to zero.
private lemma isCompression_zero (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) :
    F.IsCompression η σ 0 0 := fun X Y => by
  change F.vac (star (X : 𝔅) * 0 * Y) = F.vac (star (σ X : 𝔅) * 0 * σ Y)
  simp only [mul_zero, zero_mul]

omit hη in
-- Compressions are additive.
private lemma isCompression_add {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {A B : 𝔅} {O P : F.lllAlgebra η}
    (hA : F.IsCompression η σ A O) (hB : F.IsCompression η σ B P) :
    F.IsCompression η σ (A + B) (O + P) := fun X Y => by
  have h1 : star (X : 𝔅) * ((O + P : F.lllAlgebra η) : 𝔅) * Y =
      star (X : 𝔅) * O * Y + star (X : 𝔅) * P * Y := by
    change star (X : 𝔅) * ((O : 𝔅) + (P : 𝔅)) * Y = _
    rw [mul_add, add_mul]
  have h2 : star (σ X : 𝔅) * (A + B) * σ Y =
      star (σ X : 𝔅) * A * σ Y + star (σ X : 𝔅) * B * σ Y := by
    rw [mul_add, add_mul]
  rw [h1, h2, map_add, map_add, hA X Y, hB X Y]

omit hη in
-- Compressions respect subtraction.
private lemma isCompression_sub {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {A B : 𝔅} {O P : F.lllAlgebra η}
    (hA : F.IsCompression η σ A O) (hB : F.IsCompression η σ B P) :
    F.IsCompression η σ (A - B) (O - P) := fun X Y => by
  have h1 : star (X : 𝔅) * ((O - P : F.lllAlgebra η) : 𝔅) * Y =
      star (X : 𝔅) * O * Y - star (X : 𝔅) * P * Y := by
    change star (X : 𝔅) * ((O : 𝔅) - (P : 𝔅)) * Y = _
    rw [mul_sub, sub_mul]
  have h2 : star (σ X : 𝔅) * (A - B) * σ Y =
      star (σ X : 𝔅) * A * σ Y - star (σ X : 𝔅) * B * σ Y := by
    rw [mul_sub, sub_mul]
  rw [h1, h2, map_sub, map_sub, hA X Y, hB X Y]

omit hη in
-- Compressions are homogeneous under complex scalar multiplication.
private lemma isCompression_smul {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {A : 𝔅} {O : F.lllAlgebra η} (c : ℂ) (hA : F.IsCompression η σ A O) :
    F.IsCompression η σ (c • A) (c • O) := fun X Y => by
  have h1 : star (X : 𝔅) * ((c • O : F.lllAlgebra η) : 𝔅) * Y =
      c • (star (X : 𝔅) * O * Y) := by
    change star (X : 𝔅) * (c • (O : 𝔅)) * Y = _
    rw [mul_smul_comm, smul_mul_assoc]
  have h2 : star (σ X : 𝔅) * (c • A) * σ Y =
      c • (star (σ X : 𝔅) * A * σ Y) := by
    rw [mul_smul_comm, smul_mul_assoc]
  rw [h1, h2, map_smul, map_smul, hA X Y]

omit hη in
-- The linear subspace of observables that have a compression.
private def compSubmodule (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) : Submodule ℂ 𝔅 where
  carrier := {A : 𝔅 | ∃ O : F.lllAlgebra η, F.IsCompression η σ A O}
  zero_mem' := ⟨0, isCompression_zero F σ⟩
  add_mem' := by
    rintro A B ⟨O, hO⟩ ⟨P, hP⟩
    exact ⟨O + P, isCompression_add F hO hP⟩
  smul_mem' := by
    rintro c A ⟨O, hO⟩
    exact ⟨c • O, isCompression_smul F c hO⟩

-- The subspace of compressible observables is closed in norm.
private lemma isClosed_compSubmodule {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) : IsClosed (compSubmodule F σ : Set 𝔅) := by
  haveI : CompleteSpace (F.lllAlgebra η) := (isClosed_lllAlgebra F η).completeSpace_coe
  refine IsSeqClosed.isClosed fun u A hu hlim => ?_
  choose O hO using hu
  have hCauchy : CauchySeq O := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hle : ‖O m - O n‖ ≤ ‖u m - u n‖ :=
      IsCompression.norm_le F hη hσ (isCompression_sub F (hO m) (hO n))
    have hlt := hN m hm n hn
    rw [dist_eq_norm] at hlt ⊢
    exact hle.trans_lt hlt
  obtain ⟨Olim, hOlim⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨Olim, fun X Y => ?_⟩
  have h1 : Tendsto (fun n => F.vac (star (X : 𝔅) * (O n : 𝔅) * Y)) atTop
      (𝓝 (F.vac (star (X : 𝔅) * Olim * Y))) :=
    ((F.vac.continuous.comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)).tendsto Olim).comp hOlim
  have h2 : Tendsto (fun n => F.vac (star (σ X : 𝔅) * u n * σ Y)) atTop
      (𝓝 (F.vac (star (σ X : 𝔅) * A * σ Y))) :=
    ((F.vac.continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).tendsto A).comp hlim
  have heq : (fun n => F.vac (star (X : 𝔅) * (O n : 𝔅) * Y)) =
      (fun n => F.vac (star (σ X : 𝔅) * u n * σ Y)) := funext fun n => hO n X Y
  exact tendsto_nhds_unique (heq ▸ h1) h2

omit hη in
-- Conjugating the vacuum expectation takes the adjoint of the argument.
private lemma conj_vac_star (A : 𝔅) : conj (F.vac (star A)) = F.vac A := by
  rw [map_star_of_nonneg F.vac_one F.vac_nonneg]
  simp

omit hη in
-- Product of slot annihilation operators along a list of slots.
private def annWord (l : List Slot) : 𝔅 := (l.map F.a).prod

omit hη in
-- Appending a slot multiplies an annihilator word on the right.
private lemma annWord_append (l : List Slot) (x : Slot) :
    annWord F (l ++ [x]) = annWord F l * F.a x := by
  simp [annWord]

omit hη in
-- The linear span of normal-ordered words `W₁* W₂` in the slot modes.
private noncomputable def normalSpan : Submodule ℂ 𝔅 :=
  Submodule.span ℂ {A : 𝔅 | ∃ l₁ l₂ : List Slot, A = star (annWord F l₁) * annWord F l₂}

omit hη in
-- Multiplying on the left by a creation operator preserves the normal-ordered span.
private lemma star_a_mul_mem_normalSpan (x : Slot) {A : 𝔅} (hA : A ∈ normalSpan F) :
    star (F.a x) * A ∈ normalSpan F := by
  have hle : normalSpan F ≤
      ({ carrier := {B : 𝔅 | star (F.a x) * B ∈ normalSpan F}
         add_mem' := fun {a b} ha hb => by
           change star (F.a x) * (a + b) ∈ normalSpan F
           rw [mul_add]; exact add_mem ha hb
         zero_mem' := by
           change star (F.a x) * 0 ∈ normalSpan F
           rw [mul_zero]; exact zero_mem _
         smul_mem' := fun c a ha => by
           change star (F.a x) * (c • a) ∈ normalSpan F
           rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha } :
        Submodule ℂ 𝔅) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l₁, l₂, rfl⟩
    refine Submodule.subset_span ⟨l₁ ++ [x], l₂, ?_⟩
    rw [annWord_append, star_mul, mul_assoc]
  exact hle hA

omit hη in
-- Moving a slot annihilator past a creation word stays in the normal-ordered span.
private lemma a_mul_normalWord (x : Slot) (l₁ l₂ : List Slot) :
    F.a x * (star (annWord F l₁) * annWord F l₂) ∈ normalSpan F := by
  refine List.reverseRecOn l₁ ?_ fun l y ih => ?_
  · refine Submodule.subset_span ⟨[], x :: l₂, ?_⟩
    simp [annWord]
  · have hstep : star (annWord F (l ++ [y])) = star (F.a y) * star (annWord F l) := by
      rw [annWord_append, star_mul]
    have hcar : F.a x * star (F.a y) = (if x = y then (1 : 𝔅) else 0) - star (F.a y) * F.a x :=
      eq_sub_of_add_eq (F.car x y)
    have hmul : F.a x * (star (annWord F (l ++ [y])) * annWord F l₂) =
        (if x = y then (1 : 𝔅) else 0) * (star (annWord F l) * annWord F l₂) -
          star (F.a y) * (F.a x * (star (annWord F l) * annWord F l₂)) := by
      calc F.a x * (star (annWord F (l ++ [y])) * annWord F l₂)
          = (F.a x * star (F.a y)) * (star (annWord F l) * annWord F l₂) := by
              rw [hstep, mul_assoc, ← mul_assoc (F.a x)]
        _ = ((if x = y then (1 : 𝔅) else 0) - star (F.a y) * F.a x) *
              (star (annWord F l) * annWord F l₂) := by rw [hcar]
        _ = (if x = y then (1 : 𝔅) else 0) * (star (annWord F l) * annWord F l₂) -
              star (F.a y) * (F.a x * (star (annWord F l) * annWord F l₂)) := by
              rw [sub_mul, mul_assoc]
    rw [hmul]
    refine sub_mem ?_ (star_a_mul_mem_normalSpan F y ih)
    split_ifs
    · rw [one_mul]
      exact Submodule.subset_span ⟨l, l₂, rfl⟩
    · rw [zero_mul]
      exact zero_mem _

omit hη in
-- Multiplying on the left by an annihilator preserves the normal-ordered span.
private lemma a_mul_mem_normalSpan (x : Slot) {A : 𝔅} (hA : A ∈ normalSpan F) :
    F.a x * A ∈ normalSpan F := by
  have hle : normalSpan F ≤
      ({ carrier := {B : 𝔅 | F.a x * B ∈ normalSpan F}
         add_mem' := fun {a b} ha hb => by
           change F.a x * (a + b) ∈ normalSpan F
           rw [mul_add]; exact add_mem ha hb
         zero_mem' := by
           change F.a x * 0 ∈ normalSpan F
           rw [mul_zero]; exact zero_mem _
         smul_mem' := fun c a ha => by
           change F.a x * (c • a) ∈ normalSpan F
           rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha } :
        Submodule ℂ 𝔅) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l₁, l₂, rfl⟩
    exact a_mul_normalWord F x l₁ l₂
  exact hle hA

omit hη in
-- Multiplying on the left by an annihilator word preserves the normal-ordered span.
private lemma annWord_mul_mem_normalSpan (l : List Slot) {B : 𝔅} (hB : B ∈ normalSpan F) :
    annWord F l * B ∈ normalSpan F := by
  induction l with
  | nil => simpa [annWord] using hB
  | cons x l ih =>
    rw [show annWord F (x :: l) = F.a x * annWord F l by simp [annWord], mul_assoc]
    exact a_mul_mem_normalSpan F x ih

omit hη in
-- Multiplying on the left by a creation word preserves the normal-ordered span.
private lemma star_annWord_mul_mem_normalSpan (l : List Slot) {B : 𝔅} (hB : B ∈ normalSpan F) :
    star (annWord F l) * B ∈ normalSpan F := by
  refine List.reverseRecOn l ?_ fun l' x ih => ?_
  · simpa [annWord] using hB
  · rw [annWord_append, star_mul, mul_assoc]
    exact star_a_mul_mem_normalSpan F x ih

omit hη in
-- The normal-ordered span is closed under multiplication.
private lemma mul_mem_normalSpan {A B : 𝔅} (hA : A ∈ normalSpan F) (hB : B ∈ normalSpan F) :
    A * B ∈ normalSpan F := by
  have hle : normalSpan F ≤
      ({ carrier := {C : 𝔅 | C * B ∈ normalSpan F}
         add_mem' := fun {a b} ha hb => by
           change (a + b) * B ∈ normalSpan F
           rw [add_mul]; exact add_mem ha hb
         zero_mem' := by
           change (0 : 𝔅) * B ∈ normalSpan F
           rw [zero_mul]; exact zero_mem _
         smul_mem' := fun c a ha => by
           change (c • a) * B ∈ normalSpan F
           rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha } :
        Submodule ℂ 𝔅) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l₁, l₂, rfl⟩
    change (star (annWord F l₁) * annWord F l₂) * B ∈ normalSpan F
    rw [mul_assoc]
    exact star_annWord_mul_mem_normalSpan F l₁ (annWord_mul_mem_normalSpan F l₂ hB)
  exact hle hA

omit hη in
-- The normal-ordered span is closed under the adjoint.
private lemma star_mem_normalSpan {A : 𝔅} (hA : A ∈ normalSpan F) :
    star A ∈ normalSpan F := by
  have hle : normalSpan F ≤
      ({ carrier := {B : 𝔅 | star B ∈ normalSpan F}
         add_mem' := fun {a b} ha hb => by
           change star (a + b) ∈ normalSpan F
           rw [star_add]; exact add_mem ha hb
         zero_mem' := by
           change star (0 : 𝔅) ∈ normalSpan F
           rw [star_zero]; exact zero_mem _
         smul_mem' := fun c a ha => by
           change star (c • a) ∈ normalSpan F
           rw [star_smul]; exact Submodule.smul_mem _ (star c) ha } :
        Submodule ℂ 𝔅) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l₁, l₂, rfl⟩
    refine Submodule.subset_span ⟨l₂, l₁, ?_⟩
    rw [star_mul, star_star]
  exact hle hA

omit hη in
-- The normal-ordered span as a *-subalgebra of `𝔅`.
private noncomputable def normalStarSubalgebra : StarSubalgebra ℂ 𝔅 where
  carrier := (normalSpan F : Set 𝔅)
  mul_mem' := mul_mem_normalSpan F
  add_mem' := add_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], [], by simp [annWord]⟩)
  star_mem' := star_mem_normalSpan F

omit hη in
-- Every element of the *-algebra generated by the slot modes lies in the normal-ordered span.
private lemma adjoin_le_normalSpan {A : 𝔅} (hA : A ∈ StarAlgebra.adjoin ℂ (Set.range F.a)) :
    A ∈ normalSpan F := by
  have hle : StarAlgebra.adjoin ℂ (Set.range F.a) ≤ normalStarSubalgebra F := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨[], [x], by simp [annWord]⟩
  exact hle hA

omit hη in
-- Inserting an element strictly above `j` leaves `occSign j` unchanged.
private lemma occSign_insert_of_lt {ι : Type*} [LinearOrder ι] {j a : ι} {S : Finset ι}
    (hja : j < a) : occSign j (insert a S) = occSign j S := by
  unfold occSign
  refine congrArg (fun n : ℕ => (-1 : ℂ) ^ n) (congrArg Finset.card ?_)
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hk, hkj⟩ => ⟨hk.resolve_left (fun h => by subst h; exact lt_asymm hja hkj), hkj⟩,
    fun ⟨hk, hkj⟩ => ⟨Or.inr hk, hkj⟩⟩

omit hη in
-- Entry formula for `c_i c_j*` on the finite sphere.
private lemma sphere_annihilate_mul_conjTranspose_apply {q : ℕ} (i j : Sphere.Orbital q)
    (S T : Sphere.Occ q) :
    (Sphere.annihilate q i * (Sphere.annihilate q j).conjTranspose) S T =
      if j ∉ T then Sphere.annihilate q i S (insert j T) * occSign j T else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ T
  · rw [if_neg (not_not.mpr hj)]
    refine Finset.sum_eq_zero fun R _ => ?_
    rw [annihilate_conjTranspose_apply, if_neg (fun h => h.1 hj), mul_zero]
  · rw [if_pos hj, Finset.sum_eq_single (insert j T)]
    · rw [annihilate_conjTranspose_apply, if_pos ⟨hj, rfl⟩]
    · intro R _ hR
      rw [annihilate_conjTranspose_apply, if_neg (fun h => hR h.2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

omit hη in
-- Entry formula for `c_j* c_i` on the finite sphere.
private lemma sphere_conjTranspose_mul_annihilate_apply {q : ℕ} (i j : Sphere.Orbital q)
    (S T : Sphere.Occ q) :
    ((Sphere.annihilate q j).conjTranspose * Sphere.annihilate q i) S T =
      if i ∈ T then (Sphere.annihilate q j).conjTranspose S (T.erase i) * occSign i T else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ T
  · rw [if_pos hi, Finset.sum_eq_single (T.erase i)]
    · rw [annihilate_apply, if_pos ⟨hi, rfl⟩]
    · intro R _ hR
      rw [annihilate_apply, if_neg (fun h => hR h.2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun R _ => ?_
    rw [annihilate_apply, if_neg (fun h => hi h.1), mul_zero]

omit hη in
-- Diagonal CAR entry identity for finite-sphere annihilation matrices.
private lemma sphere_annihilate_car_diag {q : ℕ} (i : Sphere.Orbital q) (S T : Sphere.Occ q) :
    (Sphere.annihilate q i * (Sphere.annihilate q i).conjTranspose +
      (Sphere.annihilate q i).conjTranspose * Sphere.annihilate q i) S T =
      (1 : Sphere.FockOp q) S T := by
  rw [Matrix.add_apply, Matrix.one_apply, sphere_annihilate_mul_conjTranspose_apply,
    sphere_conjTranspose_mul_annihilate_apply]
  by_cases hi : i ∈ T
  · rw [if_neg (not_not.mpr hi), if_pos hi, zero_add, annihilate_conjTranspose_apply]
    have hni : i ∉ T.erase i := by simp
    have hins : insert i (T.erase i) = T := Finset.insert_erase hi
    have hsign : occSign i (T.erase i) = occSign i T := by
      rw [← occSign_insert_self i (T.erase i), hins]
    by_cases hST : S = T
    · rw [if_pos ⟨hni, by rw [hins, hST]⟩, if_pos hST, hsign, occSign_mul_self]
    · rw [if_neg (fun h => hST (by rw [h.2, hins])), if_neg hST, zero_mul]
  · rw [if_pos hi, if_neg hi, add_zero, annihilate_apply]
    have hins : i ∈ insert i T := Finset.mem_insert_self i T
    have her : (insert i T).erase i = T := Finset.erase_insert hi
    by_cases hST : S = T
    · rw [if_pos ⟨hins, by rw [her, hST]⟩, if_pos hST, occSign_insert_self, occSign_mul_self]
    · rw [if_neg (fun h => hST (by rw [h.2, her])), if_neg hST, zero_mul]

omit hη in
-- Off-diagonal CAR entry identity for finite-sphere annihilation matrices.
private lemma sphere_annihilate_car_offDiag {q : ℕ} {i j : Sphere.Orbital q} (hij : i ≠ j)
    (S T : Sphere.Occ q) :
    (Sphere.annihilate q i * (Sphere.annihilate q j).conjTranspose +
      (Sphere.annihilate q j).conjTranspose * Sphere.annihilate q i) S T = 0 := by
  rw [Matrix.add_apply, sphere_annihilate_mul_conjTranspose_apply,
    sphere_conjTranspose_mul_annihilate_apply]
  by_cases hj : j ∈ T
  · rw [if_neg (not_not.mpr hj), zero_add]
    split_ifs with hi
    · rw [annihilate_conjTranspose_apply,
        if_neg (fun h => h.1 (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)), zero_mul]
    · rfl
  · by_cases hi : i ∈ T
    · rw [if_pos hj, if_pos hi, annihilate_apply, annihilate_conjTranspose_apply]
      have herase : (insert j T).erase i = insert j (T.erase i) := by
        ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm]
      have hj_er : j ∉ T.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hi_ins : i ∈ insert j T := Finset.mem_insert_of_mem hi
      rw [herase]
      by_cases hS : S = insert j (T.erase i)
      · rw [if_pos ⟨hi_ins, hS⟩, if_pos ⟨hj_er, hS⟩]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have h1 : occSign i (insert j T) = occSign i T := occSign_insert_of_lt hlt
          have h2 : occSign j T = -occSign j (T.erase i) := by
            conv_lhs => rw [← Finset.insert_erase hi]
            exact occSign_insert hlt (by simp)
          rw [h1, h2]; ring
        · have h1 : occSign i (insert j T) = -occSign i T := occSign_insert hgt hj
          have h2 : occSign j T = occSign j (T.erase i) := by
            conv_lhs => rw [← Finset.insert_erase hi]
            exact occSign_insert_of_lt hgt
          rw [h1, h2]; ring
      · rw [if_neg (fun h => hS h.2), if_neg (fun h => hS h.2), zero_mul, zero_mul, add_zero]
    · rw [if_pos hj, if_neg hi, add_zero, annihilate_apply,
        if_neg (fun h => by
          rcases Finset.mem_insert.mp h.1 with rfl | h'
          · exact hij rfl
          · exact hi h'), zero_mul]

omit hη in
-- Canonical anticommutation relations for finite-sphere annihilation matrices.
private lemma sphere_annihilate_car {q : ℕ} (i j : Sphere.Orbital q) :
    Sphere.annihilate q i * (Sphere.annihilate q j).conjTranspose +
      (Sphere.annihilate q j).conjTranspose * Sphere.annihilate q i =
      if i = j then 1 else 0 := by
  ext S T
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact sphere_annihilate_car_diag i S T
  · rw [if_neg hij]
    exact sphere_annihilate_car_offDiag hij S T

-- Every LLL field operator anticommutes with every slot annihilation operator.
private lemma a_field_anti (x : Slot) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.a x * F.field η ψ + F.field η ψ * F.a x = 0 := by
  have h := (F.summable_field hη hψ).hasSum
  refine ((h.mul_left (F.a x)).add (h.mul_right (F.a x))).unique
    (hasSum_zero.congr_fun fun y => ?_)
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, F.anti x y, smul_zero]

-- Any two LLL field operators anticommute.
private lemma lll_field_anti {ψ φ : ℂ → ℂ} (hψ : IsLLL ψ) (hφ : IsLLL φ) :
    F.field η ψ * F.field η φ + F.field η φ * F.field η ψ = 0 := by
  have h := (F.summable_field hη hψ).hasSum
  refine ((h.mul_right (F.field η φ)).add (h.mul_left (F.field η φ))).unique
    (hasSum_zero.congr_fun fun y => ?_)
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, a_field_anti F hη y hφ, smul_zero]

-- Anticommutator of a slot annihilator with an LLL field creation operator.
private lemma a_star_field_car (x : Slot) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.a x * star (F.field η ψ) + star (F.field η ψ) * F.a x =
      conj (braket ψ (atomFn η x)) • (1 : 𝔅) := by
  have hstar : HasSum (fun y : Slot => conj (braket ψ (atomFn η y)) • star (F.a y))
      (star (F.field η ψ)) := by
    have h := (F.summable_field hη hψ).hasSum.map (starAddEquiv : 𝔅 ≃+ 𝔅) continuous_star
    refine h.congr_fun fun y => ?_
    change conj (braket ψ (atomFn η y)) • star (F.a y) = star (braket ψ (atomFn η y) • F.a y)
    rw [star_smul]
    rfl
  have hsingle : HasSum (fun y : Slot => if y = x then conj (braket ψ (atomFn η x)) • (1 : 𝔅) else 0)
      (conj (braket ψ (atomFn η x)) • (1 : 𝔅)) := hasSum_ite_eq x _
  refine ((hstar.mul_left (F.a x)).add (hstar.mul_right (F.a x))).unique
    (hsingle.congr_fun fun y => ?_)
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, F.car x y]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [if_neg hyx, if_neg (Ne.symm hyx), smul_zero]

-- The vacuum annihilates every LLL field operator on the right.
private lemma vac_mul_field {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (Z : 𝔅) :
    F.vac (Z * F.field η ψ) = 0 := by
  have h := ((F.summable_field hη hψ).hasSum.mul_left Z).map F.vac F.vac.continuous
  refine h.unique (hasSum_zero.congr_fun fun y => ?_)
  change F.vac (Z * (braket ψ (atomFn η y) • F.a y)) = 0
  rw [mul_smul_comm, map_smul, F.vac_annihilate Z y, smul_zero]

omit hη in
-- The `j`-th lowest Landau level orbital annihilation operator in `A_LLL`.
private noncomputable def orb (cut : ℝ → ℝ) (j : ℕ) : F.lllAlgebra cut :=
  ⟨F.field cut (fockBargmann j), F.field_mem (isLLL_fockBargmann j)⟩

-- Orbital field operators satisfy the CAR in `𝔅`.
private lemma field_fockBargmann_car (i j : ℕ) :
    F.field η (fockBargmann i) * star (F.field η (fockBargmann j)) +
      star (F.field η (fockBargmann j)) * F.field η (fockBargmann i) =
      if i = j then 1 else 0 := by
  obtain ⟨ρ, hρ, _⟩ := F.exists_embedding hη (max i j)
  let i' : Sphere.Orbital (max i j) := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
  let j' : Sphere.Orbital (max i j) := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
  have hcar := congrArg ρ (sphere_annihilate_car i' j')
  rw [map_add, map_mul, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hρ i', hρ j'] at hcar
  change F.field η (fockBargmann i) * star (F.field η (fockBargmann j)) +
    star (F.field η (fockBargmann j)) * F.field η (fockBargmann i) = _ at hcar
  rw [hcar]
  by_cases hij : i = j
  · have hij' : i' = j' := Fin.ext hij
    rw [if_pos hij', if_pos hij, map_one]
  · have hij' : i' ≠ j' := fun h => hij (congrArg Fin.val h)
    rw [if_neg hij', if_neg hij, map_zero]

-- Orbital annihilation and creation operators satisfy the CAR in `A_LLL`.
private lemma orb_car (i j : ℕ) :
    orb F η i * star (orb F η j) + star (orb F η j) * orb F η i =
      if i = j then 1 else 0 := by
  apply Subtype.ext
  change F.field η (fockBargmann i) * star (F.field η (fockBargmann j)) +
    star (F.field η (fockBargmann j)) * F.field η (fockBargmann i) = _
  rw [field_fockBargmann_car F hη i j]
  split_ifs <;> rfl

-- The image fields `c(g_j)` satisfy the CAR.
private lemma g_field_car {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (i j : ℕ) :
    F.field η (g i) * star (F.field η (g j)) + star (F.field η (g j)) * F.field η (g i) =
      if i = j then 1 else 0 := by
  have h := congrArg (fun Z : F.lllAlgebra η => (σ Z : 𝔅)) (orb_car F hη i j)
  simp only [map_add, map_mul, map_star] at h
  change (σ (orb F η i) : 𝔅) * star (σ (orb F η j) : 𝔅) +
    star (σ (orb F η j) : 𝔅) * (σ (orb F η i) : 𝔅) = _ at h
  rw [hσ.map i (orb F η i) rfl, hσ.map j (orb F η j) rfl] at h
  rw [h]
  split_ifs <;> simp

omit hη in
-- Anticommutator of a finite linear combination of CAR modes with its adjoint.
private lemma car_sum_anticomm {𝒜 : Type*} [CStarAlgebra 𝒜] {b : ℕ → 𝒜}
    (hcar : ∀ i j, b i * star (b j) + star (b j) * b i = if i = j then 1 else 0)
    (s : Finset ℕ) (u : ℕ → ℂ) :
    (∑ j ∈ s, u j • b j) * star (∑ j ∈ s, u j • b j) +
      star (∑ j ∈ s, u j • b j) * (∑ j ∈ s, u j • b j) =
      ((∑ j ∈ s, ‖u j‖ ^ 2 : ℝ) : ℂ) • (1 : 𝒜) := by
  have hstar : star (∑ j ∈ s, u j • b j) = ∑ j ∈ s, conj (u j) • star (b j) := by
    simp only [star_sum, star_smul]; rfl
  have h1 : (∑ j ∈ s, u j • b j) * star (∑ j ∈ s, u j • b j) =
      ∑ i ∈ s, ∑ j ∈ s, (u i * conj (u j)) • (b i * star (b j)) := by
    rw [hstar, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : star (∑ j ∈ s, u j • b j) * (∑ j ∈ s, u j • b j) =
      ∑ i ∈ s, ∑ j ∈ s, (u i * conj (u j)) • (star (b j) * b i) := by
    rw [hstar, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (conj (u j)) (u i)]
  rw [h1, h2]
  simp only [← Finset.sum_add_distrib, ← smul_add, hcar]
  have hdiag : ∀ i ∈ s, ∑ j ∈ s, (u i * conj (u j)) • (if i = j then (1 : 𝒜) else 0) =
      ((‖u i‖ ^ 2 : ℝ) : ℂ) • (1 : 𝒜) := fun i hi => by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro j _ hji; rw [if_neg hji.symm, smul_zero]
    · intro h; exact absurd hi h
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_smul, ← Complex.ofReal_sum]

omit hη in
-- A finite linear combination of anticommuting CAR modes squares to zero.
private lemma car_sum_sq_zero {𝒜 : Type*} [CStarAlgebra 𝒜] {b : ℕ → 𝒜}
    (hanti : ∀ i j, b i * b j + b j * b i = 0) (s : Finset ℕ) (u : ℕ → ℂ) :
    (∑ j ∈ s, u j • b j) * (∑ j ∈ s, u j • b j) = 0 := by
  set S := ∑ j ∈ s, u j • b j
  have h1 : S * S = ∑ i ∈ s, ∑ j ∈ s, (u i * u j) • (b i * b j) := by
    simp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : S * S = ∑ i ∈ s, ∑ j ∈ s, (u i * u j) • (b j * b i) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (u j) (u i)]
  have hSS : S * S + S * S = 0 := by
    calc S * S + S * S
        = (∑ i ∈ s, ∑ j ∈ s, (u i * u j) • (b i * b j)) +
            (∑ i ∈ s, ∑ j ∈ s, (u i * u j) • (b j * b i)) := by rw [← h1, ← h2]
      _ = ∑ i ∈ s, ∑ j ∈ s, (u i * u j) • (b i * b j + b j * b i) := by
            simp only [← Finset.sum_add_distrib, ← smul_add]
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            rw [hanti i j, smul_zero]
  have htwo : (2 : ℂ) • (S * S) = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul, hSS]
  calc S * S = (2 : ℂ)⁻¹ • ((2 : ℂ) • (S * S)) := by rw [inv_smul_smul₀ two_ne_zero]
    _ = 0 := by rw [htwo, smul_zero]

omit hη in
-- A finite linear combination of CAR modes has squared norm at most the sum of squared weights.
private lemma norm_sum_car_sq_le {𝒜 : Type*} [CStarAlgebra 𝒜] {b : ℕ → 𝒜}
    (hanti : ∀ i j, b i * b j + b j * b i = 0)
    (hcar : ∀ i j, b i * star (b j) + star (b j) * b i = if i = j then 1 else 0)
    (s : Finset ℕ) (u : ℕ → ℂ) :
    ‖∑ j ∈ s, u j • b j‖ ^ 2 ≤ ∑ j ∈ s, ‖u j‖ ^ 2 := by
  set S := ∑ j ∈ s, u j • b j
  set r := ∑ j ∈ s, ‖u j‖ ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2 : S * S = 0 := car_sum_sq_zero hanti s u
  have hScar : S * star S + star S * S = (r : ℂ) • (1 : 𝒜) := car_sum_anticomm hcar s u
  have hP2 : (S * star S) * (S * star S) = (r : ℂ) • (S * star S) := by
    have hsub : star S * S = (r : ℂ) • (1 : 𝒜) - S * star S := eq_sub_of_add_eq' hScar
    calc (S * star S) * (S * star S)
        = S * (star S * S) * star S := by simp only [mul_assoc]
      _ = S * ((r : ℂ) • (1 : 𝒜) - S * star S) * star S := by rw [hsub]
      _ = (r : ℂ) • (S * star S) - (S * S) * (star S * star S) := by
          rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc]
          simp only [mul_assoc]
      _ = (r : ℂ) • (S * star S) := by rw [hS2, zero_mul, sub_zero]
  have hnormP : ‖S * star S‖ * ‖S * star S‖ = r * ‖S * star S‖ := by
    have h1 := CStarRing.norm_star_mul_self (x := S * star S)
    rw [star_mul, star_star, hP2, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr] at h1
    exact h1.symm
  have hPle : ‖S * star S‖ ≤ r := by
    rcases eq_or_lt_of_le (norm_nonneg (S * star S)) with h0 | hpos
    · rw [← h0]; exact hr
    · exact le_of_eq (mul_right_cancel₀ hpos.ne' hnormP)
  have hnormS : ‖S‖ ^ 2 = ‖S * star S‖ := by
    have h1 := CStarRing.norm_star_mul_self (x := star S)
    rw [star_star, norm_star, ← sq] at h1
    exact h1.symm
  rw [hnormS]
  exact hPle

omit hη in
-- Expansion coefficient `conj⟨g_j, z_x⟩` of `a_x` along the orbital `g_j`.
private noncomputable def slotCoeff (cut : ℝ → ℝ) (g : ℕ → ℂ → ℂ) (x : Slot) (j : ℕ) : ℂ :=
  conj (braket (g j) (atomFn cut x))

omit hη in
-- Finite partial sum of the orbital expansion of `a_x` along `g`.
private noncomputable def partialSum (cut : ℝ → ℝ) (g : ℕ → ℂ → ℂ) (x : Slot) (s : Finset ℕ) :
    F.lllAlgebra cut :=
  ∑ j ∈ s, slotCoeff cut g x j • orb F cut j

omit hη in
-- Coercion of a finite partial sum to `𝔅`.
private lemma coe_partialSum (cut : ℝ → ℝ) (g : ℕ → ℂ → ℂ) (x : Slot) (s : Finset ℕ) :
    (partialSum F cut g x s : 𝔅) =
      ∑ j ∈ s, slotCoeff cut g x j • F.field cut (fockBargmann j) := by
  unfold partialSum
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change slotCoeff cut g x j • F.field cut (fockBargmann j) +
      ((∑ k ∈ s, slotCoeff cut g x k • orb F cut k : F.lllAlgebra cut) : 𝔅) = _
    rw [ih]

-- Image under `σ` of a finite partial sum of the orbital expansion.
private lemma map_partialSum {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) (s : Finset ℕ) :
    (σ (partialSum F η g x s) : 𝔅) = ∑ j ∈ s, slotCoeff η g x j • F.field η (g j) := by
  unfold partialSum
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.sum_cons, Finset.sum_cons, map_add, map_smul]
    change slotCoeff η g x j • (σ (orb F η j) : 𝔅) +
      (σ (∑ k ∈ s, slotCoeff η g x k • orb F η k) : 𝔅) = _
    rw [hσ.map j (orb F η j) rfl, ih]

-- Algebraic Bessel inequality for the slot coefficients along `g`.
private lemma sum_norm_slotCoeff_sq_le {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) (s : Finset ℕ) :
    ∑ j ∈ s, ‖slotCoeff η g x j‖ ^ 2 ≤ 1 := by
  set S : 𝔅 := ∑ j ∈ s, slotCoeff η g x j • F.field η (g j)
  set R : 𝔅 := F.a x - S
  set r : ℝ := ∑ j ∈ s, ‖slotCoeff η g x j‖ ^ 2
  have h1 : F.a x * star S + star S * F.a x = (r : ℂ) • (1 : 𝔅) := by
    have hSstar : star S = ∑ j ∈ s, conj (slotCoeff η g x j) • star (F.field η (g j)) := by
      simp only [S, star_sum, star_smul]; rfl
    rw [hSstar, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ s, F.a x * (conj (slotCoeff η g x j) • star (F.field η (g j))) +
        conj (slotCoeff η g x j) • star (F.field η (g j)) * F.a x =
        ((‖slotCoeff η g x j‖ ^ 2 : ℝ) : ℂ) • (1 : 𝔅) := fun j _ => by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, a_star_field_car F hη x (hσ.lll j)]
      change (conj (slotCoeff η g x j)) • (slotCoeff η g x j • (1 : 𝔅)) = _
      rw [smul_smul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Complex.ofReal_sum]
  have h2 : S * star (F.a x) + star (F.a x) * S = (r : ℂ) • (1 : 𝔅) := by
    have hs := congrArg star h1
    simpa only [star_add, star_mul, star_star, star_smul, star_one,
      Complex.star_def, Complex.conj_ofReal] using hs
  have h3 : S * star S + star S * S = (r : ℂ) • (1 : 𝔅) :=
    car_sum_anticomm (g_field_car F hη hσ) s (slotCoeff η g x)
  have hR : R * star R + star R * R = ((1 - r : ℝ) : ℂ) • (1 : 𝔅) := by
    have hax : F.a x * star (F.a x) + star (F.a x) * F.a x = 1 := by simpa using F.car x x
    have hexp : R * star R + star R * R =
        (F.a x * star (F.a x) + star (F.a x) * F.a x) - (F.a x * star S + star S * F.a x) -
          (S * star (F.a x) + star (F.a x) * S) + (S * star S + star S * S) := by
      simp only [R, star_sub, sub_mul, mul_sub]; abel
    rw [hexp, hax, h1, h2, h3, sub_add_cancel, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul]
  have hnn1 : 0 ≤ (F.vac (R * star R)).re := by
    have h := (F.vac_nonneg (star R)).1; rwa [star_star] at h
  have hre : (F.vac (R * star R + star R * R)).re = 1 - r := by
    rw [hR, map_smul, F.vac_one, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [map_add, Complex.add_re] at hre
  linarith [(F.vac_nonneg R).1]

-- The partial sums of the orbital expansion converge in `A_LLL`.
private lemma exists_limit_partialSum {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) :
    ∃ C : F.lllAlgebra η,
      Tendsto (fun n : ℕ => partialSum F η g x (Finset.range n)) atTop (𝓝 C) := by
  haveI : CompleteSpace (F.lllAlgebra η) := (isClosed_lllAlgebra F η).completeSpace_coe
  let t : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, ‖slotCoeff η g x j‖ ^ 2
  have ht_mono : Monotone t := fun m n hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ => sq_nonneg _
  have ht_bdd : BddAbove (Set.range t) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact sum_norm_slotCoeff_sq_le F hη hσ x (Finset.range n)⟩
  have ht_lim : Tendsto t atTop (𝓝 (⨆ n, t n)) := tendsto_atTop_ciSup ht_mono ht_bdd
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht_lim.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hbound : ∀ a b, N ≤ a → a ≤ b →
      ‖partialSum F η g x (Finset.range b) - partialSum F η g x (Finset.range a)‖ < ε := by
    intro a b ha hab
    have hsdiff : partialSum F η g x (Finset.range b) - partialSum F η g x (Finset.range a) =
        partialSum F η g x (Finset.range b \ Finset.range a) :=
      (eq_sub_of_add_eq (Finset.sum_sdiff (Finset.range_mono hab))).symm
    have htsdiff : t b - t a = ∑ j ∈ Finset.range b \ Finset.range a, ‖slotCoeff η g x j‖ ^ 2 :=
      (eq_sub_of_add_eq (Finset.sum_sdiff (Finset.range_mono hab))).symm
    have hsq : ‖partialSum F η g x (Finset.range b \ Finset.range a)‖ ^ 2 ≤ t b - t a := by
      rw [htsdiff]
      change ‖(partialSum F η g x (Finset.range b \ Finset.range a) : 𝔅)‖ ^ 2 ≤ _
      rw [coe_partialSum]
      exact norm_sum_car_sq_le
        (fun i j => lll_field_anti F hη (isLLL_fockBargmann i) (isLLL_fockBargmann j))
        (field_fockBargmann_car F hη) _ _
    have hlt : t b - t a < ε ^ 2 := by
      have hd := hN b (ha.trans hab) a ha
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ht_mono hab))] at hd
    rw [hsdiff]; by_contra hge; push_neg at hge
    nlinarith [norm_nonneg (partialSum F η g x (Finset.range b \ Finset.range a))]
  rcases le_total m n with hmn | hnm
  · rw [dist_eq_norm, norm_sub_rev]; exact hbound m n hm hmn
  · rw [dist_eq_norm]; exact hbound n m hn hnm

-- Lipschitz bound for `W ↦ vac(Z * σ(W))` on `A_LLL`.
private lemma norm_vac_mul_map_le {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (Z : 𝔅) (W : F.lllAlgebra η) :
    ‖F.vac (Z * (σ W : 𝔅))‖ ≤ Real.sqrt (F.vac (Z * star Z)).re * ‖W‖ := by
  have h1 : Z * (σ W : 𝔅) = star (star Z) * (1 : 𝔅) * (σ W : 𝔅) := by rw [star_star, mul_one]
  have hbound := F.norm_vac_le (1 : 𝔅) (star Z) (σ W : 𝔅)
  rw [← h1, star_star] at hbound
  have hnorm1 : ‖(1 : 𝔅)‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := (1 : 𝔅))
    rw [star_one, mul_one] at h
    rcases eq_or_lt_of_le (norm_nonneg (1 : 𝔅)) with h0 | hpos
    · rw [← h0]; exact zero_le_one
    · exact le_of_eq (mul_right_cancel₀ hpos.ne' (by rw [one_mul]; exact h.symm))
  have hvacW : F.vac (star (σ W : 𝔅) * (σ W : 𝔅)) = F.vac (star (W : 𝔅) * (W : 𝔅)) := by
    have hm : (σ (star W * W) : 𝔅) = star (σ W : 𝔅) * (σ W : 𝔅) := by rw [map_mul, map_star]; rfl
    have hw : ((star W * W : F.lllAlgebra η) : 𝔅) = star (W : 𝔅) * (W : 𝔅) := rfl
    rw [← hm, ← hw]
    exact IsFieldHom.vac_map F hη hσ (star W * W)
  have hre : (F.vac (star (W : 𝔅) * (W : 𝔅))).re ≤ ‖W‖ ^ 2 := by
    calc (F.vac (star (W : 𝔅) * (W : 𝔅))).re
        ≤ ‖F.vac (star (W : 𝔅) * (W : 𝔅))‖ := Complex.re_le_norm _
      _ ≤ ‖star (W : 𝔅) * (W : 𝔅)‖ := norm_map_le_of_nonneg F.vac_one F.vac_nonneg _
      _ = ‖(W : 𝔅)‖ * ‖(W : 𝔅)‖ := CStarRing.norm_star_mul_self
      _ = ‖W‖ ^ 2 := by rw [← sq]; rfl
  have hsqrt : Real.sqrt (F.vac (star (σ W : 𝔅) * (σ W : 𝔅))).re ≤ ‖W‖ := by
    rw [hvacW]
    exact (Real.sqrt_le_sqrt hre).trans_eq (Real.sqrt_sq (norm_nonneg W))
  calc ‖F.vac (Z * (σ W : 𝔅))‖
      ≤ ‖(1 : 𝔅)‖ * Real.sqrt (F.vac (Z * star Z)).re *
          Real.sqrt (F.vac (star (σ W : 𝔅) * (σ W : 𝔅))).re := hbound
    _ ≤ 1 * Real.sqrt (F.vac (Z * star Z)).re * ‖W‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hnorm1 (Real.sqrt_nonneg _)) hsqrt
            (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt (F.vac (Z * star Z)).re * ‖W‖ := by rw [one_mul]

-- The functional `W ↦ vac(Z * σ(W))` is continuous on `A_LLL`.
private lemma continuous_vac_mul_map {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (Z : 𝔅) :
    Continuous fun W : F.lllAlgebra η => F.vac (Z * (σ W : 𝔅)) := by
  rw [Metric.continuous_iff]
  intro W₀ ε hε
  set K := Real.sqrt (F.vac (Z * star Z)).re + 1
  have hKpos : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hKpos, fun W hW => ?_⟩
  rw [dist_eq_norm] at hW ⊢
  have hsub : F.vac (Z * (σ W : 𝔅)) - F.vac (Z * (σ W₀ : 𝔅)) =
      F.vac (Z * (σ (W - W₀) : 𝔅)) := by
    rw [← map_sub, ← mul_sub, map_sub σ W W₀]
    rfl
  rw [hsub]
  calc ‖F.vac (Z * (σ (W - W₀) : 𝔅))‖
      ≤ Real.sqrt (F.vac (Z * star Z)).re * ‖W - W₀‖ := norm_vac_mul_map_le F hη hσ Z (W - W₀)
    _ ≤ K * ‖W - W₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hW hKpos
    _ = ε := mul_div_cancel₀ ε hKpos.ne'

omit hη in
-- The remainder `a_x - σ(S_n)` after subtracting the first `n` orbital modes.
private noncomputable def rem (cut : ℝ → ℝ) (g : ℕ → ℂ → ℂ)
    (σ : F.lllAlgebra cut →⋆ₐ[ℂ] F.lllAlgebra cut) (x : Slot) (n : ℕ) : 𝔅 :=
  F.a x - (σ (partialSum F cut g x (Finset.range n)) : 𝔅)

-- The vacuum annihilates `a_x - σ(S_n)` on the right.
private lemma vac_mul_rem {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) (n : ℕ) (Z : 𝔅) :
    F.vac (Z * rem F η g σ x n) = 0 := by
  unfold rem
  rw [map_partialSum F hη hσ x (Finset.range n), mul_sub, map_sub, F.vac_annihilate Z x,
    Finset.mul_sum, map_sum, Finset.sum_eq_zero, sub_zero]
  intro j _
  rw [mul_smul_comm, map_smul, vac_mul_field F hη (hσ.lll j) Z, smul_zero]

-- `a_x - σ(S_n)` anticommutes with every `c(g_j)`.
private lemma rem_anticomm_field {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) (n j : ℕ) :
    rem F η g σ x n * F.field η (g j) = -(F.field η (g j) * rem F η g σ x n) := by
  apply eq_neg_of_add_eq_zero_left
  have h1 : F.a x * F.field η (g j) + F.field η (g j) * F.a x = 0 :=
    a_field_anti F hη x (hσ.lll j)
  have h2 : (σ (partialSum F η g x (Finset.range n)) : 𝔅) * F.field η (g j) +
      F.field η (g j) * (σ (partialSum F η g x (Finset.range n)) : 𝔅) = 0 := by
    rw [map_partialSum F hη hσ x (Finset.range n), Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, lll_field_anti F hη (hσ.lll k) (hσ.lll j),
      smul_zero]
  calc rem F η g σ x n * F.field η (g j) + F.field η (g j) * rem F η g σ x n
      = (F.a x * F.field η (g j) + F.field η (g j) * F.a x) -
          ((σ (partialSum F η g x (Finset.range n)) : 𝔅) * F.field η (g j) +
            F.field η (g j) * (σ (partialSum F η g x (Finset.range n)) : 𝔅)) := by
          simp only [rem, sub_mul, mul_sub]; abel
    _ = 0 := by rw [h1, h2, sub_self]

-- `a_x - σ(S_n)` anticommutes with `c(g_j)*` for `j < n`.
private lemma rem_anticomm_star_field {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) {n j : ℕ} (hj : j < n) :
    rem F η g σ x n * star (F.field η (g j)) = -(star (F.field η (g j)) * rem F η g σ x n) := by
  apply eq_neg_of_add_eq_zero_left
  have h1 : F.a x * star (F.field η (g j)) + star (F.field η (g j)) * F.a x =
      slotCoeff η g x j • (1 : 𝔅) := a_star_field_car F hη x (hσ.lll j)
  have h2 : (σ (partialSum F η g x (Finset.range n)) : 𝔅) * star (F.field η (g j)) +
      star (F.field η (g j)) * (σ (partialSum F η g x (Finset.range n)) : 𝔅) =
      slotCoeff η g x j • (1 : 𝔅) := by
    rw [map_partialSum F hη hσ x (Finset.range n), Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_eq_single j]
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_add, g_field_car F hη hσ j j, if_pos rfl]
    · intro k _ hkj
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add, g_field_car F hη hσ k j, if_neg hkj, smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  calc rem F η g σ x n * star (F.field η (g j)) + star (F.field η (g j)) * rem F η g σ x n
      = (F.a x * star (F.field η (g j)) + star (F.field η (g j)) * F.a x) -
          ((σ (partialSum F η g x (Finset.range n)) : 𝔅) * star (F.field η (g j)) +
            star (F.field η (g j)) * (σ (partialSum F η g x (Finset.range n)) : 𝔅)) := by
          simp only [rem, sub_mul, mul_sub]; abel
    _ = 0 := by rw [h1, h2, sub_self]

omit hη in
-- Product of orbital annihilation (`false`) and creation (`true`) operators along a word.
private noncomputable def orbWord (cut : ℝ → ℝ) (w : List (ℕ × Bool)) : F.lllAlgebra cut :=
  (w.map fun p => if p.2 then star (orb F cut p.1) else orb F cut p.1).prod

omit hη in
-- Cons decomposition of an orbital word.
private lemma orbWord_cons (cut : ℝ → ℝ) (p : ℕ × Bool) (w : List (ℕ × Bool)) :
    orbWord F cut (p :: w) =
      (if p.2 then star (orb F cut p.1) else orb F cut p.1) * orbWord F cut w := by
  simp [orbWord]

omit hη in
-- Concatenation of orbital words multiplies them.
private lemma orbWord_append (cut : ℝ → ℝ) (w₁ w₂ : List (ℕ × Bool)) :
    orbWord F cut (w₁ ++ w₂) = orbWord F cut w₁ * orbWord F cut w₂ := by
  simp [orbWord]

omit hη in
-- The adjoint of an orbital word reverses it and flips each generator flag.
private lemma star_orbWord (cut : ℝ → ℝ) (w : List (ℕ × Bool)) :
    star (orbWord F cut w) = orbWord F cut (w.reverse.map fun p => (p.1, !p.2)) := by
  induction w with
  | nil => simp [orbWord]
  | cons p w ih =>
    rw [orbWord_cons, star_mul, ih, List.reverse_cons, List.map_append, orbWord_append]
    congr 1
    rcases p with ⟨j, _ | _⟩ <;> simp [orbWord]

omit hη in
-- Linear span in `𝔅` of all orbital words.
private noncomputable def orbWordSpan (cut : ℝ → ℝ) : Submodule ℂ 𝔅 :=
  Submodule.span ℂ {A : 𝔅 | ∃ w : List (ℕ × Bool), A = (orbWord F cut w : 𝔅)}

omit hη in
-- Left multiplication by an orbital word preserves the orbital word span.
private lemma orbWord_mul_mem_orbWordSpan (cut : ℝ → ℝ) (w : List (ℕ × Bool)) {B : 𝔅}
    (hB : B ∈ orbWordSpan F cut) : (orbWord F cut w : 𝔅) * B ∈ orbWordSpan F cut := by
  have hle : orbWordSpan F cut ≤
      ({ carrier := {C : 𝔅 | (orbWord F cut w : 𝔅) * C ∈ orbWordSpan F cut}
         add_mem' := fun {a b} ha hb => by
           change (orbWord F cut w : 𝔅) * (a + b) ∈ orbWordSpan F cut
           rw [mul_add]; exact add_mem ha hb
         zero_mem' := by
           change (orbWord F cut w : 𝔅) * 0 ∈ orbWordSpan F cut
           rw [mul_zero]; exact zero_mem _
         smul_mem' := fun c a ha => by
           change (orbWord F cut w : 𝔅) * (c • a) ∈ orbWordSpan F cut
           rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha } :
        Submodule ℂ 𝔅) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w', rfl⟩
    refine Submodule.subset_span ⟨w ++ w', ?_⟩
    rw [orbWord_append]; rfl
  exact hle hB

omit hη in
-- The orbital word span is closed under multiplication.
private lemma mul_mem_orbWordSpan (cut : ℝ → ℝ) {A B : 𝔅} (hA : A ∈ orbWordSpan F cut)
    (hB : B ∈ orbWordSpan F cut) : A * B ∈ orbWordSpan F cut := by
  have hle : orbWordSpan F cut ≤
      ({ carrier := {C : 𝔅 | C * B ∈ orbWordSpan F cut}
         add_mem' := fun {a b} ha hb => by
           change (a + b) * B ∈ orbWordSpan F cut
           rw [add_mul]; exact add_mem ha hb
         zero_mem' := by
           change (0 : 𝔅) * B ∈ orbWordSpan F cut
           rw [zero_mul]; exact zero_mem _
         smul_mem' := fun c a ha => by
           change (c • a) * B ∈ orbWordSpan F cut
           rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha } :
        Submodule ℂ 𝔅) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    exact orbWord_mul_mem_orbWordSpan F cut w hB
  exact hle hA

omit hη in
-- The orbital word span is closed under the adjoint.
private lemma star_mem_orbWordSpan (cut : ℝ → ℝ) {A : 𝔅} (hA : A ∈ orbWordSpan F cut) :
    star A ∈ orbWordSpan F cut := by
  have hle : orbWordSpan F cut ≤
      ({ carrier := {C : 𝔅 | star C ∈ orbWordSpan F cut}
         add_mem' := fun {a b} ha hb => by
           change star (a + b) ∈ orbWordSpan F cut
           rw [star_add]; exact add_mem ha hb
         zero_mem' := by
           change star (0 : 𝔅) ∈ orbWordSpan F cut
           rw [star_zero]; exact zero_mem _
         smul_mem' := fun c a ha => by
           change star (c • a) ∈ orbWordSpan F cut
           rw [star_smul]; exact Submodule.smul_mem _ (star c) ha } :
        Submodule ℂ 𝔅) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    refine Submodule.subset_span ⟨w.reverse.map fun p => (p.1, !p.2), ?_⟩
    change star (orbWord F cut w : 𝔅) = _
    rw [← star_orbWord F cut w]
    rfl
  exact hle hA

omit hη in
-- The orbital word span as a *-subalgebra of `𝔅`.
private noncomputable def orbWordStarSubalgebra (cut : ℝ → ℝ) : StarSubalgebra ℂ 𝔅 where
  carrier := (orbWordSpan F cut : Set 𝔅)
  mul_mem' := mul_mem_orbWordSpan F cut
  add_mem' := add_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], by simp [orbWord]⟩)
  star_mem' := star_mem_orbWordSpan F cut

omit hη in
-- Every polynomial in the orbital fields lies in the span of orbital words.
private lemma orbitalAlgebra_le_orbWordSpan (cut : ℝ → ℝ) {A : 𝔅}
    (hA : A ∈ F.orbitalAlgebra cut) : A ∈ orbWordSpan F cut := by
  have hle : F.orbitalAlgebra cut ≤ orbWordStarSubalgebra F cut := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨[(j, false)], by simp [orbWord, orb]⟩
  exact hle hA

-- `a_x - σ(S_n)` moves past an orbital word whose indices are all `< n` up to a sign.
private lemma rem_anticomm_orbWord {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) (n : ℕ) (w : List (ℕ × Bool))
    (hw : ∀ p ∈ w, p.1 < n) :
    rem F η g σ x n * (σ (orbWord F η w) : 𝔅) =
      (-1 : ℂ) ^ w.length • ((σ (orbWord F η w) : 𝔅) * rem F η g σ x n) := by
  induction w with
  | nil => simp [orbWord]
  | cons p w ih =>
    have hp : p.1 < n := hw p (by simp)
    have hw' : ∀ q ∈ w, q.1 < n := fun q hq => hw q (by simp [hq])
    have hstep : rem F η g σ x n * (σ (if p.2 then star (orb F η p.1) else orb F η p.1) : 𝔅) =
        -((σ (if p.2 then star (orb F η p.1) else orb F η p.1) : 𝔅) * rem F η g σ x n) := by
      rcases p with ⟨j, _ | _⟩
      · rw [if_neg Bool.false_ne_true, hσ.map j (orb F η j) rfl]
        exact rem_anticomm_field F hη hσ x n j
      · rw [if_pos rfl, map_star]
        change rem F η g σ x n * star (σ (orb F η j) : 𝔅) =
          -(star (σ (orb F η j) : 𝔅) * rem F η g σ x n)
        rw [hσ.map j (orb F η j) rfl]
        exact rem_anticomm_star_field F hη hσ x hp
    have hmul : (σ (orbWord F η (p :: w)) : 𝔅) =
        (σ (if p.2 then star (orb F η p.1) else orb F η p.1) : 𝔅) * (σ (orbWord F η w) : 𝔅) := by
      rw [orbWord_cons, map_mul]; rfl
    rw [hmul, ← mul_assoc, hstep, neg_mul, mul_assoc, ih hw', mul_smul_comm, ← neg_smul,
      List.length_cons, pow_succ', neg_one_mul, mul_assoc]

omit hη in
-- Every element of a list of natural numbers is bounded by its `foldr max 0`.
private lemma le_foldr_max (l : List ℕ) {m : ℕ} (hm : m ∈ l) : m ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hm
  | cons hd tl ih =>
    rcases List.mem_cons.mp hm with h | hm'
    · rw [h]
      exact le_max_left hd (tl.foldr max 0)
    · exact (ih hm').trans (le_max_right hd (tl.foldr max 0))

-- Pulling a slot annihilator past an orbital word inside the vacuum expectation.
private lemma vac_pull_orbWord {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) {C : F.lllAlgebra η}
    (hClim : Tendsto (fun n => partialSum F η g x (Finset.range n)) atTop (𝓝 C))
    (w : List (ℕ × Bool)) (Z : 𝔅) :
    F.vac (Z * F.a x * (σ (orbWord F η w) : 𝔅)) =
      F.vac (Z * (σ (C * orbWord F η w) : 𝔅)) := by
  let N : ℕ := (w.map Prod.fst).foldr max 0 + 1
  have hN : ∀ p ∈ w, p.1 < N := fun p hp =>
    Nat.lt_succ_of_le (le_foldr_max (w.map Prod.fst) (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have heq : ∀ n, N ≤ n →
      F.vac (Z * (σ (partialSum F η g x (Finset.range n) * orbWord F η w) : 𝔅)) =
        F.vac (Z * F.a x * (σ (orbWord F η w) : 𝔅)) := by
    intro n hn
    have hrem := rem_anticomm_orbWord F hη hσ x n w (fun p hp => (hN p hp).trans_le hn)
    have h0 : F.vac (Z * rem F η g σ x n * (σ (orbWord F η w) : 𝔅)) = 0 := by
      rw [mul_assoc, hrem, mul_smul_comm, map_smul, ← mul_assoc, vac_mul_rem F hη hσ x n, smul_zero]
    have hsub : Z * rem F η g σ x n * (σ (orbWord F η w) : 𝔅) =
        Z * F.a x * (σ (orbWord F η w) : 𝔅) -
          Z * (σ (partialSum F η g x (Finset.range n) * orbWord F η w) : 𝔅) := by
      change Z * (F.a x - (σ (partialSum F η g x (Finset.range n)) : 𝔅)) *
        (σ (orbWord F η w) : 𝔅) = _
      rw [mul_sub, sub_mul, map_mul σ (partialSum F η g x (Finset.range n)) (orbWord F η w)]
      change _ = Z * F.a x * (σ (orbWord F η w) : 𝔅) -
        Z * ((σ (partialSum F η g x (Finset.range n)) : 𝔅) * (σ (orbWord F η w) : 𝔅))
      rw [mul_assoc Z (σ (partialSum F η g x (Finset.range n)) : 𝔅)]
    rw [hsub, map_sub] at h0
    exact (sub_eq_zero.mp h0).symm
  have ht1 : Tendsto (fun n => F.vac (Z * (σ (partialSum F η g x (Finset.range n) * orbWord F η w) : 𝔅)))
      atTop (𝓝 (F.vac (Z * (σ (C * orbWord F η w) : 𝔅)))) :=
    ((continuous_vac_mul_map F hη hσ Z).tendsto (C * orbWord F η w)).comp
      (hClim.mul_const (orbWord F η w))
  have ht2 : Tendsto (fun n => F.vac (Z * (σ (partialSum F η g x (Finset.range n) * orbWord F η w) : 𝔅)))
      atTop (𝓝 (F.vac (Z * F.a x * (σ (orbWord F η w) : 𝔅)))) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => (heq n hn).symm⟩)
  exact tendsto_nhds_unique ht2 ht1

-- Pulling a slot annihilator past any element of the orbital *-algebra inside `vac`.
private lemma vac_pull_orbital {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) {C : F.lllAlgebra η}
    (hClim : Tendsto (fun n => partialSum F η g x (Finset.range n)) atTop (𝓝 C))
    (Z : 𝔅) {Y : F.lllAlgebra η} (hY : (Y : 𝔅) ∈ F.orbitalAlgebra η) :
    F.vac (Z * F.a x * (σ Y : 𝔅)) = F.vac (Z * (σ (C * Y) : 𝔅)) := by
  let goodMod : Submodule ℂ 𝔅 :=
    { carrier := {A : 𝔅 | ∃ hA : A ∈ F.lllAlgebra η,
        F.vac (Z * F.a x * (σ ⟨A, hA⟩ : 𝔅)) = F.vac (Z * (σ (C * ⟨A, hA⟩) : 𝔅))}
      zero_mem' := ⟨zero_mem _, by
        change F.vac (Z * F.a x * (σ 0 : 𝔅)) = F.vac (Z * (σ (C * 0) : 𝔅))
        simp⟩
      add_mem' := by
        rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
        refine ⟨add_mem ha hb, ?_⟩
        have h1 : (σ ⟨a + b, add_mem ha hb⟩ : 𝔅) = (σ ⟨a, ha⟩ : 𝔅) + (σ ⟨b, hb⟩ : 𝔅) := by
          change (σ ((⟨a, ha⟩ : F.lllAlgebra η) + ⟨b, hb⟩) : 𝔅) = _
          rw [map_add]; rfl
        have h2 : (σ (C * ⟨a + b, add_mem ha hb⟩) : 𝔅) =
            (σ (C * ⟨a, ha⟩) : 𝔅) + (σ (C * ⟨b, hb⟩) : 𝔅) := by
          change (σ (C * ((⟨a, ha⟩ : F.lllAlgebra η) + ⟨b, hb⟩)) : 𝔅) = _
          rw [mul_add, map_add]; rfl
        rw [h1, h2, mul_add, mul_add, map_add, map_add, hfa, hfb]
      smul_mem' := by
        rintro c a ⟨ha, hfa⟩
        refine ⟨(F.lllAlgebra η).smul_mem ha c, ?_⟩
        have h1 : (σ ⟨c • a, (F.lllAlgebra η).smul_mem ha c⟩ : 𝔅) = c • (σ ⟨a, ha⟩ : 𝔅) := by
          change (σ (c • (⟨a, ha⟩ : F.lllAlgebra η)) : 𝔅) = _
          rw [map_smul]; rfl
        have h2 : (σ (C * ⟨c • a, (F.lllAlgebra η).smul_mem ha c⟩) : 𝔅) =
            c • (σ (C * ⟨a, ha⟩) : 𝔅) := by
          change (σ (C * (c • (⟨a, ha⟩ : F.lllAlgebra η))) : 𝔅) = _
          rw [mul_smul_comm, map_smul]; rfl
        rw [h1, h2, mul_smul_comm, mul_smul_comm, map_smul, map_smul, hfa] }
  have hspan : orbWordSpan F η ≤ goodMod := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨(orbWord F η w).2, vac_pull_orbWord F hη hσ x hClim w Z⟩
  obtain ⟨_, hEq⟩ := hspan (orbitalAlgebra_le_orbWordSpan F η hY)
  exact hEq

-- Pulling a single slot annihilator into the image of `σ` inside the vacuum expectation.
private lemma exists_pull_slot {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (x : Slot) :
    ∃ C : F.lllAlgebra η, ∀ (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * F.a x * (σ Y : 𝔅)) = F.vac (Z * (σ (C * Y) : 𝔅)) := by
  obtain ⟨C, hClim⟩ := exists_limit_partialSum F hη hσ x
  refine ⟨C, fun Z Y => ?_⟩
  have hclosed : IsClosed {W : F.lllAlgebra η |
      F.vac (Z * F.a x * (σ W : 𝔅)) = F.vac (Z * (σ (C * W) : 𝔅))} :=
    isClosed_eq (continuous_vac_mul_map F hη hσ (Z * F.a x))
      ((continuous_vac_mul_map F hη hσ Z).comp (continuous_const.mul continuous_id))
  have hsub : {W : F.lllAlgebra η | (W : 𝔅) ∈ F.orbitalAlgebra η} ⊆
      {W : F.lllAlgebra η | F.vac (Z * F.a x * (σ W : 𝔅)) = F.vac (Z * (σ (C * W) : 𝔅))} :=
    fun _ hW => vac_pull_orbital F hη hσ x hClim Z hW
  exact closure_minimal hsub hclosed ((F.dense_orbitalAlgebra hη) Y)

-- Pulling a word of slot annihilators into the image of `σ` inside the vacuum expectation.
private lemma exists_pull_word {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (l : List Slot) :
    ∃ W : F.lllAlgebra η, ∀ (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * annWord F l * (σ Y : 𝔅)) = F.vac (Z * (σ (W * Y) : 𝔅)) := by
  induction l with
  | nil =>
    refine ⟨1, fun Z Y => ?_⟩
    simp [annWord]
  | cons x l ih =>
    obtain ⟨C, hC⟩ := exists_pull_slot F hη hσ x
    obtain ⟨W, hW⟩ := ih
    refine ⟨C * W, fun Z Y => ?_⟩
    have h1 : Z * annWord F (x :: l) * (σ Y : 𝔅) = (Z * F.a x) * annWord F l * (σ Y : 𝔅) := by
      simp [annWord, mul_assoc]
    rw [h1, hW (Z * F.a x) Y, hC Z (W * Y), mul_assoc]

-- Every normal-ordered monomial `W₁* W₂` admits a compression.
private lemma exists_compression_normalWord {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) (l₁ l₂ : List Slot) :
    ∃ O : F.lllAlgebra η, F.IsCompression η σ (star (annWord F l₁) * annWord F l₂) O := by
  obtain ⟨W₁, hW₁⟩ := exists_pull_word F hη hσ l₁
  obtain ⟨W₂, hW₂⟩ := exists_pull_word F hη hσ l₂
  refine ⟨star W₁ * W₂, fun X Y => ?_⟩
  have hrhs : F.vac (star (σ X : 𝔅) * (star (annWord F l₁) * annWord F l₂) * σ Y) =
      F.vac (star (σ X : 𝔅) * star (annWord F l₁) * (σ (W₂ * Y) : 𝔅)) := by
    rw [← mul_assoc (star (σ X : 𝔅)), hW₂]
  have hstar1 : star (star (σ X : 𝔅) * star (annWord F l₁) * (σ (W₂ * Y) : 𝔅)) =
      star (σ (W₂ * Y) : 𝔅) * annWord F l₁ * (σ X : 𝔅) := by
    rw [star_mul, star_mul, star_star, star_star, mul_assoc]
  have hpull1 : F.vac (star (σ (W₂ * Y) : 𝔅) * annWord F l₁ * (σ X : 𝔅)) =
      F.vac ((star (W₂ * Y) * (W₁ * X) : F.lllAlgebra η) : 𝔅) := by
    rw [hW₁]
    have hmap : star (σ (W₂ * Y) : 𝔅) * (σ (W₁ * X) : 𝔅) =
        (σ (star (W₂ * Y) * (W₁ * X)) : 𝔅) := by
      rw [map_mul σ (star (W₂ * Y)) (W₁ * X), map_star σ (W₂ * Y)]
      rfl
    rw [hmap]
    exact IsFieldHom.vac_map F hη hσ (star (W₂ * Y) * (W₁ * X))
  have hstar2 : star ((star (W₂ * Y) * (W₁ * X) : F.lllAlgebra η) : 𝔅) =
      star (X : 𝔅) * ((star W₁ * W₂ : F.lllAlgebra η) : 𝔅) * Y := by
    change star (star ((W₂ : 𝔅) * (Y : 𝔅)) * ((W₁ : 𝔅) * (X : 𝔅))) =
      star (X : 𝔅) * (star (W₁ : 𝔅) * (W₂ : 𝔅)) * (Y : 𝔅)
    rw [star_mul, star_star, star_mul, mul_assoc, mul_assoc, mul_assoc]
  rw [hrhs, ← conj_vac_star F (star (σ X : 𝔅) * star (annWord F l₁) * (σ (W₂ * Y) : 𝔅)),
    hstar1, hpull1, ← map_star_of_nonneg F.vac_one F.vac_nonneg, hstar2]

/-- **Compressions exist** for all observables of the slots. -/
theorem exists_compression {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) {A : 𝔅} (hA : A ∈ F.allSlots) :
    ∃ O : F.lllAlgebra η, F.IsCompression η σ A O := by
  have hspan : normalSpan F ≤ compSubmodule F σ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l₁, l₂, rfl⟩
    exact exists_compression_normalWord F hη hσ l₁ l₂
  have hsub : (StarAlgebra.adjoin ℂ (Set.range F.a) : Set 𝔅) ⊆ (compSubmodule F σ : Set 𝔅) :=
    fun B hB => hspan (adjoin_le_normalSpan F hB)
  exact closure_minimal hsub (isClosed_compSubmodule F hη hσ) hA

end SlotFermions

end LaughlinFQHE.Plane
