/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Compression
public import LaughlinFQHE.Plane.Dynamics
public import LaughlinFQHE.Plane.Invariance
public import LaughlinFQHE.Plane.NumberPhase
public import LaughlinFQHE.Plane.ShiftClose
public import LaughlinFQHE.Defs.Model

/-!
# A phase times a magnetic translation, on `A_LLL`

The endomorphism `σ` of `A_LLL` with `σ(c(ϕ_j)) = c(u W_a ϕ_j)`, `|u| = 1`, is surjective, commutes with the gauge
action, and keeps the values of a translation invariant state on neutral elements. So the compression of a neutral
observable along `σ` and its compression along the identity have the same value in such a state.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- The gauge action on `A_LLL`. -/
noncomputable def gaugeLLL (hη : IsCutoff η) (θ : ℝ) (Z : F.lllAlgebra η) : F.lllAlgebra η :=
  ⟨F.gauge θ Z, F.gauge_mem_lll hη θ Z Z.2⟩

/-- The span of the normally ordered monomials of fields. -/
noncomputable def monomialSpan (η : ℝ → ℝ) : Submodule ℂ 𝔅 := Submodule.span ℂ
  {X | ∃ fs gs : List (ℂ → ℂ), (∀ f ∈ fs, IsLLL f) ∧ (∀ g ∈ gs, IsLLL g) ∧ X = F.monomial η fs gs}

lemma star_field_mul_mem {f : ℂ → ℂ} (hf : IsLLL f) {X : 𝔅} (hX : X ∈ F.monomialSpan η) :
    star (F.field η f) * X ∈ F.monomialSpan η := by
  refine Submodule.span_induction (p := fun X _ => star (F.field η f) * X ∈ F.monomialSpan η) ?_ ?_ ?_ ?_ hX
  · rintro X ⟨fs, gs, hfs, hgs, rfl⟩
    refine Submodule.subset_span ⟨f :: fs, gs, fun g hg => ?_, hgs, ?_⟩
    · rcases List.mem_cons.mp hg with rfl | h
      · exact hf
      · exact hfs g h
    · simp only [monomial, List.map_cons, List.prod_cons, mul_assoc]
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro X Y _ _ h1 h2
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro c X _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c h

include hη in
lemma field_mul_mem {f : ℂ → ℂ} (hf : IsLLL f) {X : 𝔅} (hX : X ∈ F.monomialSpan η) :
    F.field η f * X ∈ F.monomialSpan η := by
  have key : ∀ fs gs : List (ℂ → ℂ), (∀ f ∈ fs, IsLLL f) → (∀ g ∈ gs, IsLLL g) →
      F.field η f * F.monomial η fs gs ∈ F.monomialSpan η := fun fs gs hfs hgs => by
    induction fs with
    | nil =>
      refine Submodule.subset_span ⟨[], f :: gs, by simp, fun g hg => ?_, ?_⟩
      · rcases List.mem_cons.mp hg with rfl | h
        · exact hf
        · exact hgs g h
      · simp only [monomial, List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons]
    | cons f' fs ih =>
      have hf' := hfs f' List.mem_cons_self
      have h1 := ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      have h2 : F.monomial η (f' :: fs) gs = star (F.field η f') * F.monomial η fs gs := by
        simp only [monomial, List.map_cons, List.prod_cons, mul_assoc]
      have h3 : F.field η f * F.monomial η (f' :: fs) gs = braket f f' • F.monomial η fs gs -
          star (F.field η f') * (F.field η f * F.monomial η fs gs) := by
        have h4 := eq_sub_of_add_eq (F.field_car hη hf hf')
        rw [h2, ← mul_assoc, h4, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
      rw [h3]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨fs, gs, fun g hg => hfs g (List.mem_cons_of_mem _ hg), hgs, rfl⟩)) (F.star_field_mul_mem hf' h1)
  refine Submodule.span_induction (p := fun X _ => F.field η f * X ∈ F.monomialSpan η) ?_ ?_ ?_ ?_ hX
  · rintro X ⟨fs, gs, hfs, hgs, rfl⟩
    exact key fs gs hfs hgs
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro X Y _ _ h1 h2
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro c X _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c h

include hη in
/-- The algebra of the orbital fields consists of combinations of normally ordered monomials. -/
lemma orbital_le_monomialSpan {X : 𝔅} (hX : X ∈ F.orbitalAlgebra η) : X ∈ F.monomialSpan η := by
  have h1 : X ∈ Algebra.adjoin ℂ ({A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} ∪
      star {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)}) := by
    rw [← StarAlgebra.adjoin_toSubalgebra]
    exact hX
  have h2 : ∀ Y ∈ F.monomialSpan η, X * Y ∈ F.monomialSpan η := by
    refine Algebra.adjoin_induction (p := fun X _ => ∀ Y ∈ F.monomialSpan η, X * Y ∈ F.monomialSpan η)
      ?_ ?_ ?_ ?_ h1
    · rintro A (⟨j, rfl⟩ | ⟨j, hj⟩) Y hY
      · exact F.field_mul_mem hη (isLLL_fockBargmann j) hY
      · rw [← star_star A, hj]
        exact F.star_field_mul_mem (isLLL_fockBargmann j) hY
    · intro r Y hY
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hY
    · intro A B _ _ h1 h2 Y hY
      rw [add_mul]
      exact Submodule.add_mem _ (h1 Y hY) (h2 Y hY)
    · intro A B _ _ h1 h2 Y hY
      rw [mul_assoc]
      exact h1 _ (h2 Y hY)
  have h3 : (1 : 𝔅) ∈ F.monomialSpan η :=
    Submodule.subset_span ⟨[], [], by simp, by simp, by simp [monomial]⟩
  simpa only [mul_one] using h2 1 h3

section Translation

variable {a u : ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}

/-- Endomorphisms of `A_LLL` are continuous. -/
lemma continuous_endo (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) : Continuous σ :=
  AddMonoidHomClass.continuous_of_bound σ 1 fun X => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le σ X

include hη in
/-- The value of `σ` on every field. -/
lemma coe_translation (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ) {ψ : ℂ → ℂ}
    (hψ : IsLLL ψ) {A : F.lllAlgebra η} (hA : (A : 𝔅) = F.field η ψ) :
    (σ A : 𝔅) = conj u • F.field η (magTrans a ψ) := by
  set c : ℕ → F.lllAlgebra η := fun j => ⟨F.field η (fockBargmann j), F.field_mem (isLLL_fockBargmann j)⟩ with hc
  have h1 : HasSum (fun j => conj (braket (fockBargmann j) ψ) • c j) A := by
    refine (Topology.IsInducing.subtypeVal.hasSum_iff (g := (F.lllAlgebra η).subtype) _ _).mp ?_
    change HasSum (fun j => conj (braket (fockBargmann j) ψ) • F.field η (fockBargmann j)) (A : 𝔅)
    rw [hA]
    exact F.hasSum_field_coeff hη hψ
  have h2 : HasSum (fun j => (σ (conj (braket (fockBargmann j) ψ) • c j) : 𝔅)) (σ A : 𝔅) :=
    (h1.map σ (F.continuous_endo σ)).map (F.lllAlgebra η).subtype continuous_subtype_val
  have h3 := (F.hasSum_field_isometry hη (isLLLIsometry_magTrans a) hψ).const_smul (conj u)
  refine h2.unique (h3.congr_fun fun j => ?_)
  have h4 : (σ (c j) : 𝔅) = conj u • F.field η (magTrans a (fockBargmann j)) := by
    rw [hσ.map j (c j) rfl, F.field_const_mul]
  rw [map_smul]
  change conj (braket (fockBargmann j) ψ) • (σ (c j) : 𝔅) = _
  rw [h4, smul_comm]

include hη in
/-- The values of `σ` and of the gauge action on monomials of fields. -/
lemma exists_monomial_values (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    (fs gs : List (ℂ → ℂ)) (hf : ∀ f ∈ fs, IsLLL f) (hg : ∀ g ∈ gs, IsLLL g) :
    ∃ Z : F.lllAlgebra η, (Z : 𝔅) = F.monomial η fs gs ∧
      (σ Z : 𝔅) = (u ^ fs.length * conj u ^ gs.length) •
        F.monomial η (fs.map (magTrans a)) (gs.map (magTrans a)) := by
  have h1 : ∃ Z : F.lllAlgebra η, (Z : 𝔅) = (fs.map fun f => star (F.field η f)).prod ∧
      (σ Z : 𝔅) = u ^ fs.length • ((fs.map (magTrans a)).map fun f => star (F.field η f)).prod := by
    induction fs with
    | nil => exact ⟨1, by simp, by simp⟩
    | cons f fs ih =>
      obtain ⟨Z, e1, e2⟩ := ih fun g hg => hf g (List.mem_cons_of_mem _ hg)
      have hf' := hf f List.mem_cons_self
      refine ⟨star ⟨F.field η f, F.field_mem hf'⟩ * Z, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, ← e1]
        rfl
      · have e3 := F.coe_translation hη hσ hf' (A := ⟨F.field η f, F.field_mem hf'⟩) rfl
        rw [map_mul, map_star, List.map_cons, List.map_cons, List.prod_cons, List.length_cons]
        change star (σ ⟨F.field η f, F.field_mem hf'⟩ : 𝔅) * (σ Z : 𝔅) = _
        rw [e3, e2, star_smul, Complex.star_def, Complex.conj_conj, smul_mul_smul_comm, pow_succ']
  have h2 : ∃ Z : F.lllAlgebra η, (Z : 𝔅) = (gs.map fun f => F.field η f).prod ∧
      (σ Z : 𝔅) = conj u ^ gs.length • ((gs.map (magTrans a)).map fun f => F.field η f).prod := by
    induction gs with
    | nil => exact ⟨1, by simp, by simp⟩
    | cons f gs ih =>
      obtain ⟨Z, e1, e2⟩ := ih fun g hg' => hg g (List.mem_cons_of_mem _ hg')
      have hf' := hg f List.mem_cons_self
      refine ⟨⟨F.field η f, F.field_mem hf'⟩ * Z, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, ← e1]
        rfl
      · have e3 := F.coe_translation hη hσ hf' (A := ⟨F.field η f, F.field_mem hf'⟩) rfl
        rw [map_mul, List.map_cons, List.map_cons, List.prod_cons, List.length_cons]
        change (σ ⟨F.field η f, F.field_mem hf'⟩ : 𝔅) * (σ Z : 𝔅) = _
        rw [e3, e2, smul_mul_smul_comm, pow_succ']
  obtain ⟨Z₁, e1, e2⟩ := h1
  obtain ⟨Z₂, e3, e4⟩ := h2
  refine ⟨Z₁ * Z₂, ?_, ?_⟩
  · change (Z₁ : 𝔅) * Z₂ = _
    rw [e1, e3]
    rfl
  · rw [map_mul]
    change (σ Z₁ : 𝔅) * (σ Z₂ : 𝔅) = _
    rw [e2, e4, smul_mul_smul_comm]
    rfl

include hη in
/-- The gauge action multiplies monomials of fields by a phase. -/
lemma gauge_monomial (θ : ℝ) (fs gs : List (ℂ → ℂ)) (hf : ∀ f ∈ fs, IsLLL f) (hg : ∀ g ∈ gs, IsLLL g) :
    F.gauge θ (F.monomial η fs gs) = (Complex.exp (θ * Complex.I) ^ fs.length *
      conj (Complex.exp (θ * Complex.I)) ^ gs.length) • F.monomial η fs gs := by
  have e0 : Complex.exp (-(θ : ℂ) * Complex.I) = conj (Complex.exp (θ * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring
  have h1 : F.gauge θ (fs.map fun f => star (F.field η f)).prod =
      Complex.exp (θ * Complex.I) ^ fs.length • (fs.map fun f => star (F.field η f)).prod := by
    induction fs with
    | nil => simp
    | cons f fs ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih fun g hg => hf g (List.mem_cons_of_mem _ hg), map_star,
        F.gauge_field hη (hf f List.mem_cons_self), e0, star_smul, Complex.star_def, Complex.conj_conj,
        smul_mul_smul_comm, List.length_cons, pow_succ']
  have h2 : F.gauge θ (gs.map fun f => F.field η f).prod =
      conj (Complex.exp (θ * Complex.I)) ^ gs.length • (gs.map fun f => F.field η f).prod := by
    induction gs with
    | nil => simp
    | cons f gs ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih fun g hg' => hg g (List.mem_cons_of_mem _ hg'),
        F.gauge_field hη (hg f List.mem_cons_self), e0, smul_mul_smul_comm, List.length_cons, pow_succ']
  unfold monomial
  rw [map_mul, h1, h2, smul_mul_smul_comm]

include hη in
/-- Two continuous linear maps on `A_LLL` that agree on monomials of fields are equal. -/
lemma eq_of_monomials {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℂ E]
    {L₁ L₂ : F.lllAlgebra η → E} (hc₁ : Continuous L₁) (hc₂ : Continuous L₂)
    (ha₁ : ∀ A B, L₁ (A + B) = L₁ A + L₁ B) (ha₂ : ∀ A B, L₂ (A + B) = L₂ A + L₂ B)
    (hs₁ : ∀ (c : ℂ) A, L₁ (c • A) = c • L₁ A) (hs₂ : ∀ (c : ℂ) A, L₂ (c • A) = c • L₂ A)
    (h : ∀ fs gs : List (ℂ → ℂ), (∀ f ∈ fs, IsLLL f) → (∀ g ∈ gs, IsLLL g) →
      ∃ Z : F.lllAlgebra η, (Z : 𝔅) = F.monomial η fs gs ∧ L₁ Z = L₂ Z) (Z : F.lllAlgebra η) :
    L₁ Z = L₂ Z := by
  have h1 : ∀ X ∈ F.monomialSpan η, ∃ Z : F.lllAlgebra η, (Z : 𝔅) = X ∧ L₁ Z = L₂ Z := fun X hX => by
    refine Submodule.span_induction (p := fun X _ => ∃ Z : F.lllAlgebra η, (Z : 𝔅) = X ∧ L₁ Z = L₂ Z)
      ?_ ?_ ?_ ?_ hX
    · rintro X ⟨fs, gs, hfs, hgs, rfl⟩
      exact h fs gs hfs hgs
    · refine ⟨0, rfl, ?_⟩
      have e1 := hs₁ 0 0
      have e2 := hs₂ 0 0
      rw [zero_smul, zero_smul] at e1 e2
      rw [e1, e2]
    · rintro X Y _ _ ⟨A, rfl, e1⟩ ⟨B, rfl, e2⟩
      exact ⟨A + B, rfl, by rw [ha₁, ha₂, e1, e2]⟩
    · rintro c X _ ⟨A, rfl, e1⟩
      exact ⟨c • A, rfl, by rw [hs₁, hs₂, e1]⟩
  have h2 : {Z : F.lllAlgebra η | (Z : 𝔅) ∈ F.orbitalAlgebra η} ⊆ {Z | L₁ Z = L₂ Z} := fun Z hZ => by
    obtain ⟨Z', e1, e2⟩ := h1 Z (F.orbital_le_monomialSpan hη hZ)
    rwa [Subtype.ext e1] at e2
  have h3 := closure_minimal h2 (isClosed_eq hc₁ hc₂)
  exact h3 (F.dense_orbitalAlgebra hη Z)

include hη in
/-- `σ` commutes with the gauge action. -/
lemma translation_gauge (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ) (θ : ℝ)
    (Z : F.lllAlgebra η) : (σ (F.gaugeLLL hη θ Z) : 𝔅) = F.gauge θ (σ Z : 𝔅) := by
  have hG : Continuous (F.gaugeLLL hη θ) :=
    ((F.gaugeCLM θ).continuous.comp continuous_subtype_val).subtype_mk _
  refine F.eq_of_monomials hη (L₁ := fun Z => (σ (F.gaugeLLL hη θ Z) : 𝔅)) (L₂ := fun Z => F.gauge θ (σ Z : 𝔅))
    (continuous_subtype_val.comp ((F.continuous_endo σ).comp hG))
    ((F.gaugeCLM θ).continuous.comp (continuous_subtype_val.comp (F.continuous_endo σ)))
    (fun A B => ?_) (fun A B => ?_) (fun c A => ?_) (fun c A => ?_) (fun fs gs hf hg => ?_) Z
  · have h1 : F.gaugeLLL hη θ (A + B) = F.gaugeLLL hη θ A + F.gaugeLLL hη θ B :=
      Subtype.ext (map_add (F.gauge θ) (A : 𝔅) B)
    change (σ (F.gaugeLLL hη θ (A + B)) : 𝔅) = _
    rw [h1, map_add]
    rfl
  · rw [map_add]
    exact map_add (F.gauge θ) (σ A : 𝔅) (σ B)
  · have h1 : F.gaugeLLL hη θ (c • A) = c • F.gaugeLLL hη θ A := Subtype.ext (map_smul (F.gauge θ) c (A : 𝔅))
    change (σ (F.gaugeLLL hη θ (c • A)) : 𝔅) = _
    rw [h1, map_smul]
    rfl
  · rw [map_smul]
    exact map_smul (F.gauge θ) c (σ A : 𝔅)
  · obtain ⟨Z, e1, e2⟩ := F.exists_monomial_values hη hσ fs gs hf hg
    refine ⟨Z, e1, ?_⟩
    have h1 : F.gaugeLLL hη θ Z = (Complex.exp (θ * Complex.I) ^ fs.length *
        conj (Complex.exp (θ * Complex.I)) ^ gs.length) • Z := by
      refine Subtype.ext ?_
      change F.gauge θ (Z : 𝔅) = _ • (Z : 𝔅)
      rw [e1]
      exact F.gauge_monomial hη θ fs gs hf hg
    have hm : ∀ l : List (ℂ → ℂ), (∀ f ∈ l, IsLLL f) → ∀ f ∈ l.map (magTrans a), IsLLL f := fun l hl f hf => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact isLLL_magTrans (hl g hg) a
    change (σ (F.gaugeLLL hη θ Z) : 𝔅) = F.gauge θ (σ Z : 𝔅)
    rw [h1, map_smul]
    change _ • (σ Z : 𝔅) = _
    rw [e2, map_smul, F.gauge_monomial hη θ _ _ (hm fs hf) (hm gs hg), List.length_map, List.length_map,
      smul_comm]

include hη in
/-- A translation invariant state has the same value on `Z` and `σ(Z)`, for neutral `Z`. -/
lemma state_translation (hu : ‖u‖ = 1) (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    {ω₀ : F.lllAlgebra η →L[ℂ] ℂ} (htransl : ∀ a : ℂ, F.IsInvariant η ω₀ (magTrans a)) {Z : F.lllAlgebra η}
    (hZ : F.IsNeutral (Z : 𝔅)) : ω₀ (σ Z) = ω₀ Z := by
  set θ := Complex.arg u with hθ
  have hexp : Complex.exp (θ * Complex.I) = u := by
    have h1 := Complex.norm_mul_exp_arg_mul_I u
    rwa [hu, Complex.ofReal_one, one_mul] at h1
  have hG : Continuous (F.gaugeLLL hη θ) :=
    ((F.gaugeCLM θ).continuous.comp continuous_subtype_val).subtype_mk _
  have key := F.eq_of_monomials hη (L₁ := fun Z => ω₀ (σ Z)) (L₂ := fun Z => ω₀ (F.gaugeLLL hη θ Z))
    (ω₀.continuous.comp (F.continuous_endo σ)) (ω₀.continuous.comp hG)
    (fun A B => by simp only [map_add]) (fun A B => by
      have h1 : F.gaugeLLL hη θ (A + B) = F.gaugeLLL hη θ A + F.gaugeLLL hη θ B :=
        Subtype.ext (map_add (F.gauge θ) (A : 𝔅) B)
      simp only [h1, map_add])
    (fun c A => by simp only [map_smul]) (fun c A => by
      have h1 : F.gaugeLLL hη θ (c • A) = c • F.gaugeLLL hη θ A :=
        Subtype.ext (map_smul (F.gauge θ) c (A : 𝔅))
      simp only [h1, map_smul]) (fun fs gs hf hg => ?_) Z
  · have h1 : F.gaugeLLL hη θ Z = Z := Subtype.ext (hZ θ)
    simp only [h1] at key
    exact key
  · obtain ⟨Z, e1, e2⟩ := F.exists_monomial_values hη hσ fs gs hf hg
    have hm : ∀ l : List (ℂ → ℂ), (∀ f ∈ l, IsLLL f) → ∀ f ∈ l.map (magTrans a), IsLLL f := fun l hl f hf => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact isLLL_magTrans (hl g hg) a
    obtain ⟨Z', e3, -⟩ := F.exists_monomial_values hη hσ _ _ (hm fs hf) (hm gs hg)
    refine ⟨Z, e1, ?_⟩
    have h1 : F.gaugeLLL hη θ Z = (u ^ fs.length * conj u ^ gs.length) • Z := by
      refine Subtype.ext ?_
      change F.gauge θ (Z : 𝔅) = _ • (Z : 𝔅)
      rw [e1, F.gauge_monomial hη θ fs gs hf hg, hexp]
    have h2 : σ Z = (u ^ fs.length * conj u ^ gs.length) • Z' := by
      refine Subtype.ext ?_
      change (σ Z : 𝔅) = _ • (Z' : 𝔅)
      rw [e2, e3]
    change ω₀ (σ Z) = ω₀ (F.gaugeLLL hη θ Z)
    rw [h1, h2, map_smul, map_smul, htransl a fs gs hf hg Z' Z e3 e1]

/-- The magnetic translations by `a` and `-a` are inverse to each other. -/
lemma magTrans_magTrans_neg (a : ℂ) (ψ : ℂ → ℂ) : magTrans a (magTrans (-a) ψ) = ψ := by
  funext z
  simp only [magTrans, map_neg, map_sub, sub_neg_eq_add, sub_add_cancel]
  rw [← mul_assoc, ← Complex.exp_add]
  have hzero : (z * conj a - conj z * a) / 4 +
      ((z - a) * -conj a - (conj z - conj a) * -a) / 4 = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]

include hη in
/-- `σ` is surjective. -/
lemma surjective_translation (hu : ‖u‖ = 1)
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ) : Function.Surjective σ := by
  have hiso : ∀ X, ‖σ X‖ = ‖X‖ := fun X => by
    refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le σ X) ?_
    have hcomp : F.IsCompression η σ (σ X : 𝔅) X := fun Y Z => by
      have h1 : star (σ Y : 𝔅) * (σ X : 𝔅) * (σ Z : 𝔅) = (σ (star Y * X * Z) : 𝔅) := by
        rw [map_mul, map_mul, map_star]
        rfl
      rw [h1, IsFieldHom.vac_map F hη hσ]
      rfl
    exact IsCompression.norm_le F hη hσ hcomp
  have hcl : IsClosed (Set.range σ) := (AddMonoidHomClass.isometry_of_norm σ hiso).isClosedEmbedding.isClosed_range
  have hu' : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  have h1 : F.orbitalAlgebra η ≤ (σ.range).map (F.lllAlgebra η).subtype := by
    refine StarAlgebra.adjoin_le ?_
    rintro A ⟨j, rfl⟩
    have hL : IsLLL (magTrans (-a) (fockBargmann j)) := isLLL_magTrans (isLLL_fockBargmann j) (-a)
    refine ⟨σ (u • ⟨F.field η (magTrans (-a) (fockBargmann j)), F.field_mem hL⟩), ⟨_, rfl⟩, ?_⟩
    change (σ (u • ⟨F.field η (magTrans (-a) (fockBargmann j)), F.field_mem hL⟩) : 𝔅) = _
    rw [map_smul]
    change u • (σ ⟨F.field η (magTrans (-a) (fockBargmann j)), F.field_mem hL⟩ : 𝔅) = _
    rw [F.coe_translation hη hσ hL rfl, magTrans_magTrans_neg, smul_smul, hu', one_smul]
  have h2 : {Z : F.lllAlgebra η | (Z : 𝔅) ∈ F.orbitalAlgebra η} ⊆ Set.range σ := fun Z hZ => by
    obtain ⟨Y, ⟨X, hX⟩, hY⟩ := h1 hZ
    exact ⟨X, hX.trans (Subtype.ext hY)⟩
  exact fun Z => closure_minimal h2 hcl (F.dense_orbitalAlgebra hη Z)

end Translation

include hη in
/-- The compression of a neutral observable to `A_LLL` is neutral. -/
lemma neutral_compression {A : 𝔅} (hA : A ∈ F.allSlots) (hn : F.IsNeutral A) {O : F.lllAlgebra η}
    (hO : F.IsCompression η (StarAlgHom.id ℂ _) A O) : F.IsNeutral (O : 𝔅) := fun θ => by
  have hgg : ∀ X ∈ F.lllAlgebra η, F.gauge θ ((F.gauge θ).symm X) = X := fun X _ =>
    (F.gauge θ).apply_symm_apply X
  have h0 : ∀ X : F.lllAlgebra η, ∃ X' : F.lllAlgebra η, F.gauge θ (X' : 𝔅) = X := fun X => by
    have h1 : F.gaugeLLL hη θ (F.gaugeLLL hη (-θ) X) = X := by
      refine F.eq_of_monomials hη (L₁ := fun X => F.gaugeLLL hη θ (F.gaugeLLL hη (-θ) X)) (L₂ := fun X => X)
        ?_ continuous_id (fun A B => ?_) (fun _ _ => rfl) (fun c A => ?_) (fun _ _ => rfl) (fun fs gs hf hg => ?_) X
      · exact ((F.gaugeCLM θ).continuous.comp (continuous_subtype_val.comp
          (((F.gaugeCLM (-θ)).continuous.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
      · refine Subtype.ext ?_
        change F.gauge θ (F.gauge (-θ) ((A : 𝔅) + B)) = F.gauge θ (F.gauge (-θ) A) + F.gauge θ (F.gauge (-θ) B)
        rw [map_add, map_add]
      · refine Subtype.ext ?_
        change F.gauge θ (F.gauge (-θ) (c • (A : 𝔅))) = c • F.gauge θ (F.gauge (-θ) A)
        rw [map_smul, map_smul]
      · have hm : F.monomial η fs gs ∈ F.lllAlgebra η := by
          refine mul_mem (list_prod_mem fun x hx => ?_) (list_prod_mem fun x hx => ?_)
          · obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hx
            exact star_mem (F.field_mem (hf f hf'))
          · obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hx
            exact F.field_mem (hg f hf')
        refine ⟨⟨_, hm⟩, rfl, Subtype.ext ?_⟩
        change F.gauge θ (F.gauge (-θ) (F.monomial η fs gs)) = F.monomial η fs gs
        have e1 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = conj (Complex.exp (θ * Complex.I)) := by
          rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          congr 1
          push_cast
          ring
        have e2 : Complex.exp (θ * Complex.I) * conj (Complex.exp (θ * Complex.I)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow,
            Complex.ofReal_one]
        rw [F.gauge_monomial hη (-θ) fs gs hf hg, map_smul, F.gauge_monomial hη θ fs gs hf hg, smul_smul, e1,
          Complex.conj_conj]
        have e3 : conj (Complex.exp (θ * Complex.I)) ^ fs.length * Complex.exp (θ * Complex.I) ^ gs.length *
            (Complex.exp (θ * Complex.I) ^ fs.length * conj (Complex.exp (θ * Complex.I)) ^ gs.length) =
            (Complex.exp (θ * Complex.I) * conj (Complex.exp (θ * Complex.I))) ^ fs.length *
              (Complex.exp (θ * Complex.I) * conj (Complex.exp (θ * Complex.I))) ^ gs.length := by
          rw [mul_pow, mul_pow]
          ring
        rw [e3, e2, one_pow, one_pow, one_mul, one_smul]
    exact ⟨F.gaugeLLL hη (-θ) X, congrArg Subtype.val h1⟩
  have hsl := F.lllAlgebra_le_allSlots hη
  have h1 : F.IsCompression η (StarAlgHom.id ℂ _) A (F.gaugeLLL hη θ O) := fun X Y => by
    obtain ⟨X', hX'⟩ := h0 X
    obtain ⟨Y', hY'⟩ := h0 Y
    have h2 := hO X' Y'
    have e1 : star (X : 𝔅) * F.gauge θ O * Y = F.gauge θ (star (X' : 𝔅) * O * Y') := by
      rw [map_mul, map_mul, map_star, hX', hY']
    have e2 : star (X : 𝔅) * A * Y = F.gauge θ (star (X' : 𝔅) * A * Y') := by
      rw [map_mul, map_mul, map_star, hX', hY', hn θ]
    change F.vac (star (X : 𝔅) * F.gauge θ O * Y) = F.vac (star (X : 𝔅) * A * Y)
    rw [e1, e2, F.vac_gauge θ (mul_mem (mul_mem (star_mem (hsl X'.2)) (hsl O.2)) (hsl Y'.2)),
      F.vac_gauge θ (mul_mem (mul_mem (star_mem (hsl X'.2)) hA) (hsl Y'.2))]
    exact h2
  exact congrArg Subtype.val (IsCompression.unique F hη h1 hO)

include hη in
/-- **The compression along a translation in a translation invariant state.** -/
theorem state_compression_translation {ω₀ : F.lllAlgebra η →L[ℂ] ℂ}
    (htransl : ∀ a : ℂ, F.IsInvariant η ω₀ (magTrans a)) {x : ℂ} (hx : x ≠ 0)
    {σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ₂ : F.IsFieldHom η (transOrbital x) σ₂) {A : 𝔅}
    (hA : A ∈ F.allSlots) (hn : F.IsNeutral A) {O₀ O₂ : F.lllAlgebra η}
    (hO₀ : F.IsCompression η (StarAlgHom.id ℂ _) A O₀) (hO₂ : F.IsCompression η σ₂ A O₂) :
    ω₀ O₂ = ω₀ O₀ := by
  have hu : ‖x / (‖x‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hx)]
  have hσ' : F.IsFieldHom η (fun j z => x / (‖x‖ : ℂ) *
      magTrans (x / ((‖x‖ ^ 2 : ℝ) : ℂ)) (fockBargmann j) z) σ₂ := hσ₂
  have hsurj := F.surjective_translation hη hu hσ'
  have h1 : σ₂ O₂ = O₀ := by
    refine IsCompression.unique F hη (fun X' Y' => ?_) hO₀
    obtain ⟨X, rfl⟩ := hsurj X'
    obtain ⟨Y, rfl⟩ := hsurj Y'
    have h1 : star (σ₂ X : 𝔅) * (σ₂ O₂ : 𝔅) * (σ₂ Y : 𝔅) = (σ₂ (star X * O₂ * Y) : 𝔅) := by
      rw [map_mul, map_mul, map_star]
      rfl
    rw [h1, IsFieldHom.vac_map F hη hσ₂]
    exact hO₂ X Y
  have hinj : Function.Injective σ₂ := fun X Y hXY => by
    have hcomp : ∀ X : F.lllAlgebra η, F.IsCompression η σ₂ (σ₂ X : 𝔅) X := fun X Y Z => by
      have h1 : star (σ₂ Y : 𝔅) * (σ₂ X : 𝔅) * (σ₂ Z : 𝔅) = (σ₂ (star Y * X * Z) : 𝔅) := by
        rw [map_mul, map_mul, map_star]
        rfl
      rw [h1, IsFieldHom.vac_map F hη hσ₂]
      rfl
    have h2 := hcomp Y
    rw [← hXY] at h2
    exact IsCompression.unique F hη (hcomp X) h2
  have h2 : F.IsNeutral (O₂ : 𝔅) := fun θ => by
    have h3 : σ₂ (F.gaugeLLL hη θ O₂) = σ₂ O₂ := by
      refine Subtype.ext ?_
      rw [F.translation_gauge hη hσ' θ O₂, h1]
      exact F.neutral_compression hη hA hn hO₀ θ
    exact congrArg Subtype.val (hinj h3)
  rw [← h1]
  exact (F.state_translation hη hu hσ' htransl h2).symm

end SlotFermions

end LaughlinFQHE.Plane
