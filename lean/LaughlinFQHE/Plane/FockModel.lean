/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-! # The Fock space over the slots realizes `SlotFermions`; every state has a GNS representation -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped ComplexConjugate InnerProductSpace ENNReal symmDiff

/-! ## 1. Weighted permutation operators on `ℓ²(κ)` -/

section Weighted

variable {κ : Type}

/-- The exponent `2` of `ℓ²` is positive. -/
private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

/-- `‖w(k) f(e k)‖² ≤ ‖f(e k)‖²` for a weight with `|w| ≤ 1`. -/
private lemma weighted_le (e : κ ≃ κ) {w : κ → ℂ} (hw : ∀ k, ‖w k‖ ≤ 1) (f : κ → ℂ) (k : κ) :
    ‖w k * f (e k)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f (e k)‖ ^ (2 : ℝ≥0∞).toReal := by
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ two_toReal_pos.le
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw k)

/-- The squares `‖f(e k)‖²` are summable for `f ∈ ℓ²`. -/
private lemma summable_perm (e : κ ≃ κ) (f : lp (fun _ : κ => ℂ) 2) :
    Summable fun k => ‖f (e k)‖ ^ (2 : ℝ≥0∞).toReal :=
  e.summable_iff.2 ((lp.memℓp f).summable two_toReal_pos)

/-- The squares `‖w(k) f(e k)‖²` are summable for `f ∈ ℓ²`. -/
private lemma summable_weighted (e : κ ≃ κ) {w : κ → ℂ} (hw : ∀ k, ‖w k‖ ≤ 1)
    (f : lp (fun _ : κ => ℂ) 2) :
    Summable fun k => ‖w k * f (e k)‖ ^ (2 : ℝ≥0∞).toReal :=
  Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (weighted_le e hw f) (summable_perm e f)

/-- The operator `(W f)(k) = w(k) f(e k)` on `ℓ²(κ)`, `e` a permutation and `|w| ≤ 1`. -/
private noncomputable def weightedPerm (e : κ ≃ κ) (w : κ → ℂ) (hw : ∀ k, ‖w k‖ ≤ 1) :
    lp (fun _ : κ => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun k => w k * f (e k), memℓp_gen (summable_weighted e hw f)⟩
      map_add' := fun f g => by
        ext k
        exact mul_add (w k) (f (e k)) (g (e k))
      map_smul' := fun c f => by
        ext k
        exact mul_left_comm (w k) c (f (e k)) }
    1 fun f => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le two_toReal_pos (norm_nonneg f) ?_
      rw [lp.norm_rpow_eq_tsum two_toReal_pos f,
        ← e.tsum_eq fun k => ‖f k‖ ^ (2 : ℝ≥0∞).toReal]
      exact (summable_weighted e hw f).tsum_le_tsum (weighted_le e hw f) (summable_perm e f)

/-- The defining formula of `weightedPerm`. -/
private lemma weightedPerm_apply (e : κ ≃ κ) (w : κ → ℂ) (hw : ∀ k, ‖w k‖ ≤ 1)
    (f : lp (fun _ : κ => ℂ) 2) (k : κ) : weightedPerm e w hw f k = w k * f (e k) := rfl

/-- The adjoint of a weighted permutation is the weighted inverse permutation. -/
private lemma star_weightedPerm (e : κ ≃ κ) (w : κ → ℂ) (hw : ∀ k, ‖w k‖ ≤ 1) :
    star (weightedPerm e w hw) = weightedPerm e.symm (fun k => conj (w (e.symm k)))
      (fun k => by simpa using hw (e.symm k)) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← e.tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [weightedPerm_apply, RCLike.inner_apply, e.symm_apply_apply, map_mul,
    Complex.conj_conj]
  ring

end Weighted

/-! ## 2. The fermion modes on `ℓ²(Finset ι)` -/

section Modes

variable {ι : Type} [DecidableEq ι]

/-- The permutation `S ↦ S ∆ {x}` of the finite sets. -/
private def toggle (x : ι) : Finset ι ≃ Finset ι :=
  Function.Involutive.toPerm (fun S => S ∆ {x}) fun S => symmDiff_symmDiff_cancel_right {x} S

/-- The defining formula of `toggle`. -/
private lemma toggle_apply (x : ι) (S : Finset ι) : toggle x S = S ∆ {x} := rfl

/-- `toggle x` is its own inverse. -/
private lemma toggle_symm_apply (x : ι) (S : Finset ι) : (toggle x).symm S = S ∆ {x} := rfl

/-- `x ∈ S ∆ {x}` if and only if `x ∉ S`. -/
private lemma mem_toggle_self (x : ι) (S : Finset ι) : x ∈ S ∆ {x} ↔ x ∉ S := by
  simp [Finset.mem_symmDiff]

/-- `y ∈ S ∆ {x}` if and only if `y ∈ S`, for `y ≠ x`. -/
private lemma mem_toggle_of_ne {x y : ι} (h : y ≠ x) (S : Finset ι) : y ∈ S ∆ {x} ↔ y ∈ S := by
  simp [Finset.mem_symmDiff, h]

open Classical in
/-- The sign `-1` if `z` comes before `x` in a fixed well-order of the modes, else `1`. -/
private noncomputable def ordSign (z x : ι) : ℂ := if WellOrderingRel z x then -1 else 1

/-- The Jordan-Wigner sign `(-1)^{#{z ∈ S : z before x}}`. -/
private noncomputable def jwSign (x : ι) (S : Finset ι) : ℂ := ∏ z ∈ S, ordSign z x

omit [DecidableEq ι] in
/-- `ordSign` is `1` or `-1`. -/
private lemma ordSign_cases (z x : ι) : ordSign z x = 1 ∨ ordSign z x = -1 := by
  unfold ordSign
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- No mode comes before itself. -/
private lemma ordSign_self (x : ι) : ordSign x x = 1 := ite_eq_right (irrefl x)

omit [DecidableEq ι] in
/-- For two different modes exactly one comes before the other. -/
private lemma ordSign_add_swap {x y : ι} (h : x ≠ y) : ordSign x y + ordSign y x = 0 := by
  unfold ordSign
  rcases trichotomous_of WellOrderingRel x y with hxy | hxy | hxy
  · rw [ite_eq_left hxy, ite_eq_right (asymm hxy)]
    ring
  · exact absurd hxy h
  · rw [ite_eq_right (asymm hxy), ite_eq_left hxy]
    ring

omit [DecidableEq ι] in
/-- `jwSign` is `1` or `-1`. -/
private lemma jwSign_cases (x : ι) (S : Finset ι) : jwSign x S = 1 ∨ jwSign x S = -1 := by
  classical
  unfold jwSign
  induction S using Finset.induction_on with
  | empty => simp
  | insert z S hz ih =>
    rw [Finset.prod_insert hz]
    rcases ih with h | h <;> rcases ordSign_cases z x with h' | h' <;> simp [h, h']

/-- The change of the Jordan-Wigner sign under `S ↦ S ∆ {y}`. -/
private lemma jwSign_toggle (x y : ι) (S : Finset ι) :
    jwSign x (S ∆ {y}) = jwSign x S * ordSign y x := by
  by_cases hy : y ∈ S
  · have h : S ∆ {y} = S.erase y := by
      ext z
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hz : z = y
      · simp [hz, hy]
      · simp [hz]
    rw [h, jwSign, jwSign, ← Finset.prod_erase_mul S _ hy, mul_assoc]
    rcases ordSign_cases y x with h' | h' <;> simp [h']
  · have h : S ∆ {y} = insert y S := by
      ext z
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hz : z = y
      · simp [hz, hy]
      · simp [hz]
    rw [h, jwSign, jwSign, Finset.prod_insert hy, mul_comm]

omit [DecidableEq ι] in
/-- The square of the Jordan-Wigner sign is `1`. -/
private lemma jwSign_mul_self (x : ι) (S : Finset ι) : jwSign x S * jwSign x S = 1 := by
  rcases jwSign_cases x S with h | h <;> simp [h]

/-- The annihilation operator of the mode `x`: `a_x e_S = ± e_{S \ x}` if `x ∈ S`, else `0`. -/
private noncomputable def annihilator (x : ι) :
    lp (fun _ : Finset ι => ℂ) 2 →L[ℂ] lp (fun _ : Finset ι => ℂ) 2 :=
  weightedPerm (toggle x) (fun S => if x ∈ S then 0 else jwSign x S) fun S => by
    split_ifs
    · simp
    · rcases jwSign_cases x S with h | h <;> simp [h]

/-- The formula of `a_x` on functions. -/
private lemma annihilator_apply (x : ι) (f : lp (fun _ : Finset ι => ℂ) 2) (S : Finset ι) :
    annihilator x f S = (if x ∈ S then 0 else jwSign x S) * f (S ∆ {x}) := rfl

/-- The formula of `a_x*` on functions. -/
private lemma star_annihilator_apply (x : ι) (f : lp (fun _ : Finset ι => ℂ) 2) (S : Finset ι) :
    star (annihilator x) f S = (if x ∈ S then jwSign x S else 0) * f (S ∆ {x}) := by
  rw [annihilator, star_weightedPerm, weightedPerm_apply, toggle_symm_apply]
  congr 1
  simp only [mem_toggle_self, jwSign_toggle, ordSign_self, mul_one]
  by_cases hx : x ∈ S
  · rcases jwSign_cases x S with h | h <;> simp [hx, h]
  · simp [hx]

/-- `a_x a_y + a_y a_x = 0`. -/
private lemma annihilator_anti (x y : ι) :
    annihilator x * annihilator y + annihilator y * annihilator x = 0 := by
  ext f S
  change annihilator x (annihilator y f) S + annihilator y (annihilator x f) S = 0
  simp only [annihilator_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ S <;> simp [mem_toggle_self, hx]
  · rw [symmDiff_right_comm S {y} {x}]
    simp only [mem_toggle_of_ne hxy, mem_toggle_of_ne (Ne.symm hxy), jwSign_toggle]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ite_true, ite_false,
      zero_mul, mul_zero, add_zero]
    linear_combination (jwSign x S * jwSign y S * f (S ∆ {x} ∆ {y})) * ordSign_add_swap hxy

/-- `a_x a_y* + a_y* a_x = δ_{xy}`. -/
private lemma annihilator_car (x y : ι) :
    annihilator x * star (annihilator y) + star (annihilator y) * annihilator x =
      if x = y then 1 else 0 := by
  ext f S
  change annihilator x (star (annihilator y) f) S + star (annihilator y) (annihilator x f) S = _
  simp only [annihilator_apply, star_annihilator_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, symmDiff_symmDiff_cancel_right]
    change _ = f S
    by_cases hx : x ∈ S <;> simp only [mem_toggle_self, jwSign_toggle, ordSign_self, hx, ite_true,
      ite_false, not_true, not_false_iff, zero_mul, zero_add, add_zero, mul_one]
    all_goals linear_combination f S * jwSign_mul_self x S
  · rw [ite_eq_right hxy, symmDiff_right_comm S {y} {x}]
    change _ = (0 : ℂ)
    simp only [mem_toggle_of_ne hxy, mem_toggle_of_ne (Ne.symm hxy), jwSign_toggle]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ite_true, ite_false,
      zero_mul, mul_zero, add_zero]
    linear_combination (jwSign x S * jwSign y S * f (S ∆ {x} ∆ {y})) * ordSign_add_swap hxy

/-- The vacuum vector `e_∅`. -/
private noncomputable def vacuum : lp (fun _ : Finset ι => ℂ) 2 := lp.single 2 ∅ (1 : ℂ)

/-- `e_∅` is a unit vector. -/
private lemma norm_vacuum : ‖(vacuum : lp (fun _ : Finset ι => ℂ) 2)‖ = 1 := by
  rw [vacuum, lp.norm_single (by norm_num), norm_one]

/-- `a_x e_∅ = 0`. -/
private lemma annihilator_vacuum (x : ι) : annihilator x vacuum = 0 := by
  ext S
  rw [annihilator_apply]
  change _ = (0 : ℂ)
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx, zero_mul]
  · have h : S ∆ {x} ≠ ∅ := fun h => by
      have := (mem_toggle_self x S).2 hx
      simp [h] at this
    rw [vacuum, lp.single_apply_ne (E := fun _ : Finset ι => ℂ) 2 ∅ (1 : ℂ) h, mul_zero]

/-- The operator `e^{iθN}`, `N` the particle number. -/
private noncomputable def numberPhase (θ : ℝ) :
    lp (fun _ : Finset ι => ℂ) 2 →L[ℂ] lp (fun _ : Finset ι => ℂ) 2 :=
  weightedPerm (Equiv.refl _) (fun S => Complex.exp (((S.card * θ : ℝ) : ℂ) * Complex.I))
    fun _ => (Complex.norm_exp_ofReal_mul_I _).le

omit [DecidableEq ι] in
/-- The formula of `e^{iθN}` on functions. -/
private lemma numberPhase_apply (θ : ℝ) (f : lp (fun _ : Finset ι => ℂ) 2) (S : Finset ι) :
    numberPhase θ f S = Complex.exp (((S.card * θ : ℝ) : ℂ) * Complex.I) * f S := rfl

omit [DecidableEq ι] in
/-- The adjoint of `e^{iθN}` is `e^{-iθN}`. -/
private lemma star_numberPhase (θ : ℝ) :
    star (numberPhase θ : lp (fun _ : Finset ι => ℂ) 2 →L[ℂ] _) = numberPhase (-θ) := by
  ext f S
  rw [numberPhase, star_weightedPerm, weightedPerm_apply, numberPhase_apply, ← Complex.exp_conj]
  simp

omit [DecidableEq ι] in
/-- `e^{iθN} e^{-iθN} = 1`. -/
private lemma numberPhase_mul_neg (θ : ℝ) :
    (numberPhase θ : lp (fun _ : Finset ι => ℂ) 2 →L[ℂ] _) * numberPhase (-θ) = 1 := by
  ext f S
  change numberPhase θ (numberPhase (-θ) f) S = f S
  rw [numberPhase_apply, numberPhase_apply, ← mul_assoc, ← Complex.exp_add]
  simp

omit [DecidableEq ι] in
/-- `e^{iθN}` is unitary. -/
private lemma numberPhase_mem_unitary (θ : ℝ) :
    (numberPhase θ : lp (fun _ : Finset ι => ℂ) 2 →L[ℂ] _) ∈ unitary _ := by
  rw [Unitary.mem_iff, star_numberPhase]
  exact ⟨by simpa using numberPhase_mul_neg (ι := ι) (-θ), numberPhase_mul_neg θ⟩

/-- `e^{iθN} a_x e^{-iθN} = e^{-iθ} a_x`. -/
private lemma numberPhase_conj_annihilator (θ : ℝ) (x : ι) :
    numberPhase θ * annihilator x * star (numberPhase θ) =
      Complex.exp (-(θ : ℂ) * Complex.I) • annihilator x := by
  rw [star_numberPhase]
  ext f S
  change numberPhase θ (annihilator x (numberPhase (-θ) f)) S =
    Complex.exp (-(θ : ℂ) * Complex.I) * annihilator x f S
  simp only [numberPhase_apply, annihilator_apply]
  by_cases hx : x ∈ S
  · simp [hx]
  · have hcard : (S ∆ {x}).card = S.card + 1 := by
      have h : S ∆ {x} = insert x S := by
        ext z
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hz : z = x
        · simp [hz, hx]
        · simp [hz]
      rw [h, Finset.card_insert_of_notMem hx]
    have hexp : Complex.exp (((S.card * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((S ∆ {x}).card * -θ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, hcard]
      congr 1
      push_cast
      ring
    rw [ite_eq_right hx, ← hexp]
    ring

end Modes

/-! ## 3. The two existence theorems -/

/-- `⟨v, A* A v⟩ = ‖A v‖²` is real and nonnegative. -/
private lemma inner_star_mul_self {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) (A : H →L[ℂ] H) :
    ⟪v, (star A * A) v⟫_ℂ = ((‖A v‖ ^ 2 : ℝ) : ℂ) := by
  change ⟪v, star A (A v)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- There is a C*-algebra with fermion modes on the slots, vacuum state and gauge automorphisms: the
bounded operators on the Fock space `ℓ²(Finset Λ_∞)`. -/
theorem exists_slotFermions : ∃ (𝔅 : Type) (_ : CStarAlgebra 𝔅), Nonempty (SlotFermions 𝔅) := by
  refine ⟨lp (fun _ : Finset Slot => ℂ) 2 →L[ℂ] lp (fun _ : Finset Slot => ℂ) 2,
    inferInstance, ⟨?_⟩⟩
  exact
    { a := annihilator
      anti := annihilator_anti
      car := annihilator_car
      vac := (innerSL ℂ vacuum).comp (ContinuousLinearMap.apply ℂ _ vacuum)
      vac_one := by
        change ⟪(vacuum : lp (fun _ : Finset Slot => ℂ) 2), vacuum⟫_ℂ = 1
        rw [inner_self_eq_norm_sq_to_K, norm_vacuum]
        simp
      vac_nonneg := fun A => by
        change 0 ≤ (⟪vacuum, (star A * A) vacuum⟫_ℂ).re ∧ (⟪vacuum, (star A * A) vacuum⟫_ℂ).im = 0
        rw [inner_star_mul_self]
        exact ⟨by rw [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩
      vac_annihilate := fun A x => by
        change ⟪vacuum, A (annihilator x vacuum)⟫_ℂ = 0
        rw [annihilator_vacuum, map_zero, inner_zero_right]
      gauge := fun θ => Unitary.conjStarAlgAut ℂ _ ⟨numberPhase θ, numberPhase_mem_unitary θ⟩
      gauge_apply := numberPhase_conj_annihilator }

open scoped ComplexOrder in
/-- Every state of a unital C*-algebra has a GNS representation. -/
theorem exists_gnsData {𝔄 : Type} [CStarAlgebra 𝔄] (ω : 𝔄 →L[ℂ] ℂ) (hω : IsState ω) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Nonempty (GNSData ω H) := by
  let _ := CStarAlgebra.spectralOrder 𝔄
  have := CStarAlgebra.spectralOrderedRing 𝔄
  have hpos : ∀ A : 𝔄, 0 ≤ A → 0 ≤ ω.toLinearMap A := fun A hA => by
    obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA
    exact Complex.nonneg_iff.2 ⟨(hω.nonneg B).1, (hω.nonneg B).2.symm⟩
  let φ : 𝔄 →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ω.toLinearMap hpos
  have hrep : ∀ A : 𝔄, φ.gnsStarAlgHom A (φ.toPreGNS 1 : φ.GNS) = (φ.toPreGNS A : φ.GNS) :=
    fun A => by
      change φ.gnsNonUnitalStarAlgHom A (φ.toPreGNS 1 : φ.GNS) = _
      rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
        PositiveLinearMap.leftMulMapPreGNS_apply, PositiveLinearMap.ofPreGNS_toPreGNS, mul_one]
  refine ⟨φ.GNS, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { rep := φ.gnsStarAlgHom
      vec := (φ.toPreGNS 1 : φ.GNS)
      cyclic := by
        simp only [hrep]
        exact UniformSpace.Completion.denseRange_coe.comp φ.toPreGNS.surjective.denseRange
          (UniformSpace.Completion.continuous_coe _)
      apply := fun A => by
        rw [hrep, UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
          PositiveLinearMap.ofPreGNS_toPreGNS, PositiveLinearMap.ofPreGNS_toPreGNS, star_one,
          one_mul]
        rfl }

end LaughlinFQHE.Plane
