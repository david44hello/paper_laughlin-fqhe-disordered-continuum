/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Coordinates
public import LaughlinFQHE.Plane.FieldAux
public import LaughlinFQHE.Abstract.Fermi

/-!
# The field operators `c(ψ)` over the lowest Landau level

The canonical anticommutation relations over `H_LLL`, the norm of `c(ψ)`, gauge action and vacuum,
and the sphere states on the algebra of the lowest `q + 1` orbitals.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

-- The algebra is not zero, because `vac 1 = 1`.
include F in
lemma nontrivial_alg : Nontrivial 𝔅 := by
  refine ⟨1, 0, fun h => ?_⟩
  have h1 := F.vac_one
  rw [h, map_zero] at h1
  exact zero_ne_one h1

-- The modes satisfy the relations of `IsCAR`.
lemma isCAR : Abstract.IsCAR F.a := by
  refine ⟨F.anti, fun x y => ?_⟩
  rw [F.car]

include hη

/-- `{c(ψ), c*(χ)} = ⟨ψ, χ⟩` on `H_LLL`. -/
theorem field_car {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) :
    F.field η ψ * star (F.field η χ) + star (F.field η χ) * F.field η ψ = braket ψ χ • (1 : 𝔅) := by
  have := F.nontrivial_alg
  unfold field
  rw [F.isCAR.smear_car (summable_frame hη hψ) (summable_frame hη hχ),
    (hasSum_frame hη hψ hχ).tsum_eq]

/-- `{c(ψ), c(χ)} = 0` on `H_LLL`. -/
theorem field_anti {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) :
    F.field η ψ * F.field η χ + F.field η χ * F.field η ψ = 0 := by
  have := F.nontrivial_alg
  exact F.isCAR.smear_anti (summable_frame hη hψ) (summable_frame hη hχ)

/-- `‖c(ψ)‖² = ‖ψ‖²` on `H_LLL`. -/
theorem norm_field {ψ : ℂ → ℂ} (hψ : IsLLL ψ) : ‖F.field η ψ‖ ^ 2 = (braket ψ ψ).re := by
  have := F.nontrivial_alg
  unfold field
  rw [F.isCAR.norm_smear (summable_frame hη hψ)]
  have h := Complex.hasSum_re (hasSum_frame hη hψ hψ)
  rw [← h.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem summable_field {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    Summable fun x : Slot => braket ψ (atomFn η x) • F.a x := by
  have := F.nontrivial_alg
  exact F.isCAR.summable_smear (summable_frame hη hψ)

theorem gauge_field {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (θ : ℝ) :
    F.gauge θ (F.field η ψ) = Complex.exp (-(θ : ℂ) * Complex.I) • F.field η ψ := by
  have hc : Continuous (F.gauge θ) := (StarAlgEquiv.isometry (F.gauge θ)).continuous
  have h := (F.summable_field hη hψ).hasSum
  have h1 := h.map (F.gauge θ) hc
  have h2 := h.const_smul (Complex.exp (-(θ : ℂ) * Complex.I))
  refine h1.unique (h2.congr_fun fun x => ?_)
  rw [Function.comp_apply, map_smul, F.gauge_apply, smul_comm]

theorem vac_field {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (A : 𝔅) : F.vac (A * F.field η ψ) = 0 := by
  have h := ((F.summable_field hη hψ).hasSum.mul_left A).mapL F.vac
  refine h.unique (hasSum_zero.congr_fun fun x => ?_)
  rw [mul_smul_comm, map_smul, F.vac_annihilate, smul_zero]

-- The rest `ψ - ∑_{j ∈ s} b_j ϕ_j` lies in `H_LLL`.
omit hη in
private lemma isLLL_rest {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (s : Finset ℕ) (b : ℕ → ℂ) :
    IsLLL fun z => ψ z - ∑ j ∈ s, b j * fockBargmann j z := by
  have h := isLLL_sum_fock s b
  obtain ⟨⟨f, hf, hfψ⟩, hL⟩ := hψ
  obtain ⟨⟨g, hg, hgs⟩, hL'⟩ := h
  exact ⟨⟨fun z => f z - g z, hf.sub hg, fun z =>
    (congrArg₂ (· - ·) (hfψ z) (hgs z)).trans (sub_mul _ _ _).symm⟩, hL.sub hL'⟩

-- The bracket of the rest with a function of `H_LLL`.
omit hη in
private lemma braket_rest {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) (s : Finset ℕ) (b : ℕ → ℂ) :
    braket (fun z => ψ z - ∑ j ∈ s, b j * fockBargmann j z) χ =
      braket ψ χ - ∑ j ∈ s, conj (b j) * braket (fockBargmann j) χ := by
  have h1 : ∀ j ∈ s, Integrable fun z => conj (b j) * (conj (fockBargmann j z) * χ z) :=
    fun j _ => (integrable_conj_mul (isLLL_fockBargmann j).2 hχ.2).const_mul _
  unfold braket
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s h1, ← integral_sub (integrable_conj_mul hψ.2 hχ.2)
    (integrable_finsetSum s h1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [map_sub, map_sum, map_mul, sub_mul, Finset.sum_mul, mul_assoc]

-- The field of the rest.
private lemma field_rest {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (s : Finset ℕ) (b : ℕ → ℂ) :
    F.field η (fun z => ψ z - ∑ j ∈ s, b j * fockBargmann j z) =
      F.field η ψ - ∑ j ∈ s, conj (b j) • F.field η (fockBargmann j) := by
  have h1 := (F.summable_field hη hψ).hasSum
  have h2 := hasSum_sum (s := s) fun j _ =>
    (F.summable_field hη (isLLL_fockBargmann j)).hasSum.const_smul (conj (b j))
  refine HasSum.tsum_eq ((h1.sub h2).congr_fun fun x => ?_)
  rw [braket_rest hψ (isLLL_atomFn hη x), sub_smul, Finset.sum_smul]
  simp only [mul_smul]

-- `‖ψ - ∑_{j ∈ s} ⟨ϕ_j, ψ⟩ ϕ_j‖² = ‖ψ‖² - ∑_{j ∈ s} |⟨ϕ_j, ψ⟩|²`.
omit hη in
private lemma braket_rest_self {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (s : Finset ℕ) :
    (braket (fun z => ψ z - ∑ j ∈ s, braket (fockBargmann j) ψ * fockBargmann j z)
      (fun z => ψ z - ∑ j ∈ s, braket (fockBargmann j) ψ * fockBargmann j z)).re =
      (braket ψ ψ).re - ∑ j ∈ s, ‖braket (fockBargmann j) ψ‖ ^ 2 := by
  have hr := isLLL_rest hψ s fun j => braket (fockBargmann j) ψ
  have h0 : ∀ j ∈ s, braket (fockBargmann j)
      (fun z => ψ z - ∑ i ∈ s, braket (fockBargmann i) ψ * fockBargmann i z) = 0 := fun j hj => by
    rw [← conj_braket, braket_rest hψ (isLLL_fockBargmann j)]
    simp only [braket_fockBargmann, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' s j, ite_eq_left hj, conj_braket, sub_self, map_zero]
  rw [braket_rest hψ hr, Finset.sum_eq_zero fun j hj => by rw [h0 j hj, mul_zero], sub_zero,
    ← conj_braket, braket_rest hψ hψ, Complex.conj_re, Complex.sub_re, Complex.re_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `c(ψ)` is the norm-convergent series of its coordinates: `c(ψ) = ∑_j conj⟨ϕ_j, ψ⟩ c(ϕ_j)`. -/
theorem hasSum_field_coeff {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    HasSum (fun j : ℕ => conj (braket (fockBargmann j) ψ) • F.field η (fockBargmann j))
      (F.field η ψ) := by
  have h1 : HasSum (fun j => ‖braket (fockBargmann j) ψ‖ ^ 2) (braket ψ ψ).re := by
    refine (Complex.hasSum_re (hasSum_braket hψ hψ)).congr_fun fun j => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : ∀ s : Finset ℕ,
      ‖F.field η ψ - ∑ j ∈ s, conj (braket (fockBargmann j) ψ) • F.field η (fockBargmann j)‖ ^ 2 =
        (braket ψ ψ).re - ∑ j ∈ s, ‖braket (fockBargmann j) ψ‖ ^ 2 := fun s => by
    rw [← F.field_rest hη hψ s fun j => braket (fockBargmann j) ψ,
      F.norm_field hη (isLLL_rest hψ s _), braket_rest_self hψ s]
  have h3 : Filter.Tendsto (fun s : Finset ℕ => ‖F.field η ψ -
      ∑ j ∈ s, conj (braket (fockBargmann j) ψ) • F.field η (fockBargmann j)‖ ^ 2) Filter.atTop
      (nhds 0) := by
    simp only [h2]
    simpa using (tendsto_const_nhds (x := (braket ψ ψ).re)).sub h1
  have h4 := h3.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h4
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (h4.congr fun s => norm_sub_rev _ _)

/-- `A_LLL` is generated by the `c(ϕ_j)`. -/
theorem lllAlgebra_eq : F.lllAlgebra η =
    (StarAlgebra.adjoin ℂ {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)}).topologicalClosure := by
  refine le_antisymm (StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
    (StarSubalgebra.isClosed_topologicalClosure _)) (StarSubalgebra.topologicalClosure_mono
      (StarAlgebra.adjoin_mono ?_))
  · rintro A ⟨ψ, hψ, rfl⟩
    refine mem_closure_of_tendsto (F.hasSum_field_coeff hη hψ)
      (Filter.Eventually.of_forall fun s => ?_)
    exact sum_mem fun j _ => SMulMemClass.smul_mem _ (StarAlgebra.subset_adjoin ℂ _ ⟨j, rfl⟩)
  · rintro A ⟨j, rfl⟩
    exact ⟨fockBargmann j, isLLL_fockBargmann j, rfl⟩

-- The vacuum state is hermitian, because it is positive.
omit hη in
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

-- The relation `{c(ϕ_i), c*(ϕ_j)} = δ_{ij}` of the orbitals.
private lemma car_orbital {q : ℕ} (i j : Sphere.Orbital q) :
    F.field η (fockBargmann i.val) * star (F.field η (fockBargmann j.val)) +
      star (F.field η (fockBargmann j.val)) * F.field η (fockBargmann i.val) =
        if i = j then 1 else 0 := by
  rw [F.field_car hη (isLLL_fockBargmann _) (isLLL_fockBargmann _), braket_fockBargmann, ite_smul,
    one_smul, zero_smul]
  exact if_congr Fin.val_inj rfl rfl

-- The relation `{c*(ϕ_i), c*(ϕ_j)} = 0` of the orbitals.
private lemma anti_orbital {q : ℕ} (i j : Sphere.Orbital q) :
    star (F.field η (fockBargmann i.val)) * star (F.field η (fockBargmann j.val)) +
      star (F.field η (fockBargmann j.val)) * star (F.field η (fockBargmann i.val)) = 0 := by
  rw [← star_mul, ← star_mul, ← star_add,
    F.field_anti hη (isLLL_fockBargmann _) (isLLL_fockBargmann _), star_zero]

-- `c(ϕ_j) c*_S = ± c*_{S \ j}` under the vacuum, or `0` if `j ∉ S`.
private lemma vac_mul_createSet {q : ℕ} (A : 𝔅) (j : Sphere.Orbital q) (S : Sphere.Occ q) :
    F.vac (A * (F.field η (fockBargmann j.val) * F.createSet η S)) =
      if j ∈ S then occSign j S • F.vac (A * F.createSet η (S.erase j)) else 0 := by
  have h := annihilate_mul_orderedProd (F.car_orbital hη) j S
  have h' : F.field η (fockBargmann j.val) * F.createSet η S =
      (if j ∈ S then occSign j S • F.createSet η (S.erase j) else 0) +
        (-1 : ℂ) ^ S.card • (F.createSet η S * F.field η (fockBargmann j.val)) := h
  rw [h', mul_add, map_add, mul_smul_comm, map_smul, ← mul_assoc,
    F.vac_field hη (isLLL_fockBargmann _), smul_zero, add_zero]
  split_ifs
  · rw [mul_smul_comm, map_smul]
  · rw [mul_zero, map_zero]

-- The vectors `c*_S` are orthonormal: `vac((c*_T)* c*_S) = δ_{TS}`.
private lemma vac_createSet {q : ℕ} (T S : Sphere.Occ q) :
    F.vac (star (F.createSet η T) * F.createSet η S) = if T = S then 1 else 0 := by
  have h0 : F.createSet η (∅ : Sphere.Occ q) = 1 := orderedProd_empty _
  have hins : ∀ (a : Sphere.Orbital q) (R : Sphere.Occ q), (∀ b ∈ R, a < b) →
      F.createSet η (insert a R) = star (F.field η (fockBargmann a.val)) * F.createSet η R :=
    fun a R h => orderedProd_insert _ h
  induction T using Finset.induction_on_min generalizing S with
  | empty =>
    rw [h0, star_one, one_mul]
    induction S using Finset.induction_on_min with
    | empty => rw [h0, F.vac_one, ite_eq_left rfl]
    | insert a S haS _ =>
      rw [ite_eq_right (Finset.insert_ne_empty a S).symm, ← star_star (F.createSet η (insert a S)),
        F.vac_star, hins a S haS, star_mul, star_star, F.vac_field hη (isLLL_fockBargmann _),
        map_zero]
  | insert a T haT ih =>
    have ha : a ∉ T := fun h => lt_irrefl a (haT a h)
    rw [hins a T haT, star_mul, star_star, mul_assoc, F.vac_mul_createSet hη]
    by_cases haS : a ∈ S
    · rw [ite_eq_left haS, ih]
      by_cases hTS : T = S.erase a
      · have hS : insert a T = S := by rw [hTS, Finset.insert_erase haS]
        rw [ite_eq_left hTS, ite_eq_left hS, ← hS, occSign_insert_self,
          occSign_of_le fun b hb => (haT b hb).le, one_smul]
      · rw [ite_eq_right hTS, ite_eq_right fun h => hTS (by rw [← h, Finset.erase_insert ha]),
          smul_zero]
    · rw [ite_eq_right haS,
        ite_eq_right fun h => haS (by rw [← h]; exact Finset.mem_insert_self a T)]

-- A Fock matrix acts on the vectors `c*_T` by its columns.
private lemma vac_carHom_createSet {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (hρ : ∀ j, ρ (Sphere.annihilate q j) = F.field η (fockBargmann j.val)) (M : Sphere.FockOp q) :
    ∀ (A : 𝔅) (T : Sphere.Occ q), F.vac (A * (ρ M * F.createSet η T)) =
      ∑ S, M S T • F.vac (A * F.createSet η S) := by
  refine fockOp_induction (P := fun M => ∀ (A : 𝔅) (T : Sphere.Occ q),
    F.vac (A * (ρ M * F.createSet η T)) = ∑ S, M S T • F.vac (A * F.createSet η S))
    ?_ ?_ ?_ ?_ ?_ ?_ M
  · intro A T
    simp [Matrix.one_apply]
  · intro M N hM hN A T
    simp only [map_add, add_mul, mul_add, hM, hN, Matrix.add_apply, add_smul,
      Finset.sum_add_distrib]
  · intro z M hM A T
    rw [map_smul, smul_mul_assoc, mul_smul_comm, map_smul, hM, Finset.smul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [Matrix.smul_apply, smul_assoc]
  · intro M N hM hN A T
    rw [map_mul ρ, mul_assoc (ρ M), ← mul_assoc A, hN]
    simp only [mul_assoc, hM, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun R _ => by
      rw [smul_smul, mul_comm]
  · intro j A T
    rw [hρ, F.vac_mul_createSet hη, sum_annihilate_smul]
  · intro j A T
    have h : star (F.field η (fockBargmann j.val)) * F.createSet η T =
        if j ∈ T then 0 else occSign j T • F.createSet η (insert j T) :=
      mul_orderedProd (F.anti_orbital hη) j T
    rw [← Matrix.star_eq_conjTranspose, map_star, hρ, h, Matrix.star_eq_conjTranspose,
      sum_annihilate_conjTranspose_smul]
    split_ifs
    · rw [mul_zero, map_zero]
    · rw [mul_smul_comm, map_smul]

/-- The state of a unit Fock vector of the sphere, on operators of the lowest `q + 1` orbitals: if `ρ`
carries the Fock matrices to the plane by `c_j ↦ c(ϕ_j)`, then the state is the expectation value in
the Fock space of the sphere. -/
theorem sphereState_carHom {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (hρ : ∀ j, ρ (Sphere.annihilate q j) = F.field η (fockBargmann j.val))
    (Ω : Sphere.FockVec q) (M : Sphere.FockOp q) :
    F.sphereState η Ω (ρ M) = star Ω ⬝ᵥ (M *ᵥ Ω) := by
  have h1 : ∀ S, F.vac (star (∑ S, Ω S • F.createSet η S) * F.createSet η S) = star (Ω S) := by
    intro S
    simp only [star_sum, star_smul, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
      F.vac_createSet hη, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ S, ite_eq_left (Finset.mem_univ S)]
  unfold sphereState
  rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, F.vac_carHom_createSet hη ρ hρ, h1, dotProduct, Matrix.mulVec,
    Finset.mul_sum, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring

/-- A unit Fock vector gives a normalized positive functional. -/
theorem sphereState_isState {q : ℕ} (Ω : Sphere.FockVec q) (hΩ : star Ω ⬝ᵥ Ω = 1) :
    F.sphereState η Ω 1 = 1 ∧ ∀ A : 𝔅, 0 ≤ (F.sphereState η Ω (star A * A)).re ∧
      (F.sphereState η Ω (star A * A)).im = 0 := by
  constructor
  · unfold sphereState
    rw [mul_one, ← hΩ]
    simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul, F.vac_createSet hη, smul_eq_mul, mul_ite, mul_one, mul_zero, dotProduct,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ S, ite_eq_left (Finset.mem_univ S), mul_comm]
  · intro A
    have h : ∀ X : 𝔅, star X * (star A * A) * X = star (A * X) * (A * X) := fun X => by
      rw [star_mul]
      simp only [mul_assoc]
    unfold sphereState
    rw [h]
    exact F.vac_nonneg _

end LaughlinFQHE.Plane.SlotFermions
