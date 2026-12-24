/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CleanLimit
public import LaughlinFQHE.Plane.FlowPlane

/-! # The ground states of the disordered spheres converge -/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped BigOperators ComplexConjugate Topology Matrix
open Filter

-- The vacuum kills a field at the right end, by continuity from finite sums.
private lemma groundLimit_vac_field {𝔅 : Type} [CStarAlgebra 𝔅]
    (fermions : SlotFermions 𝔅) (η : ℝ → ℝ) (left : 𝔅) (wave : ℂ → ℂ) :
    fermions.vac (left * fermions.field η wave) = 0 := by
  classical
  unfold field
  by_cases hsummable :
      Summable (fun mode : Slot => braket wave (atomFn η mode) • fermions.a mode)
  · have hlimit : Tendsto (fun modes : Finset Slot =>
        fermions.vac (left *
          ∑ mode ∈ modes, braket wave (atomFn η mode) • fermions.a mode))
        atTop (𝓝 (fermions.vac (left *
          ∑' mode : Slot, braket wave (atomFn η mode) • fermions.a mode))) :=
      (fermions.vac.continuous.tendsto _).comp
        (tendsto_const_nhds.mul hsummable.hasSum)
    have hzero : Tendsto (fun modes : Finset Slot =>
        fermions.vac (left *
          ∑ mode ∈ modes, braket wave (atomFn η mode) • fermions.a mode))
        atTop (𝓝 (0 : ℂ)) := by
      simpa only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
        fermions.vac_annihilate, smul_zero, Finset.sum_const_zero] using
        (tendsto_const_nhds :
          Tendsto (fun _ : Finset Slot => (0 : ℂ)) atTop (𝓝 0))
    exact tendsto_nhds_unique hlimit hzero
  · rw [tsum_eq_zero_of_not_summable hsummable, mul_zero, map_zero]

-- The orbital fields satisfy the mixed canonical anticommutation relation.
private lemma groundLimit_car_orbital {𝔅 : Type} [CStarAlgebra 𝔅]
    (fermions : SlotFermions 𝔅) {η : ℝ → ℝ} (hCutoff : IsCutoff η)
    {q : ℕ} (first second : Sphere.Orbital q) :
    fermions.field η (fockBargmann first.val) *
        star (fermions.field η (fockBargmann second.val)) +
      star (fermions.field η (fockBargmann second.val)) *
        fermions.field η (fockBargmann first.val) =
      if first = second then 1 else 0 := by
  rw [fermions.field_car hCutoff (isLLL_fockBargmann _) (isLLL_fockBargmann _),
    braket_fockBargmann, ite_smul, one_smul, zero_smul]
  exact if_congr Fin.val_inj rfl rfl

-- The orbital creation operators anticommute.
private lemma groundLimit_anti_orbital {𝔅 : Type} [CStarAlgebra 𝔅]
    (fermions : SlotFermions 𝔅) {η : ℝ → ℝ} (hCutoff : IsCutoff η)
    {q : ℕ} (first second : Sphere.Orbital q) :
    star (fermions.field η (fockBargmann first.val)) *
        star (fermions.field η (fockBargmann second.val)) +
      star (fermions.field η (fockBargmann second.val)) *
        star (fermions.field η (fockBargmann first.val)) = 0 := by
  rw [← star_mul, ← star_mul, ← star_add,
    fermions.field_anti hCutoff (isLLL_fockBargmann _) (isLLL_fockBargmann _),
    star_zero]

-- An annihilator acts on an occupation set by removing its orbital under the vacuum.
private lemma groundLimit_vac_mul_createSet {𝔅 : Type} [CStarAlgebra 𝔅]
    (fermions : SlotFermions 𝔅) {η : ℝ → ℝ} (hCutoff : IsCutoff η)
    {q : ℕ} (left : 𝔅) (orbital : Sphere.Orbital q) (occupation : Sphere.Occ q) :
    fermions.vac (left *
        (fermions.field η (fockBargmann orbital.val) * fermions.createSet η occupation)) =
      if orbital ∈ occupation then
        occSign orbital occupation •
          fermions.vac (left * fermions.createSet η (occupation.erase orbital))
      else 0 := by
  have action := annihilate_mul_orderedProd
    (groundLimit_car_orbital fermions hCutoff) orbital occupation
  have action' :
      fermions.field η (fockBargmann orbital.val) * fermions.createSet η occupation =
        (if orbital ∈ occupation then
          occSign orbital occupation • fermions.createSet η (occupation.erase orbital)
        else 0) +
          (-1 : ℂ) ^ occupation.card •
            (fermions.createSet η occupation *
              fermions.field η (fockBargmann orbital.val)) := action
  rw [action', mul_add, map_add, mul_smul_comm, map_smul, ← mul_assoc,
    groundLimit_vac_field, smul_zero, add_zero]
  split_ifs
  · rw [mul_smul_comm, map_smul]
  · rw [mul_zero, map_zero]

-- An embedded Fock matrix acts by its columns on occupation creators under the vacuum.
private lemma groundLimit_vac_matrix_createSet {𝔅 : Type} [CStarAlgebra 𝔅]
    (fermions : SlotFermions 𝔅) {η : ℝ → ℝ} (hCutoff : IsCutoff η)
    {q : ℕ} (embedding : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (hEmbedding : ∀ orbital, embedding (Sphere.annihilate q orbital) =
      fermions.field η (fockBargmann orbital.val)) (operator : Sphere.FockOp q) :
    ∀ (left : 𝔅) (occupation : Sphere.Occ q),
      fermions.vac (left * (embedding operator * fermions.createSet η occupation)) =
        ∑ row, operator row occupation •
          fermions.vac (left * fermions.createSet η row) := by
  refine fockOp_induction (P := fun operator => ∀ (left : 𝔅) (occupation : Sphere.Occ q),
    fermions.vac (left * (embedding operator * fermions.createSet η occupation)) =
      ∑ row, operator row occupation • fermions.vac (left * fermions.createSet η row))
    ?_ ?_ ?_ ?_ ?_ ?_ operator
  · intro left occupation
    simp [Matrix.one_apply]
  · intro first second hfirst hsecond left occupation
    simp only [map_add, add_mul, mul_add, hfirst, hsecond, Matrix.add_apply,
      add_smul, Finset.sum_add_distrib]
  · intro scalar operator hoperator left occupation
    rw [map_smul, smul_mul_assoc, mul_smul_comm, map_smul, hoperator, Finset.smul_sum]
    exact Finset.sum_congr rfl fun row _ => by rw [Matrix.smul_apply, smul_assoc]
  · intro first second hfirst hsecond left occupation
    rw [map_mul embedding, mul_assoc (embedding first), ← mul_assoc left, hsecond]
    simp only [mul_assoc, hfirst, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun middle _ => by
      rw [smul_smul, mul_comm]
  · intro orbital left occupation
    rw [hEmbedding, groundLimit_vac_mul_createSet fermions hCutoff, sum_annihilate_smul]
  · intro orbital left occupation
    have action : star (fermions.field η (fockBargmann orbital.val)) *
        fermions.createSet η occupation =
        if orbital ∈ occupation then 0
        else occSign orbital occupation • fermions.createSet η (insert orbital occupation) :=
      mul_orderedProd (groundLimit_anti_orbital fermions hCutoff) orbital occupation
    rw [← Matrix.star_eq_conjTranspose, map_star, hEmbedding, action,
      Matrix.star_eq_conjTranspose, sum_annihilate_conjTranspose_smul]
    split_ifs
    · rw [mul_zero, map_zero]
    · rw [mul_smul_comm, map_smul]

-- Summing the column action identifies the right creation operator under the vacuum.
private lemma groundLimit_vac_mulVec_right {𝔅 : Type} [CStarAlgebra 𝔅]
    (fermions : SlotFermions 𝔅) {η : ℝ → ℝ} (hCutoff : IsCutoff η)
    {q : ℕ} {embedding : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hEmbedding : fermions.IsEmbedding η embedding)
    (operator : Sphere.FockOp q) (vector : Sphere.FockVec q) (left : 𝔅) :
    fermions.vac (left * fermions.createVec η (operator *ᵥ vector)) =
      fermions.vac (left * (embedding operator * fermions.createVec η vector)) := by
  symm
  calc
    _ = ∑ column, vector column •
        ∑ row, operator row column •
          fermions.vac (left * fermions.createSet η row) := by
      simp only [createVec, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
        groundLimit_vac_matrix_createSet fermions hCutoff embedding hEmbedding]
    _ = fermions.vac (left * fermions.createVec η (operator *ᵥ vector)) := by
      simp only [createVec, Matrix.mulVec, dotProduct, Finset.sum_smul,
        Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun row _ =>
        Finset.sum_congr rfl fun column _ => by
          rw [mul_comm (vector column) (operator row column)]

-- Hermiticity of the vacuum gives the corresponding identity for the left factor.
private lemma groundLimit_vac_mulVec_left {𝔅 : Type} [CStarAlgebra 𝔅]
    (fermions : SlotFermions 𝔅) {η : ℝ → ℝ} (hCutoff : IsCutoff η)
    {q : ℕ} {embedding : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hEmbedding : fermions.IsEmbedding η embedding)
    (operator : Sphere.FockOp q) (vector : Sphere.FockVec q) (right : 𝔅) :
    fermions.vac (star (fermions.createVec η (operator *ᵥ vector)) * right) =
      fermions.vac (star (fermions.createVec η vector) * star (embedding operator) * right) := by
  have hstar (element : 𝔅) :
      fermions.vac (star element) = conj (fermions.vac element) :=
    map_star_of_nonneg fermions.vac_one fermions.vac_nonneg element
  calc
    _ = conj (fermions.vac
        (star right * fermions.createVec η (operator *ᵥ vector))) := by
      rw [← hstar]
      simp only [star_mul, star_star]
    _ = conj (fermions.vac
        (star right * (embedding operator * fermions.createVec η vector))) :=
      congrArg conj
        (groundLimit_vac_mulVec_right fermions hCutoff hEmbedding operator vector (star right))
    _ = _ := by
      rw [← hstar]
      simp only [star_mul, star_star]

/-- The state of `M Ω` is the state of `Ω` on `ρ(M)* A ρ(M)`. -/
theorem sphereState_mulVec {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}
    (hη : IsCutoff η) {q : ℕ} {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ)
    (M : Sphere.FockOp q) (Ω : Sphere.FockVec q) (A : 𝔅) :
    F.sphereState η (M *ᵥ Ω) A = F.sphereState η Ω (star (ρ M) * A * ρ M) := by
  change F.vac (star (F.createVec η (M *ᵥ Ω)) * A * F.createVec η (M *ᵥ Ω)) =
    F.vac (star (F.createVec η Ω) * (star (ρ M) * A * ρ M) * F.createVec η Ω)
  rw [groundLimit_vac_mulVec_right F hη hρ M Ω (star (F.createVec η (M *ᵥ Ω)) * A)]
  simpa only [mul_assoc] using
    (groundLimit_vac_mulVec_left F hη hρ M Ω (A * (ρ M * F.createVec η Ω)))

-- Decreasing the asserted gap preserves the ground-state property.
private lemma isSectorGround_gap_mono {q particleCount : ℕ}
    {operator : Sphere.FockOp q} {gap smallerGap : ℝ} {vector : Sphere.FockVec q}
    (hle : smallerGap ≤ gap)
    (hground : Sphere.IsSectorGround operator particleCount gap vector) :
    Sphere.IsSectorGround operator particleCount smallerGap vector := by
  rcases hground with ⟨hnorm, hsector, heigen, hunique, hgap⟩
  refine ⟨hnorm, hsector, heigen, hunique, ?_⟩
  intro energy henergy hne
  exact (add_le_add (le_refl (Sphere.sectorEnergy operator particleCount)) hle).trans
    (hgap energy henergy hne)

-- Removing a scalar of modulus one preserves the normalization of a vector.
private lemma normalized_of_unit_phase {q : ℕ} {vector : Sphere.FockVec q} {phase : ℂ}
    (hphase : ‖phase‖ = 1)
    (hnorm : star (phase • vector) ⬝ᵥ (phase • vector) = 1) :
    star vector ⬝ᵥ vector = 1 := by
  have hscalar : star phase * phase = (1 : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hphase]
    norm_num
  calc
    star vector ⬝ᵥ vector =
        (star phase * phase) * (star vector ⬝ᵥ vector) := by
      rw [hscalar, one_mul]
    _ = star (phase • vector) ⬝ᵥ (phase • vector) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        star_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro occupation hoccupation
      ring
    _ = 1 := hnorm

-- Finite-volume transport identifies the disordered state with a conjugated clean state.
lemma sphereState_flow_eq {𝔅 : Type} [CStarAlgebra 𝔅]
    (fermions : SlotFermions 𝔅) {η : ℝ → ℝ} (hCutoff : IsCutoff η)
    {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hStability : Sphere.StabilityInput lamStar NStar mu0 Cnum C1)
    {N : ℕ} (hN : NStar ≤ N) {Fil W : ℝ → ℝ}
    (hFilter : IsFilter (1 / 50) Fil W) {φ : ℂ → ℝ} (hDisorder : Sphere.IsDisorder φ)
    {lam : ℝ} (hCoupling : |lam| ≤ lamStar)
    {embedding : Sphere.FockOp (Sphere.laughlinFlux N) →⋆ₐ[ℂ] 𝔅}
    (hEmbedding : fermions.IsEmbedding η embedding)
    {flow : ℝ → Sphere.FockOp (Sphere.laughlinFlux N)}
    (hFlow : IsSphereFlow (Sphere.laughlinFlux N) φ W flow)
    {cleanVector groundVector : Sphere.FockVec (Sphere.laughlinFlux N)}
    (hclean : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N))
      N (1 / 25) cleanVector)
    (hground : Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) lam φ)
      N (1 / 50) groundVector) (observable : 𝔅) :
    fermions.sphereState η groundVector observable =
      fermions.sphereCLM η cleanVector
        (star (embedding (flow lam)) * observable * embedding (flow lam)) := by
  have hzero : Sphere.IsSectorGround
      (Sphere.perturbed (Sphere.laughlinFlux N) 0 φ) N (1 / 50) cleanVector := by
    simpa [Sphere.perturbed] using
      (isSectorGround_gap_mono (by norm_num : (1 : ℝ) / 50 ≤ 1 / 25) hclean)
  obtain ⟨phase, hphase, htransport⟩ :=
    sphereFlow_transports (by norm_num : (0 : ℝ) < 1 / 50) hFilter
      (fun coupling hcoupling => Sphere.sector_gap hStability hN hDisorder hcoupling)
      hFlow hCoupling hzero hground
  have hnorm : star (flow lam *ᵥ cleanVector) ⬝ᵥ (flow lam *ᵥ cleanVector) = 1 := by
    apply normalized_of_unit_phase hphase
    simpa only [htransport] using hground.1
  calc
    _ = fermions.sphereCLM η groundVector observable :=
      (fermions.sphereCLM_apply _ _).symm
    _ = fermions.sphereCLM η (flow lam *ᵥ cleanVector) observable :=
      fermions.sphereCLM_phase hnorm hground.1 htransport observable
    _ = _ := by
      simpa only [fermions.sphereCLM_apply] using
        fermions.sphereState_mulVec hCutoff hEmbedding (flow lam) cleanVector observable

-- Norm convergence of the conjugated observables transfers the clean weak-* limit.
lemma tendsto_sphereStates_of_conjugation {𝔅 : Type} [CStarAlgebra 𝔅]
    (fermions : SlotFermions 𝔅) {η : ℝ → ℝ} (hCutoff : IsCutoff η) {NStar : ℕ}
    {ω₀ : fermions.lllAlgebra η →L[ℂ] ℂ}
    {α : fermions.lllAlgebra η ≃⋆ₐ[ℂ] fermions.lllAlgebra η}
    {cleanVectors groundVectors : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N)}
    {conjugated : ℕ → fermions.lllAlgebra η → 𝔅}
    (hnorm : ∀ N, NStar ≤ N → star (cleanVectors N) ⬝ᵥ cleanVectors N = 1)
    (hcleanLimit : ∀ observable : fermions.lllAlgebra η,
      Tendsto (fun N => fermions.sphereState η (cleanVectors N) observable)
        atTop (𝓝 (ω₀ observable)))
    (hconjugatedLimit : ∀ observable : fermions.lllAlgebra η,
      Tendsto (fun N => ‖conjugated N observable - (α observable : 𝔅)‖) atTop (𝓝 0))
    (hstate : ∀ N, NStar ≤ N → ∀ observable : fermions.lllAlgebra η,
      fermions.sphereState η (groundVectors N) observable =
        fermions.sphereCLM η (cleanVectors N) (conjugated N observable)) :
    ∀ observable : fermions.lllAlgebra η,
      Tendsto (fun N => fermions.sphereState η (groundVectors N) observable)
        atTop (𝓝 (ω₀ (α observable))) := by
  intro observable
  have herror : Tendsto (fun N => fermions.sphereCLM η (cleanVectors N)
      (conjugated N observable - (α observable : 𝔅))) atTop (𝓝 (0 : ℂ)) := by
    refine squeeze_zero_norm' ?_ (hconjugatedLimit observable)
    filter_upwards [eventually_ge_atTop NStar] with N hN
    exact fermions.norm_sphereCLM_le hCutoff (hnorm N hN) _
  have hsum : Tendsto (fun N =>
      fermions.sphereCLM η (cleanVectors N)
        (conjugated N observable - (α observable : 𝔅)) +
      fermions.sphereState η (cleanVectors N) (α observable))
      atTop (𝓝 (ω₀ (α observable))) := by
    simpa only [zero_add] using herror.add (hcleanLimit (α observable))
  refine (tendsto_congr' ?_).mp hsum
  filter_upwards [eventually_ge_atTop NStar] with N hN
  rw [← fermions.sphereCLM_apply (cleanVectors N) (α observable),
    ← map_add, sub_add_cancel]
  exact (hstate N hN observable).symm

/-- **The states `ω₀ ∘ α` are the limits of the ground states of the disordered spheres.** -/
theorem isGroundLimit_of_flow {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}
    (hη : IsCutoff η) {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {ω₀ : F.lllAlgebra η →L[ℂ] ℂ}
    (hst : IsState ω₀)
    (hlim : ∀ Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N),
      (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
        (1 / 25) (Ω N)) →
      ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω₀ A)))
    {Fil W : ℝ → ℝ} (hW : IsFilter (1 / 50) Fil W) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {lam : ℝ}
    (hlam : |lam| ≤ lamStar) {α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η}
    (hα : F.IsFlowLimit η W lam φ α) :
    F.IsGroundLimit η NStar lam φ (F.transported η ω₀ α) := by
  classical
  rcases hα.flow_limit with ⟨flow, embedding, hflow, hembedding, hconvergence⟩
  let cleanVectors : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N) :=
    fun N => if hN : NStar ≤ N then (exists_cleanGround hS hN).choose else 0
  have hclean : ∀ N, NStar ≤ N →
      Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N))
        N (1 / 25) (cleanVectors N) := by
    intro N hN
    simpa only [cleanVectors, dif_pos hN] using (exists_cleanGround hS hN).choose_spec
  refine ⟨?_, ?_, ?_⟩
  · rcases hst with ⟨hone, hpositive⟩
    constructor
    · change ω₀ (α 1) = 1
      simpa only [map_one] using hone
    · intro observable
      change 0 ≤ (ω₀ (α (star observable * observable))).re ∧
        (ω₀ (α (star observable * observable))).im = 0
      rw [map_mul, map_star]
      exact hpositive (α observable)
  · intro N hN
    exact Sphere.sector_gap hS hN hφ hlam
  · intro groundVectors hground
    change ∀ observable : F.lllAlgebra η,
      Tendsto (fun N => F.sphereState η (groundVectors N) observable)
        atTop (𝓝 (ω₀ (α observable)))
    apply tendsto_sphereStates_of_conjugation F hη
      (NStar := NStar) (ω₀ := ω₀) (α := α)
      (cleanVectors := cleanVectors)
      (conjugated := fun N observable =>
        star (embedding N (flow N lam)) * (observable : 𝔅) * embedding N (flow N lam))
    · exact fun N hN => (hclean N hN).1
    · exact hlim cleanVectors hclean
    · exact hconvergence
    · intro N hN observable
      exact sphereState_flow_eq F hη hS hN hW hφ hlam
        (hembedding N) (hflow N) (hclean N hN) (hground N hN) observable

end LaughlinFQHE.Plane.SlotFermions
