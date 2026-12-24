/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Plane.LinearFlow
public import LaughlinFQHE.Plane.SectorForm

/-! # The spectral flow on the sphere transports the ground states ((3.8)) -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped Matrix Topology
open MeasureTheory Set Sphere

variable {q : ℕ} {φ : ℂ → ℝ}

/-! ## 1. The evolution on the sphere -/

/-- The disorder operator `V = dΓ(T_q(φ))`. -/
private noncomputable abbrev potential (q : ℕ) (φ : ℂ → ℝ) : FockOp q := secondQuant q (Sphere.toeplitz q φ)

/-- `V` is self-adjoint. -/
private lemma potential_isHermitian : (potential q φ).IsHermitian :=
  secondQuant_isHermitian (toeplitz_isHermitian φ)

/-- `H_s = H_t + (s - t) V`. -/
private lemma perturbed_eq_add (s t : ℝ) :
    perturbed q s φ = perturbed q t φ + ((s - t : ℝ) : ℂ) • potential q φ := by
  rw [perturbed, perturbed, add_assoc, ← add_smul]
  push_cast
  rw [add_sub_cancel]

/-- The entries of `H_s` have the entries of `V` as derivatives. -/
private lemma hasDerivAt_perturbed (s : ℝ) (S T : Occ q) :
    HasDerivAt (fun r : ℝ => perturbed q r φ S T) (potential q φ S T) s := by
  have h1 : HasDerivAt (fun r : ℝ => hamiltonian q S T + (r : ℂ) * potential q φ S T)
      (1 * potential q φ S T) s :=
    ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const _).const_add _
  rw [one_mul] at h1
  exact h1

/-- An operator that preserves the particle number commutes with `𝒩`. -/
private lemma Shifts.commute_number {M : FockOp q} (h : Shifts 0 M) : Commute (number q) M := by
  ext S T
  rw [number, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : M S T = 0
  · rw [h0, mul_zero, zero_mul]
  · rw [← h S T h0, add_zero, mul_comm]

/-- An operator that commutes with `𝒩` preserves the particle number. -/
private lemma shifts_of_commute {M : FockOp q} (h : number q * M = M * number q) : Shifts 0 M := by
  intro S T h0
  have h1 := congrFun (congrFun h S) T
  rw [number, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h1
  have h2 := mul_left_cancel₀ h0 h1
  rw [add_zero]
  exact_mod_cast h2

/-- `e^{itH_s}`. -/
private noncomputable def propag (q : ℕ) (s : ℝ) (φ : ℂ → ℝ) (t : ℝ) : FockOp q :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • perturbed q s φ)

/-- `(e^{itH_s})* = e^{-itH_s}`. -/
private lemma propag_conjTranspose (s t : ℝ) :
    (propag q s φ t)ᴴ = NormedSpace.exp (-((t : ℂ) * Complex.I) • perturbed q s φ) := by
  rw [propag, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, (perturbed_isHermitian s φ).eq]
  congr 2
  simp

/-- `τ_t(M) = e^{itH_s} M (e^{itH_s})*`. -/
private lemma sphereEvolve_eq (s t : ℝ) (M : FockOp q) :
    sphereEvolve q s φ t M = propag q s φ t * M * (propag q s φ t)ᴴ := by
  rw [propag_conjTranspose]; rfl

/-- `e^{itH_s}` is unitary. -/
private lemma propag_mem (s t : ℝ) : propag q s φ t ∈ Matrix.unitaryGroup (Occ q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, propag_conjTranspose, propag,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul,
    add_neg_cancel, zero_smul, NormedSpace.exp_zero]

open scoped Matrix.Norms.Operator in
/-- `e^{itH_s}` is continuous in `t`. -/
private lemma continuous_propag_time (s : ℝ) : Continuous fun t : ℝ => propag q s φ t := by
  refine (NormedSpace.exp_continuous (𝔸 := FockOp q)).comp ?_
  fun_prop

open scoped Matrix.Norms.Operator in
/-- `e^{itH_s}` is continuous in `s`. -/
private lemma continuous_propag_coupling (t : ℝ) : Continuous fun s : ℝ => propag q s φ t := by
  refine (NormedSpace.exp_continuous (𝔸 := FockOp q)).comp ?_
  unfold perturbed
  fun_prop

open scoped Matrix.Norms.Operator in
/-- `e^A v = e^a v` for an eigenvector. -/
private lemma exp_mulVec_of_eigen {A : FockOp q} {v : FockVec q} {a : ℂ} (h : A *ᵥ v = a • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp a • v := by
  have h1 : ∀ n : ℕ, A ^ n *ᵥ v = a ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have h3 : HasSum (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • A ^ n) *ᵥ v) (NormedSpace.exp A *ᵥ v) :=
    h2.map (AddMonoidHom.mk' (fun M : FockOp q => M *ᵥ v) fun M N => Matrix.add_mulVec M N v)
      (Continuous.matrix_mulVec continuous_id continuous_const)
  have h4 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v
  rw [← Complex.exp_eq_exp_ℂ] at h4
  refine h3.unique ?_
  convert h4 using 2 with n
  rw [Matrix.smul_mulVec, h1, smul_smul, smul_eq_mul]

/-- `⟨u, τ_t(M) v⟩ = e^{i(a - b)t} ⟨u, M v⟩` for eigenvectors `u`, `v` of `H_s`. -/
private lemma dot_sphereEvolve {s a b : ℝ} {u v : FockVec q}
    (hu : perturbed q s φ *ᵥ u = (a : ℂ) • u) (hv : perturbed q s φ *ᵥ v = (b : ℂ) • v) (t : ℝ)
    (M : FockOp q) : star u ⬝ᵥ (sphereEvolve q s φ t M *ᵥ v) =
      Complex.exp (Complex.I * ((a - b) * t : ℝ)) * (star u ⬝ᵥ (M *ᵥ v)) := by
  have h1 : (propag q s φ t)ᴴ *ᵥ v = Complex.exp (-((t : ℂ) * Complex.I) * b) • v := by
    rw [propag_conjTranspose]
    exact exp_mulVec_of_eigen (by rw [Matrix.smul_mulVec, hv, smul_smul])
  have h2 : (propag q s φ t)ᴴ *ᵥ u = Complex.exp (-((t : ℂ) * Complex.I) * a) • u := by
    rw [propag_conjTranspose]
    exact exp_mulVec_of_eigen (by rw [Matrix.smul_mulVec, hu, smul_smul])
  have h3 : star u ᵥ* propag q s φ t = Complex.exp ((t : ℂ) * Complex.I * a) • star u := by
    have h4 := Matrix.star_mulVec (propag q s φ t)ᴴ u
    rw [h2, Matrix.conjTranspose_conjTranspose, star_smul, Complex.star_def, ← Complex.exp_conj] at h4
    rw [← h4]
    congr 2
    simp
  rw [sphereEvolve_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h3,
    h1, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ## 2. The generator of the flow -/

/-- The entries of `τ_t(M)` are bounded, uniformly in `s` and `t`. -/
private lemma norm_sphereEvolve_le (s t : ℝ) (M : FockOp q) (S T : Occ q) :
    ‖sphereEvolve q s φ t M S T‖ ≤ ∑ R, ∑ R', ‖M R' R‖ := by
  rw [sphereEvolve_eq, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun R _ => ?_)
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun R' _ => ?_)
  rw [norm_mul, norm_mul, Matrix.conjTranspose_apply, norm_star]
  have h1 := entry_norm_bound_of_unitary (propag_mem (φ := φ) s t) S R'
  have h2 := entry_norm_bound_of_unitary (propag_mem (φ := φ) s t) T R
  calc ‖propag q s φ t S R'‖ * ‖M R' R‖ * ‖propag q s φ t T R‖ ≤ 1 * ‖M R' R‖ * 1 := by gcongr
    _ = ‖M R' R‖ := by ring

/-- The entries of `τ_t^{(s)}(M)` are continuous in `t`. -/
private lemma continuous_sphereEvolve_time (s : ℝ) (M : FockOp q) (S T : Occ q) :
    Continuous fun t : ℝ => sphereEvolve q s φ t M S T := by
  simp only [sphereEvolve_eq]
  exact (((continuous_propag_time s).matrix_mul continuous_const).matrix_mul
    (continuous_propag_time s).matrix_conjTranspose).matrix_elem S T

/-- The entries of `τ_t^{(s)}(M)` are continuous in `s`. -/
private lemma continuous_sphereEvolve_coupling (t : ℝ) (M : FockOp q) (S T : Occ q) :
    Continuous fun s : ℝ => sphereEvolve q s φ t M S T := by
  simp only [sphereEvolve_eq]
  exact (((continuous_propag_coupling t).matrix_mul continuous_const).matrix_mul
    (continuous_propag_coupling t).matrix_conjTranspose).matrix_elem S T

variable {Δ : ℝ} {Fil W : ℝ → ℝ}

/-- The time kernel is integrable. -/
private lemma IsFilter.integrable (hW : IsFilter Δ Fil W) : Integrable W := by
  simpa using hW.moments 0

/-- The integrand of `D_q(s)` is integrable. -/
private lemma integrable_quasiGen (hW : IsFilter Δ Fil W) (s : ℝ) (M : FockOp q) (S T : Occ q) :
    Integrable fun t : ℝ => (W t : ℂ) * sphereEvolve q s φ t M S T := by
  refine (hW.integrable.norm.mul_const (∑ R, ∑ R', ‖M R' R‖)).mono' ?_ (.of_forall fun t => ?_)
  · exact hW.integrable.ofReal.aestronglyMeasurable.mul
      (continuous_sphereEvolve_time s M S T).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_sphereEvolve_le s t M S T) (norm_nonneg _)

/-- A bound for the integrand of `D_q(s)`, uniform in `s`. -/
private lemma norm_integrand_le (s t : ℝ) (M : FockOp q) (S T : Occ q) :
    ‖(W t : ℂ) * sphereEvolve q s φ t M S T‖ ≤ ‖W t‖ * ∑ R, ∑ R', ‖M R' R‖ := by
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (norm_sphereEvolve_le s t M S T) (norm_nonneg _)

/-- The integral over `t` is continuous in `s` (dominated convergence). -/
private lemma continuous_integral_sphereEvolve (hW : IsFilter Δ Fil W) (M : FockOp q)
    (S T : Occ q) : Continuous fun s : ℝ => ∫ t : ℝ, (W t : ℂ) * sphereEvolve q s φ t M S T :=
  continuous_of_dominated (fun s => (integrable_quasiGen hW s M S T).aestronglyMeasurable)
    (fun s => .of_forall fun t => norm_integrand_le s t M S T) (hW.integrable.norm.mul_const _)
    (.of_forall fun t => (continuous_sphereEvolve_coupling t M S T).const_mul _)

/-- The entries of `D_q(s)` are continuous in `s`. -/
private lemma continuous_quasiGen (hW : IsFilter Δ Fil W) (S T : Occ q) :
    Continuous fun s => quasiGen q φ W s S T :=
  continuous_integral_sphereEvolve hW (potential q φ) S T

/-- `D_q(s)` is self-adjoint. -/
private lemma quasiGen_isHermitian (s : ℝ) : (quasiGen q φ W s).IsHermitian := by
  ext S T
  rw [Matrix.conjTranspose_apply]
  unfold quasiGen
  rw [← starRingEnd_apply, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h1 : (sphereEvolve q s φ t (potential q φ))ᴴ = sphereEvolve q s φ t (potential q φ) := by
    rw [sphereEvolve_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, potential_isHermitian.eq, Matrix.mul_assoc]
  have h2 := congrFun (congrFun h1 S) T
  rw [Matrix.conjTranspose_apply] at h2
  change (starRingEnd ℂ) ((W t : ℂ) * sphereEvolve q s φ t (potential q φ) T S) =
    (W t : ℂ) * sphereEvolve q s φ t (potential q φ) S T
  rw [map_mul, Complex.conj_ofReal, starRingEnd_apply, h2]

/-- `D_q(s)` preserves the particle number. -/
private lemma shifts_quasiGen (s : ℝ) : Shifts 0 (quasiGen q φ W s) := by
  intro S T h0
  by_contra hne
  refine h0 ?_
  unfold quasiGen
  refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
  have hH := Shifts.commute_number (shifts_perturbed (q := q) s φ)
  have h1 : Commute (number q) (sphereEvolve q s φ t (potential q φ)) :=
    ((hH.smul_right _).exp_right.mul_right
      (Shifts.commute_number (shifts_secondQuant _))).mul_right (hH.smul_right _).exp_right
  have h2 : sphereEvolve q s φ t (potential q φ) S T = 0 := by
    by_contra h3
    exact hne (shifts_of_commute h1 S T h3)
  simp only [Pi.zero_apply]
  rw [h2, mul_zero]

/-- The form of an integral of operators. -/
private lemma dot_integral_mulVec {F : ℝ → FockOp q} (hF : ∀ S T, Integrable fun t => F t S T)
    (u v : FockVec q) : star u ⬝ᵥ ((fun S T => ∫ t, F t S T : FockOp q) *ᵥ v) =
      ∫ t, star u ⬝ᵥ (F t *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [integral_finsetSum _ fun S _ => (integrable_finsetSum _ fun T _ =>
    (hF S T).mul_const _).const_mul _]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun T _ => (hF S T).mul_const _]
  congr 1
  exact Finset.sum_congr rfl fun T _ => (integral_mul_const _ _).symm

/-- The spectral formula `⟨u, D_q(s) v⟩ = i F(a - b) ⟨u, V v⟩` for eigenvectors `u`, `v` of `H_s`. -/
private lemma dot_quasiGen (hW : IsFilter Δ Fil W) {s a b : ℝ} {u v : FockVec q}
    (hu : perturbed q s φ *ᵥ u = (a : ℂ) • u) (hv : perturbed q s φ *ᵥ v = (b : ℂ) • v) :
    star u ⬝ᵥ (quasiGen q φ W s *ᵥ v) =
      Complex.I * (Fil (a - b) : ℂ) * (star u ⬝ᵥ (potential q φ *ᵥ v)) := by
  have h1 := dot_integral_mulVec
    (F := fun t => (W t : ℂ) • sphereEvolve q s φ t (potential q φ))
    (fun S T => integrable_quasiGen hW s _ S T) u v
  refine h1.trans ?_
  rw [← hW.transform, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [dot_sphereEvolve hu hv, mul_assoc]

/-! ## 3. Existence and uniqueness of the flow -/

/-- For two solutions `X`, `Y` of the flow equation, `X* Y` is constant. -/
private lemma conjTranspose_mul_const {X Y : ℝ → FockOp q}
    (hX : ∀ s S T, HasDerivAt (fun r => X r S T) ((-Complex.I • (quasiGen q φ W s * X s)) S T) s)
    (hY : ∀ s S T, HasDerivAt (fun r => Y r S T) ((-Complex.I • (quasiGen q φ W s * Y s)) S T) s)
    (s : ℝ) : (X s)ᴴ * Y s = (X 0)ᴴ * Y 0 := by
  ext S T
  have h1 : ∀ r, HasDerivAt (fun r => ((X r)ᴴ * Y r) S T) 0 r := by
    intro r
    have h2 : HasDerivAt (fun r => ((X r)ᴴ * Y r) S T)
        (((-Complex.I • (quasiGen q φ W r * X r))ᴴ * Y r +
          (X r)ᴴ * (-Complex.I • (quasiGen q φ W r * Y r))) S T) r := by
      simp only [Matrix.add_apply, Matrix.mul_apply (M := (X _)ᴴ),
        Matrix.mul_apply (M := (-Complex.I • (quasiGen q φ W r * X r))ᴴ), Matrix.conjTranspose_apply,
        ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun R _ => (hX r R S).star.mul (hY r R T)
    convert h2 using 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (quasiGen_isHermitian r).eq,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← add_smul]
    simp
  exact is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv) s 0

/-- Every solution of the flow equation is unitary. -/
private lemma IsSphereFlow.unitary {U : ℝ → FockOp q} (hU : IsSphereFlow q φ W U) (s : ℝ) :
    (U s)ᴴ * U s = 1 := by
  rw [conjTranspose_mul_const hU.2 hU.2, hU.1, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Every solution of the flow equation preserves the particle number. -/
private lemma IsSphereFlow.number {U : ℝ → FockOp q} (hU : IsSphereFlow q φ W U) (s : ℝ) :
    U s * number q = number q * U s := by
  have h1 : ∀ s S T, HasDerivAt (fun r => (Sphere.number q * U r) S T)
      ((-Complex.I • (quasiGen q φ W s * (Sphere.number q * U s))) S T) s := by
    intro s S T
    have h2 : -Complex.I • (quasiGen q φ W s * (Sphere.number q * U s)) =
        Sphere.number q * (-Complex.I • (quasiGen q φ W s * U s)) := by
      rw [← Matrix.mul_assoc, ← (Shifts.commute_number (shifts_quasiGen s)).eq, Matrix.mul_assoc,
        Matrix.mul_smul]
    rw [h2]
    simp only [Sphere.number, Matrix.diagonal_mul]
    exact (hU.2 s S T).const_mul _
  have h3 := conjTranspose_mul_const hU.2 h1 s
  rw [hU.1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h3
  have h4 : U s * (U s)ᴴ = 1 := mul_eq_one_comm.mp (hU.unitary s)
  calc U s * Sphere.number q = U s * ((U s)ᴴ * (Sphere.number q * U s)) := by rw [h3]
    _ = Sphere.number q * U s := by rw [← Matrix.mul_assoc, h4, Matrix.one_mul]

open scoped Matrix.Norms.Operator in
/-- The flow equation (3.8) has a solution. It is unitary and preserves the particle number. -/
theorem exists_sphereFlow (q : ℕ) {φ : ℂ → ℝ} {Δ : ℝ} {Fil W : ℝ → ℝ} (hW : IsFilter Δ Fil W) :
    ∃ U : ℝ → Sphere.FockOp q, IsSphereFlow q φ W U ∧
      ∀ s, (U s)ᴴ * U s = 1 ∧ U s * Sphere.number q = Sphere.number q * U s := by
  have hD : Continuous fun s => quasiGen q φ W s :=
    continuous_matrix fun S T => continuous_quasiGen hW S T
  have hK : Continuous fun s => -Complex.I • quasiGen q φ W s := hD.fun_const_smul _
  obtain ⟨U, hU0, hU⟩ := exists_linearFlow hK
  have hflow : IsSphereFlow q φ W U := by
    refine ⟨hU0, fun s S T => ?_⟩
    have h1 := (Matrix.entryLinearMap ℝ ℂ S T).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hU s)
    rw [Matrix.smul_mul] at h1
    exact h1
  exact ⟨U, hflow, fun s => ⟨hflow.unitary s, hflow.number s⟩⟩

/-- The flow equation (3.8) has only one solution. -/
theorem sphereFlow_unique {q : ℕ} {φ : ℂ → ℝ} {Δ : ℝ} {Fil W : ℝ → ℝ} (hW : IsFilter Δ Fil W)
    {U V : ℝ → Sphere.FockOp q} (hU : IsSphereFlow q φ W U) (hV : IsSphereFlow q φ W V) : U = V := by
  funext s
  have h1 := conjTranspose_mul_const hU.2 hV.2 s
  rw [hU.1, hV.1, Matrix.conjTranspose_one, Matrix.one_mul] at h1
  have h2 : U s * (U s)ᴴ = 1 := mul_eq_one_comm.mp (hU.unitary s)
  calc U s = U s * ((U s)ᴴ * V s) := by rw [h1, Matrix.mul_one]
    _ = V s := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

/-! ## 4. Transport of the ground state -/

/-- The derivative of the energy in the moving frame: `G_s = V + i [D_q(s), H_s]`. -/
private noncomputable def frameDeriv (q : ℕ) (φ : ℂ → ℝ) (W : ℝ → ℝ) (s : ℝ) : FockOp q :=
  potential q φ + Complex.I •
    (quasiGen q φ W s * perturbed q s φ - perturbed q s φ * quasiGen q φ W s)

/-- `G_s` is self-adjoint. -/
private lemma frameDeriv_isHermitian (s : ℝ) : (frameDeriv q φ W s).IsHermitian := by
  unfold Matrix.IsHermitian frameDeriv
  rw [Matrix.conjTranspose_add, potential_isHermitian.eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (quasiGen_isHermitian s).eq, (perturbed_isHermitian s φ).eq, Complex.star_def, Complex.conj_I,
    neg_smul, ← smul_neg, neg_sub]

/-- `G_s` preserves the particle number. -/
private lemma shifts_frameDeriv (s : ℝ) : Shifts 0 (frameDeriv q φ W s) := by
  have h1 := Shifts.commute_number (shifts_secondQuant (Sphere.toeplitz q φ))
  have h2 := Shifts.commute_number (shifts_quasiGen (q := q) (φ := φ) (W := W) s)
  have h3 := Shifts.commute_number (shifts_perturbed (q := q) s φ)
  exact shifts_of_commute
    (h1.add_right (((h2.mul_right h3).sub_right (h3.mul_right h2)).smul_right Complex.I))

/-- An operator that preserves the particle number preserves every sector. -/
private lemma Shifts.inSector {M : FockOp q} (hM : Shifts 0 M) {n : ℕ} {ψ : FockVec q}
    (hψ : InSector n ψ) : InSector n (M *ᵥ ψ) := by
  intro S hS
  change ∑ T, M S T * ψ T = 0
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases h0 : M S T = 0
  · rw [h0, zero_mul]
  · have h1 := hM S T h0
    rw [hψ T (by omega), mul_zero]

/-- The filter removes the matrix elements of `G_s` between the ground state and the rest of the
sector: `G_s Ω_s = ⟨V⟩_s Ω_s`. -/
private lemma frameDeriv_mulVec_ground (hΔ : 0 < Δ) (hW : IsFilter Δ Fil W) {N : ℕ} {s : ℝ}
    {Ω : FockVec q} (hΩ : IsSectorGround (perturbed q s φ) N Δ Ω) :
    frameDeriv q φ W s *ᵥ Ω = (qf (potential q φ) Ω : ℂ) • Ω := by
  have hV := dot_mulVec_eq_qf (potential_isHermitian (q := q) (φ := φ)) Ω
  set E := sectorEnergy (perturbed q s φ) N with hE
  have hsec : InSector N (frameDeriv q φ W s *ᵥ Ω - (qf (potential q φ) Ω : ℂ) • Ω) := by
    intro S hS
    rw [Pi.sub_apply, Pi.smul_apply, Shifts.inSector (shifts_frameDeriv s) hΩ.2.1 S hS,
      hΩ.2.1 S hS, smul_zero, sub_zero]
  refine sub_eq_zero.mp (sector_complete (perturbed_isHermitian s φ) (shifts_perturbed s φ) hsec
    fun u a hu ha => ?_)
  have h1 : star u ⬝ᵥ (frameDeriv q φ W s *ᵥ Ω) =
      (1 + (a - E) * Fil (a - E) : ℝ) * (star u ⬝ᵥ (potential q φ *ᵥ Ω)) := by
    have h2 := dot_quasiGen hW ha hΩ.2.2.1
    rw [← hE] at h2
    rw [frameDeriv, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hΩ.2.2.1,
      ← hE, Matrix.mulVec_smul, dotProduct_smul,
      dot_mulVec_of_eigen (perturbed_isHermitian s φ) ha, h2, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination (-(a - E) * Fil (a - E) * (star u ⬝ᵥ (potential q φ *ᵥ Ω)) : ℂ) * Complex.I_sq
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, h1]
  by_cases haE : a = E
  · obtain ⟨c, rfl⟩ := hΩ.2.2.2.1 u hu (by rw [ha, haE])
    rw [haE, sub_self, zero_mul, add_zero, Complex.ofReal_one, one_mul, star_smul, smul_dotProduct,
      smul_dotProduct, hV, hΩ.1, smul_eq_mul, smul_eq_mul, mul_one, mul_comm, sub_self]
  · by_cases hu0 : u = 0
    · rw [hu0, star_zero, zero_dotProduct, zero_dotProduct, mul_zero, mul_zero, sub_zero]
    · have h3 := hΩ.2.2.2.2 a ⟨u, hu0, hu, ha⟩ haE
      have h4 : 0 < a - E := by linarith
      have h5 : star u ⬝ᵥ Ω = 0 := by
        have h6 := dot_mulVec_of_eigen (perturbed_isHermitian s φ) ha Ω
        rw [hΩ.2.2.1, dotProduct_smul, smul_eq_mul, ← hE, ← sub_eq_zero, ← sub_mul] at h6
        refine (mul_eq_zero.mp h6).resolve_left ?_
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      rw [h5, hW.tail _ (by rw [abs_of_pos h4]; linarith)]
      have h6 : 1 + (a - E) * -(1 / (a - E)) = 0 := by field_simp; ring
      rw [h6, Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]

/-- A function `k` with derivative `k'` lies below `E` at `λ` if it starts at `E(0)`, `E` has the
tangents `g` from above, and `|k' - g| ≤ C (k - E)` on the way. -/
private lemma le_of_upper_tangents {k k' E g : ℝ → ℝ} {lam C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ s, HasDerivAt k (k' s) s) (hE : ContinuousOn E (uIcc 0 lam))
    (htan : ∀ s ∈ uIcc 0 lam, ∀ t ∈ uIcc 0 lam, E s ≤ E t + (s - t) * g t)
    (hbd : ∀ t ∈ uIcc 0 lam, |k' t - g t| ≤ C * (k t - E t)) (h0 : k 0 = E 0) : k lam ≤ E lam := by
  by_contra hlt
  rw [not_le] at hlt
  set L := |lam| * C with hL
  have hL0 : 0 ≤ L := mul_nonneg (abs_nonneg _) hC
  have hpath : ∀ x ∈ Icc (0 : ℝ) 1, lam * (1 - x) ∈ uIcc 0 lam := by
    intro x hx
    rcases le_total 0 lam with h1 | h1
    · rw [uIcc_of_le h1]; constructor <;> nlinarith [hx.1, hx.2]
    · rw [uIcc_of_ge h1]; constructor <;> nlinarith [hx.1, hx.2]
  have hkc : Continuous k := continuous_iff_continuousAt.mpr fun s => (hk s).continuousAt
  have hpc : Continuous fun x : ℝ => lam * (1 - x) := by fun_prop
  have h1 := image_le_of_liminf_slope_right_lt_deriv_boundary' (a := 0) (b := 1)
    (f := fun x => E (lam * (1 - x)) - k (lam * (1 - x)))
    (f' := fun x => L * (k (lam * (1 - x)) - E (lam * (1 - x))))
    (B := fun x => -(k lam - E lam) * Real.exp (-(L + 1) * x))
    (B' := fun x => -(k lam - E lam) * (Real.exp (-(L + 1) * x) * (-(L + 1) * 1)))
    ((hE.comp hpc.continuousOn hpath).sub (hkc.comp hpc).continuousOn) ?_ (by simp)
    (Continuous.continuousOn (by fun_prop))
    (fun x _ => ((((hasDerivAt_id x).const_mul (-(L + 1))).exp).const_mul _).hasDerivWithinAt) ?_
    (right_mem_Icc.mpr zero_le_one)
  · simp only [sub_self, mul_zero] at h1
    rw [h0, sub_self] at h1
    nlinarith [Real.exp_pos (-(L + 1) * 1)]
  · intro x hx r hr
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have h2 : HasDerivAt (fun y => k (lam * (1 - y))) (k' (lam * (1 - x)) * (lam * (-1))) x := by
      refine (hk _).comp x ?_
      simpa using ((hasDerivAt_id x).const_sub 1).const_mul lam
    have h3 := (hasDerivAt_iff_tendsto_slope.mp h2).mono_left
      (nhdsWithin_mono x (fun z (hz : x < z) => ne_of_gt hz))
    have h4 : -(k' (lam * (1 - x)) * (lam * (-1))) - lam * g (lam * (1 - x)) < r := by
      refine lt_of_le_of_lt ?_ hr
      calc -(k' (lam * (1 - x)) * (lam * (-1))) - lam * g (lam * (1 - x))
          = lam * (k' (lam * (1 - x)) - g (lam * (1 - x))) := by ring
        _ ≤ |lam| * |k' (lam * (1 - x)) - g (lam * (1 - x))| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |lam| * (C * (k (lam * (1 - x)) - E (lam * (1 - x)))) :=
            mul_le_mul_of_nonneg_left (hbd _ (hpath x hx')) (abs_nonneg _)
        _ = L * (k (lam * (1 - x)) - E (lam * (1 - x))) := by rw [hL]; ring
    refine Filter.Eventually.frequently ?_
    filter_upwards [(h3.neg.sub_const _).eventually (gt_mem_nhds h4), Ioo_mem_nhdsGT hx.2]
      with z hz hxz
    refine lt_of_le_of_lt ?_ hz
    have h5 := htan _ (hpath z ⟨hx.1.trans hxz.1.le, hxz.2.le⟩) _ (hpath x hx')
    have h6 : 0 < z - x := sub_pos.mpr hxz.1
    rw [slope_def_field, slope_def_field, ← neg_div, div_sub' h6.ne',
      div_le_div_iff_of_pos_right h6]
    linarith
  · intro x _ hx
    have h2 : k (lam * (1 - x)) - E (lam * (1 - x)) =
        (k lam - E lam) * Real.exp (-(L + 1) * x) := by linarith
    have h3 : 0 < (k lam - E lam) * Real.exp (-(L + 1) * x) :=
      mul_pos (sub_pos.mpr hlt) (Real.exp_pos _)
    simp only [h2]
    nlinarith

/-- `d/ds ⟨χ, H_s χ⟩ = ⟨χ, G_s χ⟩` along `χ(s) = U(s) Ω₀`. -/
private lemma hasDerivAt_energy {U : ℝ → FockOp q} (hU : IsSphereFlow q φ W U) (Ω₀ : FockVec q)
    (s : ℝ) : HasDerivAt (fun r => qf (perturbed q r φ) (U r *ᵥ Ω₀))
      (qf (frameDeriv q φ W s) (U s *ᵥ Ω₀)) s := by
  set χ : ℝ → FockVec q := fun r => U r *ᵥ Ω₀ with hχ
  set D := quasiGen q φ W s with hD
  set H := perturbed q s φ with hH
  have h1 : ∀ S, HasDerivAt (fun r => χ r S) ((-Complex.I • (D *ᵥ χ s)) S) s := by
    intro S
    have h2 : HasDerivAt (fun r => ∑ T, U r S T * Ω₀ T)
        (∑ T, (-Complex.I • (D * U s)) S T * Ω₀ T) s :=
      HasDerivAt.fun_sum fun T _ => (hU.2 s S T).mul_const _
    have h3 : (-Complex.I • (D *ᵥ χ s)) = (-Complex.I • (D * U s)) *ᵥ Ω₀ := by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rw [h3]
    exact h2
  have h2 : ∀ S, HasDerivAt (fun r => (perturbed q r φ *ᵥ χ r) S)
      ((potential q φ *ᵥ χ s + H *ᵥ (-Complex.I • (D *ᵥ χ s))) S) s := by
    intro S
    have h3 : HasDerivAt (fun r => ∑ T, perturbed q r φ S T * χ r T)
        (∑ T, (potential q φ S T * χ s T + H S T * (-Complex.I • (D *ᵥ χ s)) T)) s :=
      HasDerivAt.fun_sum fun T _ => (hasDerivAt_perturbed s S T).mul (h1 T)
    rw [Finset.sum_add_distrib] at h3
    exact h3
  have h3 : HasDerivAt (fun r => ∑ S, star (χ r S) * (perturbed q r φ *ᵥ χ r) S)
      (∑ S, (star ((-Complex.I • (D *ᵥ χ s)) S) * (H *ᵥ χ s) S + star (χ s S) *
        (potential q φ *ᵥ χ s + H *ᵥ (-Complex.I • (D *ᵥ χ s))) S)) s :=
    HasDerivAt.fun_sum fun S _ => (h1 S).star.mul (h2 S)
  have h4 : (∑ S, (star ((-Complex.I • (D *ᵥ χ s)) S) * (H *ᵥ χ s) S + star (χ s S) *
      (potential q φ *ᵥ χ s + H *ᵥ (-Complex.I • (D *ᵥ χ s))) S)) =
      star (χ s) ⬝ᵥ (frameDeriv q φ W s *ᵥ χ s) := by
    rw [Finset.sum_add_distrib]
    change star (-Complex.I • (D *ᵥ χ s)) ⬝ᵥ (H *ᵥ χ s) + star (χ s) ⬝ᵥ
      (potential q φ *ᵥ χ s + H *ᵥ (-Complex.I • (D *ᵥ χ s))) = _
    have h5 : star (D *ᵥ χ s) = star (χ s) ᵥ* D := by
      rw [Matrix.star_mulVec, (quasiGen_isHermitian s).eq]
    rw [star_smul, h5, smul_dotProduct, ← Matrix.dotProduct_mulVec, frameDeriv, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_sub, Matrix.mulVec_smul,
      dotProduct_smul, ← hD, ← hH]
    simp only [smul_eq_mul, star_neg, Complex.star_def, Complex.conj_I]
    ring
  rw [h4] at h3
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h3

/-- A unit vector is a multiple of the ground state plus an orthogonal part `ξ`. The form of a
self-adjoint `M` with `M Ω = m Ω` differs from `m` by a form in `ξ` alone. -/
private lemma form_split {M : FockOp q} (hM : M.IsHermitian) {m : ℝ} {Ω χ : FockVec q}
    (hΩ : M *ᵥ Ω = (m : ℂ) • Ω) (hχ : sqNorm χ = 1) :
    qf M χ - m = qf (M - (m : ℂ) • (1 : FockOp q)) (χ - (star Ω ⬝ᵥ χ) • Ω) := by
  have h1 : (M - (m : ℂ) • (1 : FockOp q)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, hM.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have h2 : (M - (m : ℂ) • (1 : FockOp q)) *ᵥ Ω = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hΩ, sub_self]
  have h3 := qf_add_null h1 h2 (χ - (star Ω ⬝ᵥ χ) • Ω) (star Ω ⬝ᵥ χ)
  rw [sub_add_cancel] at h3
  rw [← h3, qf_sub, qf_smul, qf_one, hχ, mul_one]

/-- If the `N`-particle ground state of `H_q(s, φ)` has a gap of at least `Δ` for all `|s| ≤ λ_*`, the
flow takes the ground state at `0` to the ground state at `λ`, up to a phase. -/
theorem sphereFlow_transports {q N : ℕ} {φ : ℂ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) {Fil W : ℝ → ℝ}
    (hW : IsFilter Δ Fil W) {lamStar : ℝ}
    (hgap : ∀ s, |s| ≤ lamStar → ∃ Ω, Sphere.IsSectorGround (Sphere.perturbed q s φ) N Δ Ω)
    {U : ℝ → Sphere.FockOp q} (hU : IsSphereFlow q φ W U) {lam : ℝ} (hlam : |lam| ≤ lamStar)
    {Ω₀ Ω : Sphere.FockVec q} (h₀ : Sphere.IsSectorGround (Sphere.perturbed q 0 φ) N Δ Ω₀)
    (h : Sphere.IsSectorGround (Sphere.perturbed q lam φ) N Δ Ω) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ Ω = c • (U lam *ᵥ Ω₀) := by
  classical
  choose! Ωg hΩg using hgap
  have hI : ∀ s ∈ uIcc 0 lam, |s| ≤ lamStar := by
    intro s hs
    refine le_trans ?_ hlam
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  set χ : ℝ → FockVec q := fun s => U s *ᵥ Ω₀ with hχ
  set E : ℝ → ℝ := fun s => sectorEnergy (perturbed q s φ) N with hE
  set g : ℝ → ℝ := fun s => qf (potential q φ) (Ωg s) with hg
  set CV : ℝ := ∑ S, ∑ T, ‖potential q φ S T‖ with hCV
  have hone : ∀ {ψ : FockVec q}, star ψ ⬝ᵥ ψ = 1 → sqNorm ψ = 1 := fun {ψ} h1 => by
    rw [sqNorm, h1, Complex.one_re]
  -- the moving vector is a unit vector in the sector
  have hχ1 : ∀ s, sqNorm (χ s) = 1 := fun s => by
    refine hone ?_
    rw [hχ]
    simp only
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU.unitary s,
      Matrix.one_mulVec, h₀.1]
  have hχN : ∀ s, InSector N (χ s) := fun s =>
    Shifts.inSector (shifts_of_commute (hU.number s).symm) h₀.2.1
  -- the part orthogonal to the ground state is controlled by the energy
  have hξ : ∀ s (Ω' : FockVec q), IsSectorGround (perturbed q s φ) N Δ Ω' →
      Δ * sqNorm (χ s - (star Ω' ⬝ᵥ χ s) • Ω') ≤ qf (perturbed q s φ) (χ s) - E s := by
    intro s Ω' h1
    have h2 : InSector N (χ s - (star Ω' ⬝ᵥ χ s) • Ω') := fun S hS => by
      rw [Pi.sub_apply, Pi.smul_apply, hχN s S hS, h1.2.1 S hS, smul_zero, sub_zero]
    have h3 := h1.gap (perturbed_isHermitian s φ) (shifts_perturbed s φ) h2 (by
      rw [dotProduct_sub, dotProduct_smul, h1.1, smul_eq_mul, mul_one, sub_self])
    rw [form_split (perturbed_isHermitian s φ) h1.2.2.1 (hχ1 s), qf_sub, qf_smul, qf_one]
    linarith
  -- the ground energy has the tangent `g t` from above at every `t`
  have htan : ∀ s ∈ uIcc 0 lam, ∀ t ∈ uIcc 0 lam, E s ≤ E t + (s - t) * g t := by
    intro s hs t ht
    have h1 := hΩg t (hI t ht)
    have h2 := (hΩg s (hI s hs)).form_ge (perturbed_isHermitian s φ) (shifts_perturbed s φ) hΔ.le
      h1.2.1
    rw [hone h1.1, mul_one, perturbed_eq_add s t, qf_add, qf_smul, qf_of_eigen h1.2.2.1, hone h1.1,
      mul_one, ← perturbed_eq_add s t] at h2
    exact h2
  have hgb : ∀ t ∈ uIcc 0 lam, |g t| ≤ CV := fun t ht => by
    have h1 := abs_qf_le (potential q φ) (Ωg t)
    rwa [hone (hΩg t (hI t ht)).1, mul_one] at h1
  have hEc : ContinuousOn E (uIcc 0 lam) := by
    have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1 : ∀ s ∈ uIcc 0 lam, ∀ t ∈ uIcc 0 lam, E s - E t ≤ CV * |s - t| := by
      intro s hs t ht
      have h2 : (s - t) * g t ≤ |s - t| * CV := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb t ht) (abs_nonneg _))
      linarith [htan s hs t ht]
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨CV, hCV0⟩) fun s hs t ht => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    refine ⟨?_, h1 s hs t ht⟩
    have h2 := h1 t ht s hs
    rw [abs_sub_comm] at h2
    change -(CV * |s - t|) ≤ _
    linarith
  -- a bound for the entries of `G_s` on the way
  have hGc : Continuous fun s => ∑ S, ∑ T, (‖frameDeriv q φ W s S T‖ + CV) := by
    have h1 : Continuous fun s => frameDeriv q φ W s := by
      have h2 : Continuous fun s => quasiGen q φ W s :=
        continuous_matrix fun S T => continuous_quasiGen hW S T
      have h3 : Continuous fun s => perturbed q s φ := continuous_matrix fun S T =>
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_perturbed s S T).continuousAt
      exact continuous_const.fun_add
        (((h2.matrix_mul h3).fun_sub (h3.matrix_mul h2)).fun_const_smul _)
    exact continuous_finsetSum _ fun S _ => continuous_finsetSum _ fun T _ =>
      (h1.matrix_elem S T).norm.add continuous_const
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
    hGc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 left_mem_uIcc)
  have hbd : ∀ t ∈ uIcc 0 lam, |qf (frameDeriv q φ W t) (χ t) - g t| ≤
      C / Δ * (qf (perturbed q t φ) (χ t) - E t) := by
    intro t ht
    have h1 := hΩg t (hI t ht)
    have h2 := hξ t _ h1
    rw [form_split (frameDeriv_isHermitian t) (frameDeriv_mulVec_ground hΔ hW h1) (hχ1 t)]
    refine (abs_qf_le _ _).trans ?_
    have h3 : (∑ S, ∑ T, ‖(frameDeriv q φ W t - (g t : ℂ) • (1 : FockOp q)) S T‖) ≤ C := by
      refine le_trans ?_ ((le_abs_self _).trans (hC t ht))
      refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => ?_
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h4 : ‖(1 : FockOp q) S T‖ ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> simp
      calc |g t| * ‖(1 : FockOp q) S T‖ ≤ |g t| * 1 :=
            mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ ≤ CV := by rw [mul_one]; exact hgb t ht
    calc _ ≤ C * sqNorm (χ t - (star (Ωg t) ⬝ᵥ χ t) • Ωg t) :=
          mul_le_mul_of_nonneg_right h3 (sqNorm_nonneg _)
      _ = C / Δ * (Δ * sqNorm (χ t - (star (Ωg t) ⬝ᵥ χ t) • Ωg t)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg hC0 hΔ.le)
  have hstart : qf (perturbed q 0 φ) (χ 0) = E 0 := by
    rw [hχ]
    simp only
    rw [hU.1, Matrix.one_mulVec, qf_of_eigen h₀.2.2.1, hone h₀.1, mul_one]
  have hend := le_of_upper_tangents (k := fun s => qf (perturbed q s φ) (χ s))
    (div_nonneg hC0 hΔ.le) (hasDerivAt_energy hU Ω₀) hEc htan hbd hstart
  -- at `λ` nothing is left orthogonal to the ground state
  have hzero : χ lam - (star Ω ⬝ᵥ χ lam) • Ω = 0 := by
    refine eq_zero_of_sqNorm ?_
    have h1 := hξ lam Ω h
    have h2 : Δ * sqNorm (χ lam - (star Ω ⬝ᵥ χ lam) • Ω) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h2 hΔ
  set c := star Ω ⬝ᵥ χ lam with hc
  have hχc : χ lam = c • Ω := sub_eq_zero.mp hzero
  have hcn : ‖c‖ = 1 := by
    have h1 := hχ1 lam
    rw [hχc, sqNorm, star_smul, smul_dotProduct, dotProduct_smul, h.1, smul_eq_mul, smul_eq_mul,
      mul_one, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).mp h1
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hcn]; exact one_ne_zero)
  refine ⟨c⁻¹, by rw [norm_inv, hcn, inv_one], ?_⟩
  change Ω = c⁻¹ • χ lam
  rw [hχc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

end LaughlinFQHE.Plane
