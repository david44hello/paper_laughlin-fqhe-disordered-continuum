/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.TimeLR
public import LaughlinFQHE.Plane.Dynamics
public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Plane.SphereDecay
public import LaughlinFQHE.Sphere.CarHom
public import LaughlinFQHE.Sphere.Resolution
import all LaughlinFQHE.Plane.SpectralFlow
import all LaughlinFQHE.Sphere.Resolution

/-!
# The operators of the sphere in the algebra of the plane

The embedding `J_q` carries `c(u)`, `u` a vector of the sphere, to the smeared slot operator with the
coefficients `conj⟨z_x, J_q u⟩`. The Hamiltonian, the potential, the generator of the spectral flow and
the flow itself are written in the algebra of the plane.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

variable {𝔅 : Type} [CStarAlgebra 𝔅]

/-! ## 1. Linear maps on the Fock matrices -/

section Fock

variable {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)

/-- `ρ(M) = ∑_{S,T} M_{ST} ρ(E_{ST})`. -/
lemma map_eq_sum (M : Sphere.FockOp q) :
    ρ M = ∑ S, ∑ T, M S T • ρ (Matrix.single S T 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- `ρ` commutes with integrals that are taken entry by entry. -/
lemma map_integral {X : Type} [MeasurableSpace X] {μ : Measure X} {G : X → Sphere.FockOp q}
    {M : Sphere.FockOp q} (hG : ∀ S T, Integrable (fun x => G x S T) μ)
    (hM : ∀ S T, M S T = ∫ x, G x S T ∂μ) :
    Integrable (fun x => ρ (G x)) μ ∧ ρ M = ∫ x, ρ (G x) ∂μ := by
  have h1 : ∀ S T, Integrable (fun x => G x S T • ρ (Matrix.single S T 1)) μ := fun S T =>
    (hG S T).smul_const _
  have h2 : (fun x => ρ (G x)) = fun x => ∑ S, ∑ T, G x S T • ρ (Matrix.single S T 1) :=
    funext fun x => map_eq_sum ρ _
  rw [h2]
  refine ⟨integrable_finsetSum _ fun S _ => integrable_finsetSum _ fun T _ => h1 S T, ?_⟩
  rw [map_eq_sum, integral_finsetSum _ fun S _ => integrable_finsetSum _ fun T _ => h1 S T]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_finsetSum _ fun T _ => h1 S T]
  exact Finset.sum_congr rfl fun T _ => by rw [hM, integral_smul_const]

/-- `ρ` of a family with continuous entries is continuous. -/
private lemma continuous_map {X : Type} [TopologicalSpace X] {G : X → Sphere.FockOp q}
    (hG : ∀ S T, Continuous fun x => G x S T) : Continuous fun x => ρ (G x) := by
  simp only [map_eq_sum ρ (G _)]
  exact continuous_finsetSum _ fun S _ => continuous_finsetSum _ fun T _ =>
    (hG S T).smul continuous_const

/-- `ρ` of a family with differentiable entries is differentiable. -/
private lemma hasDerivAt_map {G : ℝ → Sphere.FockOp q} {G' : Sphere.FockOp q} {s : ℝ}
    (hG : ∀ S T, HasDerivAt (fun r => G r S T) (G' S T) s) :
    HasDerivAt (fun r => ρ (G r)) (ρ G') s := by
  simp only [map_eq_sum ρ (G _)]
  rw [map_eq_sum ρ G']
  exact HasDerivAt.fun_sum fun S _ => HasDerivAt.fun_sum fun T _ => (hG S T).smul_const _

open scoped Matrix.Norms.Operator in
/-- `ρ(e^M) = e^{ρ(M)}`. -/
lemma map_matrix_exp (M : Sphere.FockOp q) :
    ρ (NormedSpace.exp M) = NormedSpace.exp (ρ M) := by
  let : NormedAlgebra ℚ (Sphere.FockOp q) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ 𝔅 := NormedAlgebra.restrictScalars ℚ ℂ 𝔅
  exact NormedSpace.map_exp ρ (continuous_map ρ fun S T => continuous_id.matrix_elem S T) M

/-- `ρ` carries the evolution on the sphere to the evolution in `𝔅`. -/
private lemma map_sphereEvolve (s : ℝ) (φ : ℂ → ℝ) (t : ℝ) (M : Sphere.FockOp q) :
    ρ (sphereEvolve q s φ t M) = Abstract.evolve (ρ (Sphere.perturbed q s φ)) t (ρ M) := by
  have h : ∀ r : ℝ, ((r : ℂ) * Complex.I) • ρ (Sphere.perturbed q s φ) =
      r • (Complex.I • ρ (Sphere.perturbed q s φ)) := fun r => by rw [mul_smul, Complex.coe_smul]
  rw [sphereEvolve, map_mul, map_mul, map_matrix_exp, map_matrix_exp, map_smul, map_smul, h,
    ← neg_mul, ← Complex.ofReal_neg, h]
  rfl

/-- `c(f_z)` is continuous in `z` if the coefficients are. -/
private lemma continuous_fieldOp {f : ℂ → ℕ → ℂ} (hf : ∀ j, Continuous fun z => f z j) :
    Continuous fun z => Sphere.fieldOp q (f z) := by
  unfold Sphere.fieldOp
  exact continuous_finsetSum _ fun j _ =>
    (Complex.continuous_conj.comp (hf j.val)).smul continuous_const

/-- The excited orbital is continuous in `z`. -/
private lemma continuous_excitedVec (q j : ℕ) : Continuous fun z => Sphere.excitedVec q z j := by
  unfold Sphere.excitedVec
  fun_prop

/-- The entries of `M(z)* M(z)` are integrable over a disk for continuous `M`. -/
private lemma integrableOn_sq {M : ℂ → Sphere.FockOp q} (hM : Continuous M) (r : ℝ)
    (S T : Sphere.Occ q) :
    IntegrableOn (fun z => ((M z).conjTranspose * M z) S T) (Metric.ball (0 : ℂ) r) :=
  Sphere.integrableOn_disk ((hM.matrix_conjTranspose.matrix_mul hM).matrix_elem S T) r

/-- The entries of `φ(z) c*(k_z) c(k_z)` are integrable over the Lambert disk. -/
private lemma integrableOn_potential {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) {r : ℝ}
    (S T : Sphere.Occ q) : IntegrableOn (fun z => (φ z : ℂ) *
      ((Sphere.fieldOp q (Sphere.coherentVec q z)).conjTranspose *
        Sphere.fieldOp q (Sphere.coherentVec q z)) S T) (Metric.ball (0 : ℂ) r) := by
  refine Integrable.bdd_mul (c := 1)
    (integrableOn_sq (continuous_fieldOp (Sphere.continuous_coherentVec q)) r S T)
    (Complex.measurable_ofReal.comp hφ.1).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hφ.2 z

end Fock

/-! ## 2. The embedding -/

namespace SlotFermions

variable (F : SlotFermions 𝔅) (η : ℝ → ℝ)

/-- `c(J_q u) = ∑_x conj⟨z_x, J_q u⟩ a_x` for a vector `u` of the sphere of flux `q`. -/
noncomputable def sphereField (q : ℕ) (u : ℕ → ℂ) : 𝔅 :=
  ∑' x : Slot, conj (sphereFrameCoeff η q u x) • F.a x

/-- The energy density `(2q-1)/(2πq) B(z)* B(z) + s (q+1)/(2πq) φ(z) c*(k_z) c(k_z)` of the sphere of
flux `q`, as an operator of the plane. -/
noncomputable def sphereEnergy (q : ℕ) (s : ℝ) (φ : ℂ → ℝ) (z : ℂ) : 𝔅 :=
  (((2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ)) : ℝ) : ℂ) •
      (star (F.sphereField η q (Sphere.excitedVec q z) * F.sphereField η q (Sphere.coherentVec q z)) *
        (F.sphereField η q (Sphere.excitedVec q z) * F.sphereField η q (Sphere.coherentVec q z))) +
    ((s * (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ))) * φ z : ℝ) : ℂ) •
      (star (F.sphereField η q (Sphere.coherentVec q z)) * F.sphereField η q (Sphere.coherentVec q z))

variable {η} (hη : IsCutoff η) {q : ℕ}
include hη

/-- The `c(ϕ_j)`, `j ≤ q`, satisfy the canonical anticommutation relations. -/
private lemma isCAR_orbital :
    Abstract.IsCAR fun j : Sphere.Orbital q => F.field η (fockBargmann j.val) := by
  refine ⟨fun i j => F.field_anti hη (isLLL_fockBargmann _) (isLLL_fockBargmann _), fun i j => ?_⟩
  rw [F.field_car hη (isLLL_fockBargmann _) (isLLL_fockBargmann _), braket_fockBargmann, ite_smul,
    one_smul, zero_smul]
  exact if_congr Fin.val_inj rfl rfl

/-- `‖c(J_q u)‖² = ∑_{j ≤ q} |u_j|²`. -/
private lemma norm_embedding_fieldOp {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ)
    (u : ℕ → ℂ) : ‖ρ (Sphere.fieldOp q u)‖ ^ 2 = ∑ j : Sphere.Orbital q, ‖u j.val‖ ^ 2 := by
  have := F.nontrivial_alg
  have h := (F.isCAR_orbital hη (q := q)).norm_finite Finset.univ fun j => conj (u j.val)
  simp only [RCLike.norm_conj] at h
  rw [← h, Sphere.fieldOp, map_sum]
  simp only [map_smul]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [hρ j]

/-- The embedding exists, with values in `A_LLL`. -/
theorem exists_embedding (q : ℕ) : ∃ ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅,
    F.IsEmbedding η ρ ∧ ∀ M, ρ M ∈ F.lllAlgebra η := by
  have h := F.isCAR_orbital hη (q := q)
  have h1 : ∀ i j : Sphere.Orbital q, (if i = j then (1 : 𝔅) else 0) =
      ((if i = j then 1 else 0 : F.lllAlgebra η) : 𝔅) := fun i j => by split_ifs <;> rfl
  obtain ⟨ρ, hρ⟩ := Sphere.exists_carHom (𝔅 := F.lllAlgebra η)
    (fun j : Sphere.Orbital q =>
      ⟨F.field η (fockBargmann j.val), F.field_mem (isLLL_fockBargmann j.val)⟩)
    (fun i j => Subtype.ext (h.anti i j)) fun i j => Subtype.ext ((h.car i j).trans (h1 i j))
  exact ⟨(F.lllAlgebra η).subtype.comp ρ, fun j => congrArg Subtype.val (hρ j), fun M => (ρ M).2⟩

/-- The embedding of `c(u)`. -/
theorem embedding_fieldOp {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ) (u : ℕ → ℂ) :
    ρ (Sphere.fieldOp q u) = F.sphereField η q u := by
  have h := hasSum_sum (s := Finset.univ) fun (j : Sphere.Orbital q) _ =>
    (F.summable_field hη (isLLL_fockBargmann j.val)).hasSum.const_smul (conj (u j.val))
  have h1 : ρ (Sphere.fieldOp q u) =
      ∑ j : Sphere.Orbital q, conj (u j.val) • F.field η (fockBargmann j.val) := by
    rw [Sphere.fieldOp, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hρ j]
  rw [h1]
  refine (HasSum.tsum_eq (h.congr_fun fun x => ?_)).symm
  rw [sphereFrameCoeff, map_sum, Finset.sum_smul,
    ← Fin.sum_univ_eq_sum_range fun j => conj (conj (atomCoeff η x j) * u j) • F.a x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_atomFn hη, map_mul, Complex.conj_conj, smul_smul, mul_comm]

/-- The Hamiltonian of the disordered sphere is the integral of its energy density over the Lambert
disk. -/
theorem embedding_perturbed (hq : 1 ≤ q) {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ)
    {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) (s : ℝ) :
    IntegrableOn (F.sphereEnergy η q s φ) (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) ∧
      ρ (Sphere.perturbed q s φ) =
        ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))), F.sphereEnergy η q s φ z := by
  set disk := Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))
  set cH : ℝ := (2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))
  set cV : ℝ := ((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ))
  set P : ℂ → Sphere.FockOp q := fun z => (Sphere.pairOp q z).conjTranspose * Sphere.pairOp q z
  set N : ℂ → Sphere.FockOp q := fun z => (Sphere.fieldOp q (Sphere.coherentVec q z)).conjTranspose *
    Sphere.fieldOp q (Sphere.coherentVec q z)
  have hP : ∀ S T, IntegrableOn (fun z => P z S T) disk := integrableOn_sq
    ((continuous_fieldOp (continuous_excitedVec q)).matrix_mul
      (continuous_fieldOp (Sphere.continuous_coherentVec q))) _
  have hN : ∀ S T, IntegrableOn (fun z => (φ z : ℂ) * N z S T) disk := fun S T =>
    integrableOn_potential hφ S T
  have hG : ∀ S T, IntegrableOn (fun z => ((cH : ℂ) • P z + ((s * cV * φ z : ℝ) : ℂ) • N z) S T)
      disk := fun S T => by
    refine (((hP S T).const_mul (cH : ℂ)).add ((hN S T).const_mul ((s * cV : ℝ) : ℂ))).congr
      (.of_forall fun z => ?_)
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hE : ∀ z, ρ ((cH : ℂ) • P z + ((s * cV * φ z : ℝ) : ℂ) • N z) = F.sphereEnergy η q s φ z := by
    intro z
    simp only [P, N, Sphere.pairOp, ← Matrix.star_eq_conjTranspose, map_add, map_smul, map_mul,
      map_star, F.embedding_fieldOp hη hρ]
    rfl
  have hH : ∀ S T, Sphere.perturbed q s φ S T =
      ∫ z in disk, ((cH : ℂ) • P z + ((s * cV * φ z : ℝ) : ℂ) • N z) S T := by
    intro S T
    have h1 : Sphere.hamiltonian q S T = (cH : ℂ) * ∫ z in disk, P z S T :=
      Sphere.hamiltonian_eq_integral hq S T
    have h2 : Sphere.secondQuant q (Sphere.toeplitz q φ) S T =
        (cV : ℂ) * ∫ z in disk, (φ z : ℂ) * N z S T := Sphere.secondQuant_eq_integral hq hφ S T
    rw [Sphere.perturbed, Matrix.add_apply, Matrix.smul_apply, h1, h2, smul_eq_mul,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hP S T).const_mul _) (((hN S T).const_mul _).const_mul _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h := map_integral ρ hG hH
  simp only [hE] at h
  exact h

/-- `‖dΓ(T_q(φ))‖ ≤ q + 1`. -/
theorem norm_embedding_potential_le (hq : 1 ≤ q) {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : F.IsEmbedding η ρ) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ) :
    ‖ρ (Sphere.secondQuant q (Sphere.toeplitz q φ))‖ ≤ (q : ℝ) + 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set disk := Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))) with hdisk
  set cV : ℝ := ((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) with hcV
  have hcV0 : 0 ≤ cV := by positivity
  set N : ℂ → Sphere.FockOp q := fun z => (Sphere.fieldOp q (Sphere.coherentVec q z)).conjTranspose *
    Sphere.fieldOp q (Sphere.coherentVec q z) with hNdef
  have hG : ∀ S T, IntegrableOn (fun z => (((cV * φ z : ℝ) : ℂ) • N z) S T) disk := fun S T => by
    refine ((integrableOn_potential hφ S T).const_mul (cV : ℂ)).congr (.of_forall fun z => ?_)
    simp only [N, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hV : ∀ S T, Sphere.secondQuant q (Sphere.toeplitz q φ) S T =
      ∫ z in disk, (((cV * φ z : ℝ) : ℂ) • N z) S T := by
    intro S T
    have h1 : Sphere.secondQuant q (Sphere.toeplitz q φ) S T =
        (cV : ℂ) * ∫ z in disk, (φ z : ℂ) * N z S T := Sphere.secondQuant_eq_integral hq hφ S T
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [N, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hbd : ∀ z ∈ disk, ‖ρ (((cV * φ z : ℝ) : ℂ) • N z)‖ ≤ cV := by
    intro z hz
    have h1 : ‖ρ (N z)‖ = 1 := by
      rw [hNdef]
      simp only [← Matrix.star_eq_conjTranspose, map_mul, map_star]
      rw [CStarRing.norm_star_mul_self, ← pow_two, F.norm_embedding_fieldOp hη hρ]
      exact (Sphere.coherentVec_excitedVec_orthonormal hq hz).1
    rw [map_smul, norm_smul, h1, mul_one, Complex.norm_real, norm_mul, Real.norm_of_nonneg hcV0]
    exact mul_le_of_le_one_right hcV0 (hφ.2 z)
  have harea : volume.real disk = 2 * Real.pi * q := by
    rw [hdisk, Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  rw [(map_integral ρ hG hV).2]
  refine (norm_setIntegral_le_of_norm_le_const (by
    rw [hdisk, Complex.volume_ball]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)
    hbd).trans_eq ?_
  rw [harea, hcV]
  field_simp

omit hη in
/-- The generator of the spectral flow in the algebra of the plane. -/
theorem embedding_quasiGen (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) (φ : ℂ → ℝ) {Δ : ℝ} {Fil W : ℝ → ℝ}
    (hW : IsFilter Δ Fil W) (s : ℝ) :
    ρ (quasiGen q φ W s) = ∫ t, W t • Abstract.evolve (ρ (Sphere.perturbed q s φ)) t
      (ρ (Sphere.secondQuant q (Sphere.toeplitz q φ))) := by
  have h := (map_integral ρ (μ := volume)
    (G := fun t => (W t : ℂ) • sphereEvolve q s φ t (Sphere.secondQuant q (Sphere.toeplitz q φ)))
    (fun S T => integrable_quasiGen hW s _ S T) fun S T => rfl).2
  refine h.trans (integral_congr_ae (.of_forall fun t => ?_))
  change ρ ((W t : ℂ) • _) = _
  rw [map_smul, map_sphereEvolve, Complex.coe_smul]

omit hη in
/-- The adjoint of the spectral flow is the propagator of its generator, and the generator is
continuous and self-adjoint. -/
theorem embedding_flow (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) {φ : ℂ → ℝ} {Δ : ℝ} {Fil W : ℝ → ℝ}
    (hW : IsFilter Δ Fil W) {U : ℝ → Sphere.FockOp q} (hU : IsSphereFlow q φ W U) :
    Continuous (fun s => ρ (quasiGen q φ W s)) ∧ (∀ s, IsSelfAdjoint (ρ (quasiGen q φ W s))) ∧
      Abstract.IsPropagator (fun s => ρ (quasiGen q φ W s)) fun s => star (ρ (U s)) := by
  have hD : ∀ s, star (ρ (quasiGen q φ W s)) = ρ (quasiGen q φ W s) := fun s => by
    rw [← map_star, Matrix.star_eq_conjTranspose, (quasiGen_isHermitian s).eq]
  refine ⟨continuous_map ρ fun S T => continuous_quasiGen hW S T, hD, ?_, fun s => ?_, fun s => ?_⟩
  · simp only [hU.1, map_one, star_one]
  · have h1 : star (ρ (U s)) * ρ (U s) = 1 := by
      rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hU.unitary s, map_one]
    have h2 : ρ (U s) * star (ρ (U s)) = 1 := by
      rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, mul_eq_one_comm.mp (hU.unitary s),
        map_one]
    exact Unitary.star_mem (Unitary.mem_iff.mpr ⟨h1, h2⟩)
  · refine (hasDerivAt_map ρ (hU.2 s)).star.congr_deriv ?_
    rw [map_smul, map_mul, star_smul, star_mul, hD, star_neg, Complex.star_def, Complex.conj_I,
      neg_neg]

end SlotFermions

end LaughlinFQHE.Plane
