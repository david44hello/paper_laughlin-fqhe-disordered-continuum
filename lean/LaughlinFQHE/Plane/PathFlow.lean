/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FlowEquiv
public import LaughlinFQHE.Plane.FlowPlane
public import LaughlinFQHE.Plane.MatrixFlow
public import LaughlinFQHE.Plane.PathClose
public import LaughlinFQHE.Plane.RadialIntegrals

/-!
# The flow of the pinning path in the plane

The flows of the pinning paths of the spheres converge to a flow on the slot algebra, which restricts to an
automorphism of `A_LLL`. It moves an observable that is localized around `x` by `O(1/|x|²)`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract Sphere

variable {η : ℝ → ℝ} {𝔅 : Type} [CStarAlgebra 𝔅]

/-- The Hamiltonian of the path is self-adjoint, also at flux zero. -/
lemma pathHam_isHermitian' (q : ℕ) (s : ℝ) : (pathHam q s).IsHermitian := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h1 : pathHam 0 s = 0 := by
      funext S T
      simp [pathHam, pairNorm]
    rw [h1]
    exact Matrix.isHermitian_zero
  · exact (pathHam_symmetry hq s).1

lemma pathPot_isHermitian (q : ℕ) (s : ℝ) : (pathPot q s).IsHermitian := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h1 : pathPot 0 s = 0 := by
      funext S T
      simp [pathPot, pairNorm]
    rw [h1]
    exact Matrix.isHermitian_zero
  · have h1 := pathHam_isHermitian' q s
    have h2 : (logWeight q).IsHermitian := secondQuant_isHermitian (Matrix.isHermitian_diagonal_of_self_adjoint _
      (funext fun j => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]))
    rw [pathPot_eq hq, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1.eq, h2.eq, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]

lemma continuous_path' (q : ℕ) (S T : Occ q) :
    Continuous (fun s => pathHam q s S T) ∧ Continuous (fun s => pathPot q s S T) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · constructor
    · have h1 : (fun s => pathHam 0 s S T) = fun _ => 0 := by
        funext s
        simp [pathHam, pairNorm]
      rw [h1]
      exact continuous_const
    · have h1 : (fun s => pathPot 0 s S T) = fun _ => 0 := by
        funext s
        simp [pathPot, pairNorm]
      rw [h1]
      exact continuous_const
  · exact continuous_path hq S T

namespace SlotFermions

variable (F : SlotFermions 𝔅) (hη : IsCutoff η)

/-- **The pinning paths of the spheres approximate the pinning path of the plane.** -/
theorem path_approximant {ρ : (q : ℕ) → FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q)) :
    Approximant (F.pathRoof hη) (F.planePath hη).energyFam.sys (F.planePath hη).potFam.sys
      (fun q => (F.northPath hη q).energyFam.sys) (fun q => (F.northPath hη q).potFam.sys)
      (fun q s => ρ q (pathHam q s)) (fun q s => ρ q (pathPot q s)) := by
  obtain ⟨c, n, hc, hle⟩ := F.norm_path_potential_le hη
  refine ⟨(F.northPath_converges hη).1, (F.northPath_converges hη).2, fun q s => ?_,
    ⟨c, n, hc, fun q hq s hs => hle q hq (ρ q) (hρ q) s hs⟩, fun k => ?_, fun k => ?_⟩
  · rw [IsSelfAdjoint, ← map_star]
    exact congrArg _ (pathHam_isHermitian' q s)
  · obtain ⟨D, c, hD, hc, h⟩ := F.path_generator_close hη k
    exact ⟨D, c, hD, hc, fun q hq s hs C B hB => (h q hq (ρ q) (hρ q) s hs C B hB).1⟩
  · obtain ⟨D, c, hD, hc, h⟩ := F.path_generator_close hη k
    exact ⟨D, c, hD, hc, fun q hq s hs C B hB => (h q hq (ρ q) (hρ q) s hs C B hB).2⟩

/-- `A_LLL` consists of quasi-local observables of the slots. -/
lemma lll_le_pathRoof_quasi : F.lllAlgebra η ≤ (F.pathRoof hη).quasi :=
  F.lll_le_quasi hη (lam := 0) (by simp) (φ := fun _ => 0) ⟨measurable_const, fun z => by simp⟩

/-- **The flow of the pinning path in the plane.** -/
theorem exists_pathFlow {j : ℝ → ℝ} (hj : HasMoments j) {ρ : (q : ℕ) → FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : ∀ q, F.IsEmbedding η (ρ q)) (hρm : ∀ q M, ρ q M ∈ F.lllAlgebra η)
    {U : (q : ℕ) → ℝ → FockOp q} (hU : ∀ q, IsMatrixFlow (pathGen q j) (U q)) :
    ∃ α : ℝ → 𝔅 → 𝔅, IsLimitFlow (F.planePath hη).energyFam.sys (F.planePath hη).potFam.sys j
      (fun q s => star (ρ q (U q s))) α ∧
      ∀ s, |s| ≤ 1 → ∃ β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η, ∀ A : F.lllAlgebra η,
        (β A : 𝔅) = α s A := by
  have hfilt : ∀ q, Approximant.filt (fun q s => ρ q (pathHam q s)) (fun q s => ρ q (pathPot q s)) j q =
      fun s => ρ q (pathGen q j s) := fun q => funext fun s =>
    (embedding_filterOp (ρ q) (pathHam_isHermitian' q s) hj.integrable).symm
  have hflow := fun q => embedding_matrixFlow (ρ q)
    (continuous_filterOp (fun S T => (continuous_path' q S T).1) (fun S T => (continuous_path' q S T).2)
      (pathHam_isHermitian' q) hj.integrable)
    (fun s => filterOp_isHermitian (pathHam_isHermitian' q s) (pathPot_isHermitian q s) j) (hU q)
  obtain ⟨α, h1, h2⟩ := (F.path_approximant hη hρ).exists_limitFlow hj (F.planePath hη).energyFam.sys_isLip
    (F.planePath hη).potFam.sys_isLip (w := fun q s => star (ρ q (U q s)))
    (fun q => by rw [hfilt]; exact (hflow q).1) (fun q s => by rw [hfilt]; exact (hflow q).2.1 s)
    (fun q => by rw [hfilt]; exact (hflow q).2.2)
  exact ⟨α, h1, fun s hs => h2 _ (isClosed_lllAlgebra F η) (F.lll_le_pathRoof_quasi hη) s hs
    fun q => star_mem (hρm q _)⟩

/-- The derivation of the potential of the path on an observable localized around `x`. -/
theorem exists_path_der_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (x : ℂ) (K : ℝ) (B : 𝔅),
    (F.pathRoof hη).LocBd x 4 K B →
      ‖((F.planePath hη).potFam.sys.slice r).der B‖ ≤ C / (1 + ‖x‖ ^ 2) * K := by
  obtain ⟨C, hC, hle⟩ := exists_integral_rho_le
  set c := (F.pathModel hη).dominating.cst 4 with hc
  have hc0 : 0 ≤ c := (F.pathModel hη).dominating.family.cst_nonneg 4
  refine ⟨4 * 2 ^ 4 * c * C, by positivity, fun r x K B hB => ?_⟩
  have hK := hB.pos
  rw [(F.planePath hη).potFam.der_sys hB r, norm_smul, Complex.norm_I, one_mul]
  have hpt : ∀ z, ‖(F.planePath hη).potFam.dens r z * B - B * (F.planePath hη).potFam.dens r z‖ ≤
      4 * 2 ^ 4 * c * K * ((chartRho z)⁻¹ * ((1 + ‖z - x‖) ^ 4)⁻¹) := fun z => by
    have hρ : 0 ≤ (chartRho z)⁻¹ := inv_nonneg.mpr (zero_le_one.trans (one_le_chartRho z))
    refine ((F.planePath hη).potFam.norm_comm_dens_le hB r z hρ fun X =>
      (F.planePath hη).norm_potC_le r z hρ (fun y => (F.planePath_gain hη r z y).1)
        (fun y => (F.planePath_gain hη r z y).2) X).trans (le_of_eq (by ring))
  refine (norm_integral_le_of_norm_le ((hle x).1.const_mul _) (Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hle x).2 (by positivity)).trans (le_of_eq (by ring))

/-- **The flow of the pinning path moves an observable around `x` by `O(1/|x|²)`.** -/
theorem exists_pathFlow_near {j : ℝ → ℝ} (hj : HasMoments j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : ℕ → ℝ → 𝔅) (α : ℝ → 𝔅 → 𝔅),
      IsLimitFlow (F.planePath hη).energyFam.sys (F.planePath hη).potFam.sys j w α →
      ∀ s, |s| ≤ 1 → ∀ (x : ℂ) (K : ℝ) (A : 𝔅), (F.roof hη).LocBd x 4 K A →
        ‖α s A - A‖ ≤ C / (1 + ‖x‖ ^ 2) * K := by
  obtain ⟨C, hC, hle⟩ := F.exists_path_der_le hη
  set S := (F.planePath hη).energyFam.sys with hSdef
  set V := (F.planePath hη).potFam.sys with hVdef
  have hg := (F.pathRoof hη).growthConst_nonneg 4
  have hw := wMoment_nonneg j 7
  refine ⟨C * (F.pathRoof hη).growthConst 4 * wMoment j 7, by positivity, fun w α hα s hs x K A hA => ?_⟩
  have hA' := (F.locBd_pathRoof hη).mpr hA
  have hK := hA.pos
  have hδ : 0 ≤ C / (1 + ‖x‖ ^ 2) := by positivity
  refine hα.near s hs x K _ A hA' fun r hr => ?_
  have hb : ∀ t, ‖(S.slice r).flow t ((V.slice r).der ((S.slice r).flow (-t) A))‖ ≤
      C / (1 + ‖x‖ ^ 2) * ((F.pathRoof hη).growthConst 4 * K) * (1 + |t|) ^ 7 := fun t => by
    have h1 : (F.pathRoof hη).LocBd x 4 ((F.pathRoof hη).tgrowth 4 t * K) ((S.slice r).flow (-t) A) :=
      (S.locBd_slice (s := r)).mp (LatticeSystem.LocBd.flow_tgrowth (by norm_num)
        ((S.locBd_slice (s := r)).mpr hA') (le_of_eq (abs_neg t)))
    have h2 : (V.slice r).der ((S.slice r).flow (-t) A) ∈ (S.slice r).quasi :=
      ((V.locBd_slice (s := r)).mpr h1).der_mem_quasi
    rw [(S.slice r).norm_flow h2]
    refine (hle r x _ _ h1).trans ?_
    calc C / (1 + ‖x‖ ^ 2) * ((F.pathRoof hη).tgrowth 4 t * K)
        ≤ C / (1 + ‖x‖ ^ 2) * ((F.pathRoof hη).growthConst 4 * (1 + |t|) ^ (4 + 3) * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            ((F.pathRoof hη).tgrowth_le 4 t) hK.le) hδ
      _ = _ := by ring
  refine (hj.norm_integral_smul_le hb).trans (le_of_eq (by ring))

end SlotFermions

end LaughlinFQHE.Plane
