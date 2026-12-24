/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.SignKernel
public import LaughlinFQHE.Plane.DiskFlow
public import LaughlinFQHE.Plane.HoleStep
public import LaughlinFQHE.Plane.SlotFlow

/-!
# From `k` to `k + 1` quasiholes: the flow and the shift

The shift `σ` of the orbitals, the compression `E` along it, and the flow `α` of the pinning path of the plane with
its restriction `β` to `A_LLL`. The limit state with `k + 1` quasiholes is `ω ∘ β ∘ E`, if `ω` is the limit state with
`k` quasiholes.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Matrix Topology
open MeasureTheory Filter Abstract Sphere

variable {𝔅 : Type} [CStarAlgebra 𝔅]

/-- The flux of the spheres with `k` quasiholes grows with the particle number. -/
lemma tendsto_holeFlux (k : ℕ) : Tendsto (fun N => holeFlux N k) atTop atTop :=
  tendsto_atTop_mono (fun N => by unfold holeFlux Sphere.laughlinFlux; omega) (tendsto_sub_atTop_nat 1)

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

include hη in
/-- The compression along an endomorphism as a contraction of `A_LLL`. -/
theorem exists_compressionLLL {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) : ∃ E : F.lllAlgebra η →L[ℂ] F.lllAlgebra η,
      ∀ A : F.lllAlgebra η, F.IsCompression η σ (A : 𝔅) (E A) := by
  choose f hf using fun A : F.lllAlgebra η =>
    F.exists_compression hη hσ (F.lllAlgebra_le_allSlots hη A.2)
  have hadd : ∀ A B, f (A + B) = f A + f B := fun A B =>
    IsCompression.unique F hη (hf (A + B)) fun X Y => by
      have h1 := hf A X Y
      have h2 := hf B X Y
      change F.vac (star (X : 𝔅) * ((f A : 𝔅) + f B) * Y) = F.vac (star (σ X : 𝔅) * ((A : 𝔅) + B) * σ Y)
      rw [mul_add, add_mul, map_add, h1, h2, ← map_add, ← add_mul, ← mul_add]
  have hsmul : ∀ (c : ℂ) A, f (c • A) = c • f A := fun c A =>
    IsCompression.unique F hη (hf (c • A)) fun X Y => by
      have h1 := hf A X Y
      change F.vac (star (X : 𝔅) * (c • (f A : 𝔅)) * Y) = F.vac (star (σ X : 𝔅) * (c • (A : 𝔅)) * σ Y)
      rw [mul_smul_comm, smul_mul_assoc, map_smul, h1, ← map_smul, ← smul_mul_assoc, ← mul_smul_comm]
  exact ⟨LinearMap.mkContinuous ⟨⟨f, hadd⟩, hsmul⟩ 1 fun A => by
    rw [one_mul]
    exact IsCompression.norm_le F hη hσ (hf A), hf⟩

/-- The data of the step from `k` to `k + 1` quasiholes. -/
structure IsShiftFlow (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) (E : F.lllAlgebra η →L[ℂ] F.lllAlgebra η)
    (α : 𝔅 → 𝔅) (β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) : Prop where
  shift : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ
  comp : ∀ A : F.lllAlgebra η, F.IsCompression η σ (A : 𝔅) (E A)
  coe : ∀ A : F.lllAlgebra η, (β A : 𝔅) = α A
  near : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℂ) (K : ℝ) (A : 𝔅), (F.roof hη).LocBd x 4 K A →
    ‖α A - A‖ ≤ C / (1 + ‖x‖ ^ 2) * K
  disk : ∃ C : ℝ, 0 ≤ C ∧ ∀ R, 0 < R → ‖α (F.diskNumber η R) - F.diskNumber η R‖ ≤ C / (1 + R)
  compress : ∀ A ∈ F.allSlots, ∀ O : F.lllAlgebra η, F.IsCompression η (StarAlgHom.id ℂ _) A O →
    F.IsCompression η (StarAlgHom.id ℂ _) (α A) (β O)
  limit : ∀ {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}, StabilityInput lamStar NStar mu0 Cnum C1 →
    ∀ (k : ℕ) (Ψ : (N : ℕ) → FockVec (holeFlux N k)) (Ψ' : (N : ℕ) → FockVec (holeFlux N (k + 1))),
      (∀ N, NStar ≤ N → IsQuasihole N k (Ψ N)) → (∀ N, NStar ≤ N → IsQuasihole N (k + 1) (Ψ' N)) →
      ∀ ω : F.lllAlgebra η →L[ℂ] ℂ,
        (∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ψ N) A) atTop (𝓝 (ω A))) →
        ∀ (A : 𝔅) (O : F.lllAlgebra η), F.IsCompression η σ A O →
          Tendsto (fun N => F.sphereState η (Ψ' N) A) atTop (𝓝 (ω (β O)))

/-- **The flow of the pinning path and the shift exist,** if the gap of the pinning path is given. -/
theorem exists_shiftFlow {qPin : ℕ} {gammaPin : ℝ} (hP : PinningInput qPin gammaPin) :
    ∃ σ E α β, F.IsShiftFlow hη σ E α β := by
  obtain ⟨σ, hσ⟩ := F.exists_fieldHom hη (g := fun j => fockBargmann (j + 1))
    (fun j => isLLL_fockBargmann _) (fun i j => by
      rw [braket_fockBargmann]
      simp only [add_left_inj])
  obtain ⟨E, hE⟩ := F.exists_compressionLLL hη hσ
  obtain ⟨j, hj, -, htrans⟩ := exists_sign_kernel (g := gammaPin / 5) (by linarith [hP.gammaPin_pos])
  have hjm : HasMoments j := hj
  choose ρ hρ hρm using fun q => F.exists_embedding hη q
  choose U hU hU' using fun q => exists_matrixFlow (K := pathGen q j)
    (continuous_filterOp (fun S T => (continuous_path' q S T).1) (fun S T => (continuous_path' q S T).2)
      (pathHam_isHermitian' q) hjm.integrable)
    (fun s => filterOp_isHermitian (pathHam_isHermitian' q s) (pathPot_isHermitian q s) j)
  obtain ⟨α, hα, hβ⟩ := F.exists_pathFlow hη hjm hρ hρm hU
  obtain ⟨β, hβ⟩ := hβ 1 (by simp)
  obtain ⟨C, hC, hnear⟩ := F.exists_pathFlow_near hη hjm
  obtain ⟨C', hC', hdisk⟩ := F.exists_path_disk_le hη hjm
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have hquasi : (F.pathRoof hη).quasi = F.allSlots := by rw [pathRoof_quasi, roof_quasi]
  have hlll := F.lll_le_pathRoof_quasi hη
  refine ⟨σ, E, α 1, β, hσ, hE, hβ, ⟨C, hC, fun x K A hA => hnear _ α hα 1 h1 x K A hA⟩,
    ⟨C', hC', fun R hR => hdisk _ α hα 1 h1 R hR⟩, fun A hA O hO => ?_, ?_⟩
  · exact F.compression_limitFlow hα h1 (fun q => star_mem (hρm q _)) hlll hβ (hquasi ▸ hA) hO
  · intro lamStar NStar mu0 Cnum C1 hS k Ψ Ψ' hΨ hΨ' ω hω A O hO
    have h2 := (hα.tendsto 1 h1 O (hlll O.2)).comp (tendsto_holeFlux k)
    rw [← hβ O] at h2
    simp only [Function.comp_def, star_star] at h2
    have h3 : Tendsto (fun N => F.sphereState η (Ψ N) (star (ρ (holeFlux N k) (U (holeFlux N k) 1)) * O *
        ρ (holeFlux N k) (U (holeFlux N k) 1)) - F.sphereState η (Ψ N) (β O)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop NStar).mono fun N hN => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp h2)
      rw [← sphereCLM_apply, ← sphereCLM_apply, ← map_sub]
      exact F.norm_sphereCLM_le hη (hΨ N hN).1 _
    have h4 := h3.add (hω (β O))
    rw [zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop NStar, (tendsto_holeFlux k).eventually_ge_atTop qPin] with N hN hq
    rw [sub_add_cancel]
    exact (F.sphereState_succ hη hS hP hN (hq.trans (Nat.le_succ _)) hσ hjm.integrable htrans
      (hU (holeFlux N k)) (hρ _) (hΨ N hN) (hΨ' N hN) hO).symm

end SlotFermions

end LaughlinFQHE.Plane
