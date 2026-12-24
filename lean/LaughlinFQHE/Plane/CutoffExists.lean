/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.NumberPhase

/-! # Cutoffs exist, and the embedding of the sphere is unique -/

@[expose] public section

namespace LaughlinFQHE.Plane

/-- A cutoff with the properties of (B.1) exists. -/
theorem exists_isCutoff : ∃ η : ℝ → ℝ, IsCutoff η := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  refine ⟨bump, bump.contDiff, fun _ => bump.nonneg, ?_, fun t ht => bump.pos_of_mem_ball ?_⟩
  · rw [bump.tsupport_eq, Real.closedBall_eq_Icc]
    exact fun t ht => ⟨by have := ht.1; norm_num at this ⊢; linarith,
      by have := ht.2; norm_num at this ⊢; linarith⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    change |t| < 3 / 2
    linarith

/-- The embedding `J_q` is unique: two star homomorphisms that agree on all `c(e_j)` are equal. -/
theorem SlotFermions.embedding_unique {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}
    {q : ℕ} {ρ ρ' : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (h : F.IsEmbedding η ρ) (h' : F.IsEmbedding η ρ') :
    ρ = ρ' := by
  refine StarAlgHom.ext fun M => fockOp_induction (P := fun M => ρ M = ρ' M) ?_
    (fun M N hM hN => ?_) (fun z M hM => ?_) (fun M N hM hN => ?_) (fun j => ?_) (fun j => ?_) M
  · rw [map_one, map_one]
  · rw [map_add, map_add, hM, hN]
  · rw [map_smul, map_smul, hM]
  · rw [map_mul, map_mul, hM, hN]
  · rw [h j, h' j]
  · rw [← Matrix.star_eq_conjTranspose, map_star, map_star, h j, h' j]

end LaughlinFQHE.Plane
