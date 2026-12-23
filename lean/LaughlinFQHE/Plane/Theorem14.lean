/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Main11

/-!
# Theorem 1.4 (3): the plateau in infinite volume

The limit states of Theorem 1.1 are gapped ground states of the grand-canonical dynamics for every
chemical potential of the open interval `(μ₀ - 3a/4, μ₀ + 3a/4)`, on all charge sectors. The states do
not depend on the chemical potential.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅)

/-- **Theorem 1.4 (3)** from the cited results of [OAI26a] and [OAI26b]. -/
theorem theorem14_plateau {η : ℝ → ℝ} (hη : IsCutoff η) {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {NZero : ℕ} {cExp bExp C : ℝ}
    {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem) :
    F.Theorem14Plateau η lamStar NStar mu0 (Sphere.coercivity mu0 Cnum) := by
  obtain ⟨-, ω, -, hω, -⟩ := F.theorem11 hη hS hN
  refine ⟨ω, hω, fun e mu hmu => ?_⟩
  have hlam1 : |e.1.1| ≤ 1 := e.2.1.trans hS.lamStar_le_one
  have hΔ : 0 < min (1 / 50) (3 / 4 * Sphere.coercivity mu0 Cnum - |mu - mu0|) :=
    lt_min (by norm_num) (by linarith)
  have h1 := F.isGappedGround_grand hη hS e.2.2 e.2.1 (hω e) hlam1 hmu
  have hdyn := F.isDynamics hη hlam1 e.2.2 mu
  exact ⟨hΔ, isPure_of_isGappedGround hdyn.zero hdyn.add hΔ h1, _, hdyn, h1⟩

end LaughlinFQHE.Plane.SlotFermions
