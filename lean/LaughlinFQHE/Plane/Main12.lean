/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.DynamicsUnique
public import LaughlinFQHE.Plane.HallValue
public import LaughlinFQHE.Plane.Main11
public import LaughlinFQHE.Plane.ResponseLimit

/-!
# Theorem 1.2

The Hall conductance of the Laughlin phase in the disordered plane is `1/3`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped Topology
open Filter Abstract MeasureTheory

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
  (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1)

include hη hS in
/-- **Theorem 1.2.** The input is the stability theorem on the spheres and the northern limit of the
Laughlin states. -/
theorem theorem12 {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ}
    (hN : F.NorthernInput η NZero cExp bExp C Crem) : F.Theorem12 η lamStar NStar := by
  obtain ⟨ω₀, hst, _, hlim, _, _⟩ := F.exists_cleanLimit hη hN hS
  obtain ⟨Fil₀, W₀, hW₀⟩ := exists_isFilter (Δ := 1 / 50) (by norm_num)
  have hex : ∀ e : Parameters lamStar, ∃ ω : F.lllAlgebra η →L[ℂ] ℂ,
      F.IsGroundLimit η NStar e.1.1 e.1.2 ω := fun e => by
    obtain ⟨α, hα, _⟩ := F.exists_flow hη hW₀ e.2.2 (e.2.1.trans hS.lamStar_le_one)
    exact ⟨_, F.isGroundLimit_of_flow hη hS hst hlim hW₀ e.2.2 e.2.1 hα⟩
  choose ω hω using hex
  refine ⟨ω, hω, ⟨Fil₀, W₀, hW₀⟩, fun e => ?_⟩
  have hlam1 : |e.1.1| ≤ 1 := e.2.1.trans hS.lamStar_le_one
  have hdyn := F.isDynamics hη hlam1 e.2.2 0
  refine ⟨⟨_, hdyn⟩, fun τ hτ Fil W hF => ?_⟩
  obtain rfl := F.isDynamics_unique hτ hdyn
  refine ⟨F.hallObs hη hlam1 e.2.2 hF.moments, F.hasHallObservable hη hlam1 e.2.2 hF.moments,
    F.hasLinearResponse hη hlam1 e.2.2 (hω e) hF, ?_⟩
  have h1 := F.hall_value hη hS hst hlim e.2.1 hlam1 e.2.2 (hω e) hF
  unfold hallObs
  rw [map_smul, map_sub, h1, smul_eq_mul]
  have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  rw [Complex.I_sq]
  ring

end LaughlinFQHE.Plane.SlotFermions
