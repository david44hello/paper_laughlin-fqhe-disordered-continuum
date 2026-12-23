/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Sphere.Resolution

/-!
# The pinning path with the zero at the north pole

With `ρ = 1 + |z|²/2` the weights `((1+j)/ρ)^{-s/2}` multiply the coherent orbital and the first excited
orbital at `z`. The pair annihilators `L_z(s)` of the weighted orbitals give a Hamiltonian
`C_q ∫ L_z(s)* L_z(s) d²z`, whose kernel is `T(s) ker H_q`, `T(s) = ∏_j (1+j)^{s n_j/2}`. The second order
Taylor remainder `a_z(j)` of `½ log(1+j)` at `1 + j = ρ` gives the density `i(L* L' - L'* L)`, `L' = [L, dΓ(a_z)]`,
of the commutator `i[H(s), dΓ(½ log(1+j))]`. It is smaller than the energy density by a factor `1/ρ`.
-/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-- `ρ = 1 + |z|²/2`. -/
noncomputable def chartRho (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2 / 2

/-- The weight `((1+j)/ρ)^{-s/2}`. -/
noncomputable def pinMult (s ρ : ℝ) (j : ℕ) : ℝ := ((1 + (j : ℝ)) / ρ) ^ (-(s / 2))

/-- The Taylor remainder `a(j) = ½ (log v - (v - 1))`, `v = (1+j)/ρ`. -/
noncomputable def pinCurv (ρ : ℝ) (j : ℕ) : ℝ :=
  1 / 2 * (Real.log ((1 + (j : ℝ)) / ρ) - ((1 + (j : ℝ)) / ρ - 1))

/-- The weighted orbital `((1+j)/ρ)^{-s/2} u_z(j)`. -/
noncomputable def pinVec (s : ℝ) (u : ℂ → ℕ → ℂ) (z : ℂ) (j : ℕ) : ℂ :=
  (pinMult s (chartRho z) j : ℂ) * u z j

/-- The weighted orbital times the Taylor remainder. -/
noncomputable def pinVecCurv (s : ℝ) (u : ℂ → ℕ → ℂ) (z : ℂ) (j : ℕ) : ℂ :=
  (pinCurv (chartRho z) j : ℂ) * pinVec s u z j

/-- `L_z(s) = c(M U(g_z) e_1) c(M U(g_z) e_0)`. -/
noncomputable def pinPair (q : ℕ) (s : ℝ) (z : ℂ) : FockOp q :=
  fieldOp q (pinVec s (excitedVec q) z) * fieldOp q (pinVec s (coherentVec q) z)

/-- `L'_z(s) = [L_z(s), dΓ(a_z)]`. -/
noncomputable def pinPairCurv (q : ℕ) (s : ℝ) (z : ℂ) : FockOp q :=
  fieldOp q (pinVecCurv s (excitedVec q) z) * fieldOp q (pinVec s (coherentVec q) z) +
    fieldOp q (pinVec s (excitedVec q) z) * fieldOp q (pinVecCurv s (coherentVec q) z)

/-- The constant `(2q-1)/(2πq)` of the resolution of the pair operators. -/
noncomputable def pairNorm (q : ℕ) : ℝ := (2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))

/-- The Hamiltonian of the pinning path, `C_q ∫ L_z(s)* L_z(s) d²z` over the Lambert disk. -/
noncomputable def pathHam (q : ℕ) (s : ℝ) : FockOp q := fun S T =>
  (pairNorm q : ℂ) * ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
    ((pinPair q s z)ᴴ * pinPair q s z) S T

/-- The potential of the pinning path, `C_q ∫ i(L* L' - L'* L) d²z`. -/
noncomputable def pathPot (q : ℕ) (s : ℝ) : FockOp q := fun S T =>
  (pairNorm q : ℂ) * ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
    (Complex.I • ((pinPair q s z)ᴴ * pinPairCurv q s z - (pinPairCurv q s z)ᴴ * pinPair q s z)) S T

/-- `D = ∑_j ½ log(1+j) c_j* c_j`. -/
noncomputable def logWeight (q : ℕ) : FockOp q :=
  secondQuant q (Matrix.diagonal fun j => ((1 / 2 * Real.log (1 + (j.val : ℝ)) : ℝ) : ℂ))

/-- `T(s) = e^{sD}`: it multiplies the occupation set `S` by `∏_{j ∈ S} (1+j)^{s/2}`. -/
noncomputable def pinDiag (q : ℕ) (s : ℝ) : FockOp q :=
  Matrix.diagonal fun S => ((∏ j ∈ S, (1 + (j.val : ℝ)) ^ (s / 2) : ℝ) : ℂ)

/-- The weighted row `∑_{i<j} v_p(i,j) ((1+i)(1+j))^{-s/2} c_j c_i`. -/
noncomputable def northRow (q : ℕ) (s : ℝ) (p : ℕ) : FockOp q :=
  ∑ i : Orbital q, ∑ j : Orbital q, if i < j then
    ((pairCoeff q p i j * ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2)) : ℝ) : ℂ) •
      (annihilate q j * annihilate q i) else 0

/-- The square of the norm of the weighted row. -/
noncomputable def northNormSq (q : ℕ) (s : ℝ) (p : ℕ) : ℝ :=
  ∑ i : Orbital q, ∑ j : Orbital q, if i < j then
    (pairCoeff q p i j) ^ 2 * ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-s) else 0

/-- The occupation sets on which `ψ` lives have the total angular momentum `M`. -/
def InWeight {q : ℕ} (M : ℕ) (ψ : FockVec q) : Prop := ∀ S : Occ q, ∑ j ∈ S, j.val ≠ M → ψ S = 0

/-- The orbitals `0, ..., r - 1` are empty. -/
def EmptyBelow {q : ℕ} (r : ℕ) (ψ : FockVec q) : Prop := ∀ S : Occ q, (∃ j ∈ S, j.val < r) → ψ S = 0

/-- The shift `e_j ↦ e_{j+1}` from flux `q` to flux `q + 1`, on Fock vectors. -/
noncomputable def shiftVec {q : ℕ} (ψ : FockVec q) : FockVec (q + 1) := fun S =>
  ∑ T : Occ q, if S = T.map (Fin.succEmb (q + 1)) then ψ T else 0

end LaughlinFQHE.Sphere
