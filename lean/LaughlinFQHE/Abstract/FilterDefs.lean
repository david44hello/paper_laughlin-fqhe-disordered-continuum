/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-! # The time kernel of a spectral window: the density and its signed tail -/

@[expose] public section

namespace LaughlinFQHE.Abstract

open MeasureTheory

/-- The real inverse Fourier transform of an even window, `(2π)⁻¹ ∫ χ(ω) cos(ω t) dω`. -/
noncomputable def windowDensity (window : ℝ → ℝ) (time : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ frequency : ℝ, window frequency * Real.cos (frequency * time)

/-- The negative right tail `-∫_t^∞ ρ` for `t > 0`, extended to an odd function. -/
noncomputable def oddTail (density : ℝ → ℝ) (time : ℝ) : ℝ :=
  if 0 < time then -(∫ position : ℝ in Set.Ioi time, density position)
  else if time < 0 then ∫ position : ℝ in Set.Ioi (-time), density position
  else 0

end LaughlinFQHE.Abstract
