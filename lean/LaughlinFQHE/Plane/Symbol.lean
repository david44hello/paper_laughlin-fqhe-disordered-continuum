/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-!
# Symbols: window functions on the orbital index

`f` is a symbol at the window number `k` if it lives on `|√(1+j) - k| ≤ A` and its `r`-th
differences are `O(k^{-r})`. The operators `T f(j) = √j (f/s)(j-1) - ρ f(j)` and
`T' f(j) = √(j+1) f(j+1) - √(k²-1) f(j)` keep this class.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

/-- Symbols at window number `k`, with support constant `A` and difference constants `C`. -/
structure IsSymbol (A : ℝ) (C : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) : Prop where
  supp : ∀ j, f j ≠ 0 → |Real.sqrt (1 + (j : ℝ)) - k| ≤ A
  diff : ∀ r j, |(fwdDiff 1)^[r] f j| ≤ C r / (k : ℝ) ^ r

/-- The lowering step of a window at inverse flux `ε` (`ε = 0` is the plane):
`(T f)(j) = √j f(j-1)/√(1 - ε(j-1)) - √(m/(1 - ε m)) f(j)`, `m = k² - 1`, and no first term at
`j = 0`. -/
noncomputable def lowerStep (ε : ℝ) (k : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then 0 else Real.sqrt j * (f (j - 1) / Real.sqrt (1 - ε * ((j : ℝ) - 1)))) -
    Real.sqrt (((k : ℝ) ^ 2 - 1) / (1 - ε * ((k : ℝ) ^ 2 - 1))) * f j

/-- The raising step of a window: `(T' f)(j) = √(j+1) √(1 - ε j) f(j+1) - √(m (1 - ε m)) f(j)`,
`m = k² - 1`. -/
noncomputable def raiseStep (ε : ℝ) (k : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt ((j : ℝ) + 1) * Real.sqrt (1 - ε * j) * f (j + 1) -
    Real.sqrt (((k : ℝ) ^ 2 - 1) * (1 - ε * ((k : ℝ) ^ 2 - 1))) * f j

end LaughlinFQHE.Plane
