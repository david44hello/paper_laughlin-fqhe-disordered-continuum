/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Plane.CornerOps
public import LaughlinFQHE.BergmanChern

/-!
# The trace of the corner commutator (Proposition 4.2)

`Tr [Π χ₁ Π, Π χ₂^{(b)} Π] = (1/2π) ∫ ⟨k_z, C k_z⟩ d²z = -i/(2π)` for every height `b` of the cut.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- The vertical half-plane indicator is a unit symbol. -/
private lemma unit_cutRe (cut : ℝ) : IsUnitSymbol (cutRe cut) where
  measurable :=
    Measurable.ite (measurableSet_le measurable_const Complex.continuous_re.measurable)
      measurable_const measurable_const
  le_one point := by
    unfold cutRe
    split_ifs <;> norm_num

/-- The horizontal half-plane indicator is a unit symbol. -/
private lemma unit_cutIm (height : ℝ) : IsUnitSymbol (cutIm height) where
  measurable :=
    Measurable.ite (measurableSet_le measurable_const Complex.continuous_im.measurable)
      measurable_const measurable_const
  le_one point := by
    unfold cutIm
    split_ifs <;> norm_num

/-- A shifted unit symbol obeys the linear growth bound used in concentration estimates. -/
private lemma unit_shift_growth {symbol : ℂ → ℝ} (hsymbol : IsUnitSymbol symbol) (base point : ℂ) :
    |symbol point - symbol base| ≤ 2 * (1 + ‖point - base‖) := by
  have hpoint := hsymbol.le_one point
  have hbase := hsymbol.le_one base
  rw [abs_le] at hpoint hbase ⊢
  constructor <;> linarith [norm_nonneg (point - base)]

/-- Every function in `H_LLL` is continuous on the plane. -/
private lemma continuous_of_isLLL {wavefn : ℂ → ℂ} (hwavefn : IsLLL wavefn) :
    Continuous wavefn := by
  have hpos : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfun : wavefn = fun point =>
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * braket (coherentState point) wavefn := by
    ext point
    rw [braket_coherentState hwavefn point, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  rw [hfun]
  exact continuous_const.mul (continuous_braket_coherentState hwavefn)

/-- Every coherent state is square integrable. -/
private lemma memLp_coherentState (base : ℂ) : MemLp (coherentState base) 2 volume := by
  obtain ⟨concConst, hconcConst, hconc⟩ := conc_coherentState 4
  obtain ⟨_, _, hmem⟩ := memLp_of_conc
  exact (hmem base concConst (coherentState base) hconcConst.le (hconc base)
    (continuous_of_isLLL (isLLL_coherentState base)).aestronglyMeasurable).1

/-- A shifted Toeplitz operator maps coherent states into `L²(ℝ²)`. -/
private lemma memLp_toeplitz_shift_coherentState {symbol : ℂ → ℝ} (hsymbol : IsUnitSymbol symbol)
    (base : ℂ) :
    MemLp (toeplitz (fun point => symbol point - symbol base) (coherentState base)) 2 volume := by
  obtain ⟨cohConst, hcohConst, hcoh⟩ := conc_coherentState 12
  obtain ⟨toepConst, htoepConst, htoep⟩ := conc_toeplitz 4
  obtain ⟨_, _, hmem⟩ := memLp_of_conc
  have hconc := htoep base 0 cohConst (coherentState base)
    (fun point => symbol point - symbol base) le_rfl hcohConst.le (hcoh base)
    (unit_shift_growth hsymbol base) (fun _ hlt => absurd hlt (not_lt_of_ge (norm_nonneg _)))
  have hlll : IsLLL (toeplitz (fun point => symbol point - symbol base) (coherentState base)) :=
    isLLL_bergProj (hsymbol.memLp_shift (memLp_coherentState base) base)
  exact (hmem base _ _ (by positivity) hconc (continuous_of_isLLL hlll).aestronglyMeasurable).1

/-- A composition of two shifted Toeplitz operators maps coherent states into `L²(ℝ²)`. -/
private lemma memLp_toeplitz_shift_two_coherentState {symA symB : ℂ → ℝ}
    (hf : IsUnitSymbol symA) (hg : IsUnitSymbol symB) (base : ℂ) :
    MemLp (toeplitz (fun first => symA first - symA base)
      (toeplitz (fun second => symB second - symB base) (coherentState base))) 2 volume := by
  obtain ⟨twoConst, htwoConst, htwo⟩ := conc_two 4
  obtain ⟨_, _, hmem⟩ := memLp_of_conc
  have hconc := htwo (fun first => symA first - symA base)
    (fun second => symB second - symB base) base 0 0 le_rfl le_rfl
    (unit_shift_growth hf base) (unit_shift_growth hg base)
    (fun _ hlt => absurd hlt (not_lt_of_ge (norm_nonneg _)))
    (fun _ hlt => absurd hlt (not_lt_of_ge (norm_nonneg _)))
  have hlll : IsLLL (toeplitz (fun first => symA first - symA base)
      (toeplitz (fun second => symB second - symB base) (coherentState base))) :=
    isLLL_bergProj (hf.memLp_shift (memLp_toeplitz_shift_coherentState hg base) base)
  exact (hmem base _ _ (by positivity) hconc (continuous_of_isLLL hlll).aestronglyMeasurable).1

/-- Left translation on `ℂ` preserves Lebesgue measure. -/
private lemma measurePreserving_addLeft_complex (shift : ℂ) :
    MeasurePreserving (MeasurableEquiv.addLeft shift) volume volume :=
  measurePreserving_add_left volume shift

/-- Left translation on `ℝ` preserves Lebesgue measure. -/
private lemma measurePreserving_addLeft_real (shift : ℝ) :
    MeasurePreserving (MeasurableEquiv.addLeft shift) volume volume :=
  measurePreserving_add_left volume shift

/-- Complex Lebesgue integration is invariant under left translation. -/
private lemma integral_shift_complex (base : ℂ) (func : ℂ → ℂ) :
    ∫ point : ℂ, func point = ∫ shift : ℂ, func (base + shift) :=
  ((measurePreserving_addLeft_complex base).integral_comp' func).symm

/-- Real Lebesgue integration is invariant under left translation. -/
private lemma integral_shift_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (shift : ℝ) (func : ℝ → E) :
    ∫ point : ℝ, func point = ∫ point : ℝ, func (shift + point) :=
  ((measurePreserving_addLeft_real shift).integral_comp' func).symm

/-- The coherent-state bracket is `√(2π)` times the Bergman projection. -/
private lemma braket_coherentState_eq_mul_bergProj (func : ℂ → ℂ) (base : ℂ) :
    braket (coherentState base) func =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bergProj func base := by
  have hpos : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [bergProj_eq_braket, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

/-- The square of `√(2π)` in `ℂ` is `2π`. -/
private lemma sqrt_two_pi_mul_self :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

/-- The translation-invariant three-point Bergman kernel product. -/
private noncomputable def kernelTriple (shiftA shiftC : ℂ) : ℂ :=
  (1 / ((2 * Real.pi : ℂ) ^ 3)) *
    Complex.exp (-((((Complex.normSq shiftA + Complex.normSq shiftC -
      (shiftA.re * shiftC.re + shiftA.im * shiftC.im)) / 2 : ℝ) : ℂ)) -
      (Complex.I / 2) * ((shiftA.re * shiftC.im - shiftA.im * shiftC.re : ℝ) : ℂ))

/-- The three-point kernel product is continuous on pairs of shifts. -/
private lemma continuous_kernelTriple :
    Continuous (fun shifts : ℂ × ℂ => kernelTriple shifts.1 shifts.2) := by
  unfold kernelTriple
  have hre1 : Continuous fun shifts : ℂ × ℂ => shifts.1.re :=
    Complex.continuous_re.comp continuous_fst
  have him1 : Continuous fun shifts : ℂ × ℂ => shifts.1.im :=
    Complex.continuous_im.comp continuous_fst
  have hre2 : Continuous fun shifts : ℂ × ℂ => shifts.2.re :=
    Complex.continuous_re.comp continuous_snd
  have him2 : Continuous fun shifts : ℂ × ℂ => shifts.2.im :=
    Complex.continuous_im.comp continuous_snd
  have hns1 : Continuous fun shifts : ℂ × ℂ => Complex.normSq shifts.1 :=
    Complex.continuous_normSq.comp continuous_fst
  have hns2 : Continuous fun shifts : ℂ × ℂ => Complex.normSq shifts.2 :=
    Complex.continuous_normSq.comp continuous_snd
  have hreal : Continuous fun shifts : ℂ × ℂ =>
      (Complex.normSq shifts.1 + Complex.normSq shifts.2 -
        (shifts.1.re * shifts.2.re + shifts.1.im * shifts.2.im)) / 2 :=
    ((hns1.add hns2).sub ((hre1.mul hre2).add (him1.mul him2))).div_const 2
  have himag : Continuous fun shifts : ℂ × ℂ =>
      shifts.1.re * shifts.2.im - shifts.1.im * shifts.2.re :=
    (hre1.mul him2).sub (him1.mul hre2)
  exact continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp hreal).neg.sub
      (continuous_const.mul (Complex.continuous_ofReal.comp himag))))

/-- The three-point kernel product decays as a product of two Gaussians. -/
private lemma norm_kernelTriple_le (shiftA shiftC : ℂ) :
    ‖kernelTriple shiftA shiftC‖ ≤
      ((2 * Real.pi)⁻¹ ^ 3) *
        Real.exp (-(‖shiftA‖ ^ 2 / 4)) * Real.exp (-(‖shiftC‖ ^ 2 / 4)) := by
  have hthree := sec4_bergman_chern_commutator_and_geometry.1 0 shiftA shiftC
  simp only [zero_add] at hthree
  change bergmanKernel 0 shiftA * bergmanKernel shiftA shiftC * bergmanKernel shiftC 0 =
    kernelTriple shiftA shiftC at hthree
  rw [← hthree, norm_mul, norm_mul, norm_bergmanKernel, norm_bergmanKernel, norm_bergmanKernel]
  simp only [zero_sub, norm_neg, sub_zero]
  have hexp : Real.exp (-(‖shiftA - shiftC‖ ^ 2 / 4)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc (2 * Real.pi)⁻¹ * Real.exp (-(‖shiftA‖ ^ 2 / 4)) *
        ((2 * Real.pi)⁻¹ * Real.exp (-(‖shiftA - shiftC‖ ^ 2 / 4))) *
        ((2 * Real.pi)⁻¹ * Real.exp (-(‖shiftC‖ ^ 2 / 4)))
      = ((2 * Real.pi)⁻¹ ^ 3) * Real.exp (-(‖shiftA‖ ^ 2 / 4)) *
          Real.exp (-(‖shiftC‖ ^ 2 / 4)) * Real.exp (-(‖shiftA - shiftC‖ ^ 2 / 4)) := by ring
    _ ≤ ((2 * Real.pi)⁻¹ ^ 3) * Real.exp (-(‖shiftA‖ ^ 2 / 4)) *
          Real.exp (-(‖shiftC‖ ^ 2 / 4)) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((2 * Real.pi)⁻¹ ^ 3) * Real.exp (-(‖shiftA‖ ^ 2 / 4)) *
          Real.exp (-(‖shiftC‖ ^ 2 / 4)) := by ring

/-- Simplifies the inner integral in the two-Toeplitz coherent-state matrix element. -/
private lemma braket_toeplitz_inner_eq (symA symB : ℂ → ℝ) (base first : ℂ) :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      (bergmanKernel base first *
        (((symA first - symA base : ℝ) : ℂ) *
          ∫ second : ℂ, bergmanKernel first second *
            (((symB second - symB base : ℝ) : ℂ) *
              (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bergmanKernel second base)))) =
    (2 * Real.pi : ℂ) *
      ∫ second : ℂ, (bergmanKernel base first * bergmanKernel first second *
          bergmanKernel second base) *
        (((symA first - symA base : ℝ) : ℂ) * ((symB second - symB base : ℝ) : ℂ)) := by
  rw [← mul_assoc, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun second => ?_)
  calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bergmanKernel base first *
        ((symA first - symA base : ℝ) : ℂ) *
        (bergmanKernel first second *
          (((symB second - symB base : ℝ) : ℂ) *
            (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bergmanKernel second base)))
      = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          ((bergmanKernel base first * bergmanKernel first second * bergmanKernel second base) *
            (((symA first - symA base : ℝ) : ℂ) * ((symB second - symB base : ℝ) : ℂ))) := by ring
    _ = (2 * Real.pi : ℂ) *
          ((bergmanKernel base first * bergmanKernel first second * bergmanKernel second base) *
            (((symA first - symA base : ℝ) : ℂ) * ((symB second - symB base : ℝ) : ℂ))) := by
        rw [sqrt_two_pi_mul_self]

/-- The coherent-state matrix element of two shifted Toeplitz operators as a shifted integral. -/
private lemma braket_toeplitz_shift_two {symA symB : ℂ → ℝ} (hf : IsUnitSymbol symA) (hg : IsUnitSymbol symB)
    (base : ℂ) :
    braket (coherentState base)
      (toeplitz (fun first => symA first - symA base)
        (toeplitz (fun second => symB second - symB base) (coherentState base))) =
    (2 * Real.pi : ℂ) *
      ∫ shiftA : ℂ, ∫ shiftC : ℂ,
        kernelTriple shiftA shiftC *
          (((symA (base + shiftA) - symA base : ℝ) : ℂ) *
            ((symB (base + shiftC) - symB base : ℝ) : ℂ)) := by
  have hmemAB := hf.memLp_shift (memLp_toeplitz_shift_coherentState hg base) base
  rw [toeplitz, braket_bergProj (isLLL_coherentState base) hmemAB,
    braket_coherentState_eq_mul_bergProj]
  unfold toeplitz bergProj coherentState
  rw [← integral_const_mul]
  simp_rw [braket_toeplitz_inner_eq symA symB base]
  rw [integral_const_mul, integral_shift_complex base]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun shiftA => ?_)
  dsimp only
  rw [integral_shift_complex base]
  refine integral_congr_ae (Filter.Eventually.of_forall fun shiftC => ?_)
  dsimp only
  rw [sec4_bergman_chern_commutator_and_geometry.1 base shiftA shiftC]
  rfl

/-- The shifted step-function difference `1_{s + t ≥ 0} - 1_{s ≥ 0}`. -/
private noncomputable def stepDiff (shift coord : ℝ) : ℝ :=
  (if 0 ≤ coord + shift then (1 : ℝ) else 0) - (if 0 ≤ coord then (1 : ℝ) else 0)

/-- Shifting a vertical cut reduces to the standard step difference. -/
private lemma cutRe_sub_eq_stepDiff (base shift : ℂ) :
    cutRe 0 (base + shift) - cutRe 0 base = stepDiff shift.re base.re := by
  unfold cutRe stepDiff
  simp only [Complex.add_re]

/-- Shifting a horizontal cut reduces to the standard step difference. -/
private lemma cutIm_sub_eq_stepDiff (height : ℝ) (base shift : ℂ) :
    cutIm height (base + shift) - cutIm height base =
      stepDiff shift.im (base.im - height) := by
  unfold cutIm stepDiff
  simp only [Complex.add_im]
  congr 1 <;> (split_ifs <;> linarith)

/-- Every shifted step difference has absolute value at most one. -/
private lemma abs_stepDiff_le_one (shift coord : ℝ) : |stepDiff shift coord| ≤ 1 := by
  unfold stepDiff
  split_ifs <;> norm_num

/-- The shifted step difference is jointly measurable in shift and coordinate. -/
private lemma measurable_stepDiff_uncurry :
    Measurable (fun pair : ℝ × ℝ => stepDiff pair.1 pair.2) := by
  unfold stepDiff
  have h1 : Measurable (fun pair : ℝ × ℝ => if (0 : ℝ) ≤ pair.2 + pair.1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const (measurable_snd.add measurable_fst))
      measurable_const measurable_const
  have h2 : Measurable (fun pair : ℝ × ℝ => if (0 : ℝ) ≤ pair.2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const measurable_const
  exact h1.sub h2

/-- For nonnegative shift, `stepDiff` is the indicator of `[-shift, 0)`. -/
private lemma stepDiff_eq_indicator_nonneg {shift : ℝ} (hshift : 0 ≤ shift) :
    stepDiff shift = (Set.Ico (-shift) 0).indicator (fun _ => (1 : ℝ)) := by
  ext coord
  unfold stepDiff
  rw [Set.indicator_apply]
  by_cases hmem : coord ∈ Set.Ico (-shift) 0
  · rw [if_pos hmem, if_pos (by linarith [hmem.1]), if_neg (by linarith [hmem.2])]
    norm_num
  · rw [if_neg hmem]
    simp only [Set.mem_Ico, not_and, not_lt] at hmem
    by_cases hcoord : 0 ≤ coord
    · rw [if_pos (by linarith), if_pos hcoord]; norm_num
    · rw [if_neg (fun hle => hcoord (hmem (by linarith))), if_neg hcoord]; norm_num

/-- For negative shift, `stepDiff` is minus the indicator of `[0, -shift)`. -/
private lemma stepDiff_eq_indicator_neg {shift : ℝ} (hshift : shift < 0) :
    stepDiff shift = (Set.Ico 0 (-shift)).indicator (fun _ => (-1 : ℝ)) := by
  ext coord
  unfold stepDiff
  rw [Set.indicator_apply]
  by_cases hmem : coord ∈ Set.Ico 0 (-shift)
  · rw [if_pos hmem, if_neg (by linarith [hmem.2]), if_pos hmem.1]
    norm_num
  · rw [if_neg hmem]
    simp only [Set.mem_Ico, not_and, not_lt] at hmem
    by_cases hcoord : 0 ≤ coord
    · have hle : -shift ≤ coord := hmem hcoord
      rw [if_pos (by linarith), if_pos hcoord]; norm_num
    · rw [if_neg (by linarith), if_neg hcoord]; norm_num

/-- Each shifted step difference is integrable on the real line. -/
private lemma integrable_stepDiff (shift : ℝ) : Integrable (stepDiff shift) := by
  by_cases hshift : 0 ≤ shift
  · rw [stepDiff_eq_indicator_nonneg hshift]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (((continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-shift) 0)).integrableOn_compact
        isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
  · rw [stepDiff_eq_indicator_neg (lt_of_not_ge hshift)]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (((continuousOn_const : ContinuousOn (fun _ : ℝ => (-1 : ℝ)) (Set.Icc 0 (-shift))).integrableOn_compact
        isCompact_Icc).mono_set Set.Ico_subset_Icc_self)

/-- Translating the coordinate of `stepDiff` preserves integrability. -/
private lemma integrable_stepDiff_sub (shift height : ℝ) :
    Integrable (fun coord : ℝ => stepDiff shift (coord - height)) := by
  have hcomp := (measurePreserving_addLeft_real (-height)).integrable_comp_emb
    (MeasurableEquiv.addLeft (-height)).measurableEmbedding (g := stepDiff shift)
  have hfun : (fun coord : ℝ => stepDiff shift (coord - height)) =
      stepDiff shift ∘ MeasurableEquiv.addLeft (-height) := by
    ext coord
    change stepDiff shift (coord - height) = stepDiff shift (-height + coord)
    congr 1
    ring
  rw [hfun]
  exact hcomp.mpr (integrable_stepDiff shift)

/-- The integral of the shifted step difference equals the shift. -/
private lemma integral_stepDiff (shift : ℝ) : ∫ coord : ℝ, stepDiff shift coord = shift :=
  sec4_bergman_chern_commutator_and_geometry.2.1 shift

/-- The integral of the absolute shifted step difference equals the absolute shift. -/
private lemma integral_abs_stepDiff (shift : ℝ) :
    ∫ coord : ℝ, |stepDiff shift coord| = |shift| := by
  by_cases hshift : 0 ≤ shift
  · have habs : ∀ coord : ℝ, |stepDiff shift coord| = stepDiff shift coord := by
      intro coord
      rw [stepDiff_eq_indicator_nonneg hshift, Set.indicator_apply]
      split_ifs <;> norm_num
    simp_rw [habs]
    rw [integral_stepDiff, abs_of_nonneg hshift]
  · have hneg : shift < 0 := lt_of_not_ge hshift
    have habs : ∀ coord : ℝ, |stepDiff shift coord| = -stepDiff shift coord := by
      intro coord
      rw [stepDiff_eq_indicator_neg hneg, Set.indicator_apply]
      split_ifs <;> norm_num
    simp_rw [habs]
    rw [integral_neg, integral_stepDiff, abs_of_neg hneg]

/-- The complex-valued integral of the shifted step difference equals the shift. -/
private lemma integral_stepDiff_complex (shift : ℝ) :
    ∫ coord : ℝ, ((stepDiff shift coord : ℝ) : ℂ) = (shift : ℂ) := by
  have hcomp := Complex.ofRealCLM.integral_comp_comm (integrable_stepDiff shift)
  simpa [integral_stepDiff] using hcomp

/-- The translated complex-valued integral of `stepDiff` equals the shift. -/
private lemma integral_stepDiff_sub_complex (shift height : ℝ) :
    ∫ coord : ℝ, ((stepDiff shift (coord - height) : ℝ) : ℂ) = (shift : ℂ) := by
  rw [integral_shift_real height]
  simp_rw [add_sub_cancel_left]
  exact integral_stepDiff_complex shift

/-- The translated integral of `|stepDiff|` equals the absolute shift. -/
private lemma integral_abs_stepDiff_sub (shift height : ℝ) :
    ∫ coord : ℝ, |stepDiff shift (coord - height)| = |shift| := by
  rw [integral_shift_real height]
  simp_rw [add_sub_cancel_left]
  exact integral_abs_stepDiff shift

/-- A Gaussian weighted by `1 + r` is dominated by an inverse fourth power. -/
private lemma one_add_mul_exp_neg_sq_div_four_le (radius : ℝ) (hradius : 0 ≤ radius) :
    (1 + radius) * Real.exp (-(radius ^ 2 / 4)) ≤
      (5 ^ 5 * Real.exp 1) * ((1 + radius) ^ 4)⁻¹ := by
  have h1 : 1 + radius / 5 ≤ Real.exp (radius / 5) := by
    linarith [Real.add_one_le_exp (radius / 5)]
  have h2 : (1 + radius / 5) ^ 5 ≤ Real.exp radius := by
    calc (1 + radius / 5) ^ 5
        ≤ (Real.exp (radius / 5)) ^ 5 := by gcongr
      _ = Real.exp ((5 : ℕ) * (radius / 5)) := (Real.exp_nat_mul (radius / 5) 5).symm
      _ = Real.exp radius := by congr 1; push_cast; ring
  have h3 : (1 + radius) ^ 5 ≤ 5 ^ 5 * Real.exp radius := by
    have hlin : 1 + radius ≤ 5 * (1 + radius / 5) := by linarith
    calc (1 + radius) ^ 5
        ≤ (5 * (1 + radius / 5)) ^ 5 := by gcongr
      _ = 5 ^ 5 * (1 + radius / 5) ^ 5 := mul_pow _ _ _
      _ ≤ 5 ^ 5 * Real.exp radius := by gcongr
  have h4 : -(radius ^ 2 / 4) ≤ 1 - radius := by
    nlinarith [sq_nonneg (radius - 2)]
  have h5 : Real.exp (-(radius ^ 2 / 4)) ≤ Real.exp 1 * Real.exp (-radius) := by
    calc Real.exp (-(radius ^ 2 / 4))
        ≤ Real.exp (1 - radius) := Real.exp_le_exp.mpr h4
      _ = Real.exp 1 * Real.exp (-radius) := by rw [sub_eq_add_neg, Real.exp_add]
  have h6 : (1 + radius) ^ 5 * Real.exp (-(radius ^ 2 / 4)) ≤ 5 ^ 5 * Real.exp 1 := by
    calc (1 + radius) ^ 5 * Real.exp (-(radius ^ 2 / 4))
        ≤ (5 ^ 5 * Real.exp radius) * (Real.exp 1 * Real.exp (-radius)) := by gcongr
      _ = 5 ^ 5 * Real.exp 1 * (Real.exp radius * Real.exp (-radius)) := by ring
      _ = 5 ^ 5 * Real.exp 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hpos : (0 : ℝ) < (1 + radius) ^ 4 := by positivity
  calc (1 + radius) * Real.exp (-(radius ^ 2 / 4))
      = ((1 + radius) ^ 5 * Real.exp (-(radius ^ 2 / 4))) * ((1 + radius) ^ 4)⁻¹ := by
        field_simp [hpos.ne']
    _ ≤ (5 ^ 5 * Real.exp 1) * ((1 + radius) ^ 4)⁻¹ := by gcongr

/-- The weighted Gaussian `(1 + ‖z‖) exp(-‖z‖² / 4)` is integrable on `ℂ`. -/
private lemma integrable_one_add_norm_gaussian :
    Integrable (fun point : ℂ => (1 + ‖point‖) * Real.exp (-(‖point‖ ^ 2 / 4))) := by
  have hcont : Continuous (fun point : ℂ => (1 + ‖point‖) * Real.exp (-(‖point‖ ^ 2 / 4))) :=
    (continuous_const.add continuous_norm).mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).div_const 4).neg)
  refine (integrable_decay_zero (5 ^ 5 * Real.exp 1)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun point => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_mul_exp_neg_sq_div_four_le ‖point‖ (norm_nonneg point)

/-- The factored Gaussian majorant on pairs of shifts is integrable. -/
private lemma integrable_gaussian_prod :
    Integrable (fun shifts : ℂ × ℂ =>
      ((2 * Real.pi)⁻¹ ^ 3) *
        (((1 + ‖shifts.1‖) * Real.exp (-(‖shifts.1‖ ^ 2 / 4))) *
          ((1 + ‖shifts.2‖) * Real.exp (-(‖shifts.2‖ ^ 2 / 4))))) :=
  (integrable_one_add_norm_gaussian.mul_prod integrable_one_add_norm_gaussian).const_mul _

/-- The weighted three-point kernel norm is bounded by the factored Gaussian majorant. -/
private lemma norm_kernelTriple_mul_le_majorant {alpha beta : ℂ × ℂ → ℝ}
    (hbound : ∀ shifts : ℂ × ℂ, |alpha shifts| * |beta shifts| ≤ ‖shifts.1‖ * ‖shifts.2‖)
    (shifts : ℂ × ℂ) :
    ‖kernelTriple shifts.1 shifts.2‖ * (|alpha shifts| * |beta shifts|) ≤
      ((2 * Real.pi)⁻¹ ^ 3) *
        (((1 + ‖shifts.1‖) * Real.exp (-(‖shifts.1‖ ^ 2 / 4))) *
          ((1 + ‖shifts.2‖) * Real.exp (-(‖shifts.2‖ ^ 2 / 4)))) := by
  calc ‖kernelTriple shifts.1 shifts.2‖ * (|alpha shifts| * |beta shifts|)
      ≤ (((2 * Real.pi)⁻¹ ^ 3) * Real.exp (-(‖shifts.1‖ ^ 2 / 4)) *
          Real.exp (-(‖shifts.2‖ ^ 2 / 4))) * (‖shifts.1‖ * ‖shifts.2‖) :=
        mul_le_mul (norm_kernelTriple_le shifts.1 shifts.2) (hbound shifts)
          (by positivity) (by positivity)
    _ = ((2 * Real.pi)⁻¹ ^ 3) *
          ((‖shifts.1‖ * Real.exp (-(‖shifts.1‖ ^ 2 / 4))) *
            (‖shifts.2‖ * Real.exp (-(‖shifts.2‖ ^ 2 / 4)))) := by ring
    _ ≤ ((2 * Real.pi)⁻¹ ^ 3) *
          (((1 + ‖shifts.1‖) * Real.exp (-(‖shifts.1‖ ^ 2 / 4))) *
            ((1 + ‖shifts.2‖) * Real.exp (-(‖shifts.2‖ ^ 2 / 4)))) := by
        gcongr <;> linarith

/-- One term of the shifted corner integrand before integrating over the base point. -/
private noncomputable def cornerIntegrand (height : ℝ) (alpha beta : ℂ × ℂ → ℝ)
    (base : ℂ) (shifts : ℂ × ℂ) : ℂ :=
  kernelTriple shifts.1 shifts.2 *
    (((stepDiff (alpha shifts) base.re : ℝ) : ℂ) *
      ((stepDiff (beta shifts) (base.im - height) : ℝ) : ℂ))

/-- The corner integrand is jointly measurable in the base point and shift pair. -/
private lemma measurable_cornerIntegrand_uncurry (height : ℝ) {alpha beta : ℂ × ℂ → ℝ}
    (halpha : Measurable alpha) (hbeta : Measurable beta) :
    Measurable (Function.uncurry (cornerIntegrand height alpha beta)) := by
  have hk : Measurable fun triple : ℂ × (ℂ × ℂ) => kernelTriple triple.2.1 triple.2.2 :=
    continuous_kernelTriple.measurable.comp measurable_snd
  have h1 : Measurable fun triple : ℂ × (ℂ × ℂ) =>
      ((stepDiff (alpha triple.2) triple.1.re : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_stepDiff_uncurry.comp
        ((halpha.comp measurable_snd).prodMk (Complex.continuous_re.measurable.comp measurable_fst)))
  have h2 : Measurable fun triple : ℂ × (ℂ × ℂ) =>
      ((stepDiff (beta triple.2) (triple.1.im - height) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_stepDiff_uncurry.comp
        ((hbeta.comp measurable_snd).prodMk
          ((Complex.continuous_im.measurable.comp measurable_fst).sub measurable_const)))
  exact hk.mul (h1.mul h2)

/-- For each fixed base point, the corner integrand is integrable in the shift pair. -/
private lemma integrable_cornerIntegrand_shifts (height : ℝ) {alpha beta : ℂ × ℂ → ℝ}
    (halpha : Measurable alpha) (hbeta : Measurable beta) (base : ℂ) :
    Integrable (fun shifts : ℂ × ℂ => cornerIntegrand height alpha beta base shifts) := by
  have h1 : Measurable (fun shifts : ℂ × ℂ => ((stepDiff (alpha shifts) base.re : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_stepDiff_uncurry.comp (halpha.prodMk measurable_const))
  have h2 : Measurable (fun shifts : ℂ × ℂ =>
      ((stepDiff (beta shifts) (base.im - height) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_stepDiff_uncurry.comp (hbeta.prodMk measurable_const))
  have hmeas : Measurable (fun shifts : ℂ × ℂ => cornerIntegrand height alpha beta base shifts) :=
    continuous_kernelTriple.measurable.mul (h1.mul h2)
  refine integrable_gaussian_prod.mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun shifts => ?_)
  have hnorm : ‖cornerIntegrand height alpha beta base shifts‖ ≤ ‖kernelTriple shifts.1 shifts.2‖ := by
    unfold cornerIntegrand
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖kernelTriple shifts.1 shifts.2‖ *
          (|stepDiff (alpha shifts) base.re| * |stepDiff (beta shifts) (base.im - height)|)
        ≤ ‖kernelTriple shifts.1 shifts.2‖ * (1 * 1) := by
          gcongr
          · exact abs_stepDiff_le_one _ _
          · exact abs_stepDiff_le_one _ _
      _ = ‖kernelTriple shifts.1 shifts.2‖ := by ring
  calc ‖cornerIntegrand height alpha beta base shifts‖
      ≤ ‖kernelTriple shifts.1 shifts.2‖ := hnorm
    _ ≤ ((2 * Real.pi)⁻¹ ^ 3) * Real.exp (-(‖shifts.1‖ ^ 2 / 4)) *
          Real.exp (-(‖shifts.2‖ ^ 2 / 4)) := norm_kernelTriple_le shifts.1 shifts.2
    _ = ((2 * Real.pi)⁻¹ ^ 3) *
          ((1 * Real.exp (-(‖shifts.1‖ ^ 2 / 4))) * (1 * Real.exp (-(‖shifts.2‖ ^ 2 / 4)))) := by
        ring
    _ ≤ ((2 * Real.pi)⁻¹ ^ 3) *
          (((1 + ‖shifts.1‖) * Real.exp (-(‖shifts.1‖ ^ 2 / 4))) *
            ((1 + ‖shifts.2‖) * Real.exp (-(‖shifts.2‖ ^ 2 / 4)))) := by
        gcongr <;> linarith [norm_nonneg shifts.1, norm_nonneg shifts.2]

/-- For fixed shifts, the corner integrand is integrable in the base point. -/
private lemma integrable_cornerIntegrand_base (height : ℝ) (alpha beta : ℂ × ℂ → ℝ)
    (shifts : ℂ × ℂ) :
    Integrable (fun base : ℂ => cornerIntegrand height alpha beta base shifts) := by
  have h1 : Integrable (fun coord : ℝ => ((stepDiff (alpha shifts) coord : ℝ) : ℂ)) := by
    simpa using Complex.ofRealCLM.integrable_comp (integrable_stepDiff (alpha shifts))
  have h2 : Integrable (fun coord : ℝ => ((stepDiff (beta shifts) (coord - height) : ℝ) : ℂ)) := by
    simpa using Complex.ofRealCLM.integrable_comp (integrable_stepDiff_sub (beta shifts) height)
  have hprod : Integrable (fun pair : ℝ × ℝ =>
      ((stepDiff (alpha shifts) pair.1 : ℝ) : ℂ) *
        ((stepDiff (beta shifts) (pair.2 - height) : ℝ) : ℂ)) :=
    h1.mul_prod h2
  have hcomp : Integrable (fun base : ℂ =>
      ((stepDiff (alpha shifts) base.re : ℝ) : ℂ) *
        ((stepDiff (beta shifts) (base.im - height) : ℝ) : ℂ)) :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod
  exact hcomp.const_mul (kernelTriple shifts.1 shifts.2)

/-- Integrating the norm of the corner integrand over the base point gives `‖P‖ |α| |β|`. -/
private lemma integral_norm_cornerIntegrand_base (height : ℝ) (alpha beta : ℂ × ℂ → ℝ)
    (shifts : ℂ × ℂ) :
    ∫ base : ℂ, ‖cornerIntegrand height alpha beta base shifts‖ =
      ‖kernelTriple shifts.1 shifts.2‖ * (|alpha shifts| * |beta shifts|) := by
  have hnorm : ∀ base : ℂ,
      ‖cornerIntegrand height alpha beta base shifts‖ =
        ‖kernelTriple shifts.1 shifts.2‖ *
          (|stepDiff (alpha shifts) base.re| *
            |stepDiff (beta shifts) (base.im - height)|) := by
    intro base
    unfold cornerIntegrand
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm]
  rw [integral_const_mul]
  congr 1
  have hreal := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun pair : ℝ × ℝ =>
      |stepDiff (alpha shifts) pair.1| * |stepDiff (beta shifts) (pair.2 - height)|)
  change ∫ base : ℂ,
      |stepDiff (alpha shifts) (Complex.measurableEquivRealProd base).1| *
        |stepDiff (beta shifts) ((Complex.measurableEquivRealProd base).2 - height)| =
    |alpha shifts| * |beta shifts|
  rw [hreal, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (fun coord : ℝ => |stepDiff (alpha shifts) coord|)
      (fun coord : ℝ => |stepDiff (beta shifts) (coord - height)|),
    integral_abs_stepDiff, integral_abs_stepDiff_sub]

/-- Integrating the corner integrand over the base point yields `P * (α * β)`. -/
private lemma integral_cornerIntegrand_base (height : ℝ) (alpha beta : ℂ × ℂ → ℝ)
    (shifts : ℂ × ℂ) :
    ∫ base : ℂ, cornerIntegrand height alpha beta base shifts =
      kernelTriple shifts.1 shifts.2 * (((alpha shifts : ℝ) : ℂ) * ((beta shifts : ℝ) : ℂ)) := by
  unfold cornerIntegrand
  rw [integral_const_mul]
  congr 1
  have hreal := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun pair : ℝ × ℝ =>
      ((stepDiff (alpha shifts) pair.1 : ℝ) : ℂ) *
        ((stepDiff (beta shifts) (pair.2 - height) : ℝ) : ℂ))
  change ∫ base : ℂ,
      ((stepDiff (alpha shifts) (Complex.measurableEquivRealProd base).1 : ℝ) : ℂ) *
        ((stepDiff (beta shifts) ((Complex.measurableEquivRealProd base).2 - height) : ℝ) : ℂ) =
    ((alpha shifts : ℝ) : ℂ) * ((beta shifts : ℝ) : ℂ)
  rw [hreal, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (fun coord : ℝ => ((stepDiff (alpha shifts) coord : ℝ) : ℂ))
      (fun coord : ℝ => ((stepDiff (beta shifts) (coord - height) : ℝ) : ℂ)),
    integral_stepDiff_complex, integral_stepDiff_sub_complex]

/-- The corner integrand is jointly integrable on base point and shift pair. -/
private lemma integrable_cornerIntegrand_uncurry (height : ℝ) {alpha beta : ℂ × ℂ → ℝ}
    (halpha : Measurable alpha) (hbeta : Measurable beta)
    (hbound : ∀ shifts : ℂ × ℂ, |alpha shifts| * |beta shifts| ≤ ‖shifts.1‖ * ‖shifts.2‖) :
    Integrable (Function.uncurry (cornerIntegrand height alpha beta)) (volume.prod volume) := by
  rw [integrable_prod_iff' (measurable_cornerIntegrand_uncurry height halpha hbeta).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall (integrable_cornerIntegrand_base height alpha beta), ?_⟩
  simp_rw [Function.uncurry_apply_pair, integral_norm_cornerIntegrand_base]
  have hmeas : Measurable (fun shifts : ℂ × ℂ =>
      ‖kernelTriple shifts.1 shifts.2‖ * (|alpha shifts| * |beta shifts|)) :=
    continuous_kernelTriple.norm.measurable.mul
      ((continuous_abs.measurable.comp halpha).mul (continuous_abs.measurable.comp hbeta))
  refine integrable_gaussian_prod.mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun shifts => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_kernelTriple_mul_le_majorant hbound shifts

/-- The integrated weight times the three-point kernel is integrable on shift pairs. -/
private lemma integrable_kernelTriple_mul_weight {alpha beta : ℂ × ℂ → ℝ}
    (halpha : Measurable alpha) (hbeta : Measurable beta)
    (hbound : ∀ shifts : ℂ × ℂ, |alpha shifts| * |beta shifts| ≤ ‖shifts.1‖ * ‖shifts.2‖) :
    Integrable (fun shifts : ℂ × ℂ =>
      kernelTriple shifts.1 shifts.2 *
        (((alpha shifts : ℝ) : ℂ) * ((beta shifts : ℝ) : ℂ))) := by
  have hmeas : Measurable (fun shifts : ℂ × ℂ =>
      kernelTriple shifts.1 shifts.2 *
        (((alpha shifts : ℝ) : ℂ) * ((beta shifts : ℝ) : ℂ))) :=
    continuous_kernelTriple.measurable.mul
      ((Complex.continuous_ofReal.measurable.comp halpha).mul
        (Complex.continuous_ofReal.measurable.comp hbeta))
  refine integrable_gaussian_prod.mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun shifts => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact norm_kernelTriple_mul_le_majorant hbound shifts

/-- The antisymmetrized corner integrand for the horizontal cut at `height`. -/
private noncomputable def commIntegrand (height : ℝ) (base : ℂ) (shifts : ℂ × ℂ) : ℂ :=
  cornerIntegrand height (fun pair => pair.1.re) (fun pair => pair.2.im) base shifts -
    cornerIntegrand height (fun pair => pair.2.re) (fun pair => pair.1.im) base shifts

/-- Rewrites the `cutRe`-then-`cutIm` iterated shift integral as a product integral. -/
private lemma integral_shift_cutRe_cutIm (height : ℝ) (base : ℂ) :
    (∫ shiftA : ℂ, ∫ shiftC : ℂ,
      kernelTriple shiftA shiftC *
        (((cutRe 0 (base + shiftA) - cutRe 0 base : ℝ) : ℂ) *
          ((cutIm height (base + shiftC) - cutIm height base : ℝ) : ℂ))) =
    ∫ shifts : ℂ × ℂ,
      cornerIntegrand height (fun pair => pair.1.re) (fun pair => pair.2.im) base shifts := by
  have hint : Integrable (fun shifts : ℂ × ℂ =>
      cornerIntegrand height (fun pair => pair.1.re) (fun pair => pair.2.im) base shifts) :=
    integrable_cornerIntegrand_shifts height
      (Complex.continuous_re.measurable.comp measurable_fst)
      (Complex.continuous_im.measurable.comp measurable_snd) base
  rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun shiftA =>
    integral_congr_ae (Filter.Eventually.of_forall fun shiftC => ?_))
  unfold cornerIntegrand
  dsimp only
  rw [cutRe_sub_eq_stepDiff, cutIm_sub_eq_stepDiff]

/-- Rewrites the `cutIm`-then-`cutRe` iterated shift integral as a product integral. -/
private lemma integral_shift_cutIm_cutRe (height : ℝ) (base : ℂ) :
    (∫ shiftA : ℂ, ∫ shiftC : ℂ,
      kernelTriple shiftA shiftC *
        (((cutIm height (base + shiftA) - cutIm height base : ℝ) : ℂ) *
          ((cutRe 0 (base + shiftC) - cutRe 0 base : ℝ) : ℂ))) =
    ∫ shifts : ℂ × ℂ,
      cornerIntegrand height (fun pair => pair.2.re) (fun pair => pair.1.im) base shifts := by
  have hint : Integrable (fun shifts : ℂ × ℂ =>
      cornerIntegrand height (fun pair => pair.2.re) (fun pair => pair.1.im) base shifts) :=
    integrable_cornerIntegrand_shifts height
      (Complex.continuous_re.measurable.comp measurable_snd)
      (Complex.continuous_im.measurable.comp measurable_fst) base
  rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun shiftA =>
    integral_congr_ae (Filter.Eventually.of_forall fun shiftC => ?_))
  unfold cornerIntegrand
  dsimp only
  rw [cutRe_sub_eq_stepDiff, cutIm_sub_eq_stepDiff]
  ring

/-- The coherent-state expectation of the corner commutator as a shift-pair integral. -/
private lemma braket_commOp_eq (height : ℝ) (base : ℂ) :
    braket (coherentState base) (commOp (cutRe 0) (cutIm height) (coherentState base)) =
      (2 * Real.pi : ℂ) * ∫ shifts : ℂ × ℂ, commIntegrand height base shifts := by
  have hf := unit_cutRe 0
  have hg := unit_cutIm height
  have hint1 : Integrable (fun shifts : ℂ × ℂ =>
      cornerIntegrand height (fun pair => pair.1.re) (fun pair => pair.2.im) base shifts) :=
    integrable_cornerIntegrand_shifts height
      (Complex.continuous_re.measurable.comp measurable_fst)
      (Complex.continuous_im.measurable.comp measurable_snd) base
  have hint2 : Integrable (fun shifts : ℂ × ℂ =>
      cornerIntegrand height (fun pair => pair.2.re) (fun pair => pair.1.im) base shifts) :=
    integrable_cornerIntegrand_shifts height
      (Complex.continuous_re.measurable.comp measurable_snd)
      (Complex.continuous_im.measurable.comp measurable_fst) base
  rw [commOp_shift hf hg (isLLL_coherentState base) base,
    braket_sub_right (memLp_coherentState base)
      (memLp_toeplitz_shift_two_coherentState hf hg base)
      (memLp_toeplitz_shift_two_coherentState hg hf base),
    braket_toeplitz_shift_two hf hg base, braket_toeplitz_shift_two hg hf base, ← mul_sub]
  congr 1
  rw [integral_shift_cutRe_cutIm, integral_shift_cutIm_cutRe, ← integral_sub hint1 hint2]
  rfl

/-- The real-pair integrand appearing in `bergmanChernTrace`. -/
private noncomputable def chernIntegrand (first second : ℝ × ℝ) : ℂ :=
  Complex.exp (-((((first.1 ^ 2 + first.2 ^ 2 + second.1 ^ 2 + second.2 ^ 2 -
    (first.1 * second.1 + first.2 * second.2)) / 2 : ℝ) : ℂ)) -
    (Complex.I / 2) * ((first.1 * second.2 - first.2 * second.1 : ℝ) : ℂ)) *
    ((first.1 * second.2 - first.2 * second.1 : ℝ) : ℂ)

/-- The complex-pair Chern integrand matches the real-pair integrand of `bergmanChernTrace`. -/
private lemma kernelTriple_mul_area_eq (shiftA shiftC : ℂ) :
    kernelTriple shiftA shiftC *
      (((shiftA.re : ℝ) : ℂ) * ((shiftC.im : ℝ) : ℂ) -
        ((shiftC.re : ℝ) : ℂ) * ((shiftA.im : ℝ) : ℂ)) =
    (1 / ((2 * Real.pi : ℂ) ^ 3)) *
      chernIntegrand (Complex.measurableEquivRealProd shiftA)
        (Complex.measurableEquivRealProd shiftC) := by
  unfold kernelTriple chernIntegrand
  have hsum : Complex.normSq shiftA + Complex.normSq shiftC =
      shiftA.re ^ 2 + shiftA.im ^ 2 + shiftC.re ^ 2 + shiftC.im ^ 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    ring
  have harea : ((shiftA.re : ℝ) : ℂ) * ((shiftC.im : ℝ) : ℂ) -
      ((shiftC.re : ℝ) : ℂ) * ((shiftA.im : ℝ) : ℂ) =
      ((shiftA.re * shiftC.im - shiftA.im * shiftC.re : ℝ) : ℂ) := by
    push_cast
    ring
  change (1 / ((2 * Real.pi : ℂ) ^ 3)) *
      Complex.exp (-((((Complex.normSq shiftA + Complex.normSq shiftC -
        (shiftA.re * shiftC.re + shiftA.im * shiftC.im)) / 2 : ℝ) : ℂ)) -
        (Complex.I / 2) * ((shiftA.re * shiftC.im - shiftA.im * shiftC.re : ℝ) : ℂ)) *
      (((shiftA.re : ℝ) : ℂ) * ((shiftC.im : ℝ) : ℂ) -
        ((shiftC.re : ℝ) : ℂ) * ((shiftA.im : ℝ) : ℂ)) =
    (1 / ((2 * Real.pi : ℂ) ^ 3)) *
      (Complex.exp (-((((shiftA.re ^ 2 + shiftA.im ^ 2 + shiftC.re ^ 2 + shiftC.im ^ 2 -
        (shiftA.re * shiftC.re + shiftA.im * shiftC.im)) / 2 : ℝ) : ℂ)) -
        (Complex.I / 2) * ((shiftA.re * shiftC.im - shiftA.im * shiftC.re : ℝ) : ℂ)) *
        ((shiftA.re * shiftC.im - shiftA.im * shiftC.re : ℝ) : ℂ))
  rw [hsum, harea, mul_assoc]

/-- The complex-plane double integral equals `bergmanChernTrace`. -/
private lemma integral_kernelTriple_area_eq_trace :
    (∫ shiftA : ℂ, ∫ shiftC : ℂ,
      kernelTriple shiftA shiftC *
        (((shiftA.re : ℝ) : ℂ) * ((shiftC.im : ℝ) : ℂ) -
          ((shiftC.re : ℝ) : ℂ) * ((shiftA.im : ℝ) : ℂ))) =
      bergmanChernTrace := by
  simp_rw [kernelTriple_mul_area_eq, integral_const_mul]
  unfold bergmanChernTrace
  congr 1
  have hinner : ∀ shiftA : ℂ,
      (∫ shiftC : ℂ, chernIntegrand (Complex.measurableEquivRealProd shiftA)
          (Complex.measurableEquivRealProd shiftC)) =
        ∫ second : ℝ × ℝ, chernIntegrand (Complex.measurableEquivRealProd shiftA) second :=
    fun shiftA => Complex.volume_preserving_equiv_real_prod.integral_comp'
      (fun second : ℝ × ℝ => chernIntegrand (Complex.measurableEquivRealProd shiftA) second)
  simp_rw [hinner]
  exact Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun first : ℝ × ℝ => ∫ second : ℝ × ℝ, chernIntegrand first second)

/-- The antisymmetrized corner integrand is jointly integrable on base point and shift pair. -/
private lemma integrable_commIntegrand_uncurry (height : ℝ) :
    Integrable (Function.uncurry (commIntegrand height)) (volume.prod volume) := by
  have halpha1 : Measurable (fun pair : ℂ × ℂ => pair.1.re) :=
    Complex.continuous_re.measurable.comp measurable_fst
  have hbeta1 : Measurable (fun pair : ℂ × ℂ => pair.2.im) :=
    Complex.continuous_im.measurable.comp measurable_snd
  have halpha2 : Measurable (fun pair : ℂ × ℂ => pair.2.re) :=
    Complex.continuous_re.measurable.comp measurable_snd
  have hbeta2 : Measurable (fun pair : ℂ × ℂ => pair.1.im) :=
    Complex.continuous_im.measurable.comp measurable_fst
  have hbd1 : ∀ shifts : ℂ × ℂ, |shifts.1.re| * |shifts.2.im| ≤ ‖shifts.1‖ * ‖shifts.2‖ :=
    fun shifts => mul_le_mul (Complex.abs_re_le_norm shifts.1) (Complex.abs_im_le_norm shifts.2)
      (abs_nonneg _) (norm_nonneg _)
  have hbd2 : ∀ shifts : ℂ × ℂ, |shifts.2.re| * |shifts.1.im| ≤ ‖shifts.1‖ * ‖shifts.2‖ :=
    fun shifts => by
      rw [mul_comm |shifts.2.re|]
      exact mul_le_mul (Complex.abs_im_le_norm shifts.1) (Complex.abs_re_le_norm shifts.2)
        (abs_nonneg _) (norm_nonneg _)
  exact (integrable_cornerIntegrand_uncurry height halpha1 hbeta1 hbd1).sub
    (integrable_cornerIntegrand_uncurry height halpha2 hbeta2 hbd2)

/-- The area-weighted three-point kernel is integrable on shift pairs. -/
private lemma integrable_kernelTriple_area :
    Integrable (fun shifts : ℂ × ℂ =>
      kernelTriple shifts.1 shifts.2 *
        (((shifts.1.re : ℝ) : ℂ) * ((shifts.2.im : ℝ) : ℂ) -
          ((shifts.2.re : ℝ) : ℂ) * ((shifts.1.im : ℝ) : ℂ))) := by
  have halpha1 : Measurable (fun pair : ℂ × ℂ => pair.1.re) :=
    Complex.continuous_re.measurable.comp measurable_fst
  have hbeta1 : Measurable (fun pair : ℂ × ℂ => pair.2.im) :=
    Complex.continuous_im.measurable.comp measurable_snd
  have halpha2 : Measurable (fun pair : ℂ × ℂ => pair.2.re) :=
    Complex.continuous_re.measurable.comp measurable_snd
  have hbeta2 : Measurable (fun pair : ℂ × ℂ => pair.1.im) :=
    Complex.continuous_im.measurable.comp measurable_fst
  have hbd1 : ∀ shifts : ℂ × ℂ, |shifts.1.re| * |shifts.2.im| ≤ ‖shifts.1‖ * ‖shifts.2‖ :=
    fun shifts => mul_le_mul (Complex.abs_re_le_norm shifts.1) (Complex.abs_im_le_norm shifts.2)
      (abs_nonneg _) (norm_nonneg _)
  have hbd2 : ∀ shifts : ℂ × ℂ, |shifts.2.re| * |shifts.1.im| ≤ ‖shifts.1‖ * ‖shifts.2‖ :=
    fun shifts => by
      rw [mul_comm |shifts.2.re|]
      exact mul_le_mul (Complex.abs_im_le_norm shifts.1) (Complex.abs_re_le_norm shifts.2)
        (abs_nonneg _) (norm_nonneg _)
  have hsub := (integrable_kernelTriple_mul_weight halpha1 hbeta1 hbd1).sub
    (integrable_kernelTriple_mul_weight halpha2 hbeta2 hbd2)
  refine hsub.congr (Filter.Eventually.of_forall fun shifts => ?_)
  simp only [Pi.sub_apply, mul_sub]

/-- Integrating the antisymmetrized corner integrand over base and shifts gives `bergmanChernTrace`. -/
private lemma integral_commIntegrand_eq_trace (height : ℝ) :
    (∫ base : ℂ, ∫ shifts : ℂ × ℂ, commIntegrand height base shifts) = bergmanChernTrace := by
  rw [integral_integral_swap (integrable_commIntegrand_uncurry height)]
  have hbase : ∀ shifts : ℂ × ℂ,
      (∫ base : ℂ, commIntegrand height base shifts) =
        kernelTriple shifts.1 shifts.2 *
          (((shifts.1.re : ℝ) : ℂ) * ((shifts.2.im : ℝ) : ℂ) -
            ((shifts.2.re : ℝ) : ℂ) * ((shifts.1.im : ℝ) : ℂ)) := fun shifts => by
    unfold commIntegrand
    rw [integral_sub
      (integrable_cornerIntegrand_base height _ _ shifts)
      (integrable_cornerIntegrand_base height _ _ shifts),
      integral_cornerIntegrand_base, integral_cornerIntegrand_base, ← mul_sub]
  simp_rw [hbase]
  rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl,
    integral_prod _ integrable_kernelTriple_area]
  exact integral_kernelTriple_area_eq_trace

/-- The integral over coherent states behind Proposition 4.2, for the operator `C = [Π χ₁ Π, Π χ₂^{(b)} Π]` on `H_LLL`:
`(1/2π) ∫ ⟨k_z, C k_z⟩ d²z = -i/(2π)`. -/
theorem trace_commOp (b : ℝ) : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
    ∫ z, braket (coherentState z) (commOp (cutRe 0) (cutIm b) (coherentState z)) =
      -(Complex.I / (2 * (Real.pi : ℂ))) := by
  simp_rw [braket_commOp_eq b]
  rw [integral_const_mul, ← mul_assoc]
  have hcancel : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (2 * Real.pi : ℂ) = 1 := by
    have hne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    rw [Complex.ofReal_inv]
    push_cast
    exact inv_mul_cancel₀ hne
  rw [hcancel, one_mul, integral_commIntegrand_eq_trace b]
  exact sec4_bergman_chern_commutator_and_geometry.2.2.2.2.1

end LaughlinFQHE.Plane
