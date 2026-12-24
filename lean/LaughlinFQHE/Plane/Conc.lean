/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Bergman
public import LaughlinFQHE.Plane.CoeffDecay
public import LaughlinFQHE.Abstract.DensityFamily

/-!
# Functions concentrated near a point

`Conc D C z u` says `|u(w)| ≤ C (1 + |w - z|)^{-D}`. Coherent states, their first excitations and
frame atoms are concentrated for every `D`, and Toeplitz operators with a symbol that vanishes near `z`
map concentrated functions to small concentrated functions.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- `u` is concentrated at `z`: `|u(w)| ≤ C (1 + |w - z|)^{-D}` for all `w`. -/
def Conc (D : ℕ) (C : ℝ) (z : ℂ) (u : ℂ → ℂ) : Prop := ∀ w, ‖u w‖ ≤ C * ((1 + ‖w - z‖) ^ D)⁻¹

/-- An explicit constant for the polynomial times Gaussian estimate. -/
private noncomputable def concGaussianConstant (order : ℕ) : ℝ :=
  (order.factorial : ℝ) * Real.exp 2

/-- The Gaussian estimate constant is positive. -/
private lemma concGaussianConstant_pos (order : ℕ) :
    0 < concGaussianConstant order := by
  unfold concGaussianConstant
  exact mul_pos (by exact_mod_cast Nat.factorial_pos order) (Real.exp_pos _)

/-- Every polynomial weight is bounded after multiplication by this Gaussian. -/
private lemma conc_gaussian_pow_le (order : ℕ) (radius : ℝ) (hradius : 0 ≤ radius) :
    (1 + radius) ^ order * Real.exp (-(radius ^ 2 / 4)) ≤
      concGaussianConstant order := by
  have factorialPositive : 0 < (order.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos order
  have exponentialEstimate :
      (1 + radius) ^ order / (order.factorial : ℝ) ≤ Real.exp (1 + radius) := by
    apply Real.pow_div_factorial_le_exp <;> positivity
  have polynomialBound :
      (1 + radius) ^ order ≤ (order.factorial : ℝ) * Real.exp (1 + radius) := by
    have estimate := (div_le_iff₀ factorialPositive).mp exponentialEstimate
    simpa only [mul_comm] using estimate
  calc
    (1 + radius) ^ order * Real.exp (-(radius ^ 2 / 4)) ≤
        ((order.factorial : ℝ) * Real.exp (1 + radius)) *
          Real.exp (-(radius ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_right polynomialBound (Real.exp_pos _).le
    _ = (order.factorial : ℝ) *
        Real.exp ((1 + radius) + -(radius ^ 2 / 4)) := by
      rw [mul_assoc, ← Real.exp_add]
    _ ≤ concGaussianConstant order := by
      apply mul_le_mul_of_nonneg_left _ factorialPositive.le
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (radius - 2)]

/-- A multiplicative upper bound can be expressed using a reciprocal. -/
private lemma conc_inverse_bound {value bound base : ℝ} (hbase : 0 < base)
    (hbound : value * base ≤ bound) :
    value ≤ bound * base⁻¹ := by
  simpa only [div_eq_mul_inv] using (le_div_iff₀ hbase).2 hbound

/-- A weighted Gaussian is bounded by the integrable fourth-power decay. -/
private lemma conc_gaussian_weighted (order : ℕ) (radius : ℝ) (hradius : 0 ≤ radius) :
    (1 + radius) ^ order * Real.exp (-(radius ^ 2 / 4)) ≤
      concGaussianConstant (order + 4) * ((1 + radius) ^ 4)⁻¹ := by
  apply conc_inverse_bound (by positivity : 0 < (1 + radius) ^ 4)
  calc
    ((1 + radius) ^ order * Real.exp (-(radius ^ 2 / 4))) *
        (1 + radius) ^ 4 =
        (1 + radius) ^ (order + 4) * Real.exp (-(radius ^ 2 / 4)) := by
      rw [pow_add]
      ring
    _ ≤ concGaussianConstant (order + 4) :=
      conc_gaussian_pow_le (order + 4) radius hradius

/-- Reciprocal polynomial decay decreases as the nonnegative radius increases. -/
private lemma conc_decay_antitone (order : ℕ) {threshold radius : ℝ}
    (hthreshold : 0 ≤ threshold) (hcomparison : threshold ≤ radius) :
    ((1 + radius) ^ order)⁻¹ ≤ ((1 + threshold) ^ order)⁻¹ := by
  have powerBound : (1 + threshold) ^ order ≤ (1 + radius) ^ order :=
    pow_le_pow_left₀ (by positivity) (by linarith) order
  simpa only [one_div] using
    one_div_le_one_div_of_le (by positivity : 0 < (1 + threshold) ^ order) powerBound

/-- The triangle inequality gives a multiplicative bound for one plus distance. -/
private lemma conc_triangle_product (first middle last : ℂ) :
    1 + ‖first - last‖ ≤ (1 + ‖first - middle‖) * (1 + ‖middle - last‖) := by
  have triangle : ‖first - last‖ ≤ ‖first - middle‖ + ‖middle - last‖ := by
    calc
      ‖first - last‖ = ‖(first - middle) + (middle - last)‖ := by
        congr 1
        ring
      _ ≤ _ := norm_add_le _ _
  have productNonnegative :=
    mul_nonneg (norm_nonneg (first - middle)) (norm_nonneg (middle - last))
  nlinarith

/-- Decay along two successive distances bounds decay along their total displacement. -/
private lemma conc_triangle_decay (order : ℕ) (first middle last : ℂ) :
    ((1 + ‖first - middle‖) ^ order)⁻¹ *
        ((1 + ‖middle - last‖) ^ order)⁻¹ ≤
      ((1 + ‖first - last‖) ^ order)⁻¹ := by
  have powerBound :
      (1 + ‖first - last‖) ^ order ≤
        ((1 + ‖first - middle‖) * (1 + ‖middle - last‖)) ^ order :=
    pow_le_pow_left₀ (by positivity) (conc_triangle_product first middle last) order
  have reciprocalBound :=
    one_div_le_one_div_of_le
      (by positivity : 0 < (1 + ‖first - last‖) ^ order) powerBound
  simpa only [one_div, mul_pow, mul_inv_rev, mul_comm] using reciprocalBound

/-- Moving a decay center costs a polynomial weight in the displacement. -/
private lemma conc_triangle_transfer (order : ℕ) (first middle last : ℂ) :
    ((1 + ‖middle - last‖) ^ order)⁻¹ ≤
      (1 + ‖first - middle‖) ^ order * ((1 + ‖first - last‖) ^ order)⁻¹ := by
  have powerBound :
      (1 + ‖first - last‖) ^ order ≤
        ((1 + ‖first - middle‖) * (1 + ‖middle - last‖)) ^ order :=
    pow_le_pow_left₀ (by positivity) (conc_triangle_product first middle last) order
  rw [mul_pow] at powerBound
  have fractionBound :
      (1 : ℝ) / (1 + ‖middle - last‖) ^ order ≤
        (1 + ‖first - middle‖) ^ order / (1 + ‖first - last‖) ^ order :=
    (div_le_div_iff₀ (by positivity) (by positivity)).2
      (by simpa only [one_mul] using powerBound)
  simpa only [div_eq_mul_inv, one_mul] using fractionBound

/-- An integrable decay majorant bounds a complex integral without measurability assumptions. -/
private lemma conc_integral_bound (center : ℂ) {integrand : ℂ → ℂ} {constant : ℝ}
    (bound : ∀ point, ‖integrand point‖ ≤ constant * ((1 + ‖point - center‖) ^ 4)⁻¹) :
    ‖∫ point, integrand point‖ ≤ constant * Abstract.decayInt := by
  calc
    ‖∫ point, integrand point‖ ≤
        ∫ point, constant * ((1 + ‖point - center‖) ^ 4)⁻¹ :=
      norm_integral_le_of_norm_le
        ((Abstract.integrable_decay center).const_mul constant)
        (Eventually.of_forall bound)
    _ = constant * Abstract.decayInt := by
      rw [integral_const_mul, Abstract.integral_decay]

/-- The absolute value of a Fock orbital is its radial polynomial times a Gaussian. -/
private lemma conc_norm_fock (orbital : ℕ) (point : ℂ) :
    ‖fockBargmann orbital point‖ =
      ‖point‖ ^ orbital / fockNorm orbital * Real.exp (-(‖point‖ ^ 2 / 4)) := by
  simp only [fockBargmann_eq, norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (fockNorm_pos orbital), Complex.norm_exp,
    Complex.neg_re, Complex.ofReal_re]

/-- Each Fock orbital has arbitrary polynomial decay. -/
private lemma conc_fock_decay (orbital order : ℕ) (point : ℂ) :
    ‖fockBargmann orbital point‖ ≤
      (concGaussianConstant (orbital + order) / fockNorm orbital) *
        ((1 + ‖point‖) ^ order)⁻¹ := by
  apply conc_inverse_bound (by positivity : 0 < (1 + ‖point‖) ^ order)
  rw [conc_norm_fock]
  have polynomialBound : ‖point‖ ^ orbital ≤ (1 + ‖point‖) ^ orbital :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) orbital
  calc
    (‖point‖ ^ orbital / fockNorm orbital * Real.exp (-(‖point‖ ^ 2 / 4))) *
        (1 + ‖point‖) ^ order =
        (‖point‖ ^ orbital * (1 + ‖point‖) ^ order *
          Real.exp (-(‖point‖ ^ 2 / 4))) / fockNorm orbital := by ring
    _ ≤ ((1 + ‖point‖) ^ (orbital + order) *
        Real.exp (-(‖point‖ ^ 2 / 4))) / fockNorm orbital := by
      apply div_le_div_of_nonneg_right _ (fockNorm_pos orbital).le
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right polynomialBound (by positivity)) (by positivity)
    _ ≤ concGaussianConstant (orbital + order) / fockNorm orbital :=
      div_le_div_of_nonneg_right
        (conc_gaussian_pow_le (orbital + order) ‖point‖ (norm_nonneg _))
        (fockNorm_pos orbital).le

/-- The magnetic translates of a basis function are concentrated, uniformly in the center. -/
theorem conc_magTrans (j D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z, Conc D C z (magTrans z (fockBargmann j)) := by
  refine ⟨concGaussianConstant (j + D) / fockNorm j,
    div_pos (concGaussianConstant_pos _) (fockNorm_pos _), ?_⟩
  intro center point
  simpa only [magTrans, norm_mul, norm_magTrans_phase, one_mul] using
    conc_fock_decay j D (point - center)

/-- The frame atoms are concentrated at their centers. -/
theorem conc_atomFn {η : ℝ → ℝ} (hη : IsCutoff η) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Slot, Conc D C x.center (atomFn η x) := by
  obtain ⟨coefficientBound, coefficientNonnegative, coefficientDecay⟩ :=
    coherentState_decay hη D
  let normalization : ℝ := ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹‖
  have normalizationNonnegative : 0 ≤ normalization := norm_nonneg _
  refine ⟨normalization * coefficientBound + 1, by positivity, ?_⟩
  intro slot point
  have valueFormula :
      atomFn η slot point =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          braket (coherentState point) (atomFn η slot) := by
    rw [← bergProj_eq_braket, bergProj_self (isLLL_atomFn hη slot)]
  calc
    ‖atomFn η slot point‖ =
        normalization * ‖braket (coherentState point) (atomFn η slot)‖ := by
      rw [valueFormula, norm_mul]
    _ ≤ normalization *
        (coefficientBound * ((1 + ‖point - slot.center‖) ^ D)⁻¹) :=
      mul_le_mul_of_nonneg_left (coefficientDecay point slot) normalizationNonnegative
    _ = (normalization * coefficientBound) *
        ((1 + ‖point - slot.center‖) ^ D)⁻¹ := by ring
    _ ≤ (normalization * coefficientBound + 1) *
        ((1 + ‖point - slot.center‖) ^ D)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Vanishing near the center converts half the decay into a small constant. -/
private lemma conc_tail (order : ℕ) {center : ℂ} {distance constant : ℝ}
    {function : ℂ → ℂ} (hdistance : 0 ≤ distance) (hconstant : 0 ≤ constant)
    (hfunction : Conc (2 * order) constant center function)
    (hzero : ∀ point, ‖point - center‖ < distance → function point = 0) :
    Conc order (constant * ((1 + distance) ^ order)⁻¹) center function := by
  intro point
  by_cases nearCenter : ‖point - center‖ < distance
  · rw [hzero point nearCenter, norm_zero]
    positivity
  · have reciprocalBound :=
      conc_decay_antitone order hdistance (le_of_not_gt nearCenter)
    calc
      ‖function point‖ ≤ constant * ((1 + ‖point - center‖) ^ (2 * order))⁻¹ :=
        hfunction point
      _ = constant * ((1 + ‖point - center‖) ^ order)⁻¹ *
          ((1 + ‖point - center‖) ^ order)⁻¹ := by
        rw [two_mul, pow_add, mul_inv_rev]
        ring
      _ ≤ (constant * ((1 + distance) ^ order)⁻¹) *
          ((1 + ‖point - center‖) ^ order)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left reciprocalBound hconstant) (by positivity)

/-- Four powers of decay absorb a symbol of at most linear growth. -/
private lemma conc_growth_product (order : ℕ) {center : ℂ} {constant : ℝ}
    {function : ℂ → ℂ} {symbol : ℂ → ℝ} (hconstant : 0 ≤ constant)
    (hfunction : Conc (order + 4) constant center function)
    (hsymbol : ∀ point, |symbol point| ≤ 2 * (1 + ‖point - center‖)) :
    Conc order (2 * constant) center (fun point => (symbol point : ℂ) * function point) := by
  intro point
  let base : ℝ := 1 + ‖point - center‖
  have baseOne : 1 ≤ base := by
    dsimp [base]
    linarith [norm_nonneg (point - center)]
  have basePositive : 0 < base := by linarith
  have basePower : base ≤ base ^ 4 := by
    nlinarith [sq_nonneg (base - 1), sq_nonneg (base ^ 2 - 1)]
  have symbolBound : |symbol point| ≤ 2 * base ^ 4 :=
    (hsymbol point).trans (mul_le_mul_of_nonneg_left basePower (by norm_num))
  calc
    ‖(symbol point : ℂ) * function point‖ = |symbol point| * ‖function point‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (2 * base ^ 4) * (constant * (base ^ (order + 4))⁻¹) :=
      mul_le_mul symbolBound (hfunction point) (norm_nonneg _) (by positivity)
    _ = (2 * constant * (base ^ order)⁻¹) * (base ^ 4 * (base ^ 4)⁻¹) := by
      rw [pow_add, mul_inv_rev]
      ring
    _ = 2 * constant * (base ^ order)⁻¹ := by
      rw [mul_inv_cancel₀ (by positivity : base ^ 4 ≠ 0), mul_one]

/-- The Bergman integrand has an integrable decay majorant with the desired center weight. -/
private lemma conc_kernel_majorant (order : ℕ) (center : ℂ) (constant : ℝ)
    (function : ℂ → ℂ) (hconstant : 0 ≤ constant)
    (hfunction : Conc order constant center function) (point integrationPoint : ℂ) :
    ‖bergmanKernel point integrationPoint * function integrationPoint‖ ≤
      ((2 * Real.pi)⁻¹ * concGaussianConstant (order + 4) * constant *
        ((1 + ‖point - center‖) ^ order)⁻¹) *
          ((1 + ‖integrationPoint - point‖) ^ 4)⁻¹ := by
  have transfer := conc_triangle_transfer order point integrationPoint center
  have gaussian :=
    conc_gaussian_weighted order ‖point - integrationPoint‖ (norm_nonneg _)
  rw [norm_mul, norm_bergmanKernel]
  calc
    ((2 * Real.pi)⁻¹ * Real.exp (-(‖point - integrationPoint‖ ^ 2 / 4))) *
        ‖function integrationPoint‖ ≤
        ((2 * Real.pi)⁻¹ * Real.exp (-(‖point - integrationPoint‖ ^ 2 / 4))) *
          (constant * ((1 + ‖integrationPoint - center‖) ^ order)⁻¹) :=
      mul_le_mul_of_nonneg_left (hfunction integrationPoint) (by positivity)
    _ ≤ ((2 * Real.pi)⁻¹ * Real.exp (-(‖point - integrationPoint‖ ^ 2 / 4))) *
        (constant * ((1 + ‖point - integrationPoint‖) ^ order *
          ((1 + ‖point - center‖) ^ order)⁻¹)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left transfer hconstant) (by positivity)
    _ = ((2 * Real.pi)⁻¹ * constant * ((1 + ‖point - center‖) ^ order)⁻¹) *
        ((1 + ‖point - integrationPoint‖) ^ order *
          Real.exp (-(‖point - integrationPoint‖ ^ 2 / 4))) := by ring
    _ ≤ ((2 * Real.pi)⁻¹ * constant * ((1 + ‖point - center‖) ^ order)⁻¹) *
        (concGaussianConstant (order + 4) *
          ((1 + ‖point - integrationPoint‖) ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_left gaussian (by positivity)
    _ = _ := by
      rw [norm_sub_rev integrationPoint point]
      ring

/-- The Bergman projection preserves each polynomial concentration estimate. -/
private lemma conc_projection_bound (order : ℕ) :
    ∃ projectionConstant : ℝ, 0 < projectionConstant ∧
      ∀ (center : ℂ) (constant : ℝ) (function : ℂ → ℂ), 0 ≤ constant →
        Conc order constant center function →
          Conc order (projectionConstant * constant) center (bergProj function) := by
  let kernelConstant : ℝ := (2 * Real.pi)⁻¹ * concGaussianConstant (order + 4)
  have kernelPositive : 0 < kernelConstant := by
    exact mul_pos (by positivity) (concGaussianConstant_pos _)
  have decayNonnegative := Abstract.decayInt_nonneg
  refine ⟨kernelConstant * (Abstract.decayInt + 1),
    mul_pos kernelPositive (by linarith), ?_⟩
  intro center constant function hconstant hfunction point
  change ‖∫ integrationPoint, bergmanKernel point integrationPoint * function integrationPoint‖ ≤ _
  calc
    _ ≤ (kernelConstant * constant * ((1 + ‖point - center‖) ^ order)⁻¹) *
        Abstract.decayInt :=
      conc_integral_bound point
        (fun integrationPoint =>
          conc_kernel_majorant order center constant function hconstant hfunction
            point integrationPoint)
    _ = (kernelConstant * Abstract.decayInt) * constant *
        ((1 + ‖point - center‖) ^ order)⁻¹ := by ring
    _ ≤ (kernelConstant * (Abstract.decayInt + 1)) * constant *
        ((1 + ‖point - center‖) ^ order)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hconstant
      exact mul_le_mul_of_nonneg_left (by linarith) kernelPositive.le

/-- The projection keeps concentration. A symbol `g` of linear growth that vanishes on the disk of
radius `d` around `z` gives the additional factor `(1 + d)^{-D}`. -/
theorem conc_toeplitz (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (z : ℂ) (d C : ℝ) (u : ℂ → ℂ) (g : ℂ → ℝ),
    0 ≤ d → 0 ≤ C → Conc (2 * D + 4) C z u → (∀ w, |g w| ≤ 2 * (1 + ‖w - z‖)) →
      (∀ w, ‖w - z‖ < d → g w = 0) → Conc D (c * C * ((1 + d) ^ D)⁻¹) z (toeplitz g u) := by
  obtain ⟨projectionConstant, projectionPositive, projectionEstimate⟩ :=
    conc_projection_bound D
  refine ⟨projectionConstant * 2, mul_pos projectionPositive (by norm_num), ?_⟩
  intro center distance constant function symbol hdistance hconstant hfunction hsymbol hzero
  have productBound :
      Conc (2 * D) (2 * constant) center
        (fun point => (symbol point : ℂ) * function point) :=
    conc_growth_product (2 * D) hconstant hfunction hsymbol
  have tailBound :=
    conc_tail D hdistance (by positivity : 0 ≤ 2 * constant) productBound
      (fun point hpoint => by simp only [hzero point hpoint, Complex.ofReal_zero, zero_mul])
  have projected :=
    projectionEstimate center (2 * constant * ((1 + distance) ^ D)⁻¹)
      (fun point => (symbol point : ℂ) * function point) (by positivity) tailBound
  simpa only [toeplitz, mul_assoc] using projected

/-- A bounded factor that vanishes on the disk of radius `d` around `z` gives `(1 + d)^{-D}`. -/
theorem conc_mul (D : ℕ) {z : ℂ} {d C : ℝ} {u : ℂ → ℂ} {g : ℂ → ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hu : Conc (2 * D) C z u) (hg : ∀ w, |g w| ≤ 1) (h0 : ∀ w, ‖w - z‖ < d → g w = 0) :
    Conc D (C * ((1 + d) ^ D)⁻¹) z fun w => (g w : ℂ) * u w := by
  apply conc_tail D hd hC
  · intro point
    calc
      ‖(g point : ℂ) * u point‖ = |g point| * ‖u point‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * (C * ((1 + ‖point - z‖) ^ (2 * D))⁻¹) :=
        mul_le_mul (hg point) (hu point) (norm_nonneg _) (by norm_num)
      _ = C * ((1 + ‖point - z‖) ^ (2 * D))⁻¹ := one_mul _
  · intro point hpoint
    simp only [h0 point hpoint, Complex.ofReal_zero, zero_mul]

/-- Squaring fourth-order concentration still leaves an integrable decay majorant. -/
private lemma conc_square_majorant (center : ℂ) (constant : ℝ) (function : ℂ → ℂ)
    (hconstant : 0 ≤ constant) (hfunction : Conc 4 constant center function) (point : ℂ) :
    ‖function point‖ ^ 2 ≤ constant ^ 2 * ((1 + ‖point - center‖) ^ 4)⁻¹ := by
  let weight : ℝ := ((1 + ‖point - center‖) ^ 4)⁻¹
  have weightNonnegative : 0 ≤ weight := by
    dsimp [weight]
    positivity
  have weightLeOne : weight ≤ 1 := by
    simpa only [add_zero, one_pow, inv_one] using
      conc_decay_antitone 4 (le_rfl : (0 : ℝ) ≤ 0) (norm_nonneg (point - center))
  have valueBound : ‖function point‖ ≤ constant * weight := hfunction point
  calc
    ‖function point‖ ^ 2 ≤ (constant * weight) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) valueBound 2
    _ = constant ^ 2 * weight * weight := by ring
    _ ≤ constant ^ 2 * weight * 1 :=
      mul_le_mul_of_nonneg_left weightLeOne (by positivity)
    _ = constant ^ 2 * ((1 + ‖point - center‖) ^ 4)⁻¹ := by
      rw [mul_one]

/-- Measurability and the square majorant give integrability of the squared norm. -/
private lemma conc_integrable_square (center : ℂ) (constant : ℝ) (function : ℂ → ℂ)
    (hconstant : 0 ≤ constant) (hfunction : Conc 4 constant center function)
    (hmeasurable : AEStronglyMeasurable function volume) :
    Integrable (fun point => ‖function point‖ ^ 2) := by
  refine ((Abstract.integrable_decay center).const_mul (constant ^ 2)).mono'
    (hmeasurable.norm.pow 2) (Eventually.of_forall fun point => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact conc_square_majorant center constant function hconstant hfunction point

/-- Fourth-order concentration bounds the real part of the self-bracket. -/
private lemma conc_self_braket_bound (center : ℂ) (constant : ℝ) (function : ℂ → ℂ)
    (hconstant : 0 ≤ constant) (hfunction : Conc 4 constant center function) :
    (braket function function).re ≤ constant ^ 2 * Abstract.decayInt := by
  have normBound : ‖braket function function‖ ≤ constant ^ 2 * Abstract.decayInt := by
    apply conc_integral_bound center
    intro point
    simpa only [norm_mul, Complex.norm_conj, pow_two] using
      conc_square_majorant center constant function hconstant hfunction point
  exact (Complex.re_le_norm _).trans normBound

/-- Concentrated measurable functions are square integrable, with a bound for the norm. -/
theorem memLp_of_conc : ∃ c : ℝ, 0 < c ∧ ∀ (z : ℂ) (C : ℝ) (u : ℂ → ℂ), 0 ≤ C → Conc 4 C z u →
    AEStronglyMeasurable u volume → MemLp u 2 volume ∧ Real.sqrt (braket u u).re ≤ c * C := by
  have decayNonnegative := Abstract.decayInt_nonneg
  refine ⟨Real.sqrt (Abstract.decayInt + 1), Real.sqrt_pos.2 (by linarith), ?_⟩
  intro center constant function hconstant hfunction hmeasurable
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeasurable).2
    (conc_integrable_square center constant function hconstant hfunction hmeasurable), ?_⟩
  have realBound := conc_self_braket_bound center constant function hconstant hfunction
  calc
    Real.sqrt (braket function function).re ≤
        Real.sqrt (constant ^ 2 * (Abstract.decayInt + 1)) :=
      Real.sqrt_le_sqrt
        (realBound.trans
          (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg constant)))
    _ = Real.sqrt (Abstract.decayInt + 1) * constant := by
      rw [Real.sqrt_mul (sq_nonneg constant), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hconstant, mul_comm]

/-- Two concentration estimates give an integrable majorant for their bracket integrand. -/
private lemma conc_pair_majorant (order : ℕ) (center atomCenter : ℂ)
    (constant atomConstant : ℝ) (function atom : ℂ → ℂ)
    (hconstant : 0 ≤ constant) (hatomConstant : 0 ≤ atomConstant)
    (hfunction : Conc (order + 4) constant center function)
    (hatom : Conc order atomConstant atomCenter atom) (point : ℂ) :
    ‖conj (function point) * atom point‖ ≤
      (constant * atomConstant * ((1 + ‖center - atomCenter‖) ^ order)⁻¹) *
        ((1 + ‖point - center‖) ^ 4)⁻¹ := by
  have separation :
      ((1 + ‖point - center‖) ^ order)⁻¹ *
          ((1 + ‖point - atomCenter‖) ^ order)⁻¹ ≤
        ((1 + ‖center - atomCenter‖) ^ order)⁻¹ := by
    simpa only [norm_sub_rev center point] using
      conc_triangle_decay order center point atomCenter
  calc
    ‖conj (function point) * atom point‖ = ‖function point‖ * ‖atom point‖ := by
      simp only [norm_mul, Complex.norm_conj]
    _ ≤ (constant * ((1 + ‖point - center‖) ^ (order + 4))⁻¹) *
        (atomConstant * ((1 + ‖point - atomCenter‖) ^ order)⁻¹) :=
      mul_le_mul (hfunction point) (hatom point) (norm_nonneg _)
        (mul_nonneg hconstant (by positivity))
    _ = (constant * atomConstant) *
        (((1 + ‖point - center‖) ^ order)⁻¹ *
          ((1 + ‖point - atomCenter‖) ^ order)⁻¹) *
        ((1 + ‖point - center‖) ^ 4)⁻¹ := by
      rw [pow_add, mul_inv_rev]
      ring
    _ ≤ (constant * atomConstant * ((1 + ‖center - atomCenter‖) ^ order)⁻¹) *
        ((1 + ‖point - center‖) ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left separation (mul_nonneg hconstant hatomConstant))
        (by positivity)

/-- The frame coefficients of a concentrated function decay. -/
theorem conc_coeff {η : ℝ → ℝ} (hη : IsCutoff η) (D : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (z : ℂ) (C : ℝ) (u : ℂ → ℂ) (x : Slot), 0 ≤ C → Conc (D + 4) C z u →
      ‖braket u (atomFn η x)‖ ≤ c * C * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  obtain ⟨atomConstant, atomPositive, atomDecay⟩ := conc_atomFn hη D
  have decayNonnegative := Abstract.decayInt_nonneg
  refine ⟨atomConstant * (Abstract.decayInt + 1), by positivity, ?_⟩
  intro center constant function slot hconstant hfunction
  change ‖∫ point, conj (function point) * atomFn η slot point‖ ≤ _
  calc
    _ ≤ (constant * atomConstant * ((1 + ‖center - slot.center‖) ^ D)⁻¹) *
        Abstract.decayInt :=
      conc_integral_bound center
        (fun point =>
          conc_pair_majorant D center slot.center constant atomConstant function
            (atomFn η slot) hconstant atomPositive.le hfunction (atomDecay slot) point)
    _ = (atomConstant * Abstract.decayInt) * constant *
        ((1 + ‖center - slot.center‖) ^ D)⁻¹ := by ring
    _ ≤ (atomConstant * (Abstract.decayInt + 1)) * constant *
        ((1 + ‖center - slot.center‖) ^ D)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hconstant
      exact mul_le_mul_of_nonneg_left (by linarith) atomPositive.le

end LaughlinFQHE.Plane
