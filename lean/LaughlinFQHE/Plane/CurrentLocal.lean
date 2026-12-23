/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Conc
public import LaughlinFQHE.Plane.FieldLocal
public import Mathlib

/-!
# Boundary currents: locality, measurability, dependence on the symbol (Proposition 4.4 (1))
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- The symbols that we use: measurable real functions with `|f(u) - f(w)| ≤ 2 (1 + |u - w|)`. Indicator
functions, 1-Lipschitz functions and differences of two of them divided by two are of this kind. -/
structure Tame (f : ℂ → ℝ) : Prop where
  measurable : Measurable f
  growth : ∀ u w, |f u - f w| ≤ 2 * (1 + ‖u - w‖)

/-- The clamp `r_L(z) = min(max(x₂, 0), L) = ∫_0^L 1_{x₂ ≥ b} db`. -/
noncomputable def clampIm (L : ℝ) (z : ℂ) : ℝ := min (max z.im 0) L

/-- Multiplying a translated orbital by a centered tame symbol preserves square integrability. -/
lemma memLp_centered_magTrans {f : ℂ → ℝ} (hf : Tame f)
    (orbitalIndex : ℕ) (center : ℂ) :
    MemLp (fun point => ((f point - f center : ℝ) : ℂ) *
      magTrans center (fockBargmann orbitalIndex) point) 2 volume := by
  rcases conc_magTrans orbitalIndex 5 with
    ⟨concentrationConstant, constantPositive, orbitalConcentration⟩
  have productConcentration : Conc 4 (2 * concentrationConstant) center
      (fun point => ((f point - f center : ℝ) : ℂ) *
        magTrans center (fockBargmann orbitalIndex) point) := by
    intro point
    have basePositive : 0 < 1 + ‖point - center‖ := by positivity
    calc
      ‖((f point - f center : ℝ) : ℂ) *
          magTrans center (fockBargmann orbitalIndex) point‖ =
          |f point - f center| *
            ‖magTrans center (fockBargmann orbitalIndex) point‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (2 * (1 + ‖point - center‖)) *
          (concentrationConstant * ((1 + ‖point - center‖) ^ 5)⁻¹) :=
        mul_le_mul (hf.growth point center) (orbitalConcentration center point)
          (norm_nonneg _) (by positivity)
      _ = (2 * concentrationConstant) * ((1 + ‖point - center‖) ^ 4)⁻¹ := by
        field_simp [ne_of_gt basePositive] <;> ring
  have orbitalContinuous :
      Continuous (magTrans center (fockBargmann orbitalIndex)) :=
    ((isLLL_fockBargmann orbitalIndex).magTrans center).continuous
  have productMeasurable : Measurable
      (fun point => ((f point - f center : ℝ) : ℂ) *
        magTrans center (fockBargmann orbitalIndex) point) :=
    (Complex.continuous_ofReal.measurable.comp
      (hf.measurable.sub measurable_const)).mul orbitalContinuous.measurable
  rcases memLp_of_conc with ⟨normConstant, normConstantPositive, integrability⟩
  exact (integrability center (2 * concentrationConstant) _ (by positivity)
    productConcentration productMeasurable.aestronglyMeasurable).1

/-- Pairing a centered Toeplitz orbital with an atom removes the Bergman projection. -/
lemma braket_toeplitz_centered_magTrans {η : ℝ → ℝ}
    (hCutoff : IsCutoff η) {f : ℂ → ℝ} (hf : Tame f)
    (orbitalIndex : ℕ) (center : ℂ) (slot : Slot) :
    braket (toeplitz (fun point => f point - f center)
        (magTrans center (fockBargmann orbitalIndex))) (atomFn η slot) =
      braket (fun point => ((f point - f center : ℝ) : ℂ) *
        magTrans center (fockBargmann orbitalIndex) point) (atomFn η slot) := by
  calc
    _ = conj (braket (atomFn η slot)
        (toeplitz (fun point => f point - f center)
          (magTrans center (fockBargmann orbitalIndex)))) :=
      (conj_braket _ _).symm
    _ = conj (braket (atomFn η slot)
        (fun point => ((f point - f center : ℝ) : ℂ) *
          magTrans center (fockBargmann orbitalIndex) point)) :=
      congrArg (fun value : ℂ => conj value)
        (braket_bergProj (isLLL_atomFn hCutoff slot)
          (memLp_centered_magTrans hf orbitalIndex center))
    _ = _ := conj_braket _ _

/-- A projection in the first bracket argument disappears against an LLL function. -/
private lemma braket_bergProj_left {wave testWave : ℂ → ℂ}
    (hTest : IsLLL testWave) (hWave : MemLp wave 2 volume) :
    braket (bergProj wave) testWave = braket wave testWave := by
  calc
    _ = conj (braket testWave (bergProj wave)) := (conj_braket _ _).symm
    _ = conj (braket testWave wave) :=
      congrArg (fun value : ℂ => conj value) (braket_bergProj hTest hWave)
    _ = _ := conj_braket _ _

/-- The bracket respects subtraction in its first square-integrable argument. -/
private lemma braket_sub_left_L2 {firstWave secondWave testWave : ℂ → ℂ}
    (hFirst : MemLp firstWave 2 volume) (hSecond : MemLp secondWave 2 volume)
    (hTest : MemLp testWave 2 volume) :
    braket (fun point => firstWave point - secondWave point) testWave =
      braket firstWave testWave - braket secondWave testWave := by
  unfold braket
  simp only [map_sub, sub_mul]
  exact integral_sub (integrable_conj_mul hFirst hTest)
    (integrable_conj_mul hSecond hTest)

/-- The gauge phase of an annihilation field. -/
private noncomputable def currentGaugePhase (angle : ℝ) : ℂ :=
  Complex.exp (-(angle : ℂ) * Complex.I)

/-- The annihilation-field gauge phase has inverse equal to its conjugate. -/
private lemma currentGaugePhase_unit (angle : ℝ) :
    conj (currentGaugePhase angle) * currentGaugePhase angle = 1 := by
  change conj (Complex.exp (-(angle : ℂ) * Complex.I)) *
    Complex.exp (-(angle : ℂ) * Complex.I) = 1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have exponentZero :
      conj (-(angle : ℂ) * Complex.I) + (-(angle : ℂ) * Complex.I) = 0 := by
    simp
  rw [exponentZero, Complex.exp_zero]

/-- The gauge phase of a product of two annihilation fields also has modulus one. -/
private lemma currentGaugePhase_pair_unit (angle : ℝ) :
    conj (currentGaugePhase angle * currentGaugePhase angle) *
      (currentGaugePhase angle * currentGaugePhase angle) = 1 := by
  calc
    conj (currentGaugePhase angle * currentGaugePhase angle) *
        (currentGaugePhase angle * currentGaugePhase angle) =
        (conj (currentGaugePhase angle) * currentGaugePhase angle) *
          (conj (currentGaugePhase angle) * currentGaugePhase angle) := by
      rw [map_mul]
      ring
    _ = 1 := by simp only [currentGaugePhase_unit, one_mul]

/-- Equal unit phases cancel between a starred factor and an unstarred factor. -/
private lemma star_mul_of_unit_phase {𝔅 : Type} [CStarAlgebra 𝔅] {phase : ℂ}
    (unitPhase : conj phase * phase = 1) (left right : 𝔅) :
    star (phase • left) * (phase • right) = star left * right := by
  have reverseUnit : phase * conj phase = 1 := by
    calc
      phase * conj phase = conj phase * phase := mul_comm _ _
      _ = 1 := unitPhase
  simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.star_def, unitPhase, reverseUnit, one_smul]

/-- A constant large enough for the algebraic assembly of the current localization bounds. -/
private noncomputable def currentLocConstant (bound : ℝ) : ℝ :=
  2 * ((‖((1 / Real.pi : ℝ) : ℂ)‖ + 1) *
      (12 * ((3 * (bound * bound)) * (6 * (bound * bound)))) +
    (|(2 * Real.pi)⁻¹| + 1) * (12 * (bound * bound)))

/-- The current localization constant is positive for a positive field bound. -/
private lemma currentLocConstant_pos {bound : ℝ} (hBound : 0 < bound) :
    0 < currentLocConstant bound := by
  unfold currentLocConstant
  positivity

/-- The extra eight powers of decay can be discarded for a nonnegative radius. -/
private lemma current_decay_mono (order : ℕ) {radius : ℝ} (hRadius : 0 ≤ radius) :
    ((1 + radius) ^ (order + 8))⁻¹ ≤ ((1 + radius) ^ order)⁻¹ := by
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by linarith) (by omega)

/-- The disorder coefficient has a uniform bound when coupling and disorder are bounded by one. -/
private lemma current_coefficient_norm_le {coupling potential : ℝ}
    (hCoupling : |coupling| ≤ 1) (hPotential : |potential| ≤ 1) :
    ‖((coupling / (2 * Real.pi) * potential : ℝ) : ℂ)‖ ≤ |(2 * Real.pi)⁻¹| := by
  rw [Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_mul]
  calc
    |coupling| * |(2 * Real.pi)⁻¹| * |potential| ≤
        (1 * |(2 * Real.pi)⁻¹|) * 1 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right hCoupling (abs_nonneg _))
        hPotential (abs_nonneg _) (by positivity)
    _ = |(2 * Real.pi)⁻¹| := by ring

/-- A translated orbital is jointly measurable in a measurable center and the spatial variable. -/
private lemma measurable_magTrans_orbital_current
    {α : Type*} [MeasurableSpace α] {centers : α → ℂ}
    (hCenters : Measurable centers) (orbitalIndex : ℕ) :
    Measurable (fun parameters : α × ℂ =>
      magTrans (centers parameters.1) (fockBargmann orbitalIndex) parameters.2) := by
  have centerMeasurable :
      Measurable (fun parameters : α × ℂ => centers parameters.1) :=
    hCenters.comp measurable_fst
  have orbitalMeasurable : Measurable (fockBargmann orbitalIndex) :=
    (isLLL_fockBargmann orbitalIndex).continuous.measurable
  change Measurable (fun parameters : α × ℂ =>
    Complex.exp ((parameters.2 * conj (centers parameters.1) -
      conj parameters.2 * centers parameters.1) / 4) *
        fockBargmann orbitalIndex (parameters.2 - centers parameters.1))
  fun_prop

/-- Joint measurability of a wave family gives strong measurability of every atom coefficient. -/
private lemma stronglyMeasurable_braket_parameter_current
    {α : Type*} [MeasurableSpace α] {η : ℝ → ℝ}
    (hCutoff : IsCutoff η) {waves : α → ℂ → ℂ}
    (hWaves : Measurable (Function.uncurry waves)) (slot : Slot) :
    StronglyMeasurable (fun parameter =>
      braket (waves parameter) (atomFn η slot)) := by
  have atomMeasurable :
      Measurable (fun parameters : α × ℂ => atomFn η slot parameters.2) :=
    (isLLL_atomFn hCutoff slot).continuous.measurable.comp measurable_snd
  have integrandMeasurable : Measurable (fun parameters : α × ℂ =>
      conj (waves parameters.1 parameters.2) * atomFn η slot parameters.2) := by
    fun_prop
  exact integrandMeasurable.stronglyMeasurable.integral_prod_right'

/-- Centered Toeplitz orbital coefficients are strongly measurable parameter integrals. -/
lemma stronglyMeasurable_centered_coefficient_current
    {α : Type*} [MeasurableSpace α] {η : ℝ → ℝ} (hCutoff : IsCutoff η)
    {symbols : α → ℂ → ℝ} (hSymbols : Measurable (Function.uncurry symbols))
    (hTame : ∀ parameter, Tame (symbols parameter))
    {centers : α → ℂ} (hCenters : Measurable centers)
    (orbitalIndex : ℕ) (slot : Slot) :
    StronglyMeasurable (fun parameter =>
      braket (toeplitz (fun point => symbols parameter point -
          symbols parameter (centers parameter))
        (magTrans (centers parameter) (fockBargmann orbitalIndex))) (atomFn η slot)) := by
  have centerValueMeasurable :
      Measurable (fun parameter => symbols parameter (centers parameter)) :=
    hSymbols.comp (measurable_id.prodMk hCenters)
  have centeredMeasurable : Measurable (fun parameters : α × ℂ =>
      symbols parameters.1 parameters.2 -
        symbols parameters.1 (centers parameters.1)) :=
    hSymbols.sub (centerValueMeasurable.comp measurable_fst)
  have productMeasurable : Measurable (fun parameters : α × ℂ =>
      ((symbols parameters.1 parameters.2 -
          symbols parameters.1 (centers parameters.1) : ℝ) : ℂ) *
        magTrans (centers parameters.1) (fockBargmann orbitalIndex) parameters.2) :=
    (Complex.continuous_ofReal.measurable.comp centeredMeasurable).mul
      (measurable_magTrans_orbital_current hCenters orbitalIndex)
  have coefficientIdentity :
      (fun parameter => braket (toeplitz (fun point => symbols parameter point -
          symbols parameter (centers parameter))
        (magTrans (centers parameter) (fockBargmann orbitalIndex))) (atomFn η slot)) =
      (fun parameter => braket (fun point =>
        ((symbols parameter point - symbols parameter (centers parameter) : ℝ) : ℂ) *
          magTrans (centers parameter) (fockBargmann orbitalIndex) point)
        (atomFn η slot)) := by
    funext parameter
    exact braket_toeplitz_centered_magTrans hCutoff (hTame parameter)
      orbitalIndex (centers parameter) slot
  rw [coefficientIdentity]
  exact stronglyMeasurable_braket_parameter_current hCutoff productMeasurable slot

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

include hη

/-- The fields in the current are fields of functions of `H_LLL` that are concentrated at `z`. -/
theorem toeplitz_magTrans_lll {f : ℂ → ℝ} (hf : Tame f) (j : ℕ) (z : ℂ) :
    IsLLL (toeplitz (fun u => f u - f z) (magTrans z (fockBargmann j))) := by
  exact isLLL_bergProj (memLp_centered_magTrans hf j z)

/-- Fields of Bergman projections respect subtraction of square-integrable functions. -/
lemma field_bergProj_sub {firstWave secondWave : ℂ → ℂ}
    (hFirst : MemLp firstWave 2 volume) (hSecond : MemLp secondWave 2 volume) :
    F.field η (bergProj (fun point => firstWave point - secondWave point)) =
      F.field η (bergProj firstWave) - F.field η (bergProj secondWave) := by
  have coefficientIdentity (slot : Slot) :
      braket (bergProj (fun point => firstWave point - secondWave point)) (atomFn η slot) =
        braket (bergProj firstWave) (atomFn η slot) -
          braket (bergProj secondWave) (atomFn η slot) := by
    calc
      braket (bergProj (fun point => firstWave point - secondWave point)) (atomFn η slot) =
          braket (fun point => firstWave point - secondWave point) (atomFn η slot) :=
        braket_bergProj_left (isLLL_atomFn hη slot) (hFirst.sub hSecond)
      _ = braket firstWave (atomFn η slot) - braket secondWave (atomFn η slot) :=
        braket_sub_left_L2 hFirst hSecond (isLLL_atomFn hη slot).2
      _ = braket (bergProj firstWave) (atomFn η slot) -
          braket (bergProj secondWave) (atomFn η slot) := by
        rw [braket_bergProj_left (isLLL_atomFn hη slot) hFirst,
          braket_bergProj_left (isLLL_atomFn hη slot) hSecond]
  unfold field
  simp_rw [coefficientIdentity, sub_smul]
  exact (F.summable_field hη (isLLL_bergProj hFirst)).tsum_sub
    (F.summable_field hη (isLLL_bergProj hSecond))

/-- Centered Toeplitz fields respect subtraction even when the difference is not tame. -/
private lemma field_toeplitz_centered_sub {f g : ℂ → ℝ}
    (hf : Tame f) (hg : Tame g) (orbitalIndex : ℕ) (center : ℂ) :
    F.field η (toeplitz (fun point => (f point - g point) - (f center - g center))
        (magTrans center (fockBargmann orbitalIndex))) =
      F.field η (toeplitz (fun point => f point - f center)
          (magTrans center (fockBargmann orbitalIndex))) -
        F.field η (toeplitz (fun point => g point - g center)
          (magTrans center (fockBargmann orbitalIndex))) := by
  have centeredIdentity :
      (fun point : ℂ =>
        (((f point - g point) - (f center - g center) : ℝ) : ℂ) *
          magTrans center (fockBargmann orbitalIndex) point) =
      (fun point : ℂ =>
        ((f point - f center : ℝ) : ℂ) *
            magTrans center (fockBargmann orbitalIndex) point -
          ((g point - g center : ℝ) : ℂ) *
            magTrans center (fockBargmann orbitalIndex) point) := by
    funext point
    push_cast
    ring
  simp only [toeplitz]
  rw [centeredIdentity]
  exact F.field_bergProj_sub hη (memLp_centered_magTrans hf orbitalIndex center)
    (memLp_centered_magTrans hg orbitalIndex center)

/-- The centered pair-field commutator respects subtraction of tame symbols. -/
private lemma pairFieldComm_centered_sub {f g : ℂ → ℝ}
    (hf : Tame f) (hg : Tame g) (center : ℂ) :
    F.pairFieldComm η (fun point => (f point - g point) - (f center - g center)) center =
      F.pairFieldComm η (fun point => f point - f center) center -
        F.pairFieldComm η (fun point => g point - g center) center := by
  simp only [pairFieldComm]
  rw [F.field_toeplitz_centered_sub hη hf hg 1 center,
    F.field_toeplitz_centered_sub hη hf hg 0 center]
  noncomm_ring

/-- The pair field transforms with the square of the annihilation-field phase. -/
private lemma gauge_pairField_current (angle : ℝ) (center : ℂ) :
    F.gauge angle (F.pairField η center) =
      (currentGaugePhase angle * currentGaugePhase angle) • F.pairField η center := by
  have orbitalGauge (orbitalIndex : ℕ) :
      F.gauge angle (F.field η (magTrans center (fockBargmann orbitalIndex))) =
        currentGaugePhase angle •
          F.field η (magTrans center (fockBargmann orbitalIndex)) :=
    F.gauge_field hη ((isLLL_fockBargmann orbitalIndex).magTrans center) angle
  simp only [pairField, coherentState_eq_magTrans, map_mul, orbitalGauge,
    smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The centered pair-field commutator transforms with the same phase as the pair field. -/
private lemma gauge_pairFieldComm_centered_current {f : ℂ → ℝ} (hf : Tame f)
    (angle : ℝ) (center : ℂ) :
    F.gauge angle (F.pairFieldComm η (fun point => f point - f center) center) =
      (currentGaugePhase angle * currentGaugePhase angle) •
        F.pairFieldComm η (fun point => f point - f center) center := by
  have orbitalGauge (orbitalIndex : ℕ) :
      F.gauge angle (F.field η (magTrans center (fockBargmann orbitalIndex))) =
        currentGaugePhase angle •
          F.field η (magTrans center (fockBargmann orbitalIndex)) :=
    F.gauge_field hη ((isLLL_fockBargmann orbitalIndex).magTrans center) angle
  have centeredGauge (orbitalIndex : ℕ) :
      F.gauge angle (F.field η (toeplitz (fun point => f point - f center)
          (magTrans center (fockBargmann orbitalIndex)))) =
        currentGaugePhase angle •
          F.field η (toeplitz (fun point => f point - f center)
            (magTrans center (fockBargmann orbitalIndex))) :=
    F.gauge_field hη
      (isLLL_bergProj (memLp_centered_magTrans hf orbitalIndex center)) angle
  simp only [pairFieldComm, map_add, map_mul, orbitalGauge, centeredGauge,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]

/-- Closure of the LLL algebra under the operations defining the current gives membership. -/
private lemma current_mem_algebra (lam : ℝ) (φ : ℂ → ℝ)
    {f : ℂ → ℝ} (hf : Tame f) (center : ℂ) :
    F.current η lam φ f center ∈ F.lllAlgebra η := by
  have orbitalLLL (orbitalIndex : ℕ) :
      IsLLL (magTrans center (fockBargmann orbitalIndex)) :=
    (isLLL_fockBargmann orbitalIndex).magTrans center
  have centeredLLL (orbitalIndex : ℕ) :
      IsLLL (toeplitz (fun point => f point - f center)
        (magTrans center (fockBargmann orbitalIndex))) :=
    isLLL_bergProj (memLp_centered_magTrans hf orbitalIndex center)
  have fieldMembership {wave : ℂ → ℂ} (hWave : IsLLL wave) :
      F.field η wave ∈ F.lllAlgebra η := by
    first
    | exact F.field_mem hWave
    | exact F.field_mem hη hWave
  have starredFieldMembership {wave : ℂ → ℂ} (hWave : IsLLL wave) :
      star (F.field η wave) ∈ F.lllAlgebra η :=
    star_mem (fieldMembership hWave)
  simp only [current, pairFieldComm, pairField, coherentState_eq_magTrans,
    star_mul, star_add]
  repeat' first
    | apply (F.lllAlgebra η).smul_mem
    | apply (F.lllAlgebra η).add_mem
    | apply (F.lllAlgebra η).sub_mem
    | apply (F.lllAlgebra η).mul_mem
    | exact fieldMembership (orbitalLLL _)
    | exact fieldMembership (centeredLLL _)
    | exact starredFieldMembership (orbitalLLL _)
    | exact starredFieldMembership (centeredLLL _)

/-- The unit gauge phases cancel in each starred-unstarred block of the current. -/
private lemma current_neutral (lam : ℝ) (φ : ℂ → ℝ)
    {f : ℂ → ℝ} (hf : Tame f) (center : ℂ) :
    F.IsNeutral (F.current η lam φ f center) := by
  intro angle
  have coherentGauge :
      F.gauge angle (F.field η (coherentState center)) =
        currentGaugePhase angle • F.field η (coherentState center) :=
    F.gauge_field hη (isLLL_coherentState center) angle
  have centeredCoherentLLL :
      IsLLL (toeplitz (fun point => f point - f center) (coherentState center)) := by
    rw [coherentState_eq_magTrans]
    exact isLLL_bergProj (memLp_centered_magTrans hf 0 center)
  have centeredCoherentGauge :
      F.gauge angle
          (F.field η (toeplitz (fun point => f point - f center) (coherentState center))) =
        currentGaugePhase angle •
          F.field η (toeplitz (fun point => f point - f center) (coherentState center)) :=
    F.gauge_field hη centeredCoherentLLL angle
  simp only [current, map_smul, map_add, map_sub, map_mul, map_star,
    F.gauge_pairField_current hη angle center,
    F.gauge_pairFieldComm_centered_current hη hf angle center,
    coherentGauge, centeredCoherentGauge,
    star_mul_of_unit_phase (currentGaugePhase_pair_unit angle),
    star_mul_of_unit_phase (currentGaugePhase_unit angle)]

/-- Multiplication by `I` turns each real multiple of a skew-adjoint block into a self-adjoint block. -/
private lemma current_selfAdjoint (lam : ℝ) (φ f : ℂ → ℝ) (center : ℂ) :
    IsSelfAdjoint (F.current η lam φ f center) := by
  change star (F.current η lam φ f center) = F.current η lam φ f center
  simp only [current, star_smul, star_add, star_sub, star_mul, star_star,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  simp only [smul_add, smul_sub, neg_smul, smul_neg]
  abel

/-- The current density is a neutral self-adjoint element of `A_LLL`. -/
theorem current_mem (lam : ℝ) (φ : ℂ → ℝ) {f : ℂ → ℝ} (hf : Tame f) (z : ℂ) :
    F.current η lam φ f z ∈ F.lllAlgebra η ∧ F.IsNeutral (F.current η lam φ f z) ∧
      IsSelfAdjoint (F.current η lam φ f z) := by
  exact ⟨F.current_mem_algebra hη lam φ hf z,
    F.current_neutral hη lam φ hf z,
    F.current_selfAdjoint hη lam φ f z⟩

/-- Concentration with eight extra powers gives a localized field with a linear constant. -/
lemma locBd_field_of_concentration_current (order : ℕ) :
    ∃ constant : ℝ, 0 < constant ∧
      ∀ (center : ℂ) (amplitude : ℝ) (wave : ℂ → ℂ), 0 < amplitude →
        Conc (order + 8) amplitude center wave →
          (F.roof hη).LocBd center order (constant * amplitude) (F.field η wave) := by
  obtain ⟨coefficientConstant, coefficientPositive, coefficientBound⟩ :=
    conc_coeff hη (order + 4)
  obtain ⟨smearConstant, smearPositive, smearBound⟩ := F.locBd_smear hη order
  refine ⟨smearConstant * coefficientConstant,
    mul_pos smearPositive coefficientPositive, ?_⟩
  intro center amplitude wave amplitudePositive concentration
  have coefficients (slot : Slot) :
      ‖braket wave (atomFn η slot)‖ ≤
        coefficientConstant * amplitude *
          ((1 + ‖center - slot.center‖) ^ (order + 4))⁻¹ :=
    coefficientBound center amplitude wave slot amplitudePositive.le concentration
  have localization := (smearBound center (coefficientConstant * amplitude)
    (fun slot => braket wave (atomFn η slot))
    (mul_pos coefficientPositive amplitudePositive) coefficients).2
  simpa only [field, mul_assoc] using localization

/-- Each translated orbital has a field localization bound uniform in its center. -/
private lemma locBd_magTrans_current (orbitalIndex order : ℕ) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ center : ℂ,
      (F.roof hη).LocBd center order constant
        (F.field η (magTrans center (fockBargmann orbitalIndex))) := by
  obtain ⟨fieldConstant, fieldPositive, fieldBound⟩ :=
    F.locBd_field_of_concentration_current hη order
  obtain ⟨orbitalConstant, orbitalPositive, orbitalConcentration⟩ :=
    conc_magTrans orbitalIndex (order + 8)
  refine ⟨fieldConstant * orbitalConstant, mul_pos fieldPositive orbitalPositive, ?_⟩
  intro center
  exact fieldBound center orbitalConstant _ orbitalPositive (orbitalConcentration center)

/-- A centered Toeplitz field gains the decay associated with a disk of constancy. -/
lemma locBd_centered_magTrans_current (orbitalIndex order : ℕ) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ f : ℂ → ℝ, Tame f →
      ∀ (center : ℂ) (radius : ℝ), 0 ≤ radius →
        (∀ point, ‖point - center‖ < radius → f point = f center) →
          (F.roof hη).LocBd center order (constant * ((1 + radius) ^ order)⁻¹)
            (F.field η (toeplitz (fun point => f point - f center)
              (magTrans center (fockBargmann orbitalIndex)))) := by
  obtain ⟨fieldConstant, fieldPositive, fieldBound⟩ :=
    F.locBd_field_of_concentration_current hη order
  obtain ⟨projectionConstant, projectionPositive, projectionBound⟩ :=
    conc_toeplitz (order + 8)
  obtain ⟨orbitalConstant, orbitalPositive, orbitalConcentration⟩ :=
    conc_magTrans orbitalIndex (2 * (order + 8) + 4)
  refine ⟨fieldConstant * (projectionConstant * orbitalConstant),
    mul_pos fieldPositive (mul_pos projectionPositive orbitalPositive), ?_⟩
  intro f hf center radius hRadius hConstant
  have projectedConcentration := projectionBound center radius orbitalConstant
    (magTrans center (fockBargmann orbitalIndex)) (fun point => f point - f center)
    hRadius orbitalPositive.le (orbitalConcentration center)
    (fun point => hf.growth point center)
    (fun point hPoint => sub_eq_zero.mpr (hConstant point hPoint))
  have localization := fieldBound center
    (projectionConstant * orbitalConstant * ((1 + radius) ^ (order + 8))⁻¹)
    _ (by positivity) projectedConcentration
  refine localization.mono le_rfl ?_
  calc
    _ = (fieldConstant * (projectionConstant * orbitalConstant)) *
        ((1 + radius) ^ (order + 8))⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (current_decay_mono order hRadius) (by positivity)

/-- One positive constant controls both orbital fields and both centered Toeplitz fields. -/
private lemma current_field_bounds (order : ℕ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ center : ℂ,
      (F.roof hη).LocBd center order bound
        (F.field η (magTrans center (fockBargmann 0))) ∧
      (F.roof hη).LocBd center order bound
        (F.field η (magTrans center (fockBargmann 1))) ∧
      ∀ f : ℂ → ℝ, Tame f → ∀ radius : ℝ, 0 ≤ radius →
        (∀ point, ‖point - center‖ < radius → f point = f center) →
        (F.roof hη).LocBd center order (bound * ((1 + radius) ^ order)⁻¹)
          (F.field η (toeplitz (fun point => f point - f center)
            (magTrans center (fockBargmann 0)))) ∧
        (F.roof hη).LocBd center order (bound * ((1 + radius) ^ order)⁻¹)
          (F.field η (toeplitz (fun point => f point - f center)
            (magTrans center (fockBargmann 1)))) := by
  obtain ⟨bareZero, bareZeroPositive, bareZeroBound⟩ :=
    F.locBd_magTrans_current hη 0 order
  obtain ⟨bareOne, bareOnePositive, bareOneBound⟩ :=
    F.locBd_magTrans_current hη 1 order
  obtain ⟨centeredZero, centeredZeroPositive, centeredZeroBound⟩ :=
    F.locBd_centered_magTrans_current hη 0 order
  obtain ⟨centeredOne, centeredOnePositive, centeredOneBound⟩ :=
    F.locBd_centered_magTrans_current hη 1 order
  let bound := bareZero + bareOne + centeredZero + centeredOne + 1
  have hCenteredZero : centeredZero ≤ bound := by dsimp [bound]; linarith
  have hCenteredOne : centeredOne ≤ bound := by dsimp [bound]; linarith
  refine ⟨bound, by dsimp [bound]; linarith, ?_⟩
  intro center
  refine ⟨(bareZeroBound center).mono le_rfl (by dsimp [bound]; linarith),
    (bareOneBound center).mono le_rfl (by dsimp [bound]; linarith), ?_⟩
  intro f hf radius hRadius hConstant
  constructor
  · exact (centeredZeroBound f hf center radius hRadius hConstant).mono le_rfl
      (mul_le_mul_of_nonneg_right hCenteredZero (by positivity))
  · exact (centeredOneBound f hf center radius hRadius hConstant).mono le_rfl
      (mul_le_mul_of_nonneg_right hCenteredOne (by positivity))

/-- Localization of the two orbital fields gives localization of their pair field. -/
private lemma locBd_pairField_current {order : ℕ} {center : ℂ} {bound : ℝ}
    (hZero : (F.roof hη).LocBd center order bound
      (F.field η (magTrans center (fockBargmann 0))))
    (hOne : (F.roof hη).LocBd center order bound
      (F.field η (magTrans center (fockBargmann 1)))) :
    (F.roof hη).LocBd center order (3 * (bound * bound)) (F.pairField η center) := by
  first
  | simpa only [pairField, coherentState_eq_magTrans] using hOne.mul hZero
  | simpa only [pairField, coherentState_eq_magTrans] using hZero.mul hOne

/-- Each summand of the pair commutator contains exactly one field with the small factor. -/
private lemma locBd_pairFieldComm_current {order : ℕ} {center : ℂ}
    {bound decay : ℝ} {f : ℂ → ℝ}
    (hZero : (F.roof hη).LocBd center order bound
      (F.field η (magTrans center (fockBargmann 0))))
    (hOne : (F.roof hη).LocBd center order bound
      (F.field η (magTrans center (fockBargmann 1))))
    (hCenteredZero : (F.roof hη).LocBd center order (bound * decay)
      (F.field η (toeplitz (fun point => f point - f center)
        (magTrans center (fockBargmann 0)))))
    (hCenteredOne : (F.roof hη).LocBd center order (bound * decay)
      (F.field η (toeplitz (fun point => f point - f center)
        (magTrans center (fockBargmann 1))))) :
    (F.roof hη).LocBd center order ((6 * (bound * bound)) * decay)
      (F.pairFieldComm η (fun point => f point - f center) center) := by
  have firstTerm : (F.roof hη).LocBd center order ((3 * (bound * bound)) * decay)
      (F.field η (toeplitz (fun point => f point - f center)
          (magTrans center (fockBargmann 1))) *
        F.field η (magTrans center (fockBargmann 0))) := by
    convert hCenteredOne.mul hZero using 1 <;> ring
  have secondTerm : (F.roof hη).LocBd center order ((3 * (bound * bound)) * decay)
      (F.field η (magTrans center (fockBargmann 1)) *
        F.field η (toeplitz (fun point => f point - f center)
          (magTrans center (fockBargmann 0)))) := by
    convert hOne.mul hCenteredZero using 1 <;> ring
  unfold pairFieldComm
  convert firstTerm.add secondTerm using 1 <;> ring

/-- A starred-unstarred skew block is localized with a product of its two constants. -/
private lemma locBd_skew_current {order : ℕ} {center : ℂ}
    {leftConstant rightConstant : ℝ} {left right : 𝔅}
    (hLeft : (F.roof hη).LocBd center order leftConstant left)
    (hRight : (F.roof hη).LocBd center order rightConstant right) :
    (F.roof hη).LocBd center order (12 * (leftConstant * rightConstant))
      (star left * right - star right * left) := by
  convert (hLeft.star.mul hRight).sub (hRight.star.mul hLeft) using 1 <;> ring

/-- A scalar norm bound can replace the exact scalar norm in a localization estimate. -/
private lemma locBd_smul_bound_current {order : ℕ} {center : ℂ}
    {constant scalarBound : ℝ} {observable : 𝔅} {scalar : ℂ}
    (localization : (F.roof hη).LocBd center order constant observable)
    (hConstant : 0 ≤ constant) (hScalar : ‖scalar‖ ≤ scalarBound) :
    (F.roof hη).LocBd center order ((scalarBound + 1) * constant)
      (scalar • observable) := by
  exact (localization.smul scalar).mono le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) hConstant)

/-- The four field estimates assemble into a uniform estimate for the current. -/
private lemma locBd_current_from_fields {order : ℕ} {center : ℂ}
    {bound decay : ℝ} (hBound : 0 < bound) (hDecay : 0 < decay)
    (lam : ℝ) (φ f : ℂ → ℝ) (hCoupling : |lam| ≤ 1) (hPotential : |φ center| ≤ 1)
    (hZero : (F.roof hη).LocBd center order bound
      (F.field η (magTrans center (fockBargmann 0))))
    (hOne : (F.roof hη).LocBd center order bound
      (F.field η (magTrans center (fockBargmann 1))))
    (hCenteredZero : (F.roof hη).LocBd center order (bound * decay)
      (F.field η (toeplitz (fun point => f point - f center)
        (magTrans center (fockBargmann 0)))))
    (hCenteredOne : (F.roof hη).LocBd center order (bound * decay)
      (F.field η (toeplitz (fun point => f point - f center)
        (magTrans center (fockBargmann 1))))) :
    (F.roof hη).LocBd center order (currentLocConstant bound * decay)
      (F.current η lam φ f center) := by
  have pairLocalization := F.locBd_pairField_current hη hZero hOne
  have commLocalization :=
    F.locBd_pairFieldComm_current hη hZero hOne hCenteredZero hCenteredOne
  have pairBlock := F.locBd_skew_current hη pairLocalization commLocalization
  have fieldBlock := F.locBd_skew_current hη hZero hCenteredZero
  simp only [← coherentState_eq_magTrans center] at fieldBlock
  have scaledField := F.locBd_smul_bound_current hη fieldBlock (by positivity)
    (current_coefficient_norm_le hCoupling hPotential)
  have localization :=
    ((pairBlock.smul (((1 / Real.pi : ℝ) : ℂ))).add scaledField).smul Complex.I
  convert localization using 1 <;>
    (try simp only [current, currentLocConstant, Complex.norm_I]) <;> ring

/-- **Proposition 4.4 (1).** The current density at `z` is localized at `z`, and it is small if the symbol
is constant on a large disk around `z`. The constant does not depend on `λ`, `φ`, `f`, `z`. -/
theorem current_locBd (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ) (φ : ℂ → ℝ), |lam| ≤ 1 →
    Sphere.IsDisorder φ → ∀ f : ℂ → ℝ, Tame f → ∀ (z : ℂ) (d : ℝ), 0 ≤ d →
      (∀ w, ‖w - z‖ < d → f w = f z) →
        (F.roof hη).LocBd z D (c * ((1 + d) ^ D)⁻¹) (F.current η lam φ f z) := by
  obtain ⟨bound, boundPositive, fieldBounds⟩ := F.current_field_bounds hη D
  refine ⟨currentLocConstant bound, currentLocConstant_pos boundPositive, ?_⟩
  intro lam φ hCoupling hDisorder f hf center radius hRadius hConstant
  obtain ⟨hZero, hOne, centeredBounds⟩ := fieldBounds center
  obtain ⟨hCenteredZero, hCenteredOne⟩ :=
    centeredBounds f hf radius hRadius hConstant
  exact F.locBd_current_from_fields hη boundPositive (by positivity)
    lam φ f hCoupling (hDisorder.2 center) hZero hOne hCenteredZero hCenteredOne

/-- The current is linear in the symbol. -/
theorem current_sub (lam : ℝ) (φ : ℂ → ℝ) {f g : ℂ → ℝ} (hf : Tame f) (hg : Tame g) (z : ℂ) :
    F.current η lam φ (fun u => f u - g u) z =
      F.current η lam φ f z - F.current η lam φ g z := by
  have coherentIdentity :
      F.field η (toeplitz (fun point => (f point - g point) - (f z - g z))
          (coherentState z)) =
        F.field η (toeplitz (fun point => f point - f z) (coherentState z)) -
          F.field η (toeplitz (fun point => g point - g z) (coherentState z)) := by
    simpa only [coherentState_eq_magTrans] using
      F.field_toeplitz_centered_sub hη hf hg 0 z
  unfold current
  rw [F.pairFieldComm_centered_sub hη hf hg z, coherentIdentity]
  simp only [star_sub, mul_sub, sub_mul, smul_sub, smul_add]
  abel

/-- Strongly measurable coefficients give a strongly measurable family of convergent fields. -/
private lemma stronglyMeasurable_field_of_coefficients_current
    {α : Type*} [MeasurableSpace α] {waves : α → ℂ → ℂ}
    (hWaves : ∀ parameter, IsLLL (waves parameter))
    (hCoefficients : ∀ slot : Slot, StronglyMeasurable (fun parameter =>
      braket (waves parameter) (atomFn η slot))) :
    StronglyMeasurable (fun parameter => F.field η (waves parameter)) := by
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset Slot))
    (f := fun finiteSlots parameter => ∑ slot ∈ finiteSlots,
      braket (waves parameter) (atomFn η slot) • F.a slot)
    (fun finiteSlots => ?_)
    (tendsto_pi_nhds.mpr fun parameter =>
      (F.summable_field hη (hWaves parameter)).hasSum)
  exact Finset.stronglyMeasurable_fun_sum _ fun slot _ =>
    (hCoefficients slot).smul_const _

/-- A measurable center gives a strongly measurable translated orbital field. -/
private lemma stronglyMeasurable_orbital_field_current
    {α : Type*} [MeasurableSpace α] {centers : α → ℂ}
    (hCenters : Measurable centers) (orbitalIndex : ℕ) :
    StronglyMeasurable (fun parameter =>
      F.field η (magTrans (centers parameter) (fockBargmann orbitalIndex))) := by
  apply F.stronglyMeasurable_field_of_coefficients_current hη
    (fun parameter => (isLLL_fockBargmann orbitalIndex).magTrans (centers parameter))
  intro slot
  exact stronglyMeasurable_braket_parameter_current hη
    (measurable_magTrans_orbital_current hCenters orbitalIndex) slot

/-- A measurable tame symbol family gives strongly measurable centered Toeplitz orbital fields. -/
lemma stronglyMeasurable_centered_field_current
    {α : Type*} [MeasurableSpace α] {symbols : α → ℂ → ℝ}
    (hSymbols : Measurable (Function.uncurry symbols))
    (hTame : ∀ parameter, Tame (symbols parameter))
    {centers : α → ℂ} (hCenters : Measurable centers) (orbitalIndex : ℕ) :
    StronglyMeasurable (fun parameter =>
      F.field η (toeplitz (fun point => symbols parameter point -
          symbols parameter (centers parameter))
        (magTrans (centers parameter) (fockBargmann orbitalIndex)))) := by
  apply F.stronglyMeasurable_field_of_coefficients_current hη
    (fun parameter => isLLL_bergProj
      (memLp_centered_magTrans (hTame parameter) orbitalIndex (centers parameter)))
  intro slot
  exact stronglyMeasurable_centered_coefficient_current hη hSymbols hTame
    hCenters orbitalIndex slot

/-- Measurability in the point and in a parameter of the symbol. -/
theorem stronglyMeasurable_current {α : Type*} [MeasurableSpace α] (lam : ℝ) {φ : ℂ → ℝ}
    (hφ : Measurable φ) {f : α → ℂ → ℝ} (hf : Measurable (Function.uncurry f))
    (hf' : ∀ a, Tame (f a)) {z : α → ℂ} (hz : Measurable z) :
    StronglyMeasurable fun a => F.current η lam φ (f a) (z a) := by
  have bareZero := F.stronglyMeasurable_orbital_field_current hη hz 0
  have bareOne := F.stronglyMeasurable_orbital_field_current hη hz 1
  have projectedZero := F.stronglyMeasurable_centered_field_current hη hf hf' hz 0
  have projectedOne := F.stronglyMeasurable_centered_field_current hη hf hf' hz 1
  have pairMeasurable : StronglyMeasurable (fun parameter =>
      F.pairField η (z parameter)) :=
    bareOne.mul bareZero
  have commMeasurable : StronglyMeasurable (fun parameter =>
      F.pairFieldComm η
        (fun point => f parameter point - f parameter (z parameter)) (z parameter)) :=
    (projectedOne.mul bareZero).add (bareOne.mul projectedZero)
  have coherentMeasurable : StronglyMeasurable (fun parameter =>
      F.field η (coherentState (z parameter))) := by
    simpa only [coherentState_eq_magTrans] using bareZero
  have centeredCoherentMeasurable : StronglyMeasurable (fun parameter =>
      F.field η (toeplitz
        (fun point => f parameter point - f parameter (z parameter))
        (coherentState (z parameter)))) := by
    simpa only [coherentState_eq_magTrans] using projectedZero
  have potentialMeasurable : Measurable (fun parameter => φ (z parameter)) :=
    hφ.comp hz
  have coefficientMeasurable : StronglyMeasurable (fun parameter =>
      ((lam / (2 * Real.pi) * φ (z parameter) : ℝ) : ℂ)) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact ((((pairMeasurable.star.mul commMeasurable).sub
      (commMeasurable.star.mul pairMeasurable)).const_smul (((1 / Real.pi : ℝ) : ℂ))).add
    (coefficientMeasurable.smul
      ((coherentMeasurable.star.mul centeredCoherentMeasurable).sub
        (centeredCoherentMeasurable.star.mul coherentMeasurable)))).const_smul Complex.I

end SlotFermions

end LaughlinFQHE.Plane
