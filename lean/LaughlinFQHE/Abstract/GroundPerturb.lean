/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Defs.Model

/-!
# Perturbation of an isolated ground vector by a bounded operator

`U_t = e^{itĤ}` is a strongly continuous unitary group with `U_t Ω = Ω`, `⟨ξ, Ĥ ξ⟩ ≥ Δ (‖ξ‖² - |⟨Ω, ξ⟩|²)`,
and `G` is the reduced resolvent, `Ĥ G = 1 - |Ω⟩⟨Ω|`. For small `ε` the operator `Ĥ + ε V` has a unit
ground vector `Ω_ε`, unique up to a phase, and `⟨Ω_ε, (A + ε B) Ω_ε⟩` is differentiable at `0`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped ComplexConjugate InnerProductSpace Topology
open Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The data: a unitary group with an isolated simple ground vector and its reduced resolvent `G`. -/
structure IsolatedGround (U : ℝ → H ≃ₗᵢ[ℂ] H) (Ω : H) (Δ : ℝ) (G : H →L[ℂ] H) : Prop where
  zero : ∀ ξ, U 0 ξ = ξ
  add : ∀ s t ξ, U (s + t) ξ = U s (U t ξ)
  fixed : ∀ t, U t Ω = Ω
  norm_ground : ‖Ω‖ = 1
  gap_pos : 0 < Δ
  form : ∀ ξ ζ : H, HasDerivAt (fun t => U t ξ) (Complex.I • ζ) 0 →
    (⟪ξ, ζ⟫_ℂ).im = 0 ∧ Δ * (‖ξ‖ ^ 2 - ‖⟪Ω, ξ⟫_ℂ‖ ^ 2) ≤ (⟪ξ, ζ⟫_ℂ).re
  resolvent : ∀ ξ, HasDerivAt (fun t => U t (G ξ)) (Complex.I • (ξ - ⟪Ω, ξ⟫_ℂ • Ω)) 0
  resolvent_ground : G Ω = 0
  resolvent_orthogonal : ∀ ξ, ⟪Ω, G ξ⟫_ℂ = 0

variable {U : ℝ → H ≃ₗᵢ[ℂ] H} {Ω : H} {Δ : ℝ} {G : H →L[ℂ] H}

noncomputable section

/-- Multiplication by a scalar of norm one preserves operator expectations. -/
private lemma expectation_phase_invariant (operator : H →L[ℂ] H) (vector : H)
    (phase : ℂ) (phase_norm : ‖phase‖ = 1) :
    ⟪phase • vector, operator (phase • vector)⟫_ℂ =
      ⟪vector, operator vector⟫_ℂ := by
  let phaseMap : H →ₗᵢ[ℂ] H :=
    { toLinearMap := phase • (LinearMap.id : H →ₗ[ℂ] H)
      norm_map' := by
        intro argument
        simp only [LinearMap.smul_apply, LinearMap.id_apply, norm_smul,
          phase_norm, one_mul] }
  have phase_inner :
      ⟪phase • vector, phase • operator vector⟫_ℂ =
        ⟪vector, operator vector⟫_ℂ := by
    change ⟪phaseMap vector, phaseMap (operator vector)⟫_ℂ = _
    first
    | exact phaseMap.inner_map_map vector (operator vector)
    | exact phaseMap.inner_map vector (operator vector)
  simpa only [map_smul] using phase_inner

/-- A real scalar acts identically before and after its inclusion into `ℂ`. -/
private lemma complex_smul_eq_real_smul (parameter : ℝ) (vector : H) :
    (parameter : ℂ) • vector = parameter • vector := by
  first
  | exact IsScalarTower.algebraMap_smul ℂ parameter vector
  | simpa only [Complex.real_smul, mul_one, one_smul] using
      (smul_assoc parameter (1 : ℂ) vector)

/-- The real part of the complex self-inner-product is the squared norm. -/
private lemma self_inner_real (vector : H) :
    (⟪vector, vector⟫_ℂ).re = ‖vector‖ ^ 2 := by
  simp [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re]

/-- Multiplication of a differentiable curve by its real parameter has this derivative at zero. -/
private lemma parameter_smul_hasDerivAt {curve : ℝ → H} {tangent : H}
    (curve_deriv : HasDerivAt curve tangent 0) :
    HasDerivAt (fun parameter : ℝ => parameter • curve parameter) (curve 0) 0 := by
  have product_rule := (hasDerivAt_id (0 : ℝ)).smul curve_deriv
  have pointwise :
      ((id : ℝ → ℝ) • curve : ℝ → H) =
        (fun parameter : ℝ => parameter • curve parameter) := by
    funext parameter
    rfl
  rw [pointwise] at product_rule
  simpa only [id_eq, zero_smul, one_smul, zero_add] using product_rule

/-- Differentiate an operator expectation along a differentiable vector-valued curve. -/
private lemma expectation_hasDerivAt (operator perturbation : H →L[ℂ] H)
    {curve : ℝ → H} {initial tangent : H}
    (curve_zero : curve 0 = initial) (curve_deriv : HasDerivAt curve tangent 0) :
    HasDerivAt
      (fun parameter : ℝ =>
        ⟪curve parameter,
          (operator + (parameter : ℂ) • perturbation) (curve parameter)⟫_ℂ)
      (⟪tangent, operator initial⟫_ℂ +
        ⟪initial, operator tangent + perturbation initial⟫_ℂ) 0 := by
  have operator_deriv :
      HasDerivAt (fun parameter : ℝ => operator (curve parameter))
        (operator tangent) 0 :=
    (operator.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 curve_deriv
  have perturbation_deriv :
      HasDerivAt (fun parameter : ℝ => perturbation (curve parameter))
        (perturbation tangent) 0 :=
    (perturbation.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 curve_deriv
  have product_deriv :
      HasDerivAt (fun parameter : ℝ => parameter • perturbation (curve parameter))
        (perturbation initial) 0 := by
    simpa only [curve_zero] using parameter_smul_hasDerivAt perturbation_deriv
  have vector_deriv :
      HasDerivAt
        (fun parameter : ℝ =>
          operator (curve parameter) + parameter • perturbation (curve parameter))
        (operator tangent + perturbation initial) 0 :=
    operator_deriv.add product_deriv
  have expectation_deriv := curve_deriv.inner ℂ vector_deriv
  simpa only [Pi.add_apply, Pi.smul_apply, curve_zero, zero_smul, add_zero, zero_add,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    complex_smul_eq_real_smul, add_comm] using expectation_deriv

/-- The fixed ground vector belongs to the generator domain with generator image zero. -/
private lemma generator_ground (ground_data : IsolatedGround U Ω Δ G) :
    HasDerivAt (fun time : ℝ => U time Ω) (Complex.I • (0 : H)) 0 := by
  simpa only [ground_data.fixed, smul_zero] using
    (hasDerivAt_const (0 : ℝ) Ω)

/-- The generator domain and its generator image are closed under linear combinations. -/
private lemma generator_sub_smul
    {first second first_image second_image : H}
    (first_deriv :
      HasDerivAt (fun time : ℝ => U time first) (Complex.I • first_image) 0)
    (second_deriv :
      HasDerivAt (fun time : ℝ => U time second) (Complex.I • second_image) 0)
    (coefficient : ℂ) :
    HasDerivAt (fun time : ℝ => U time (first - coefficient • second))
      (Complex.I • (first_image - coefficient • second_image)) 0 := by
  have difference := first_deriv.sub (second_deriv.const_smul coefficient)
  have pointwise :
      ((fun time : ℝ => U time first) -
        coefficient • (fun time : ℝ => U time second)) =
      (fun time : ℝ => U time (first - coefficient • second)) := by
    funext time
    simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
  rw [pointwise] at difference
  simpa only [smul_sub, smul_smul, mul_comm coefficient Complex.I] using difference

/-- The generator domain and generator image are closed under addition. -/
private lemma generator_add
    {first second first_image second_image : H}
    (first_deriv :
      HasDerivAt (fun time : ℝ => U time first) (Complex.I • first_image) 0)
    (second_deriv :
      HasDerivAt (fun time : ℝ => U time second) (Complex.I • second_image) 0) :
    HasDerivAt (fun time : ℝ => U time (first + second))
      (Complex.I • (first_image + second_image)) 0 := by
  have sum_deriv := first_deriv.add second_deriv
  have pointwise :
      ((fun time : ℝ => U time first) + (fun time : ℝ => U time second)) =
        (fun time : ℝ => U time (first + second)) := by
    funext time
    simp only [Pi.add_apply, map_add]
  rw [pointwise] at sum_deriv
  simpa only [smul_add] using sum_deriv

/-- The generator domain and generator image are closed under complex scalar multiplication. -/
private lemma generator_const_smul
    {vector image : H}
    (derivative :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0)
    (coefficient : ℂ) :
    HasDerivAt (fun time : ℝ => U time (coefficient • vector))
      (Complex.I • (coefficient • image)) 0 := by
  have scaled := derivative.const_smul coefficient
  have pointwise :
      coefficient • (fun time : ℝ => U time vector) =
        (fun time : ℝ => U time (coefficient • vector)) := by
    funext time
    simp only [Pi.smul_apply, map_smul]
  rw [pointwise] at scaled
  simpa only [smul_smul, mul_comm coefficient Complex.I] using scaled

/-- Differentiating preservation of the inner product proves symmetry on the generator domain. -/
private lemma generator_symmetric (ground_data : IsolatedGround U Ω Δ G)
    {first second first_image second_image : H}
    (first_deriv :
      HasDerivAt (fun time : ℝ => U time first) (Complex.I • first_image) 0)
    (second_deriv :
      HasDerivAt (fun time : ℝ => U time second) (Complex.I • second_image) 0) :
    ⟪first, second_image⟫_ℂ = ⟪first_image, second⟫_ℂ := by
  have differentiated :
      HasDerivAt (fun time : ℝ => ⟪U time first, U time second⟫_ℂ)
        (⟪Complex.I • first_image, second⟫_ℂ +
          ⟪first, Complex.I • second_image⟫_ℂ) 0 := by
    simpa only [ground_data.zero, add_comm] using first_deriv.inner ℂ second_deriv
  have constant_curve :
      (fun time : ℝ => ⟪U time first, U time second⟫_ℂ) =
        (fun _ : ℝ => ⟪first, second⟫_ℂ) := by
    funext time
    first
    | exact (U time).inner_map_map first second
    | exact (U time).inner_map first second
    | exact (U time).toLinearIsometry.inner_map_map first second
    | exact (U time).toLinearIsometry.inner_map first second
  rw [constant_curve] at differentiated
  have derivative_zero :=
    differentiated.unique (hasDerivAt_const (0 : ℝ) ⟪first, second⟫_ℂ)
  have scalar_identity :
      -Complex.I * ⟪first_image, second⟫_ℂ +
        Complex.I * ⟪first, second_image⟫_ℂ = 0 := by
    simpa [inner_smul_left, inner_smul_right, mul_comm] using derivative_zero
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination scalar_identity

/-- Every generator image is orthogonal to the fixed ground vector. -/
private lemma generator_image_orthogonal (ground_data : IsolatedGround U Ω Δ G)
    {vector image : H}
    (derivative :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0) :
    ⟪Ω, image⟫_ℂ = 0 := by
  have symmetry :=
    generator_symmetric ground_data (generator_ground ground_data) derivative
  simpa only [inner_zero_left] using symmetry

/-- The gap identifies the kernel of the generator with the original ground-state line. -/
private lemma generator_kernel (ground_data : IsolatedGround U Ω Δ G)
    {vector : H}
    (derivative :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • (0 : H)) 0) :
    vector = ⟪Ω, vector⟫_ℂ • Ω := by
  let remainder := vector - ⟪Ω, vector⟫_ℂ • Ω
  have remainder_deriv :
      HasDerivAt (fun time : ℝ => U time remainder) (Complex.I • (0 : H)) 0 := by
    simpa only [smul_zero, sub_zero] using
      (generator_sub_smul derivative (generator_ground ground_data) ⟪Ω, vector⟫_ℂ)
  have remainder_orthogonal : ⟪Ω, remainder⟫_ℂ = 0 := by
    simp [remainder, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, ground_data.norm_ground]
  have lower : Δ * ‖remainder‖ ^ 2 ≤ 0 := by
    simpa [remainder_orthogonal] using
      (ground_data.form remainder 0 remainder_deriv).2
  have square_nonpos : ‖remainder‖ ^ 2 ≤ 0 := by
    by_contra not_nonpos
    have positive : 0 < ‖remainder‖ ^ 2 := lt_of_not_ge not_nonpos
    exact (not_lt_of_ge lower) (mul_pos ground_data.gap_pos positive)
  have remainder_norm_zero : ‖remainder‖ = 0 := by
    nlinarith [norm_nonneg remainder]
  exact sub_eq_zero.mp (norm_eq_zero.mp remainder_norm_zero)

/-- The reduced resolvent is also a left inverse on the generator domain, modulo the ground line. -/
private lemma generator_resolvent_left_inverse (ground_data : IsolatedGround U Ω Δ G)
    {vector image : H}
    (derivative :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0) :
    G image = vector - ⟪Ω, vector⟫_ℂ • Ω := by
  have image_orthogonal := generator_image_orthogonal ground_data derivative
  have inverse_deriv :
      HasDerivAt (fun time : ℝ => U time (G image)) (Complex.I • image) 0 := by
    simpa only [image_orthogonal, zero_smul, sub_zero] using
      ground_data.resolvent image
  have difference_deriv :
      HasDerivAt (fun time : ℝ => U time (vector - G image))
        (Complex.I • (0 : H)) 0 := by
    simpa only [one_smul, sub_self] using
      generator_sub_smul derivative inverse_deriv 1
  have difference_identity := generator_kernel ground_data difference_deriv
  have overlap_identity :
      ⟪Ω, vector - G image⟫_ℂ = ⟪Ω, vector⟫_ℂ := by
    simp only [inner_sub_right, ground_data.resolvent_orthogonal, sub_zero]
  rw [overlap_identity] at difference_identity
  calc
    G image = vector - (vector - G image) := by abel
    _ = vector - ⟪Ω, vector⟫_ℂ • Ω := by rw [difference_identity]

/-- The real part of a bounded operator's quadratic form is bounded by its operator norm. -/
private lemma quadratic_re_le (operator : H →L[ℂ] H) (vector : H) :
    (⟪vector, operator vector⟫_ℂ).re ≤ ‖operator‖ * ‖vector‖ ^ 2 := by
  calc
    (⟪vector, operator vector⟫_ℂ).re ≤ ‖⟪vector, operator vector⟫_ℂ‖ :=
      Complex.re_le_norm _
    _ ≤ ‖vector‖ * ‖operator vector‖ := norm_inner_le_norm _ _
    _ ≤ ‖vector‖ * (‖operator‖ * ‖vector‖) :=
      mul_le_mul_of_nonneg_left (operator.le_opNorm vector) (norm_nonneg vector)
    _ = ‖operator‖ * ‖vector‖ ^ 2 := by ring

/-- Pairing an eigenvector equation with the vector gives its real quadratic-form identity. -/
private lemma eigen_expectation_real
    {operator : H →L[ℂ] H} {vector image : H} {energy : ℝ}
    (equation : image + operator vector = (energy : ℂ) • vector) :
    (⟪vector, image⟫_ℂ).re + (⟪vector, operator vector⟫_ℂ).re =
      energy * ‖vector‖ ^ 2 := by
  have paired := congrArg (fun result : H => (⟪vector, result⟫_ℂ).re) equation
  simpa [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    pow_two, Complex.mul_re, Complex.mul_im] using paired

/-- Testing the ground-state lower bound on the original ground vector bounds its energy. -/
private lemma ground_energy_le_norm (ground_data : IsolatedGround U Ω Δ G)
    {operator : H →L[ℂ] H} {energy : ℝ}
    (minimal : ∀ vector image : H,
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0 →
        energy * ‖vector‖ ^ 2 ≤ (⟪vector, image + operator vector⟫_ℂ).re) :
    energy ≤ ‖operator‖ := by
  have tested : energy ≤ (⟪Ω, operator Ω⟫_ℂ).re := by
    simpa only [ground_data.norm_ground, one_pow, mul_one, zero_add] using
      (minimal Ω 0 (generator_ground ground_data))
  have upper : (⟪Ω, operator Ω⟫_ℂ).re ≤ ‖operator‖ := by
    simpa only [ground_data.norm_ground, one_pow, mul_one] using
      (quadratic_re_le operator Ω)
  exact tested.trans upper

/-- A lower bound on the whole domain is at most any unit eigenvector's energy. -/
private lemma minimum_le_unit_eigenvalue
    {operator : H →L[ℂ] H} {minimum energy : ℝ}
    (minimal : ∀ vector image : H,
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0 →
        minimum * ‖vector‖ ^ 2 ≤ (⟪vector, image + operator vector⟫_ℂ).re)
    {vector image : H} (unit : ‖vector‖ = 1)
    (derivative :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0)
    (equation : image + operator vector = (energy : ℂ) • vector) :
    minimum ≤ energy := by
  have tested := minimal vector image derivative
  rw [equation] at tested
  simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, unit] using tested

/-- Below the gap, an eigenvector orthogonal to the original ground vector must vanish. -/
private lemma orthogonal_eigenvector_eq_zero
    (ground_data : IsolatedGround U Ω Δ G)
    {operator : H →L[ℂ] H} (small : 2 * ‖operator‖ < Δ)
    {energy : ℝ} (energy_bound : energy ≤ ‖operator‖)
    {vector image : H}
    (derivative :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0)
    (equation : image + operator vector = (energy : ℂ) • vector)
    (orthogonal : ⟪Ω, vector⟫_ℂ = 0) :
    vector = 0 := by
  have lower : Δ * ‖vector‖ ^ 2 ≤ (⟪vector, image⟫_ℂ).re := by
    simpa [orthogonal] using (ground_data.form vector image derivative).2
  have pairing := eigen_expectation_real equation
  have negative_bound :
      -(⟪vector, operator vector⟫_ℂ).re ≤ ‖operator‖ * ‖vector‖ ^ 2 := by
    simpa only [ContinuousLinearMap.neg_apply, inner_neg_right,
      Complex.neg_re, norm_neg] using (quadratic_re_le (-operator) vector)
  have energy_product :=
    mul_le_mul_of_nonneg_right energy_bound (sq_nonneg ‖vector‖)
  by_contra vector_ne_zero
  have square_pos : 0 < ‖vector‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr vector_ne_zero) 2
  have strict := mul_lt_mul_of_pos_right small square_pos
  nlinarith

/-- Every unit eigenvector at the bottom has nonzero overlap with the original ground vector. -/
private lemma ground_eigenvector_overlap_ne_zero
    (ground_data : IsolatedGround U Ω Δ G)
    {operator : H →L[ℂ] H} (small : 2 * ‖operator‖ < Δ)
    {energy : ℝ} (energy_bound : energy ≤ ‖operator‖)
    {vector image : H} (unit : ‖vector‖ = 1)
    (derivative :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0)
    (equation : image + operator vector = (energy : ℂ) • vector) :
    ⟪Ω, vector⟫_ℂ ≠ 0 := by
  intro orthogonal
  have vector_zero := orthogonal_eigenvector_eq_zero ground_data small
    energy_bound derivative equation orthogonal
  have zero_norm : ‖vector‖ = 0 := by rw [vector_zero, norm_zero]
  linarith

/-- Linear combinations of eigenvectors with the same energy satisfy the same equation. -/
private lemma eigen_sub_smul
    {operator : H →L[ℂ] H} {energy : ℝ}
    {first second first_image second_image : H}
    (first_equation : first_image + operator first = (energy : ℂ) • first)
    (second_equation : second_image + operator second = (energy : ℂ) • second)
    (coefficient : ℂ) :
    (first_image - coefficient • second_image) +
        operator (first - coefficient • second) =
      (energy : ℂ) • (first - coefficient • second) := by
  calc
    (first_image - coefficient • second_image) +
        operator (first - coefficient • second) =
        (first_image + operator first) -
          coefficient • (second_image + operator second) := by
      simp only [map_sub, map_smul, smul_add]
      abel
    _ = (energy : ℂ) • first - coefficient • ((energy : ℂ) • second) := by
      rw [first_equation, second_equation]
    _ = (energy : ℂ) • (first - coefficient • second) := by
      simp only [smul_sub, smul_smul, mul_comm coefficient (energy : ℂ)]

/-- A perturbation of norm less than half the original gap has at most one ground-state ray. -/
private lemma ground_unique_of_small_norm
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    (small : 2 * ‖operator‖ < Δ) {first second : H}
    (first_ground : IsGroundVector U operator first)
    (second_ground : IsGroundVector U operator second) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ second = phase • first := by
  rcases first_ground with
    ⟨first_norm, first_energy, ⟨first_image, first_deriv, first_equation⟩,
      first_minimal⟩
  rcases second_ground with
    ⟨second_norm, second_energy, ⟨second_image, second_deriv, second_equation⟩,
      second_minimal⟩
  have energies : second_energy = first_energy := le_antisymm
    (minimum_le_unit_eigenvalue second_minimal first_norm first_deriv first_equation)
    (minimum_le_unit_eigenvalue first_minimal second_norm second_deriv second_equation)
  subst second_energy
  have energy_bound := ground_energy_le_norm ground_data first_minimal
  have overlap_ne := ground_eigenvector_overlap_ne_zero ground_data small
    energy_bound first_norm first_deriv first_equation
  let phase : ℂ := ⟪Ω, second⟫_ℂ / ⟪Ω, first⟫_ℂ
  have orthogonal : ⟪Ω, second - phase • first⟫_ℂ = 0 := by
    simp only [inner_sub_right, inner_smul_right, phase]
    rw [div_mul_cancel₀ _ overlap_ne, sub_self]
  have difference_zero := orthogonal_eigenvector_eq_zero ground_data small
    energy_bound (generator_sub_smul second_deriv first_deriv phase)
    (eigen_sub_smul second_equation first_equation phase) orthogonal
  have relation : second = phase • first := sub_eq_zero.mp difference_zero
  refine ⟨phase, ?_, relation⟩
  have norm_relation := congrArg norm relation
  simpa only [norm_smul, first_norm, second_norm, mul_one] using norm_relation.symm

/-- The original ground vector satisfies the full ground-vector definition at zero perturbation. -/
private lemma ground_vector_at_zero (ground_data : IsolatedGround U Ω Δ G) :
    IsGroundVector U (0 : H →L[ℂ] H) Ω := by
  refine ⟨ground_data.norm_ground, 0, ⟨0, generator_ground ground_data, ?_⟩, ?_⟩
  · simp
  · intro vector image derivative
    have overlap_bound : ‖⟪Ω, vector⟫_ℂ‖ ≤ ‖vector‖ := by
      simpa only [ground_data.norm_ground, one_mul] using
        (norm_inner_le_norm Ω vector)
    have product_nonnegative :=
      mul_nonneg (sub_nonneg.mpr overlap_bound)
        (add_nonneg (norm_nonneg vector) (norm_nonneg ⟪Ω, vector⟫_ℂ))
    have variance_nonnegative :
        0 ≤ ‖vector‖ ^ 2 - ‖⟪Ω, vector⟫_ℂ‖ ^ 2 := by
      nlinarith only [product_nonnegative]
    have lower := mul_nonneg (le_of_lt ground_data.gap_pos) variance_nonnegative
    simpa only [zero_mul, ContinuousLinearMap.zero_apply, add_zero] using
      lower.trans (ground_data.form vector image derivative).2

/-- Adding a correction in the unit ball gives a vector of norm at most two. -/
private lemma corrected_vector_norm_le_two (ground_data : IsolatedGround U Ω Δ G)
    {correction : H} (correction_bound : ‖correction‖ ≤ 1) :
    ‖Ω + correction‖ ≤ 2 := by
  calc
    ‖Ω + correction‖ ≤ ‖Ω‖ + ‖correction‖ := norm_add_le _ _
    _ ≤ 2 := by
      rw [ground_data.norm_ground]
      linarith

/-- The bounded perturbation applied to a corrected vector has a uniform bound on the unit ball. -/
private lemma corrected_operator_norm_le_two (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) {correction : H}
    (correction_bound : ‖correction‖ ≤ 1) :
    ‖operator (Ω + correction)‖ ≤ 2 * ‖operator‖ := by
  calc
    ‖operator (Ω + correction)‖ ≤ ‖operator‖ * ‖Ω + correction‖ :=
      operator.le_opNorm _
    _ ≤ ‖operator‖ * 2 :=
      mul_le_mul_of_nonneg_left
        (corrected_vector_norm_le_two ground_data correction_bound)
        (norm_nonneg operator)
    _ = 2 * ‖operator‖ := mul_comm _ _

/-- The scalar coefficient in the fixed-point map is uniformly bounded on the unit ball. -/
private lemma corrected_overlap_norm_le_two (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) {correction : H}
    (correction_bound : ‖correction‖ ≤ 1) :
    ‖⟪Ω, operator (Ω + correction)⟫_ℂ‖ ≤ 2 * ‖operator‖ := by
  calc
    ‖⟪Ω, operator (Ω + correction)⟫_ℂ‖ ≤ ‖operator (Ω + correction)‖ := by
      simpa only [ground_data.norm_ground, one_mul] using
        (norm_inner_le_norm Ω (operator (Ω + correction)))
    _ ≤ 2 * ‖operator‖ :=
      corrected_operator_norm_le_two ground_data operator correction_bound

/-- The forcing term of the fixed-point map has norm at most four times the perturbation norm. -/
private lemma correction_forcing_norm_le_four (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) {correction : H}
    (correction_bound : ‖correction‖ ≤ 1) :
    ‖operator (Ω + correction) -
        ⟪Ω, operator (Ω + correction)⟫_ℂ • correction‖ ≤ 4 * ‖operator‖ := by
  have scalar_bound :
      ‖⟪Ω, operator (Ω + correction)⟫_ℂ‖ * ‖correction‖ ≤ 2 * ‖operator‖ := by
    calc
      ‖⟪Ω, operator (Ω + correction)⟫_ℂ‖ * ‖correction‖ ≤
          ‖⟪Ω, operator (Ω + correction)⟫_ℂ‖ * 1 :=
        mul_le_mul_of_nonneg_left correction_bound (norm_nonneg _)
      _ ≤ 2 * ‖operator‖ := by
        simpa only [mul_one] using
          corrected_overlap_norm_le_two ground_data operator correction_bound
  calc
    ‖operator (Ω + correction) -
        ⟪Ω, operator (Ω + correction)⟫_ℂ • correction‖ ≤
        ‖operator (Ω + correction)‖ +
          ‖⟪Ω, operator (Ω + correction)⟫_ℂ • correction‖ :=
      norm_sub_le _ _
    _ = ‖operator (Ω + correction)‖ +
        ‖⟪Ω, operator (Ω + correction)⟫_ℂ‖ * ‖correction‖ := by
      rw [norm_smul]
    _ ≤ 4 * ‖operator‖ := by
      linarith [corrected_operator_norm_le_two ground_data operator correction_bound]

/-- A fixed point lying in the unit ball is bounded linearly by the perturbation parameter. -/
private lemma fixed_point_norm_le (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) (parameter : ℝ) {correction : H}
    (correction_bound : ‖correction‖ ≤ 1)
    (fixed_point :
      correction = -(parameter : ℂ) •
        G (operator (Ω + correction) -
          ⟪Ω, operator (Ω + correction)⟫_ℂ • correction)) :
    ‖correction‖ ≤ 4 * |parameter| * ‖G‖ * ‖operator‖ := by
  let forcing :=
    operator (Ω + correction) - ⟪Ω, operator (Ω + correction)⟫_ℂ • correction
  have forcing_bound : ‖forcing‖ ≤ 4 * ‖operator‖ :=
    correction_forcing_norm_le_four ground_data operator correction_bound
  calc
    ‖correction‖ =
        ‖-(parameter : ℂ) •
          G (operator (Ω + correction) -
            ⟪Ω, operator (Ω + correction)⟫_ℂ • correction)‖ :=
      congrArg norm fixed_point
    _ = |parameter| * ‖G forcing‖ := by
      change ‖-(parameter : ℂ) • G forcing‖ = |parameter| * ‖G forcing‖
      simp only [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |parameter| * (‖G‖ * ‖forcing‖) :=
      mul_le_mul_of_nonneg_left (G.le_opNorm forcing) (abs_nonneg parameter)
    _ ≤ |parameter| * (‖G‖ * (4 * ‖operator‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left forcing_bound (norm_nonneg G))
        (abs_nonneg parameter)
    _ = 4 * |parameter| * ‖G‖ * ‖operator‖ := by ring

/-- Every solution of the perturbative fixed-point equation is orthogonal to the original ground. -/
private lemma fixed_point_orthogonal (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) (parameter : ℝ) {correction : H}
    (fixed_point :
      correction = -(parameter : ℂ) •
        G (operator (Ω + correction) -
          ⟪Ω, operator (Ω + correction)⟫_ℂ • correction)) :
    ⟪Ω, correction⟫_ℂ = 0 := by
  calc
    ⟪Ω, correction⟫_ℂ =
        ⟪Ω, -(parameter : ℂ) •
          G (operator (Ω + correction) -
            ⟪Ω, operator (Ω + correction)⟫_ℂ • correction)⟫_ℂ :=
      congrArg (fun vector : H => ⟪Ω, vector⟫_ℂ) fixed_point
    _ = 0 := by
      rw [inner_smul_right, ground_data.resolvent_orthogonal, mul_zero]

/-- A fixed point produces a nonzero unnormalized candidate eigenvector. -/
private lemma fixed_point_sum_ne_zero (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) (parameter : ℝ) {correction : H}
    (fixed_point :
      correction = -(parameter : ℂ) •
        G (operator (Ω + correction) -
          ⟪Ω, operator (Ω + correction)⟫_ℂ • correction)) :
    Ω + correction ≠ 0 := by
  have overlap : ⟪Ω, Ω + correction⟫_ℂ = 1 := by
    rw [inner_add_right,
      fixed_point_orthogonal ground_data operator parameter fixed_point]
    simp [inner_self_eq_norm_sq_to_K, ground_data.norm_ground]
  intro sum_zero
  rw [sum_zero, inner_zero_right] at overlap
  exact zero_ne_one overlap

/-- The fixed-point equation supplies the generator-domain eigenvector equation before normalization. -/
private lemma fixed_point_eigenvector (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) (parameter : ℝ) {correction : H}
    (fixed_point :
      correction = -(parameter : ℂ) •
        G (operator (Ω + correction) -
          ⟪Ω, operator (Ω + correction)⟫_ℂ • correction)) :
    ∃ image : H,
      HasDerivAt (fun time : ℝ => U time (Ω + correction)) (Complex.I • image) 0 ∧
      image + (parameter : ℂ) • operator (Ω + correction) =
        ((parameter : ℂ) * ⟪Ω, operator (Ω + correction)⟫_ℂ) • (Ω + correction) := by
  let forcing :=
    operator (Ω + correction) - ⟪Ω, operator (Ω + correction)⟫_ℂ • correction
  have correction_orthogonal :=
    fixed_point_orthogonal ground_data operator parameter fixed_point
  have forcing_overlap : ⟪Ω, forcing⟫_ℂ = ⟪Ω, operator (Ω + correction)⟫_ℂ := by
    simp only [forcing, inner_sub_right, inner_smul_right,
      correction_orthogonal, mul_zero, sub_zero]
  have correction_deriv :
      HasDerivAt (fun time : ℝ => U time correction)
        (Complex.I • (-(parameter : ℂ) • (forcing - ⟪Ω, forcing⟫_ℂ • Ω))) 0 := by
    simpa only [forcing, ← fixed_point] using
      generator_const_smul (ground_data.resolvent forcing) (-(parameter : ℂ))
  refine ⟨-(parameter : ℂ) • (forcing - ⟪Ω, forcing⟫_ℂ • Ω), ?_, ?_⟩
  · simpa only [zero_add] using
      generator_add (generator_ground ground_data) correction_deriv
  · rw [forcing_overlap]
    simp only [forcing, smul_sub, smul_add, smul_smul, neg_mul, neg_smul]
    abel

/-- The nonlinear forcing term in the correction equation. -/
private def correctionForcing (ground : H) (operator : H →L[ℂ] H)
    (correction : H) : H :=
  operator (ground + correction) -
    ⟪ground, operator (ground + correction)⟫_ℂ • correction

/-- The contraction map whose fixed point is the unnormalized ground-vector correction. -/
private def correctionMap (ground : H) (resolvent operator : H →L[ℂ] H)
    (parameter : ℝ) (correction : H) : H :=
  -(parameter : ℂ) • resolvent (correctionForcing ground operator correction)

/-- The scalar coefficient in the correction map is Lipschitz with constant `‖operator‖`. -/
private lemma correction_overlap_difference_norm_le
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    (first second : H) :
    ‖⟪Ω, operator (Ω + first)⟫_ℂ - ⟪Ω, operator (Ω + second)⟫_ℂ‖ ≤
      ‖operator‖ * ‖first - second‖ := by
  have difference :
      operator (Ω + first) - operator (Ω + second) = operator (first - second) := by
    rw [← map_sub]
    congr 1
    abel
  calc
    ‖⟪Ω, operator (Ω + first)⟫_ℂ - ⟪Ω, operator (Ω + second)⟫_ℂ‖ =
        ‖⟪Ω, operator (first - second)⟫_ℂ‖ := by
      rw [← inner_sub_right, difference]
    _ ≤ ‖operator (first - second)‖ := by
      simpa only [ground_data.norm_ground, one_mul] using
        (norm_inner_le_norm Ω (operator (first - second)))
    _ ≤ ‖operator‖ * ‖first - second‖ := operator.le_opNorm _

/-- Multiplying a coefficient difference by a vector in the unit ball preserves its bound. -/
private lemma correction_overlap_difference_smul_norm_le
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    (first second : H) (second_bound : ‖second‖ ≤ 1) :
    ‖(⟪Ω, operator (Ω + first)⟫_ℂ -
        ⟪Ω, operator (Ω + second)⟫_ℂ) • second‖ ≤
      ‖operator‖ * ‖first - second‖ := by
  rw [norm_smul]
  calc
    ‖⟪Ω, operator (Ω + first)⟫_ℂ -
        ⟪Ω, operator (Ω + second)⟫_ℂ‖ * ‖second‖ ≤
        ‖⟪Ω, operator (Ω + first)⟫_ℂ -
          ⟪Ω, operator (Ω + second)⟫_ℂ‖ * 1 :=
      mul_le_mul_of_nonneg_left second_bound (norm_nonneg _)
    _ ≤ ‖operator‖ * ‖first - second‖ := by
      simpa only [mul_one] using
        correction_overlap_difference_norm_le ground_data operator first second

/-- On the closed unit ball the forcing term is Lipschitz with constant `4‖operator‖`. -/
private lemma correction_forcing_difference_norm_le
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    {first second : H} (first_bound : ‖first‖ ≤ 1) (second_bound : ‖second‖ ≤ 1) :
    ‖correctionForcing Ω operator first - correctionForcing Ω operator second‖ ≤
      4 * ‖operator‖ * ‖first - second‖ := by
  have difference :
      correctionForcing Ω operator first - correctionForcing Ω operator second =
        operator (first - second) -
          ⟪Ω, operator (Ω + first)⟫_ℂ • (first - second) -
          (⟪Ω, operator (Ω + first)⟫_ℂ -
            ⟪Ω, operator (Ω + second)⟫_ℂ) • second := by
    simp only [correctionForcing, map_add, map_sub, smul_sub, sub_smul]
    abel
  have first_scaled :
      ‖⟪Ω, operator (Ω + first)⟫_ℂ • (first - second)‖ ≤
        (2 * ‖operator‖) * ‖first - second‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (corrected_overlap_norm_le_two ground_data operator first_bound) (norm_nonneg _)
  rw [difference]
  calc
    ‖operator (first - second) -
        ⟪Ω, operator (Ω + first)⟫_ℂ • (first - second) -
        (⟪Ω, operator (Ω + first)⟫_ℂ -
          ⟪Ω, operator (Ω + second)⟫_ℂ) • second‖ ≤
        ‖operator (first - second)‖ +
          ‖⟪Ω, operator (Ω + first)⟫_ℂ • (first - second)‖ +
          ‖(⟪Ω, operator (Ω + first)⟫_ℂ -
            ⟪Ω, operator (Ω + second)⟫_ℂ) • second‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖operator‖ * ‖first - second‖ +
        (2 * ‖operator‖) * ‖first - second‖ +
        ‖operator‖ * ‖first - second‖ :=
      add_le_add (add_le_add (operator.le_opNorm _) first_scaled)
        (correction_overlap_difference_smul_norm_le
          ground_data operator first second second_bound)
    _ = 4 * ‖operator‖ * ‖first - second‖ := by ring

/-- The correction map sends the unit ball into a ball with radius linear in the parameter. -/
private lemma correction_map_norm_le (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) (parameter : ℝ) {correction : H}
    (correction_bound : ‖correction‖ ≤ 1) :
    ‖correctionMap Ω G operator parameter correction‖ ≤
      4 * |parameter| * ‖G‖ * ‖operator‖ := by
  have forcing_bound : ‖correctionForcing Ω operator correction‖ ≤ 4 * ‖operator‖ :=
    correction_forcing_norm_le_four ground_data operator correction_bound
  simp only [correctionMap, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  calc
    |parameter| * ‖G (correctionForcing Ω operator correction)‖ ≤
        |parameter| * (‖G‖ * ‖correctionForcing Ω operator correction‖) :=
      mul_le_mul_of_nonneg_left (G.le_opNorm _) (abs_nonneg parameter)
    _ ≤ |parameter| * (‖G‖ * (4 * ‖operator‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left forcing_bound (norm_nonneg G))
        (abs_nonneg parameter)
    _ = 4 * |parameter| * ‖G‖ * ‖operator‖ := by ring

/-- On the unit ball the correction map has Lipschitz constant `4|parameter|‖G‖‖operator‖`. -/
private lemma correction_map_difference_norm_le
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    (parameter : ℝ) {first second : H}
    (first_bound : ‖first‖ ≤ 1) (second_bound : ‖second‖ ≤ 1) :
    ‖correctionMap Ω G operator parameter first -
        correctionMap Ω G operator parameter second‖ ≤
      (4 * |parameter| * ‖G‖ * ‖operator‖) * ‖first - second‖ := by
  have difference :
      correctionMap Ω G operator parameter first -
          correctionMap Ω G operator parameter second =
        -(parameter : ℂ) •
          G (correctionForcing Ω operator first - correctionForcing Ω operator second) := by
    simp only [correctionMap, map_sub, smul_sub]
  have forcing_bound :=
    correction_forcing_difference_norm_le ground_data operator first_bound second_bound
  rw [difference, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  calc
    |parameter| *
        ‖G (correctionForcing Ω operator first - correctionForcing Ω operator second)‖ ≤
        |parameter| * (‖G‖ *
          ‖correctionForcing Ω operator first - correctionForcing Ω operator second‖) :=
      mul_le_mul_of_nonneg_left (G.le_opNorm _) (abs_nonneg parameter)
    _ ≤ |parameter| * (‖G‖ * (4 * ‖operator‖ * ‖first - second‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left forcing_bound (norm_nonneg G))
        (abs_nonneg parameter)
    _ = (4 * |parameter| * ‖G‖ * ‖operator‖) * ‖first - second‖ := by ring

/-- The contraction theorem produces a correction in the closed unit ball. -/
private lemma exists_correction_of_small (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) (parameter : ℝ)
    (small : 4 * |parameter| * ‖G‖ * ‖operator‖ ≤ 1 / 2) :
    ∃ correction : H, ‖correction‖ ≤ 1 ∧
      correction = correctionMap Ω G operator parameter correction := by
  let ball : Set H := {correction | ‖correction‖ ≤ 1}
  have ball_closed : IsClosed ball := isClosed_le continuous_norm continuous_const
  letI : CompleteSpace ball := ball_closed.completeSpace_coe
  let ballMap : ball → ball := fun correction =>
    ⟨correctionMap Ω G operator parameter correction, by
      have bound := correction_map_norm_le ground_data operator parameter correction.property
      exact bound.trans (small.trans (by norm_num))⟩
  have contraction : ContractingWith (1 / 2 : NNReal) ballMap := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro first second
    change dist (ballMap first : H) (ballMap second : H) ≤
      ((1 / 2 : NNReal) : ℝ) * dist (first : H) (second : H)
    rw [dist_eq_norm, dist_eq_norm]
    change ‖correctionMap Ω G operator parameter first -
        correctionMap Ω G operator parameter second‖ ≤
      (1 / 2 : ℝ) * ‖(first : H) - (second : H)‖
    exact (correction_map_difference_norm_le ground_data operator parameter
      first.property second.property).trans
        (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  let initial : ball := ⟨0, by simp [ball]⟩
  letI : Nonempty ball := ⟨initial⟩
  let point : ball := ContractingWith.fixedPoint ballMap contraction
  have point_fixed : ballMap point = point :=
    ContractingWith.fixedPoint_isFixedPt contraction
  refine ⟨point.val, point.property, ?_⟩
  exact (congrArg Subtype.val point_fixed).symm

/-- The quantitative smallness condition for the correction map holds near zero. -/
private lemma correction_parameter_eventually_small
    (operator : H →L[ℂ] H) :
    ∀ᶠ parameter : ℝ in 𝓝 0,
      4 * |parameter| * ‖G‖ * ‖operator‖ ≤ 1 / 2 := by
  have bound_continuous :
      Continuous (fun parameter : ℝ => 4 * |parameter| * ‖G‖ * ‖operator‖) := by
    fun_prop
  have convergence :
      Tendsto (fun parameter : ℝ => 4 * |parameter| * ‖G‖ * ‖operator‖)
        (𝓝 0) (𝓝 0) := by
    simpa using bound_continuous.tendsto (0 : ℝ)
  filter_upwards
    [convergence.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with parameter bound
  exact le_of_lt bound

/-- Choose a correction curve that solves the fixed-point equation near zero and vanishes at zero. -/
private lemma exists_correction_curve (ground_data : IsolatedGround U Ω Δ G)
    (operator : H →L[ℂ] H) :
    ∃ correction : ℝ → H, correction 0 = 0 ∧
      ∀ᶠ parameter : ℝ in 𝓝 0, ‖correction parameter‖ ≤ 1 ∧
        correction parameter =
          correctionMap Ω G operator parameter (correction parameter) := by
  classical
  let small : ℝ → Prop :=
    fun parameter => 4 * |parameter| * ‖G‖ * ‖operator‖ ≤ 1 / 2
  have choices : ∀ parameter : ℝ, ∃ vector : H, small parameter →
      ‖vector‖ ≤ 1 ∧ vector = correctionMap Ω G operator parameter vector := by
    intro parameter
    by_cases bound : small parameter
    · obtain ⟨vector, vector_bound, vector_fixed⟩ :=
        exists_correction_of_small ground_data operator parameter bound
      exact ⟨vector, fun _ => ⟨vector_bound, vector_fixed⟩⟩
    · exact ⟨0, fun contradiction => False.elim (bound contradiction)⟩
  choose correction correction_spec using choices
  have small_zero : small 0 := by
    dsimp [small]
    norm_num
  have correction_zero : correction 0 = 0 := by
    have fixed := (correction_spec 0 small_zero).2
    simpa only [correctionMap, Complex.ofReal_zero, neg_zero, zero_smul] using fixed
  refine ⟨correction, correction_zero, ?_⟩
  filter_upwards [correction_parameter_eventually_small (G := G) operator]
    with parameter bound
  exact correction_spec parameter bound

/-- The linear fixed-point bound forces every such correction curve to converge to zero. -/
private lemma correction_curve_tendsto_zero
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    {correction : ℝ → H}
    (correction_spec : ∀ᶠ parameter : ℝ in 𝓝 0,
      ‖correction parameter‖ ≤ 1 ∧
        correction parameter =
          correctionMap Ω G operator parameter (correction parameter)) :
    Tendsto correction (𝓝 0) (𝓝 0) := by
  have bound_continuous :
      Continuous (fun parameter : ℝ => 4 * |parameter| * ‖G‖ * ‖operator‖) := by
    fun_prop
  have bound_limit :
      Tendsto (fun parameter : ℝ => 4 * |parameter| * ‖G‖ * ‖operator‖)
        (𝓝 0) (𝓝 0) := by
    simpa using bound_continuous.tendsto (0 : ℝ)
  apply Metric.tendsto_nhds.mpr
  intro radius radius_positive
  filter_upwards
    [correction_spec, bound_limit.eventually (gt_mem_nhds radius_positive)]
    with parameter specification parameter_small
  simpa only [dist_zero_right] using
    (fixed_point_norm_le ground_data operator parameter
      specification.1 specification.2).trans_lt parameter_small

/-- The resolvent of the forcing converges to the expected first-order response vector. -/
private lemma correction_resolvent_forcing_tendsto
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    {correction : ℝ → H}
    (correction_spec : ∀ᶠ parameter : ℝ in 𝓝 0,
      ‖correction parameter‖ ≤ 1 ∧
        correction parameter =
          correctionMap Ω G operator parameter (correction parameter)) :
    Tendsto
      (fun parameter : ℝ => G (correctionForcing Ω operator (correction parameter)))
      (𝓝 0) (𝓝 (G (operator Ω))) := by
  have correction_limit :=
    correction_curve_tendsto_zero ground_data operator correction_spec
  have outer_continuous :
      Continuous (fun vector : H => G (correctionForcing Ω operator vector)) := by
    unfold correctionForcing
    fun_prop
  have composed := (outer_continuous.tendsto (0 : H)).comp correction_limit
  change Tendsto
    (fun parameter : ℝ => G (correctionForcing Ω operator (correction parameter)))
    (𝓝 0) (𝓝 (G (correctionForcing Ω operator 0))) at composed
  simpa only [correctionForcing, add_zero, smul_zero, sub_zero] using composed

/-- The quadratic form of a bounded self-adjoint operator is real. -/
private lemma selfAdjoint_quadratic_im_zero
    {operator : H →L[ℂ] H} (self_adjoint : IsSelfAdjoint operator) (vector : H) :
    (⟪vector, operator vector⟫_ℂ).im = 0 := by
  have symmetry : ⟪operator vector, vector⟫_ℂ = ⟪vector, operator vector⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp self_adjoint) vector vector
  have conjugate_eq :
      conj ⟪vector, operator vector⟫_ℂ = ⟪vector, operator vector⟫_ℂ := by
    simpa only [inner_conj_symm] using symmetry
  have imaginary := congrArg Complex.im conjugate_eq
  simp only [Complex.conj_im] at imaginary
  linarith

/-- Any nonzero eigenvector of a real self-adjoint perturbation has a real eigenvalue. -/
private lemma perturbed_eigenvalue_im_zero
    (ground_data : IsolatedGround U Ω Δ G) {operator : H →L[ℂ] H}
    (self_adjoint : IsSelfAdjoint operator) (parameter : ℝ)
    {vector image : H} {eigenvalue : ℂ} (vector_ne_zero : vector ≠ 0)
    (derivative :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0)
    (equation :
      image + (parameter : ℂ) • operator vector = eigenvalue • vector) :
    eigenvalue.im = 0 := by
  have generator_real := (ground_data.form vector image derivative).1
  have operator_real := selfAdjoint_quadratic_im_zero self_adjoint vector
  have self_pairing :
      ⟪vector, vector⟫_ℂ = ((‖vector‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    change (‖vector‖ : ℂ) ^ 2 = ((‖vector‖ ^ 2 : ℝ) : ℂ)
    simp
  have paired := congrArg (fun result : H => (⟪vector, result⟫_ℂ).im) equation
  have product_zero : eigenvalue.im * ‖vector‖ ^ 2 = 0 := by
    simp only [inner_add_right, inner_smul_right, self_pairing,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      generator_real, operator_real, mul_zero, zero_mul, add_zero, zero_add] at paired
    exact paired.symm
  exact (mul_eq_zero.mp product_zero).resolve_right
    (ne_of_gt (pow_pos (norm_pos_iff.mpr vector_ne_zero) 2))

/-- A correction fixed point gives a generator-domain eigenvector with a real energy. -/
private lemma fixed_point_real_eigenvector
    (ground_data : IsolatedGround U Ω Δ G) {operator : H →L[ℂ] H}
    (self_adjoint : IsSelfAdjoint operator) (parameter : ℝ) {correction : H}
    (fixed_point : correction = correctionMap Ω G operator parameter correction) :
    ∃ energy : ℝ, ∃ image : H,
      HasDerivAt (fun time : ℝ => U time (Ω + correction)) (Complex.I • image) 0 ∧
      image + (parameter : ℂ) • operator (Ω + correction) =
        (energy : ℂ) • (Ω + correction) := by
  obtain ⟨image, derivative, equation⟩ :=
    fixed_point_eigenvector ground_data operator parameter fixed_point
  let eigenvalue : ℂ :=
    (parameter : ℂ) * ⟪Ω, operator (Ω + correction)⟫_ℂ
  have eigenvalue_real : eigenvalue.im = 0 :=
    perturbed_eigenvalue_im_zero ground_data self_adjoint parameter
      (fixed_point_sum_ne_zero ground_data operator parameter fixed_point)
      derivative equation
  have scalar_identity : (eigenvalue.re : ℂ) = eigenvalue := by
    apply Complex.ext
    · simp
    · simpa using eigenvalue_real.symm
  refine ⟨eigenvalue.re, image, derivative, ?_⟩
  rw [scalar_identity]
  exact equation

/-- The candidate eigenvalue is bounded linearly by the perturbation parameter. -/
private lemma corrected_eigenvalue_norm_le
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    (parameter : ℝ) {correction : H} (correction_bound : ‖correction‖ ≤ 1) :
    ‖(parameter : ℂ) * ⟪Ω, operator (Ω + correction)⟫_ℂ‖ ≤
      2 * |parameter| * ‖operator‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |parameter| * ‖⟪Ω, operator (Ω + correction)⟫_ℂ‖ ≤
        |parameter| * (2 * ‖operator‖) :=
      mul_le_mul_of_nonneg_left
        (corrected_overlap_norm_le_two ground_data operator correction_bound)
        (abs_nonneg parameter)
    _ = 2 * |parameter| * ‖operator‖ := by ring

/-- Normalizing a fixed-point eigenvector preserves its real eigenvalue and generator domain. -/
private lemma fixed_point_unit_eigenvector
    (ground_data : IsolatedGround U Ω Δ G) {operator : H →L[ℂ] H}
    (self_adjoint : IsSelfAdjoint operator) (parameter : ℝ) {correction : H}
    (fixed_point : correction = correctionMap Ω G operator parameter correction) :
    ∃ energy : ℝ, ∃ image : H,
      ‖((‖Ω + correction‖⁻¹ : ℝ) : ℂ) • (Ω + correction)‖ = 1 ∧
      HasDerivAt
        (fun time : ℝ =>
          U time (((‖Ω + correction‖⁻¹ : ℝ) : ℂ) • (Ω + correction)))
        (Complex.I • image) 0 ∧
      image + ((parameter : ℂ) • operator)
          (((‖Ω + correction‖⁻¹ : ℝ) : ℂ) • (Ω + correction)) =
        (energy : ℂ) • (((‖Ω + correction‖⁻¹ : ℝ) : ℂ) • (Ω + correction)) := by
  obtain ⟨energy, image, derivative, equation⟩ :=
    fixed_point_real_eigenvector ground_data self_adjoint parameter fixed_point
  have length_positive : 0 < ‖Ω + correction‖ :=
    norm_pos_iff.mpr
      (fixed_point_sum_ne_zero ground_data operator parameter fixed_point)
  let coefficient : ℂ := ((‖Ω + correction‖⁻¹ : ℝ) : ℂ)
  have coefficient_norm : ‖coefficient‖ = ‖Ω + correction‖⁻¹ := by
    dsimp [coefficient]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr length_positive)]
  refine ⟨energy, coefficient • image, ?_, ?_, ?_⟩
  · change ‖coefficient • (Ω + correction)‖ = 1
    rw [norm_smul, coefficient_norm, inv_mul_cancel₀ (ne_of_gt length_positive)]
  · exact generator_const_smul derivative coefficient
  · change coefficient • image +
        ((parameter : ℂ) • operator) (coefficient • (Ω + correction)) =
      (energy : ℂ) • (coefficient • (Ω + correction))
    calc
      coefficient • image +
          ((parameter : ℂ) • operator) (coefficient • (Ω + correction)) =
          coefficient • (image + (parameter : ℂ) • operator (Ω + correction)) := by
        rw [ContinuousLinearMap.smul_apply, map_smul]
        simp only [smul_add, smul_smul, mul_comm coefficient (parameter : ℂ)]
      _ = (energy : ℂ) • (coefficient • (Ω + correction)) := by
        rw [equation]
        simp only [smul_smul, mul_comm coefficient (energy : ℂ)]

/-- The correction's difference quotient is the negative resolvent forcing near zero. -/
private lemma correction_curve_hasDerivAt
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    {correction : ℝ → H} (correction_zero : correction 0 = 0)
    (correction_spec : ∀ᶠ parameter : ℝ in 𝓝 0,
      ‖correction parameter‖ ≤ 1 ∧ correction parameter =
        correctionMap Ω G operator parameter (correction parameter)) :
    HasDerivAt correction (-(G (operator Ω))) 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have forcing_limit :=
    (correction_resolvent_forcing_tendsto ground_data operator correction_spec).neg
  have slope_eq : slope correction 0 =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun parameter : ℝ =>
        -G (correctionForcing Ω operator (correction parameter))) := by
    filter_upwards
      [correction_spec.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with parameter specification parameter_mem
    have parameter_ne : parameter ≠ 0 := by simpa using parameter_mem
    have fixed_real :
        correction parameter =
          (-parameter) • G (correctionForcing Ω operator (correction parameter)) := by
      simpa only [correctionMap, ← Complex.ofReal_neg, complex_smul_eq_real_smul]
        using specification.2
    change (parameter - 0)⁻¹ • (correction parameter - correction 0) = _
    simp only [correction_zero, sub_zero]
    nth_rw 1 [fixed_real]
    rw [smul_smul, mul_neg, inv_mul_cancel₀ parameter_ne, neg_one_smul]
  exact (forcing_limit.mono_left nhdsWithin_le_nhds).congr' slope_eq.symm

/-- The squared norm has zero derivative when a differentiable complex Hilbert-space curve vanishes. -/
private lemma norm_square_hasDerivAt_zero
    {curve : ℝ → H} {tangent : H}
    (curve_zero : curve 0 = 0) (curve_deriv : HasDerivAt curve tangent 0) :
    HasDerivAt (fun parameter : ℝ => ‖curve parameter‖ ^ 2) 0 0 := by
  have complex_deriv :
      HasDerivAt (fun parameter : ℝ => ⟪curve parameter, curve parameter⟫_ℂ) 0 0 := by
    simpa only [curve_zero, inner_zero_left, inner_zero_right, add_zero] using
      curve_deriv.inner ℂ curve_deriv
  have real_deriv :
      HasDerivAt
        (fun parameter : ℝ => (⟪curve parameter, curve parameter⟫_ℂ).re) 0 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 complex_deriv
  simpa only [self_inner_real] using real_deriv

/-- The inverse square-root normalization factor has zero derivative at a vanishing correction. -/
private lemma inverse_length_hasDerivAt_zero
    {correction : ℝ → H} {tangent : H}
    (correction_zero : correction 0 = 0)
    (correction_deriv : HasDerivAt correction tangent 0) :
    HasDerivAt
      (fun parameter : ℝ => (Real.sqrt (1 + ‖correction parameter‖ ^ 2))⁻¹) 0 0 := by
  have square_deriv :
      HasDerivAt (fun parameter : ℝ => 1 + ‖correction parameter‖ ^ 2) 0 0 := by
    have square_rule := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      (norm_square_hasDerivAt_zero correction_zero correction_deriv)
    have pointwise :
        ((fun _ : ℝ => (1 : ℝ)) +
          (fun parameter : ℝ => ‖correction parameter‖ ^ 2)) =
        (fun parameter : ℝ => 1 + ‖correction parameter‖ ^ 2) := by
      funext parameter
      rfl
    rw [pointwise] at square_rule
    simpa only [zero_add] using square_rule
  have length_deriv :
      HasDerivAt (fun parameter : ℝ => Real.sqrt (1 + ‖correction parameter‖ ^ 2))
        0 0 := by
    simpa [correction_zero] using
      square_deriv.sqrt (by simp [correction_zero])
  have inverse_rule := length_deriv.inv (by simp [correction_zero])
  have pointwise :
      (fun parameter : ℝ => Real.sqrt (1 + ‖correction parameter‖ ^ 2))⁻¹ =
      (fun parameter : ℝ => (Real.sqrt (1 + ‖correction parameter‖ ^ 2))⁻¹) := by
    funext parameter
    rfl
  rw [pointwise] at inverse_rule
  simpa only [neg_zero, zero_div] using inverse_rule

/-- The square-root normalization has zero derivative at a vanishing correction. -/
private lemma normalized_correction_hasDerivAt
    {correction : ℝ → H} {tangent : H}
    (correction_zero : correction 0 = 0)
    (correction_deriv : HasDerivAt correction tangent 0) :
    HasDerivAt
      (fun parameter : ℝ =>
        (Real.sqrt (1 + ‖correction parameter‖ ^ 2))⁻¹ • (Ω + correction parameter))
      tangent 0 := by
  have inverse_deriv := inverse_length_hasDerivAt_zero correction_zero correction_deriv
  have sum_deriv :
      HasDerivAt (fun parameter : ℝ => Ω + correction parameter) tangent 0 := by
    have sum_rule := (hasDerivAt_const (0 : ℝ) Ω).add correction_deriv
    have pointwise :
        ((fun _ : ℝ => Ω) + correction) =
        (fun parameter : ℝ => Ω + correction parameter) := by
      funext parameter
      rfl
    rw [pointwise] at sum_rule
    simpa only [zero_add] using sum_rule
  have product_rule := inverse_deriv.smul sum_deriv
  have pointwise :
      ((fun parameter : ℝ => (Real.sqrt (1 + ‖correction parameter‖ ^ 2))⁻¹) •
        (fun parameter : ℝ => Ω + correction parameter)) =
      (fun parameter : ℝ =>
        (Real.sqrt (1 + ‖correction parameter‖ ^ 2))⁻¹ • (Ω + correction parameter)) := by
    funext parameter
    rfl
  rw [pointwise] at product_rule
  simpa only [correction_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, Real.sqrt_one, inv_one, zero_smul, one_smul, zero_add] using product_rule

/-- Orthogonality of a fixed-point correction identifies the normalization factor. -/
private lemma fixed_point_length_eq
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    (parameter : ℝ) {correction : H}
    (fixed_point : correction = correctionMap Ω G operator parameter correction) :
    Real.sqrt (1 + ‖correction‖ ^ 2) = ‖Ω + correction‖ := by
  have first_zero := fixed_point_orthogonal ground_data operator parameter fixed_point
  have second_zero : ⟪correction, Ω⟫_ℂ = 0 := by
    simpa only [inner_conj_symm, map_zero] using congrArg conj first_zero
  have self_pairing := congrArg Complex.re
    (show ⟪Ω + correction, Ω + correction⟫_ℂ =
        ⟪Ω, Ω⟫_ℂ + ⟪correction, correction⟫_ℂ by
      simp only [inner_add_left, inner_add_right, first_zero, second_zero,
        add_zero, zero_add])
  have square_identity : ‖Ω + correction‖ ^ 2 = 1 + ‖correction‖ ^ 2 := by
    simpa only [Complex.add_re, self_inner_real, ground_data.norm_ground, one_pow]
      using self_pairing
  rw [← square_identity]
  exact Real.sqrt_sq (norm_nonneg _)

/-- Adding a bounded self-adjoint operator preserves symmetry on the generator domain. -/
private lemma perturbed_generator_symmetric
    (ground_data : IsolatedGround U Ω Δ G) {operator : H →L[ℂ] H}
    (self_adjoint : IsSelfAdjoint operator)
    {first second first_image second_image : H}
    (first_deriv :
      HasDerivAt (fun time : ℝ => U time first) (Complex.I • first_image) 0)
    (second_deriv :
      HasDerivAt (fun time : ℝ => U time second) (Complex.I • second_image) 0) :
    ⟪first, second_image + operator second⟫_ℂ =
      ⟪first_image + operator first, second⟫_ℂ := by
  have symmetry : ⟪operator first, second⟫_ℂ = ⟪first, operator second⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp self_adjoint) first second
  rw [inner_add_right, inner_add_left,
    generator_symmetric ground_data first_deriv second_deriv]
  exact congrArg (fun scalar : ℂ => ⟪first_image, second⟫_ℂ + scalar) symmetry.symm

/-- Subtracting an eigenvector does not change the image under the energy-shifted operator. -/
private lemma eigen_remainder_shift
    {operator : H →L[ℂ] H} {energy : ℝ}
    {eigenvector eigenimage vector image : H}
    (equation : eigenimage + operator eigenvector = (energy : ℂ) • eigenvector)
    (coefficient : ℂ) :
    (image - coefficient • eigenimage) + operator (vector - coefficient • eigenvector) -
        (energy : ℂ) • (vector - coefficient • eigenvector) =
      image + operator vector - (energy : ℂ) • vector := by
  calc
    _ = (image + operator vector - (energy : ℂ) • vector) -
        coefficient •
          (eigenimage + operator eigenvector - (energy : ℂ) • eigenvector) := by
      simp only [map_sub, map_smul, smul_add, smul_sub, smul_smul,
        mul_comm coefficient (energy : ℂ)]
      abel
    _ = _ := by rw [equation, sub_self, smul_zero, sub_zero]

/-- Symmetry makes the shifted quadratic form unchanged by subtracting an eigenvector. -/
private lemma eigen_remainder_pairing
    (ground_data : IsolatedGround U Ω Δ G) {operator : H →L[ℂ] H}
    (self_adjoint : IsSelfAdjoint operator) {energy : ℝ}
    {eigenvector eigenimage vector image : H}
    (eigen_deriv :
      HasDerivAt (fun time : ℝ => U time eigenvector) (Complex.I • eigenimage) 0)
    (vector_deriv :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0)
    (equation : eigenimage + operator eigenvector = (energy : ℂ) • eigenvector)
    (coefficient : ℂ) :
    ⟪vector, image + operator vector - (energy : ℂ) • vector⟫_ℂ =
      ⟪vector - coefficient • eigenvector,
        (image - coefficient • eigenimage) + operator (vector - coefficient • eigenvector) -
          (energy : ℂ) • (vector - coefficient • eigenvector)⟫_ℂ := by
  have remainder_deriv := generator_sub_smul vector_deriv eigen_deriv coefficient
  have pairing :=
    perturbed_generator_symmetric ground_data self_adjoint eigen_deriv remainder_deriv
  have cross_zero :
      ⟪eigenvector,
        (image - coefficient • eigenimage) + operator (vector - coefficient • eigenvector) -
          (energy : ℂ) • (vector - coefficient • eigenvector)⟫_ℂ = 0 := by
    rw [inner_sub_right, pairing, equation, inner_smul_left, inner_smul_right]
    simp
  rw [inner_sub_left, inner_smul_left, cross_zero, mul_zero, sub_zero,
    eigen_remainder_shift equation coefficient]

/-- Pairing a vector with its real scalar multiple gives the scalar times its squared norm. -/
private lemma real_scalar_self_pairing (energy : ℝ) (vector : H) :
    (⟪vector, (energy : ℂ) • vector⟫_ℂ).re = energy * ‖vector‖ ^ 2 := by
  simpa only [ContinuousLinearMap.zero_apply, add_zero, inner_zero_right,
    Complex.zero_re] using
    (eigen_expectation_real (operator := (0 : H →L[ℂ] H))
      (vector := vector) (image := (energy : ℂ) • vector)
      (energy := energy) (by simp))

/-- The shifted perturbed form is nonnegative on the original ground vector's orthogonal complement. -/
private lemma orthogonal_shifted_form_nonneg
    (ground_data : IsolatedGround U Ω Δ G)
    {operator : H →L[ℂ] H} {energy : ℝ}
    (small : energy + ‖operator‖ ≤ Δ) {vector image : H}
    (derivative :
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0)
    (orthogonal : ⟪Ω, vector⟫_ℂ = 0) :
    0 ≤ (⟪vector, image + operator vector - (energy : ℂ) • vector⟫_ℂ).re := by
  have lower : Δ * ‖vector‖ ^ 2 ≤ (⟪vector, image⟫_ℂ).re := by
    simpa [orthogonal] using (ground_data.form vector image derivative).2
  have negative_bound :
      -(⟪vector, operator vector⟫_ℂ).re ≤ ‖operator‖ * ‖vector‖ ^ 2 := by
    simpa only [ContinuousLinearMap.neg_apply, inner_neg_right,
      Complex.neg_re, norm_neg] using quadratic_re_le (-operator) vector
  have coefficient_bound :=
    mul_le_mul_of_nonneg_right small (sq_nonneg ‖vector‖)
  rw [inner_sub_right, Complex.sub_re, inner_add_right, Complex.add_re,
    real_scalar_self_pairing]
  nlinarith

/-- A sufficiently low eigenvalue with nonzero ground overlap is a lower bound on the whole form. -/
private lemma eigenvector_minimal_of_small
    (ground_data : IsolatedGround U Ω Δ G) {operator : H →L[ℂ] H}
    (self_adjoint : IsSelfAdjoint operator) {energy : ℝ}
    (small : energy + ‖operator‖ ≤ Δ) {eigenvector eigenimage : H}
    (overlap_ne : ⟪Ω, eigenvector⟫_ℂ ≠ 0)
    (eigen_deriv :
      HasDerivAt (fun time : ℝ => U time eigenvector) (Complex.I • eigenimage) 0)
    (equation : eigenimage + operator eigenvector = (energy : ℂ) • eigenvector) :
    ∀ vector image : H,
      HasDerivAt (fun time : ℝ => U time vector) (Complex.I • image) 0 →
        energy * ‖vector‖ ^ 2 ≤ (⟪vector, image + operator vector⟫_ℂ).re := by
  intro vector image vector_deriv
  let coefficient : ℂ := ⟪Ω, vector⟫_ℂ / ⟪Ω, eigenvector⟫_ℂ
  have orthogonal : ⟪Ω, vector - coefficient • eigenvector⟫_ℂ = 0 := by
    simp only [inner_sub_right, inner_smul_right, coefficient]
    rw [div_mul_cancel₀ _ overlap_ne, sub_self]
  have nonnegative := orthogonal_shifted_form_nonneg ground_data small
    (generator_sub_smul vector_deriv eigen_deriv coefficient) orthogonal
  have pairing := eigen_remainder_pairing ground_data self_adjoint
    eigen_deriv vector_deriv equation coefficient
  have shifted_nonnegative :
      0 ≤ (⟪vector, image + operator vector - (energy : ℂ) • vector⟫_ℂ).re := by
    rw [pairing]
    exact nonnegative
  rw [inner_sub_right, Complex.sub_re, real_scalar_self_pairing] at shifted_nonnegative
  exact sub_nonneg.mp shifted_nonnegative

/-- A normalized fixed-point eigenvector has energy at most `2|parameter|‖operator‖`. -/
private lemma fixed_point_unit_energy_le
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H)
    (parameter : ℝ) {correction image : H} {energy : ℝ}
    (correction_bound : ‖correction‖ ≤ 1)
    (fixed_point : correction = correctionMap Ω G operator parameter correction)
    (derivative :
      HasDerivAt
        (fun time : ℝ => U time (((‖Ω + correction‖⁻¹ : ℝ) : ℂ) • (Ω + correction)))
        (Complex.I • image) 0)
    (equation :
      image + ((parameter : ℂ) • operator)
          (((‖Ω + correction‖⁻¹ : ℝ) : ℂ) • (Ω + correction)) =
        (energy : ℂ) • (((‖Ω + correction‖⁻¹ : ℝ) : ℂ) • (Ω + correction))) :
    energy ≤ 2 * |parameter| * ‖operator‖ := by
  let coefficient : ℂ := ((‖Ω + correction‖⁻¹ : ℝ) : ℂ)
  have coefficient_ne : coefficient ≠ 0 := by
    dsimp [coefficient]
    exact_mod_cast inv_ne_zero (ne_of_gt (norm_pos_iff.mpr
      (fixed_point_sum_ne_zero ground_data operator parameter fixed_point)))
  have overlap : ⟪Ω, Ω + correction⟫_ℂ = 1 := by
    rw [inner_add_right, fixed_point_orthogonal ground_data operator parameter fixed_point]
    simp [inner_self_eq_norm_sq_to_K, ground_data.norm_ground]
  have paired := congrArg (fun vector : H => ⟪Ω, vector⟫_ℂ) equation
  change ⟪Ω, image + ((parameter : ℂ) • operator) (coefficient • (Ω + correction))⟫_ℂ =
    ⟪Ω, (energy : ℂ) • (coefficient • (Ω + correction))⟫_ℂ at paired
  simp only [inner_add_right, generator_image_orthogonal ground_data derivative,
    zero_add, ContinuousLinearMap.smul_apply, map_smul, inner_smul_right,
    overlap, mul_one] at paired
  have energy_eq :
      (energy : ℂ) = (parameter : ℂ) * ⟪Ω, operator (Ω + correction)⟫_ℂ := by
    apply mul_left_cancel₀ coefficient_ne
    simpa only [mul_comm, mul_left_comm, mul_assoc] using paired.symm
  have bound := corrected_eigenvalue_norm_le ground_data operator parameter correction_bound
  rw [← energy_eq, Complex.norm_real, Real.norm_eq_abs] at bound
  exact (le_abs_self energy).trans bound

/-- A sufficiently small fixed-point correction gives a normalized ground vector. -/
private lemma fixed_point_ground_of_small
    (ground_data : IsolatedGround U Ω Δ G) {operator : H →L[ℂ] H}
    (self_adjoint : IsSelfAdjoint operator) (parameter : ℝ) {correction : H}
    (correction_bound : ‖correction‖ ≤ 1)
    (fixed_point : correction = correctionMap Ω G operator parameter correction)
    (small : 3 * |parameter| * ‖operator‖ ≤ Δ) :
    IsGroundVector U ((parameter : ℂ) • operator)
      (((‖Ω + correction‖⁻¹ : ℝ) : ℂ) • (Ω + correction)) := by
  obtain ⟨energy, image, unit, derivative, equation⟩ :=
    fixed_point_unit_eigenvector ground_data self_adjoint parameter fixed_point
  have energy_bound := fixed_point_unit_energy_le ground_data operator parameter
    correction_bound fixed_point derivative equation
  have overlap : ⟪Ω, Ω + correction⟫_ℂ = 1 := by
    rw [inner_add_right, fixed_point_orthogonal ground_data operator parameter fixed_point]
    simp [inner_self_eq_norm_sq_to_K, ground_data.norm_ground]
  have overlap_ne :
      ⟪Ω, (((‖Ω + correction‖⁻¹ : ℝ) : ℂ) • (Ω + correction))⟫_ℂ ≠ 0 := by
    rw [inner_smul_right, overlap, mul_one]
    exact_mod_cast inv_ne_zero (ne_of_gt (norm_pos_iff.mpr
      (fixed_point_sum_ne_zero ground_data operator parameter fixed_point)))
  have scaled_self_adjoint : IsSelfAdjoint ((parameter : ℂ) • operator) := by
    change star ((parameter : ℂ) • operator) = (parameter : ℂ) • operator
    rw [star_smul, self_adjoint.star_eq]
    simp
  have operator_norm : ‖(parameter : ℂ) • operator‖ = |parameter| * ‖operator‖ := by
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨unit, energy, ⟨image, derivative, equation⟩, ?_⟩
  apply eigenvector_minimal_of_small ground_data scaled_self_adjoint
    (energy := energy) (eigenvector := (((‖Ω + correction‖⁻¹ : ℝ) : ℂ) •
      (Ω + correction))) ?_ overlap_ne derivative equation
  rw [operator_norm]
  linarith

/-- The smallness condition needed for form minimality holds on a neighborhood of zero. -/
private lemma ground_parameter_eventually_small
    (ground_data : IsolatedGround U Ω Δ G) (operator : H →L[ℂ] H) :
    ∀ᶠ parameter : ℝ in 𝓝 0, 3 * |parameter| * ‖operator‖ ≤ Δ := by
  have bound_continuous :
      Continuous (fun parameter : ℝ => 3 * |parameter| * ‖operator‖) := by
    fun_prop
  have convergence :
      Tendsto (fun parameter : ℝ => 3 * |parameter| * ‖operator‖)
        (𝓝 0) (𝓝 0) := by
    simpa using bound_continuous.tendsto (0 : ℝ)
  filter_upwards [convergence.eventually (gt_mem_nhds ground_data.gap_pos)]
    with parameter bound
  exact le_of_lt bound

/-- For small `ε` the operator `Ĥ + ε V` has a unit ground vector `χ ε`, and
`χ ε = Ω - ε G V Ω + o(ε)`. -/
theorem IsolatedGround.exists_ground (h : IsolatedGround U Ω Δ G) {V : H →L[ℂ] H}
    (hV : IsSelfAdjoint V) : ∃ χ : ℝ → H, χ 0 = Ω ∧ HasDerivAt χ (-(G (V Ω))) 0 ∧
      ∀ᶠ ε : ℝ in 𝓝 0, IsGroundVector U ((ε : ℂ) • V) (χ ε) := by
  obtain ⟨correction, correction_zero, correction_spec⟩ := exists_correction_curve h V
  let curve : ℝ → H := fun parameter =>
    (Real.sqrt (1 + ‖correction parameter‖ ^ 2))⁻¹ • (Ω + correction parameter)
  refine ⟨curve, ?_, ?_, ?_⟩
  · simp [curve, correction_zero]
  · exact normalized_correction_hasDerivAt correction_zero
      (correction_curve_hasDerivAt h V correction_zero correction_spec)
  · filter_upwards [correction_spec, ground_parameter_eventually_small h V]
      with parameter specification small
    have ground := fixed_point_ground_of_small h hV parameter
      specification.1 specification.2 small
    have length := fixed_point_length_eq h V parameter specification.2
    simpa only [curve, length, complex_smul_eq_real_smul] using ground

/-- For small `ε` the unit ground vector of `Ĥ + ε V` is unique up to a phase. -/
theorem IsolatedGround.ground_unique (h : IsolatedGround U Ω Δ G) {V : H →L[ℂ] H}
    (hV : IsSelfAdjoint V) : ∀ᶠ ε : ℝ in 𝓝 0, ∀ ξ ξ',
      IsGroundVector U ((ε : ℂ) • V) ξ → IsGroundVector U ((ε : ℂ) • V) ξ' →
        ∃ c : ℂ, ‖c‖ = 1 ∧ ξ' = c • ξ := by
  have eventually_small : ∀ᶠ parameter : ℝ in 𝓝 0,
      ‖(parameter : ℂ) • V‖ < Δ / 2 := by
    have norm_continuous :
        Continuous (fun parameter : ℝ => ‖(parameter : ℂ) • V‖) := by
      fun_prop
    have convergence :
        Tendsto (fun parameter : ℝ => ‖(parameter : ℂ) • V‖) (𝓝 0) (𝓝 0) := by
      simpa using norm_continuous.tendsto (0 : ℝ)
    exact convergence.eventually (gt_mem_nhds (half_pos h.gap_pos))
  filter_upwards [eventually_small] with parameter small
  intro first second first_ground second_ground
  exact ground_unique_of_small_norm h ((parameter : ℂ) • V)
    (by linarith) first_ground second_ground

/-- The derivative of the expectation of `A + ε B` in the perturbed ground vectors. -/
theorem IsolatedGround.hasDerivAt_response (h : IsolatedGround U Ω Δ G) {V : H →L[ℂ] H}
    (hV : IsSelfAdjoint V) (A B : H →L[ℂ] H) {ξ : ℝ → H}
    (hξ : ∀ᶠ ε : ℝ in 𝓝 0, IsGroundVector U ((ε : ℂ) • V) (ξ ε)) :
    HasDerivAt (fun ε : ℝ => ⟪ξ ε, (A + (ε : ℂ) • B) (ξ ε)⟫_ℂ)
      (⟪Ω, B Ω⟫_ℂ - (⟪G (V Ω), A Ω⟫_ℂ + ⟪Ω, A (G (V Ω))⟫_ℂ)) 0 := by
  obtain ⟨curve, curve_zero, curve_deriv, curve_ground⟩ := h.exists_ground hV
  have expectation_eq :
      (fun ε : ℝ => ⟪ξ ε, (A + (ε : ℂ) • B) (ξ ε)⟫_ℂ) =ᶠ[𝓝 0]
        (fun ε : ℝ => ⟪curve ε, (A + (ε : ℂ) • B) (curve ε)⟫_ℂ) := by
    filter_upwards [hξ, curve_ground, h.ground_unique hV] with
      parameter given_ground chosen_ground uniqueness
    obtain ⟨phase, phase_norm, vector_eq⟩ :=
      uniqueness (curve parameter) (ξ parameter) chosen_ground given_ground
    rw [vector_eq]
    exact expectation_phase_invariant
      (A + (parameter : ℂ) • B) (curve parameter) phase phase_norm
  have calculus := expectation_hasDerivAt A B curve_zero curve_deriv
  have derivative_eq :
      (⟪-(G (V Ω)), A Ω⟫_ℂ +
        ⟪Ω, A (-(G (V Ω))) + B Ω⟫_ℂ) =
      (⟪Ω, B Ω⟫_ℂ -
        (⟪G (V Ω), A Ω⟫_ℂ + ⟪Ω, A (G (V Ω))⟫_ℂ)) := by
    simp only [map_neg, inner_neg_left, inner_add_right, inner_neg_right]
    abel
  rw [derivative_eq] at calculus
  first
  | exact calculus.congr_of_eventuallyEq expectation_eq
  | exact calculus.congr_of_eventuallyEq expectation_eq.symm

end

end LaughlinFQHE.Plane
