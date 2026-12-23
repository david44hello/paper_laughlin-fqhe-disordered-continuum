/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Defs.Model

/-!
# Auxiliary lemmas for the coordinates in the planar lowest Landau level

Taylor coefficients as Gaussian integrals, orthonormality of the `ϕ_j`, and the expansion
`ψ = ∑_j ⟨ϕ_j, ψ⟩ ϕ_j` for `ψ ∈ H_LLL`, pointwise and in `L²`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate InnerProductSpace
open MeasureTheory Filter

/-! ## 1. Taylor coefficients as Gaussian integrals -/

/-- The normalization constant `√(2π 2^j j!)` of `ϕ_j`. -/
noncomputable def fockNorm (j : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ))

-- The normalization constant is positive.
lemma fockNorm_pos (j : ℕ) : 0 < fockNorm j := Real.sqrt_pos.mpr (by positivity)

-- The normalization constant is not zero, as a complex number.
private lemma fockNorm_ne (j : ℕ) : (fockNorm j : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (fockNorm_pos j).ne'

-- The square of the normalization constant.
private lemma fockNorm_sq (j : ℕ) :
    fockNorm j * fockNorm j = 2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ) :=
  Real.mul_self_sqrt (by positivity)

-- `ϕ_j` in the form (entire function) × (Gaussian) of `IsLLL`.
lemma fockBargmann_eq (j : ℕ) (z : ℂ) :
    fockBargmann j z =
      (z ^ j / (fockNorm j : ℂ)) * Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)) := by
  unfold fockBargmann fockNorm
  rw [Complex.normSq_eq_norm_sq]
  push_cast
  rfl

-- Cauchy's formula on the unit circle. Adapted (radius one) from `circleIntegral_conj_pow_mul_entire`
-- in `PaperLib/Analysis/SeipSamplingInterpolation/BargmannFock.lean` (Apache License 2.0).
private lemma integral_unit_circle {g : ℂ → ℂ} (hg : Differentiable ℂ g) (n : ℕ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, conj (circleMap 0 1 θ) ^ n * g (circleMap 0 1 θ)) =
      2 * Real.pi / n.factorial * iteratedDeriv n g 0 := by
  have hc := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul one_pos n
    hg.differentiableOn.diffContOnCl (c := 0)
  rw [circleIntegral] at hc
  have hp : ∀ θ : ℝ, deriv (circleMap 0 1) θ •
      ((1 / (circleMap 0 1 θ - 0) ^ (n + 1)) • g (circleMap 0 1 θ)) =
      Complex.I * (conj (circleMap 0 1 θ) ^ n * g (circleMap 0 1 θ)) := by
    intro θ
    rw [deriv_circleMap]
    have hzn : ‖circleMap 0 1 θ‖ = 1 := by simp
    generalize circleMap 0 1 θ = z at hzn
    have hz0 : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact one_ne_zero
    have hpow : conj z ^ n * z ^ n = 1 := by
      rw [← mul_pow, Complex.conj_mul', hzn]; simp
    rw [eq_inv_of_mul_eq_one_left hpow, sub_zero, smul_eq_mul, smul_eq_mul, pow_succ]
    field_simp
  simp_rw [hp, intervalIntegral.integral_const_mul, smul_eq_mul] at hc
  rw [← mul_right_inj' Complex.I_ne_zero, hc]
  ring

-- The planar integral is invariant under the rotations `z ↦ e^{iθ} z`.
private lemma measurePreserving_circle (θ : ℝ) :
    MeasurePreserving (fun z : ℂ => circleMap 0 1 θ * z) volume volume := by
  have h := (rotation (Circle.exp θ)).measurePreserving
  convert h using 2 with z
  simp [circleMap, rotation_apply]

-- The planar integral is the integral of the averages over all rotations.
private lemma integral_eq_average {F : ℂ → ℂ} (hF : Continuous F) (hi : Integrable F) :
    (2 * Real.pi : ℂ) * ∫ z, F z =
      ∫ z, ∫ θ in (0 : ℝ)..2 * Real.pi, F (circleMap 0 1 θ * z) := by
  have hcont : Continuous (fun p : ℝ × ℂ => F (circleMap 0 1 p.1 * p.2)) := by fun_prop
  have hrot : ∀ θ : ℝ, ∫ z, F (circleMap 0 1 θ * z) = ∫ z, F z := by
    intro θ
    have hne : circleMap 0 1 θ ≠ 0 := by
      rw [← norm_ne_zero_iff]; simp
    exact (measurePreserving_circle θ).integral_comp
      (Homeomorph.mulLeft₀ _ hne).measurableEmbedding F
  have hrotn : ∀ θ : ℝ, ∫ z, ‖F (circleMap 0 1 θ * z)‖ = ∫ z, ‖F z‖ := by
    intro θ
    have hne : circleMap 0 1 θ ≠ 0 := by
      rw [← norm_ne_zero_iff]; simp
    exact (measurePreserving_circle θ).integral_comp
      (Homeomorph.mulLeft₀ _ hne).measurableEmbedding fun z => ‖F z‖
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (z : ℂ) => F (circleMap 0 1 θ * z))
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod volume) := by
    refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun θ => ?_, ?_⟩
    · exact (measurePreserving_circle θ).integrable_comp_of_integrable hi
    · simp only [hrotn]
      exact (intervalIntegrable_const (μ := volume) (c := ∫ z, ‖F z‖)).def'
  rw [← intervalIntegral_integral_swap hint]
  simp only [hrot]
  rw [intervalIntegral.integral_const]
  simp

-- The Gaussian moments `∫ |z|^{2n} e^{-|z|²/2} = 2π 2^n n!`.
private lemma integral_norm_pow_gauss (n : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-(‖z‖ ^ 2 / 2)) = fockNorm n * fockNorm n := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * (n : ℝ)) (b := 1 / 2)
    one_le_two (by have : (0 : ℝ) ≤ n := n.cast_nonneg
                   linarith) (by norm_num)
  have heq : ∀ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-(‖z‖ ^ 2 / 2)) =
      ‖z‖ ^ (2 * (n : ℝ)) * Real.exp (-(1 / 2) * ‖z‖ ^ (2 : ℝ)) := by
    intro z
    rw [Real.rpow_two, ← Real.rpow_natCast]
    push_cast
    congr 2
    ring
  simp_rw [heq]
  rw [h, fockNorm_sq, show (2 * (n : ℝ) + 2) / 2 = (n : ℝ) + 1 by ring,
    show -(2 * (n : ℝ) + 2) / 2 = -((n : ℝ) + 1) by ring, Real.Gamma_nat_eq_factorial,
    one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_succ]
  ring

-- The Gaussian moments are integrable.
private lemma integrable_norm_pow_gauss (n : ℕ) :
    Integrable fun z : ℂ => ‖z‖ ^ (2 * n) * Real.exp (-(‖z‖ ^ 2 / 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_norm_pow_gauss]
  exact (mul_pos (fockNorm_pos n) (fockNorm_pos n)).ne'

-- A Taylor coefficient of an entire function is a Gaussian integral.
private lemma integral_conj_pow_mul_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ)
    (hi : Integrable fun z : ℂ => conj z ^ n * f z * (Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ)) :
    ∫ z : ℂ, conj z ^ n * f z * (Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ) =
      iteratedDeriv n f 0 / n.factorial * ((fockNorm n * fockNorm n : ℝ) : ℂ) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hFc : Continuous fun z : ℂ => conj z ^ n * f z * (Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ) := by
    have := hf.continuous
    fun_prop
  have hav := integral_eq_average hFc hi
  have hinner : ∀ z : ℂ, (∫ θ in (0 : ℝ)..2 * Real.pi,
      conj (circleMap 0 1 θ * z) ^ n * f (circleMap 0 1 θ * z) *
        (Real.exp (-(‖circleMap 0 1 θ * z‖ ^ 2 / 2)) : ℂ)) =
      (2 * Real.pi / n.factorial * iteratedDeriv n f 0) *
        ((‖z‖ ^ (2 * n) * Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    intro z
    have hg : Differentiable ℂ fun w => f (z * w) := by fun_prop
    have hcirc := integral_unit_circle hg n
    have hder := congrFun (iteratedDeriv_comp_const_mul (n := n) hf.contDiff z) 0
    simp only [mul_zero] at hder
    rw [hder] at hcirc
    have hpt : ∀ θ : ℝ, conj (circleMap 0 1 θ * z) ^ n * f (circleMap 0 1 θ * z) *
        (Real.exp (-(‖circleMap 0 1 θ * z‖ ^ 2 / 2)) : ℂ) =
        (conj z ^ n * (Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ)) *
          (conj (circleMap 0 1 θ) ^ n * f (z * circleMap 0 1 θ)) := by
      intro θ
      rw [norm_mul, show ‖circleMap 0 1 θ‖ = 1 by simp, one_mul, map_mul, mul_pow,
        mul_comm (circleMap 0 1 θ) z]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, hcirc]
    have hzz : conj z ^ n * z ^ n = ((‖z‖ ^ (2 * n) : ℝ) : ℂ) := by
      rw [← mul_pow, Complex.conj_mul', ← pow_mul]
      push_cast
      rfl
    rw [Complex.ofReal_mul, ← hzz]
    ring
  simp_rw [hinner] at hav
  rw [integral_const_mul, integral_complex_ofReal, integral_norm_pow_gauss] at hav
  rw [← mul_right_inj' h2pi, hav]
  ring

/-! ## 2. The `ϕ_j` in `L²`, and the coefficients -/

-- `ϕ_j` is square integrable.
lemma memLp_fockBargmann (j : ℕ) : MemLp (fockBargmann j) 2 volume := by
  have hc : Continuous (fockBargmann j) := by
    have : fockBargmann j = fun z => (z ^ j / (fockNorm j : ℂ)) *
        Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)) := funext (fockBargmann_eq j)
    rw [this]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine ((integrable_norm_pow_gauss j).const_mul (fockNorm j * fockNorm j)⁻¹).congr
    (ae_of_all _ fun z => ?_)
  have hexp : Real.exp (-(‖z‖ ^ 2 / 2)) = Real.exp (-(‖z‖ ^ 2 / 4)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  beta_reduce
  rw [fockBargmann_eq, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_exp,
    Real.norm_of_nonneg (fockNorm_pos j).le]
  simp only [Complex.neg_re, Complex.ofReal_re, hexp]
  field_simp [(fockNorm_pos j).ne']
  ring

-- `ψ ∈ H_LLL` is continuous.
lemma IsLLL.continuous {ψ : ℂ → ℂ} (hψ : IsLLL ψ) : Continuous ψ := by
  obtain ⟨⟨f, hf, hψf⟩, -⟩ := hψ
  have := hf.continuous
  rw [funext hψf]
  fun_prop

-- The product `conj ψ · χ` of two square integrable functions is integrable.
lemma integrable_conj_mul {ψ χ : ℂ → ℂ} (hψ : MemLp ψ 2 volume) (hχ : MemLp χ 2 volume) :
    Integrable fun z => conj (ψ z) * χ z :=
  hψ.star.integrable_mul hχ

-- `⟨ϕ_n, f e^{-|z|²/4}⟩ = (f^{(n)}(0) / n!) √(2π 2^n n!)`.
private lemma coeff_eq_iteratedDeriv {ψ f : ℂ → ℂ} (hψ : MemLp ψ 2 volume) (hf : Differentiable ℂ f)
    (hψf : ∀ z, ψ z = f z * Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ))) (n : ℕ) :
    braket (fockBargmann n) ψ = iteratedDeriv n f 0 / n.factorial * (fockNorm n : ℂ) := by
  have hpt : ∀ z, conj z ^ n * f z * (Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ) =
      (fockNorm n : ℂ) * (conj (fockBargmann n z) * ψ z) := by
    intro z
    have hexp : (Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ) =
        Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)) * Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [hψf, fockBargmann_eq, hexp, map_mul, map_div₀, map_pow, Complex.conj_ofReal,
      ← Complex.exp_conj, map_neg, Complex.conj_ofReal]
    field_simp [fockNorm_ne n]
  have hi : Integrable fun z : ℂ => conj z ^ n * f z * (Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ) := by
    simp_rw [hpt]
    exact (integrable_conj_mul (memLp_fockBargmann n) hψ).const_mul _
  have h := integral_conj_pow_mul_entire hf n hi
  simp_rw [hpt] at h
  rw [integral_const_mul] at h
  unfold braket
  rw [← mul_right_inj' (fockNorm_ne n), h]
  push_cast
  ring

-- The expansion `ψ(z) = ∑_j ⟨ϕ_j, ψ⟩ ϕ_j(z)` at every point.
lemma hasSum_fock {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (z : ℂ) :
    HasSum (fun j => braket (fockBargmann j) ψ * fockBargmann j z) (ψ z) := by
  obtain ⟨⟨f, hf, hψf⟩, hL⟩ := hψ
  have h := (Complex.hasSum_taylorSeries_of_entire hf 0 z).mul_right
    (Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)))
  rw [← hψf] at h
  refine h.congr_fun fun j => ?_
  rw [coeff_eq_iteratedDeriv hL hf hψf, fockBargmann_eq]
  simp only [smul_eq_mul, sub_zero]
  field_simp [fockNorm_ne j]

-- The coefficients of a pointwise expansion in the `ϕ_j` are the inner products.
lemma coeff_eq_of_hasSum {ψ : ℂ → ℂ} (hψ : IsLLL ψ) {c : ℕ → ℂ}
    (h : ∀ z, HasSum (fun j => c j * fockBargmann j z) (ψ z)) (n : ℕ) :
    braket (fockBargmann n) ψ = c n := by
  have hz : ∀ z : ℂ, HasSum (fun j => z ^ j •
      (FormalMultilinearSeries.ofScalars ℂ
        fun j => (braket (fockBargmann j) ψ - c j) / (fockNorm j : ℂ)).coeff j) (0 : ℂ) := by
    intro z
    have h0 := ((hasSum_fock hψ z).sub (h z)).mul_right (Complex.exp (((‖z‖ ^ 2 / 4 : ℝ) : ℂ)))
    rw [sub_self, zero_mul] at h0
    refine h0.congr_fun fun j => ?_
    rw [fockBargmann_eq, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  have hp : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ)) (FormalMultilinearSeries.ofScalars ℂ
        fun j => (braket (fockBargmann j) ψ - c j) / (fockNorm j : ℂ)) 0 :=
    hasFPowerSeriesAt_iff.mpr (Eventually.of_forall hz)
  have h0 := congrArg (fun p => FormalMultilinearSeries.coeff p n) hp.eq_zero
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h0
  have h1 : (braket (fockBargmann n) ψ - c n) / (fockNorm n : ℂ) = 0 := by
    simpa [FormalMultilinearSeries.coeff] using h0
  rw [div_eq_zero_iff] at h1
  exact sub_eq_zero.mp (h1.resolve_right (fockNorm_ne n))

/-! ## 3. The expansion in `L²` -/

-- The inner product of `L²` is the bracket.
lemma inner_toLp_eq {ψ χ : ℂ → ℂ} (hψ : MemLp ψ 2 volume) (hχ : MemLp χ 2 volume) :
    ⟪hψ.toLp ψ, hχ.toLp χ⟫_ℂ = braket ψ χ := by
  rw [L2.inner_def]
  unfold braket
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp, hχ.coeFn_toLp] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

-- The bracket is conjugate symmetric.
lemma conj_braket (ψ χ : ℂ → ℂ) : conj (braket ψ χ) = braket χ ψ := by
  unfold braket
  rw [← integral_conj]
  congr 1
  funext z
  simp [mul_comm]

-- Orthonormality of the `ϕ_j`.
lemma braket_fock_fock (i j : ℕ) :
    braket (fockBargmann i) (fockBargmann j) = if i = j then 1 else 0 := by
  have hf : Differentiable ℂ fun z : ℂ => z ^ j / (fockNorm j : ℂ) := by fun_prop
  refine coeff_eq_of_hasSum (c := fun i => if i = j then 1 else 0)
    ⟨⟨_, hf, fockBargmann_eq j⟩, memLp_fockBargmann j⟩ (fun z => ?_) i
  convert hasSum_ite_eq j (fockBargmann j z) using 2 with k
  split_ifs with hk
  · rw [hk, one_mul]
  · rw [zero_mul]

-- The `ϕ_j` are an orthonormal family in `L²`.
private lemma orthonormal_fock : Orthonormal ℂ fun j => (memLp_fockBargmann j).toLp (fockBargmann j) := by
  classical
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [inner_toLp_eq, braket_fock_fock]

-- The expansion `ψ = ∑_j ⟨ϕ_j, ψ⟩ ϕ_j` in `L²`.
lemma hasSum_fock_L2 {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    HasSum (fun j => braket (fockBargmann j) ψ • (memLp_fockBargmann j).toLp (fockBargmann j))
      (hψ.2.toLp ψ) := by
  have hbessel := orthonormal_fock.inner_products_summable (x := hψ.2.toLp ψ)
  simp only [inner_toLp_eq] at hbessel
  have hsum : Summable fun j =>
      braket (fockBargmann j) ψ • (memLp_fockBargmann j).toLp (fockBargmann j) := by
    have := (orthonormal_fock.orthogonalFamily.summable_iff_norm_sq_summable
      fun j => braket (fockBargmann j) ψ).mpr hbessel
    simpa using this
  obtain ⟨S, hS⟩ := hsum
  have hlim := hS.tendsto_sum_nat
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hpart : ∀ N : ℕ, ∀ᵐ z, (∑ j ∈ Finset.range N,
      braket (fockBargmann j) ψ • (memLp_fockBargmann j).toLp (fockBargmann j) :
        Lp ℂ 2 (volume : Measure ℂ)) z =
      ∑ j ∈ Finset.range N, braket (fockBargmann j) ψ * fockBargmann j z := by
    intro N
    have h1 : ∀ᵐ z, ∀ j : ℕ, (braket (fockBargmann j) ψ •
        (memLp_fockBargmann j).toLp (fockBargmann j) : Lp ℂ 2 (volume : Measure ℂ)) z =
        braket (fockBargmann j) ψ * fockBargmann j z := by
      rw [ae_all_iff]
      intro j
      filter_upwards [Lp.coeFn_smul (braket (fockBargmann j) ψ)
        ((memLp_fockBargmann j).toLp (fockBargmann j)), (memLp_fockBargmann j).coeFn_toLp]
        with z h2 h3
      rw [h2, Pi.smul_apply, h3, smul_eq_mul]
    filter_upwards [h1, Lp.coeFn_finsetSum (Finset.range N) fun j =>
      braket (fockBargmann j) ψ • (memLp_fockBargmann j).toLp (fockBargmann j)] with z h2 h3
    rw [h3, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => h2 j
  have hSψ : S = hψ.2.toLp ψ := by
    refine Lp.ext ?_
    filter_upwards [hae, ae_all_iff.mpr hpart, hψ.2.coeFn_toLp] with z h1 h2 h3
    rw [h3]
    simp only [h2] at h1
    exact tendsto_nhds_unique h1 ((hasSum_fock hψ z).tendsto_sum_nat.comp hns.tendsto_atTop)
  rw [← hSψ]
  exact hS

/-! ## 4. Magnetic translations and coherent states -/

-- The normalization constant as a product of three square roots.
private lemma fockNorm_split (j : ℕ) :
    fockNorm j = Real.sqrt (2 * Real.pi) * (Real.sqrt 2) ^ j * Real.sqrt (j.factorial : ℝ) := by
  unfold fockNorm
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow (2 ^ j), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]

-- Completing the square in the exponent of `W_a ψ`.
private lemma magTrans_exponent (a z : ℂ) :
    Complex.exp ((z * conj a - conj z * a) / 4) *
        Complex.exp (-((‖z - a‖ ^ 2 / 4 : ℝ) : ℂ)) =
      Complex.exp (z * conj a / 2 - ((‖a‖ ^ 2 / 4 : ℝ) : ℂ)) *
        Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  rw [← Complex.conj_mul', ← Complex.conj_mul', ← Complex.conj_mul', map_sub]
  ring

-- The phase of `W_a` has modulus one.
lemma norm_magTrans_phase (a z : ℂ) :
    ‖Complex.exp ((z * conj a - conj z * a) / 4)‖ = 1 := by
  rw [Complex.norm_exp, Real.exp_eq_one_iff]
  simp [mul_comm]

-- `W_a` maps `H_LLL` into itself.
lemma IsLLL.magTrans {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (a : ℂ) : IsLLL (LaughlinFQHE.magTrans a ψ) := by
  obtain ⟨⟨f, hf, hψf⟩, hL⟩ := hψ
  have hm : MeasurePreserving (fun z : ℂ => z - a) volume volume :=
    measurePreserving_sub_right volume a
  have hL' := hL.comp_measurePreserving hm
  refine ⟨⟨fun z => Complex.exp (z * conj a / 2 - ((‖a‖ ^ 2 / 4 : ℝ) : ℂ)) * f (z - a),
    by fun_prop, fun z => ?_⟩, ?_⟩
  · unfold LaughlinFQHE.magTrans
    rw [hψf, mul_left_comm, magTrans_exponent]
    ring
  · refine hL'.of_le ?_ (ae_of_all _ fun z => ?_)
    · have hc : Continuous fun z : ℂ => Complex.exp ((z * conj a - conj z * a) / 4) := by fun_prop
      exact hc.aestronglyMeasurable.mul hL'.aestronglyMeasurable
    · unfold LaughlinFQHE.magTrans
      rw [norm_mul, norm_magTrans_phase, one_mul]
      exact le_rfl

-- The coherent state is the translated vacuum `W_w ϕ_0`.
lemma coherentState_eq_magTrans (w : ℂ) : coherentState w = magTrans w (fockBargmann 0) := by
  funext z
  have h2 : (fockNorm 0 : ℂ) * (fockNorm 0 : ℂ) = 2 * Real.pi := by
    have := fockNorm_sq 0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at this
    exact_mod_cast this
  have h3 : Real.sqrt (2 * Real.pi) = fockNorm 0 := by simp [fockNorm]
  have h4 : Complex.exp (-((((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) -
      2 * z * conj w) / 4)) = Complex.exp (z * conj w / 2 - ((‖w‖ ^ 2 / 4 : ℝ) : ℂ)) *
        Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    congr 1
    push_cast
    ring
  unfold coherentState bergmanKernel magTrans
  rw [fockBargmann_eq, h4, h3, ← h2, mul_left_comm (Complex.exp _), magTrans_exponent]
  field_simp [fockNorm_ne 0]

-- The expansion of a coherent state in the `ϕ_j`, at every point.
lemma hasSum_coherentState (w z : ℂ) :
    HasSum (fun j : ℕ => coherentCoeff w j * fockBargmann j z) (coherentState w z) := by
  have hexp : HasSum (fun j : ℕ => (z * conj w / 2) ^ j / (j.factorial : ℂ))
      (Complex.exp (z * conj w / 2)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (z * conj w / 2)
  have h := hexp.mul_right ((1 / (fockNorm 0 : ℂ)) *
    (Complex.exp (-((‖w‖ ^ 2 / 4 : ℝ) : ℂ)) * Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ))))
  have hval : coherentState w z = Complex.exp (z * conj w / 2) * ((1 / (fockNorm 0 : ℂ)) *
      (Complex.exp (-((‖w‖ ^ 2 / 4 : ℝ) : ℂ)) * Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)))) := by
    rw [coherentState_eq_magTrans]
    unfold magTrans
    rw [fockBargmann_eq, mul_left_comm (Complex.exp _), magTrans_exponent,
      sub_eq_add_neg (z * conj w / 2), Complex.exp_add]
    ring
  rw [hval]
  refine h.congr_fun fun j => ?_
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2n : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hfj : (Real.sqrt (j.factorial : ℝ) : ℂ) * (Real.sqrt (j.factorial : ℝ) : ℂ) =
      (j.factorial : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg j.factorial)
  have hfjn : (Real.sqrt (j.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr j.factorial_pos)).ne'
  have hN : (fockNorm j : ℂ) =
      (fockNorm 0 : ℂ) * (Real.sqrt 2 : ℂ) ^ j * (Real.sqrt (j.factorial : ℝ) : ℂ) := by
    rw [fockNorm_split j, fockNorm_split 0]
    push_cast
    simp
  have hw : Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)) =
      Complex.exp (-((‖w‖ ^ 2 / 4 : ℝ) : ℂ)) := by
    rw [Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  unfold coherentCoeff
  rw [fockBargmann_eq, hN, hw, ← hfj, ← hs2]
  have hN0 := fockNorm_ne 0
  rw [div_pow, div_pow, mul_pow, mul_pow]
  field_simp

-- The expansion of `W_a ϕ_j` in the `ϕ_k`, at every point.
lemma hasSum_magTrans_fock (a : ℂ) (j : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ => magTransMatrixElem j k a * fockBargmann k z)
      (magTrans a (fockBargmann j) z) := by
  classical
  have hexp : HasSum (fun s : ℕ => (z * conj a / 2) ^ s / (s.factorial : ℂ))
      (Complex.exp (z * conj a / 2)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (z * conj a / 2)
  set E : ℂ := Complex.exp (-((‖a‖ ^ 2 / 4 : ℝ) : ℂ)) *
    Complex.exp (-((‖z‖ ^ 2 / 4 : ℝ) : ℂ)) / (fockNorm j : ℂ) with hE
  set D : ℕ → ℂ := fun r => E * (z ^ r * (-a) ^ (j - r) * (Nat.choose j r : ℂ)) with hD
  set G : ℕ → ℕ → ℂ := fun r k =>
    if r ≤ k then D r * ((z * conj a / 2) ^ (k - r) / ((k - r).factorial : ℂ)) else 0 with hG
  have hGr : ∀ r, HasSum (G r) (D r * Complex.exp (z * conj a / 2)) := by
    intro r
    refine ((add_right_injective r).hasSum_iff fun k hk => ?_).mp ?_
    · have : ¬ r ≤ k := fun h => hk ⟨k - r, by simp only []; omega⟩
      simp only [hG, ite_eq_right this]
    · refine (hexp.mul_left (D r)).congr_fun fun s => ?_
      simp [hG]
  have hsum := hasSum_sum (s := Finset.range (j + 1)) fun r _ => hGr r
  have hval : magTrans a (fockBargmann j) z =
      ∑ r ∈ Finset.range (j + 1), D r * Complex.exp (z * conj a / 2) := by
    rw [← Finset.sum_mul, hD, ← Finset.mul_sum, ← add_pow, ← sub_eq_add_neg]
    unfold magTrans
    rw [fockBargmann_eq, mul_left_comm (Complex.exp _), magTrans_exponent,
      sub_eq_add_neg (z * conj a / 2), Complex.exp_add, hE]
    ring
  rw [hval]
  refine hsum.congr_fun fun k => ?_
  have hsub : ∑ r ∈ Finset.range (j + 1), G r k =
      ∑ r ∈ Finset.range (min j k + 1), G r k := by
    refine (Finset.sum_subset (fun r hr => ?_) fun r hr hr' => ?_).symm
    · simp only [Finset.mem_range] at hr ⊢
      omega
    · simp only [Finset.mem_range] at hr hr'
      have : ¬ r ≤ k := by omega
      simp only [hG, ite_eq_right this]
  rw [hsub]
  unfold magTransMatrixElem
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  obtain ⟨t, rfl⟩ : ∃ t, j = r + t := ⟨j - r, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, k = r + s := ⟨k - r, by omega⟩
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2n : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hfn : ∀ n : ℕ, (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 := fun n => by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
  have hN : ∀ n : ℕ, (fockNorm n : ℂ) =
      (fockNorm 0 : ℂ) * (Real.sqrt 2 : ℂ) ^ n * (Real.sqrt (n.factorial : ℝ) : ℂ) := fun n => by
    rw [fockNorm_split n, fockNorm_split 0]
    push_cast
    simp
  have hq : (Real.sqrt (((r + s).factorial : ℝ) / ((r + t).factorial : ℝ)) : ℂ) =
      (Real.sqrt ((r + s).factorial : ℝ) : ℂ) / (Real.sqrt ((r + t).factorial : ℝ) : ℂ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    push_cast
    rfl
  have ha : Complex.exp (-((Complex.normSq a : ℝ) / 4 : ℂ)) =
      Complex.exp (-((‖a‖ ^ 2 / 4 : ℝ) : ℂ)) := by
    rw [Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hsf : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hN0 := fockNorm_ne 0
  have h1 := hfn (r + s)
  have h2 := hfn (r + t)
  simp only [hG, hD, hE, ite_eq_left (Nat.le_add_right r s), Nat.add_sub_cancel_left]
  rw [fockBargmann_eq, hN (r + s), hN (r + t), hq, ha, ← hs2]
  simp only [div_pow, mul_pow, pow_add]
  field_simp

/-! ## 5. Windows and characters -/

-- Finite combinations of the `ϕ_j` belong to `H_LLL`.
lemma isLLL_sum_fock (S : Finset ℕ) (c : ℕ → ℂ) :
    IsLLL fun z => ∑ j ∈ S, c j * fockBargmann j z := by
  refine ⟨⟨fun z => ∑ j ∈ S, c j * (z ^ j / (fockNorm j : ℂ)), by fun_prop, fun z => ?_⟩, ?_⟩
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [fockBargmann_eq, mul_assoc]
  · exact memLp_finsetSum S fun j _ => (memLp_fockBargmann j).const_mul (c j)

-- The cutoff vanishes outside of `(-2, 2)`.
lemma IsCutoff.eq_zero {η : ℝ → ℝ} (hη : IsCutoff η) {t : ℝ} (ht : 2 ≤ |t|) : η t = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have := hη.support h
  exact absurd (abs_lt.mpr this) (not_lt.mpr ht)

-- The window `ξ_k(j)` vanishes when `√(1+j)` has distance at least two from `k`.
lemma window_eq_zero {η : ℝ → ℝ} (hη : IsCutoff η) {k j : ℕ}
    (h : 2 ≤ |Real.sqrt (1 + (j : ℝ)) - k|) : window η k j = 0 := by
  unfold window
  rw [hη.eq_zero h, zero_div]

-- The window `ξ_k(j)` vanishes for `j ≥ (k+2)²`.
lemma window_eq_zero_of_le {η : ℝ → ℝ} (hη : IsCutoff η) {k j : ℕ} (h : (k + 2) ^ 2 ≤ j) :
    window η k j = 0 := by
  refine window_eq_zero hη ?_
  have h1 : ((k : ℝ) + 2) ^ 2 ≤ j := by exact_mod_cast h
  have h2 : (k : ℝ) + 2 ≤ Real.sqrt (1 + (j : ℝ)) := Real.le_sqrt_of_sq_le (by linarith)
  exact le_trans (by linarith) (le_abs_self _)

-- The support of `ξ_{i+1}` has diameter below the Fourier length `16 (i+2)`.
lemma window_diam {η : ℝ → ℝ} (hη : IsCutoff η) {i j j' : ℕ} (h : window η (i + 1) j ≠ 0)
    (h' : window η (i + 1) j' ≠ 0) : j' < j + 16 * (i + 2) := by
  have h1 : |Real.sqrt (1 + (j : ℝ)) - ((i + 1 : ℕ) : ℝ)| < 2 := by
    by_contra hc
    exact h (window_eq_zero hη (not_lt.mp hc))
  have h2 : |Real.sqrt (1 + (j' : ℝ)) - ((i + 1 : ℕ) : ℝ)| < 2 := by
    by_contra hc
    exact h' (window_eq_zero hη (not_lt.mp hc))
  rw [abs_lt] at h1 h2
  push_cast at h1 h2
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hj' : (0 : ℝ) ≤ j' := j'.cast_nonneg
  have s1 : Real.sqrt (1 + (j : ℝ)) ^ 2 = 1 + j := Real.sq_sqrt (by linarith)
  have s2 : Real.sqrt (1 + (j' : ℝ)) ^ 2 = 1 + j' := Real.sq_sqrt (by linarith)
  have n1 : 1 ≤ Real.sqrt (1 + (j : ℝ)) := Real.le_sqrt_of_sq_le (by linarith)
  have n2 := Real.sqrt_nonneg (1 + (j' : ℝ))
  have key : (j' : ℝ) < j + 16 * (i + 2) := by
    rcases le_total ((i : ℝ) - 1) 0 with h0 | h0
    · nlinarith
    · nlinarith
  exact_mod_cast key

-- `∑_{k ≥ 1} ξ_k(j)² = 1`.
lemma hasSum_window_sq {η : ℝ → ℝ} (hη : IsCutoff η) (j : ℕ) :
    HasSum (fun i : ℕ => window η (i + 1) j ^ 2) 1 := by
  set u : ℝ := Real.sqrt (1 + (j : ℝ)) with hu
  have hu1 : 1 ≤ u := Real.le_sqrt_of_sq_le (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
  have hsum : Summable fun i : ℕ => η (u - ((i : ℝ) + 1)) ^ 2 := by
    refine summable_of_ne_finset_zero (s := Finset.range (⌈u⌉₊ + 1)) fun i hi => ?_
    rw [Finset.mem_range, not_lt] at hi
    have h1 : u ≤ ⌈u⌉₊ := Nat.le_ceil u
    have h2 : ((⌈u⌉₊ : ℝ) + 1) ≤ i := by exact_mod_cast hi
    rw [hη.eq_zero, zero_pow two_ne_zero]
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  set T : ℝ := ∑' i : ℕ, η (u - ((i : ℝ) + 1)) ^ 2 with hT
  have hTpos : 0 < T := by
    have hfl : 1 ≤ ⌊u⌋₊ := (Nat.one_le_floor_iff u).mpr hu1
    have hcast : (((⌊u⌋₊ - 1 : ℕ) : ℝ) + 1) = ⌊u⌋₊ := by
      rw [Nat.cast_sub hfl]
      simp
    have h1 : 0 < η (u - (((⌊u⌋₊ - 1 : ℕ) : ℝ) + 1)) := by
      refine hη.pos _ ?_
      rw [hcast, abs_le]
      constructor
      · linarith [Nat.floor_le (zero_le_one.trans hu1)]
      · linarith [Nat.lt_floor_add_one u]
    exact hsum.tsum_pos (fun i => sq_nonneg _) (⌊u⌋₊ - 1) (pow_pos h1 2)
  have h := hsum.hasSum.div_const T
  rw [← hT, div_self hTpos.ne'] at h
  refine h.congr_fun fun i => ?_
  unfold window
  rw [div_pow, ← hu, ← hT, Real.sq_sqrt hTpos.le]
  push_cast
  rfl

-- Orthogonality of the characters `e^{-2πijℓ/L}` for frequencies closer than `L`.
private lemma sum_character {L j j' : ℕ} (hL : 0 < L) (h1 : j' < j + L) (h2 : j < j' + L) :
    ∑ l : Fin L, Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (l.val : ℂ) / (L : ℂ))) *
        conj (Complex.exp (-(2 * Real.pi * Complex.I * (j' : ℂ) * (l.val : ℂ) / (L : ℂ)))) =
      if j = j' then (L : ℂ) else 0 := by
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j' : ℂ) - j) / L) with hζ
  have hterm : ∀ l : Fin L,
      Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (l.val : ℂ) / (L : ℂ))) *
        conj (Complex.exp (-(2 * Real.pi * Complex.I * (j' : ℂ) * (l.val : ℂ) / (L : ℂ)))) =
      ζ ^ l.val := by
    intro l
    rw [← Complex.exp_conj, ← Complex.exp_add, hζ, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_neg, map_div₀, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun l => ζ ^ l) L]
  split_ifs with hjj
  · have : ζ = 1 := by rw [hζ, hjj]; simp
    simp [this]
  · have hζL : ζ ^ L = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(j' : ℤ) - j, ?_⟩
      push_cast
      field_simp
    have hζ1 : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      have h3 : ((j' : ℂ) - j) = n * L := by
        have h4 : (2 * Real.pi * Complex.I : ℂ) * ((j' : ℂ) - j) =
            (2 * Real.pi * Complex.I : ℂ) * (n * L) := by
          rw [div_eq_iff hLc] at hn
          rw [hn]
          ring
        exact mul_left_cancel₀ h2pi h4
      have h5 : (j' : ℤ) - j = n * L := by exact_mod_cast h3
      have hn0 : n = 0 := by
        have hL' : (0 : ℤ) < L := by exact_mod_cast hL
        have b1 : n * L < 1 * L := by omega
        have b2 : (-1) * (L : ℤ) < n * L := by omega
        have := lt_of_mul_lt_mul_right b1 hL'.le
        have := lt_of_mul_lt_mul_right b2 hL'.le
        omega
      rw [hn0, zero_mul] at h5
      omega
    have := geom_sum_mul ζ L
    rw [hζL, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hζ1)

-- The sum over the slots of one window: `∑_ℓ ⟨ϕ_j, z_{kℓ}⟩ conj⟨ϕ_j', z_{kℓ}⟩ = δ_{jj'} ξ_k(j)²`.
lemma sum_atomCoeff {η : ℝ → ℝ} (hη : IsCutoff η) (i j j' : ℕ) :
    ∑ l : Fin (16 * (i + 2)), atomCoeff η ⟨i, l⟩ j * conj (atomCoeff η ⟨i, l⟩ j') =
      if j = j' then ((window η (i + 1) j ^ 2 : ℝ) : ℂ) else 0 := by
  have hterm : ∀ l : Fin (16 * (i + 2)),
      atomCoeff η ⟨i, l⟩ j * conj (atomCoeff η ⟨i, l⟩ j') =
      ((window η (i + 1) j * window η (i + 1) j' / ((16 * (i + 2) : ℕ) : ℝ) : ℝ) : ℂ) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (l.val : ℂ) /
            ((16 * (i + 2) : ℕ) : ℂ))) *
          conj (Complex.exp (-(2 * Real.pi * Complex.I * (j' : ℂ) * (l.val : ℂ) /
            ((16 * (i + 2) : ℕ) : ℂ))))) := by
    intro l
    have hs : Real.sqrt ((16 * (i + 2) : ℕ) : ℝ) * Real.sqrt ((16 * (i + 2) : ℕ) : ℝ) =
      ((16 * (i + 2) : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hw : window η (i + 1) j / Real.sqrt ((16 * (i + 2) : ℕ) : ℝ) *
        (window η (i + 1) j' / Real.sqrt ((16 * (i + 2) : ℕ) : ℝ)) =
        window η (i + 1) j * window η (i + 1) j' / ((16 * (i + 2) : ℕ) : ℝ) := by
      rw [div_mul_div_comm, hs]
    unfold atomCoeff Slot.num Slot.len
    dsimp only
    rw [map_mul, Complex.conj_ofReal, ← hw, Complex.ofReal_mul]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  by_cases h : window η (i + 1) j = 0
  · simp [h]
  by_cases h' : window η (i + 1) j' = 0
  · rw [h', mul_zero, zero_div, Complex.ofReal_zero, zero_mul]
    split_ifs with hjj
    · rw [hjj, h']
      simp
    · rfl
  have hL : (0 : ℕ) < 16 * (i + 2) := by omega
  rw [sum_character hL (window_diam hη h h') (window_diam hη h' h)]
  split_ifs with hjj
  · have hLc : ((16 * (i + 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    rw [← hjj, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hLc, sq]
  · rw [mul_zero]

end LaughlinFQHE.Plane
