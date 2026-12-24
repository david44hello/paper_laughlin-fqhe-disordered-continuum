/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Sphere.PinDefs
public import LaughlinFQHE.Sphere.Basic
import all LaughlinFQHE.Sphere.Resolution

/-! # The pinning path in terms of its rows -/

@[expose] public section

namespace LaughlinFQHE.Sphere

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ## 1. Expanding `pinPair` in the weighted rows -/

/-- `ρ = 1 + |z|²/2` is strictly positive. -/
private lemma chartRho_pos (z : ℂ) : 0 < chartRho z := by
  unfold chartRho
  positivity

/-- The product of two pinning weights factors into the orbital weight times `ρ^s`. -/
private lemma pinMult_mul (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (i j : ℕ) :
    pinMult s ρ i * pinMult s ρ j =
      ((1 + (i : ℝ)) * (1 + (j : ℝ))) ^ (-(s / 2)) * ρ ^ s := by
  unfold pinMult
  have hi : (0 : ℝ) < 1 + (i : ℝ) := by positivity
  have hj : (0 : ℝ) < 1 + (j : ℝ) := by positivity
  rw [Real.div_rpow hi.le hρ.le, Real.div_rpow hj.le hρ.le,
    Real.rpow_neg hρ.le, div_inv_eq_mul, div_inv_eq_mul]
  have h1 : (1 + (i : ℝ)) ^ (-(s / 2)) * (1 + (j : ℝ)) ^ (-(s / 2)) =
      ((1 + (i : ℝ)) * (1 + (j : ℝ))) ^ (-(s / 2)) :=
    (Real.mul_rpow hi.le hj.le).symm
  have h2 : ρ ^ (s / 2) * ρ ^ (s / 2) = ρ ^ s := by
    rw [← Real.rpow_add hρ, add_halves]
  calc
    (1 + (i : ℝ)) ^ (-(s / 2)) * ρ ^ (s / 2) * ((1 + (j : ℝ)) ^ (-(s / 2)) * ρ ^ (s / 2)) =
        ((1 + (i : ℝ)) ^ (-(s / 2)) * (1 + (j : ℝ)) ^ (-(s / 2))) *
          (ρ ^ (s / 2) * ρ ^ (s / 2)) := by ring
    _ = ((1 + (i : ℝ)) * (1 + (j : ℝ))) ^ (-(s / 2)) * ρ ^ s := by rw [h1, h2]

/-- For `i < j`, the antisymmetrized orbital product expands over the pair channels. -/
private lemma pair_diff_eq_sum {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) {i j : Orbital q} (hij : i < j) :
    coherentVec q z i.val * excitedVec q z j.val -
        coherentVec q z j.val * excitedVec q z i.val =
      ∑ p ∈ Finset.range (2 * q - 1), (pairCoeff q p i j : ℂ) * pairAmp q p z := by
  have hi : i.val < j.val := hij
  have hj : j.val ≤ q := Nat.lt_succ_iff.mp j.isLt
  let p0 : ℕ := i.val + j.val - 1
  have hp0_mem : p0 ∈ Finset.range (2 * q - 1) := by
    rw [Finset.mem_range]; omega
  have hp0_le : p0 ≤ 2 * q - 2 := by omega
  have hp0_sum : i.val + j.val = p0 + 1 := by omega
  rw [Finset.sum_eq_single p0]
  · rw [pair_amplitude hq hz hi hj, ← pairCoeff_mul_sqrt hq hp0_le hp0_sum]
    unfold pairAmp
    have hsub : 2 * q - 1 - i.val - j.val = 2 * q - 2 - p0 := by omega
    rw [hsub]
    push_cast
    ring
  · intro p _ hne
    have hnot : i.val + j.val ≠ p + 1 := by omega
    simp [pairCoeff, hnot]
  · intro hnot
    exact absurd hp0_mem hnot

/-- The pinned pair annihilator expands in the weighted rows `northRow`. -/
private lemma pinPair_eq_sum {q : ℕ} (hq : 1 ≤ q) (s : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :
    pinPair q s z = ∑ p ∈ Finset.range (2 * q - 1),
      (((chartRho z ^ s : ℝ) : ℂ) * conj (pairAmp q p z)) • northRow q s p := by
  rw [pinPair, fieldOp_mul_fieldOp]
  have hterm : ∀ i j : Orbital q,
      (if i < j then
        conj (pinVec s (coherentVec q) z i.val * pinVec s (excitedVec q) z j.val -
          pinVec s (coherentVec q) z j.val * pinVec s (excitedVec q) z i.val) •
            (annihilate q j * annihilate q i)
      else 0) =
      ∑ p ∈ Finset.range (2 * q - 1),
        if i < j then
          (((chartRho z ^ s : ℝ) : ℂ) * conj (pairAmp q p z)) •
            (((pairCoeff q p i j * ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2)) : ℝ) : ℂ) •
              (annihilate q j * annihilate q i))
        else 0 := by
    intro i j
    split_ifs with hij
    · have hfac : pinVec s (coherentVec q) z i.val * pinVec s (excitedVec q) z j.val -
          pinVec s (coherentVec q) z j.val * pinVec s (excitedVec q) z i.val =
          ((pinMult s (chartRho z) i.val * pinMult s (chartRho z) j.val : ℝ) : ℂ) *
            (coherentVec q z i.val * excitedVec q z j.val -
              coherentVec q z j.val * excitedVec q z i.val) := by
        unfold pinVec; push_cast; ring
      rw [hfac, pinMult_mul s (chartRho_pos z), pair_diff_eq_sum hq hz hij,
        Finset.mul_sum, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_smul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      congr 1; push_cast; ring
    · simp
  simp_rw [hterm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [northRow, Finset.smul_sum, smul_ite, smul_zero]

/-- Matrix entries of `L_z(s)* L_z(s)` expanded in the weighted rows. -/
private lemma pinPair_sq_apply {q : ℕ} (hq : 1 ≤ q) (s : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) (S T : Occ q) :
    ((pinPair q s z)ᴴ * pinPair q s z) S T =
      ∑ p ∈ Finset.range (2 * q - 1), ∑ p' ∈ Finset.range (2 * q - 1),
        ((chartRho z ^ (2 * s) : ℝ) : ℂ) * (pairAmp q p z * conj (pairAmp q p' z)) *
          ((northRow q s p)ᴴ * northRow q s p') S T := by
  rw [pinPair_eq_sum hq s hz, Matrix.conjTranspose_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  have hrho : chartRho z ^ s * chartRho z ^ s = chartRho z ^ (2 * s) := by
    rw [← Real.rpow_add (chartRho_pos z), two_mul]
  have hstar : star (((chartRho z ^ s : ℝ) : ℂ) * conj (pairAmp q p z)) =
      ((chartRho z ^ s : ℝ) : ℂ) * pairAmp q p z := by
    simp [Complex.star_def]
  rw [hstar]
  have hmul : (((chartRho z ^ s : ℝ) : ℂ) * pairAmp q p z) *
      (((chartRho z ^ s : ℝ) : ℂ) * conj (pairAmp q p' z)) =
      ((chartRho z ^ (2 * s) : ℝ) : ℂ) * (pairAmp q p z * conj (pairAmp q p' z)) := by
    rw [← hrho]; push_cast; ring
  rw [hmul]

/-! ## 2. Polar coordinates and diagonalization of `pathHam` -/

/-- The weight `κ_p = pairNorm q * ∫_disk ρ^(2s) |pairAmp q p z|²` of the `p`-th row. -/
private noncomputable def pathKappa (q : ℕ) (s : ℝ) (p : ℕ) : ℝ :=
  pairNorm q * ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
    chartRho z ^ (2 * s) * ‖pairAmp q p z‖ ^ 2

/-- Polar coordinates mapped to `ℂ` equal `r * exp(i θ)`. -/
private lemma equivRealProdCLM_symm_polarCoord_symm (r θ : ℝ) :
    Complex.equivRealProdCLM.symm (polarCoord.symm (r, θ)) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  apply Complex.equivRealProdCLM.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, polarCoord_symm_apply]
  apply Prod.ext
  · simp [Complex.equivRealProdCLM_apply, Complex.exp_mul_I]
    exact Or.inl rfl
  · simp [Complex.equivRealProdCLM_apply, Complex.exp_mul_I]
    exact Or.inl rfl

/-- Integral over `ℂ` equals the integral over `ℝ × ℝ` via `Complex.equivRealProdCLM.symm`. -/
private lemma integral_complex_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℂ → E) :
    ∫ z : ℂ, h z = ∫ p : ℝ × ℝ, h (Complex.equivRealProdCLM.symm p) := by
  have hcomp := MeasureTheory.MeasurePreserving.integral_comp
    Complex.volume_preserving_equiv_real_prod
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => h (Complex.equivRealProdCLM.symm p))
  have hcancel : ∀ z : ℂ, Complex.equivRealProdCLM.symm (z.re, z.im) = z := fun z => by
    apply Complex.equivRealProdCLM.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · simp [Complex.equivRealProdCLM_apply]
    · simp [Complex.equivRealProdCLM_apply]
  simpa [hcancel] using hcomp

/-- Integral of a continuous function over a disk in `ℂ` in polar coordinates. -/
private lemma integral_ball_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {f : ℂ → E} (hf : Continuous f) :
    ∫ z in Metric.ball (0 : ℂ) R, f z =
      ∫ r in Set.Ioo 0 R, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        r • f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let g : ℝ × ℝ → E := fun p => p.1 • f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
  rw [← MeasureTheory.integral_indicator measurableSet_ball, integral_complex_eq_prod,
    ← integral_comp_polarCoord_symm]
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • ((Metric.ball (0 : ℂ) R).indicator f)
        (Complex.equivRealProdCLM.symm (polarCoord.symm p)))
      ((Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator g) polarCoord.target := by
    rintro ⟨r, θ⟩ hp
    rw [polarCoord_target, Set.mem_prod] at hp
    dsimp only at hp ⊢
    rw [equivRealProdCLM_symm_polarCoord_symm]
    have hr0 : 0 < r := hp.1
    have hmem : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) R ↔
        (r, θ) ∈ Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi := by
      simp [Metric.mem_ball, hr0, abs_of_pos hr0, hp.2]
    by_cases h : (r, θ) ∈ Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi
    · simp [Set.indicator, h, hmem.mpr h, g]
    · simp [Set.indicator, h, mt hmem.mp h]
  have hmeas_t : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have hsub : Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl
  rw [MeasureTheory.setIntegral_congr_fun hmeas_t hcongr,
    MeasureTheory.setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_right.mpr hsub]
  have hg_cont : Continuous g :=
    continuous_fst.smul (hf.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))))
  exact MeasureTheory.setIntegral_prod g
    ((hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))

/-- Integral of a continuous radial real function over a disk of radius `R ≥ 0`. -/
private lemma integral_ball_radial {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ z in Metric.ball (0 : ℂ) R, g ‖z‖ = 2 * Real.pi * ∫ r in (0 : ℝ)..R, r * g r := by
  rw [integral_ball_polar (f := fun z => g ‖z‖) (hg.comp continuous_norm)]
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        r • g ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = (2 * Real.pi) * (r * g r) := by
    intro r hr
    have hcongr : Set.EqOn
        (fun θ : ℝ => r • g ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)
        (fun _ => r * g r) (Set.Ioo (-Real.pi) Real.pi) := by
      intro θ _
      simp [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner,
    MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR]

/-- For `p ≠ p'`, the angular integral of `exp(i (p' - p) θ)` over `(-π, π)` vanishes. -/
private lemma integral_exp_sub_mul_I_eq_zero {p p' : ℕ} (hne : p ≠ p') :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Complex.exp (((p' : ℂ) - (p : ℂ)) * Complex.I * (θ : ℂ)) = 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  set c : ℂ := ((p' : ℂ) - (p : ℂ)) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne.symm)) Complex.I_ne_zero
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (c * (θ : ℂ))) θ := fun θ _ => by
    have hC : HasDerivAt (fun z : ℂ => Complex.exp (c * z) / c) (Complex.exp (c * (θ : ℂ))) (θ : ℂ) := by
      simpa [hc] using (((hasDerivAt_id (θ : ℂ)).const_mul c).cexp.div_const c)
    exact hC.comp_ofReal
  have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) volume (-Real.pi) Real.pi :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
    have hdiff : c * (Real.pi : ℂ) =
        c * ((-Real.pi : ℝ) : ℂ) + (((p' : ℤ) - (p : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [c, Int.cast_sub, Int.cast_natCast, Complex.ofReal_neg]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp, sub_self]

/-- Separating radial and angular factors of `ρ^(2s) a_p conj(a_{p'})` in polar coordinates. -/
private lemma weighted_pairAmp_polar (q : ℕ) (s : ℝ) (p p' : ℕ) (r θ : ℝ) :
    r • (((chartRho ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * s) : ℝ) : ℂ) *
      (pairAmp q p ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        conj (pairAmp q p' ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))) =
    ((r : ℂ) * ((chartRho (r : ℂ) ^ (2 * s) : ℝ) : ℂ) *
      (pairAmp q p (r : ℂ) * conj (pairAmp q p' (r : ℂ)))) *
        Complex.exp (((p' : ℂ) - (p : ℂ)) * Complex.I * (θ : ℂ)) := by
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hrho_eq : chartRho ((r : ℂ) * u) = chartRho (r : ℂ) := by
    simp [chartRho, norm_mul, hu]
  have hamp1 : pairAmp q p ((r : ℂ) * u) = conj u ^ p * pairAmp q p (r : ℂ) := by
    rw [mul_comm, pairAmp_mul_unit q p hu]
  have hamp2 : conj (pairAmp q p' ((r : ℂ) * u)) = u ^ p' * conj (pairAmp q p' (r : ℂ)) := by
    rw [mul_comm, pairAmp_mul_unit q p' hu, map_mul, map_pow, Complex.conj_conj]
  have hcu : conj u = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]; congr 1; simp
  have hphase : conj u ^ p * u ^ p' =
      Complex.exp (((p' : ℂ) - (p : ℂ)) * Complex.I * (θ : ℂ)) := by
    rw [hcu, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  rw [hrho_eq, hamp1, hamp2, Complex.real_smul]
  calc
    (r : ℂ) * (((chartRho (r : ℂ) ^ (2 * s) : ℝ) : ℂ) *
        (conj u ^ p * pairAmp q p (r : ℂ) * (u ^ p' * conj (pairAmp q p' (r : ℂ))))) =
      ((r : ℂ) * ((chartRho (r : ℂ) ^ (2 * s) : ℝ) : ℂ) *
        (pairAmp q p (r : ℂ) * conj (pairAmp q p' (r : ℂ)))) * (conj u ^ p * u ^ p') := by ring
    _ = _ := by rw [hphase]

/-- The radial factor `ρ^(2s)` preserves orthogonality of distinct pair amplitudes on the disk. -/
private lemma weighted_pairAmp_offDiagonal (q : ℕ) (s : ℝ) {p p' : ℕ} (hne : p ≠ p') :
    ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
      ((chartRho z ^ (2 * s) : ℝ) : ℂ) * (pairAmp q p z * conj (pairAmp q p' z)) = 0 := by
  have hcont : Continuous fun z : ℂ =>
      ((chartRho z ^ (2 * s) : ℝ) : ℂ) * (pairAmp q p z * conj (pairAmp q p' z)) := by
    have hrho : Continuous fun z : ℂ => chartRho z ^ (2 * s) :=
      (continuous_const.add ((continuous_norm.pow 2).div_const 2)).rpow_const
        fun z => Or.inl (chartRho_pos z).ne'
    exact (Complex.continuous_ofReal.comp hrho).mul
      ((continuous_pairAmp q p).mul (Complex.continuous_conj.comp (continuous_pairAmp q p')))
  rw [integral_ball_polar hcont]
  simp_rw [weighted_pairAmp_polar q s p p']
  simp [MeasureTheory.integral_const_mul, integral_exp_sub_mul_I_eq_zero hne]

/-- The weighted pair-channel integrand is integrable on the Lambert disk. -/
private lemma integrableOn_weighted_pairAmp (q : ℕ) (s : ℝ) (p p' : ℕ) (c : ℂ) :
    IntegrableOn
      (fun z : ℂ => ((chartRho z ^ (2 * s) : ℝ) : ℂ) *
        (pairAmp q p z * conj (pairAmp q p' z)) * c)
      (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) := by
  refine integrableOn_disk ?_ _
  have hrho : Continuous fun z : ℂ => chartRho z ^ (2 * s) :=
    (continuous_const.add ((continuous_norm.pow 2).div_const 2)).rpow_const
      fun z => Or.inl (chartRho_pos z).ne'
  exact ((Complex.continuous_ofReal.comp hrho).mul
    ((continuous_pairAmp q p).mul (Complex.continuous_conj.comp (continuous_pairAmp q p')))).mul
      continuous_const

/-- The diagonal weighted pair-amplitude integral equals `pathKappa q s p` cast to `ℂ`. -/
private lemma integral_weighted_pairAmp_diag (q : ℕ) (s : ℝ) (p : ℕ) :
    (pairNorm q : ℂ) *
      (∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
        ((chartRho z ^ (2 * s) : ℝ) : ℂ) * (pairAmp q p z * conj (pairAmp q p z))) =
      (pathKappa q s p : ℂ) := by
  have hdiag : ∀ z : ℂ,
      ((chartRho z ^ (2 * s) : ℝ) : ℂ) * (pairAmp q p z * conj (pairAmp q p z)) =
        ((chartRho z ^ (2 * s) * ‖pairAmp q p z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [hdiag]
  have hcont_real : Continuous fun z : ℂ => chartRho z ^ (2 * s) * ‖pairAmp q p z‖ ^ 2 := by
    have hrho : Continuous fun z : ℂ => chartRho z ^ (2 * s) :=
      (continuous_const.add ((continuous_norm.pow 2).div_const 2)).rpow_const
        fun z => Or.inl (chartRho_pos z).ne'
    exact hrho.mul ((continuous_pairAmp q p).norm.pow 2)
  have hint_real : IntegrableOn (fun z : ℂ => chartRho z ^ (2 * s) * ‖pairAmp q p z‖ ^ 2)
      (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :=
    (hcont_real.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) (Real.sqrt (2 * (q : ℝ))))).mono_set
        Metric.ball_subset_closedBall
  have hofReal : ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
        ((chartRho z ^ (2 * s) * ‖pairAmp q p z‖ ^ 2 : ℝ) : ℂ) =
      ((∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
        chartRho z ^ (2 * s) * ‖pairAmp q p z‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_real
  rw [hofReal, pathKappa, Complex.ofReal_mul]

/-- `pathHam q s` decomposes diagonally over the pair channels with weights `pathKappa q s p`. -/
private lemma pathHam_eq_sum_kappa {q : ℕ} (hq : 1 ≤ q) (s : ℝ) :
    pathHam q s = ∑ p ∈ Finset.range (2 * q - 1),
      (pathKappa q s p : ℂ) • ((northRow q s p)ᴴ * northRow q s p) := by
  ext S T
  rw [pathHam]
  have hcongr : Set.EqOn
      (fun z => ((pinPair q s z)ᴴ * pinPair q s z) S T)
      (fun z => ∑ p ∈ Finset.range (2 * q - 1), ∑ p' ∈ Finset.range (2 * q - 1),
        ((chartRho z ^ (2 * s) : ℝ) : ℂ) * (pairAmp q p z * conj (pairAmp q p' z)) *
          ((northRow q s p)ᴴ * northRow q s p') S T)
      (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :=
    fun z hz => pinPair_sq_apply hq s hz S T
  have hint : ∀ p p' : ℕ, IntegrableOn
      (fun z : ℂ => ((chartRho z ^ (2 * s) : ℝ) : ℂ) *
        (pairAmp q p z * conj (pairAmp q p' z)) *
          ((northRow q s p)ᴴ * northRow q s p') S T)
      (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) := fun p p' =>
    integrableOn_weighted_pairAmp q s p p' _
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_ball hcongr,
    MeasureTheory.integral_finset_sum _ fun p _ =>
      MeasureTheory.integrable_finset_sum _ fun p' _ => hint p p']
  simp_rw [MeasureTheory.integral_finset_sum _ fun p' _ => hint _ p',
    MeasureTheory.integral_mul_const]
  rw [Finset.mul_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single p]
  · exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (integral_weighted_pairAmp_diag q s p))
  · intro p' _ hne
    rw [weighted_pairAmp_offDiagonal q s hne.symm, zero_mul]
  · intro hnot
    exact absurd hp hnot

/-! ## 3. Beta moments and lower bound on `pathKappa` -/

/-- The Beta probability density `(2q - 1) C(2q - 2, p) u^p (1 - u)^(2q - 2 - p)` on `[0, 1]`. -/
private noncomputable def betaDensity (q p : ℕ) (u : ℝ) : ℝ :=
  (2 * (q : ℝ) - 1) * ((2 * q - 2).choose p : ℝ) * u ^ p * (1 - u) ^ (2 * q - 2 - p)

/-- On the disk, `|pairAmp q p z|² = C(2q - 2, p) (|z|²/(2q))^p (1 - |z|²/(2q))^(2q - 2 - p)`. -/
private lemma norm_pairAmp_sq {q p : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) :
    ‖pairAmp q p z‖ ^ 2 = ((2 * q - 2).choose p : ℝ) *
      (‖z‖ ^ 2 / (2 * (q : ℝ))) ^ p * (1 - ‖z‖ ^ 2 / (2 * (q : ℝ))) ^ (2 * q - 2 - p) := by
  unfold pairAmp
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm (2 * q - 2 - p) 2,
    pow_mul, sq_abs, chartS_sq hq hz, ← pow_mul, mul_comm p 2, pow_mul, norm_chartW_sq]
  ring

/-- Substitution `u = r² / (2q)` for continuous real functions on `[0, 1]`. -/
private lemma integral_radial_subst {q : ℕ} (hq : 1 ≤ q) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ r in (0 : ℝ)..(Real.sqrt (2 * (q : ℝ))), r * F (r ^ 2 / (2 * (q : ℝ))) =
      (q : ℝ) * ∫ u in (0 : ℝ)..1, F u := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  let G : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, F t
  have hG : ∀ u : ℝ, HasDerivAt G (F u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 u)
      hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (Real.sqrt (2 * (q : ℝ))),
      HasDerivAt (fun x : ℝ => (q : ℝ) * G (x ^ 2 / (2 * (q : ℝ))))
        (r * F (r ^ 2 / (2 * (q : ℝ)))) r := fun r _ => by
    have hφ : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (q : ℝ))) (r / (q : ℝ)) r := by
      have h0 : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (q : ℝ)))
          (((2 : ℕ) : ℝ) * r ^ (2 - 1) / (2 * (q : ℝ))) r :=
        (hasDerivAt_pow 2 r).div_const (2 * (q : ℝ))
      have heq : ((2 : ℕ) : ℝ) * r ^ (2 - 1) / (2 * (q : ℝ)) = r / (q : ℝ) := by
        norm_num; field_simp
      rwa [heq] at h0
    have hcomp0 := ((hG (r ^ 2 / (2 * (q : ℝ)))).comp r hφ).const_mul (q : ℝ)
    have hmul : (q : ℝ) * (F (r ^ 2 / (2 * (q : ℝ))) * (r / (q : ℝ))) =
        r * F (r ^ 2 / (2 * (q : ℝ))) := by field_simp
    rw [hmul] at hcomp0
    simpa only [Function.comp_apply] using hcomp0
  have hint : IntervalIntegrable (fun r : ℝ => r * F (r ^ 2 / (2 * (q : ℝ)))) volume 0
      (Real.sqrt (2 * (q : ℝ))) :=
    (continuous_id.mul (hF.comp ((continuous_pow 2).div_const _))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have htop : Real.sqrt (2 * (q : ℝ)) ^ 2 / (2 * (q : ℝ)) = 1 := by
    rw [Real.sq_sqrt (by positivity), div_self (by positivity)]
  simp only [G, htop, zero_pow (by decide : 2 ≠ 0), zero_div, intervalIntegral.integral_same,
    mul_zero, sub_zero]

/-- `pathKappa q s p` equals the expectation of `(1 + q u)^(2s)` against `betaDensity q p`. -/
private lemma pathKappa_eq_integral {q p : ℕ} (hq : 1 ≤ q) (s : ℝ) :
    pathKappa q s p = ∫ u in (0 : ℝ)..1, (1 + (q : ℝ) * u) ^ (2 * s) * betaDensity q p u := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  let F : ℝ → ℝ := fun u => (1 + (q : ℝ) * max 0 u) ^ (2 * s) * betaDensity q p u
  have hF_lin : Continuous fun u : ℝ => 1 + (q : ℝ) * max 0 u :=
    continuous_const.add (continuous_const.mul (continuous_const.max continuous_id))
  have hF_cont : Continuous F :=
    (hF_lin.rpow_const fun u => Or.inl (by
      have h0 : 0 ≤ (q : ℝ) * max 0 u := mul_nonneg hqpos.le (le_max_left 0 u)
      linarith)).mul (by unfold betaDensity; fun_prop)
  let g : ℝ → ℝ := fun r =>
    (1 + r ^ 2 / 2) ^ (2 * s) * (((2 * q - 2).choose p : ℝ) *
      (r ^ 2 / (2 * (q : ℝ))) ^ p * (1 - r ^ 2 / (2 * (q : ℝ))) ^ (2 * q - 2 - p))
  have hg_lin : Continuous fun r : ℝ => 1 + r ^ 2 / 2 :=
    continuous_const.add ((continuous_pow 2).div_const 2)
  have hg_cont : Continuous g :=
    (hg_lin.rpow_const fun r => Or.inl (by positivity : (0 : ℝ) < 1 + r ^ 2 / 2).ne').mul
      (by fun_prop)
  have hcongr_disk : Set.EqOn
      (fun z : ℂ => chartRho z ^ (2 * s) * ‖pairAmp q p z‖ ^ 2)
      (fun z : ℂ => g ‖z‖) (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) := fun z hz => by
    simp only [g, chartRho, norm_pairAmp_sq hq hz]
  rw [pathKappa, MeasureTheory.setIntegral_congr_fun measurableSet_ball hcongr_disk,
    integral_ball_radial (Real.sqrt_nonneg _) hg_cont]
  have hr_eq : ∀ r : ℝ, (2 * (q : ℝ) - 1) * (r * g r) = r * F (r ^ 2 / (2 * (q : ℝ))) := fun r => by
    have hnn : 0 ≤ r ^ 2 / (2 * (q : ℝ)) := by positivity
    have hqm : (q : ℝ) * (r ^ 2 / (2 * (q : ℝ))) = r ^ 2 / 2 := by field_simp
    simp only [F, g, betaDensity, max_eq_right hnn, hqm]; ring
  have hscale : pairNorm q * (2 * Real.pi * ∫ r in (0 : ℝ)..(Real.sqrt (2 * (q : ℝ))), r * g r) =
      (1 / (q : ℝ)) * ∫ r in (0 : ℝ)..(Real.sqrt (2 * (q : ℝ))), r * F (r ^ 2 / (2 * (q : ℝ))) := by
    simp_rw [← hr_eq]
    rw [intervalIntegral.integral_const_mul, pairNorm]
    have hpi : (2 * Real.pi * (q : ℝ)) ≠ 0 := by positivity
    field_simp
  rw [hscale, integral_radial_subst hq hF_cont, ← mul_assoc, one_div_mul_cancel hqpos.ne', one_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  simp only [F, max_eq_right hu.1]

/-- Integration-by-parts step for the Beta integral `∫_0^1 u^a (1 - u)^(b+1) du`. -/
private lemma integral_pow_mul_one_sub_pow_step (a b : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ (b + 1) =
      (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * ∫ u in (0 : ℝ)..1, u ^ (a + 1) * (1 - u) ^ b := by
  have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
  let H : ℝ → ℝ := fun x => (1 - x) ^ (b + 1) * (x ^ (a + 1) / ((a + 1 : ℕ) : ℝ))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H
        (-(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (x ^ (a + 1) * (1 - x) ^ b) +
          x ^ a * (1 - x) ^ (b + 1)) x := fun x _ => by
    have hu0 : HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1))
        (((b + 1 : ℕ) : ℝ) * (1 - x) ^ (b + 1 - 1) * (-1)) x :=
      (hasDerivAt_pow (b + 1) (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
    have hu : HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1))
        (-(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)) x := by
      have heq : ((b + 1 : ℕ) : ℝ) * (1 - x) ^ (b + 1 - 1) * (-1) =
          -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b) := by simp only [Nat.add_sub_cancel]; ring
      rwa [heq] at hu0
    have hv0 : HasDerivAt (fun t : ℝ => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ))
        (((a + 1 : ℕ) : ℝ) * x ^ (a + 1 - 1) / ((a + 1 : ℕ) : ℝ)) x :=
      (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ)
    have hv : HasDerivAt (fun t : ℝ => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (x ^ a) x := by
      have heq : ((a + 1 : ℕ) : ℝ) * x ^ (a + 1 - 1) / ((a + 1 : ℕ) : ℝ) = x ^ a := by
        simp only [Nat.add_sub_cancel]; exact mul_div_cancel_left₀ _ ha1
      rwa [heq] at hv0
    have hmul := hu.mul hv
    have heq : -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b) * (x ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) +
        (1 - x) ^ (b + 1) * x ^ a =
        -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (x ^ (a + 1) * (1 - x) ^ b) +
          x ^ a * (1 - x) ^ (b + 1) := by ring
    rwa [heq] at hmul
  have hint1 : IntervalIntegrable (fun x : ℝ =>
      -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (x ^ (a + 1) * (1 - x) ^ b)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ => x ^ a * (1 - x) ^ (b + 1)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hibp
  have hH0 : H 1 - H 0 = 0 := by
    simp [H, zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
  linarith

/-- The Beta integral `∫_0^1 u^a (1 - u)^b du = a! b! / (a + b + 1)!`. -/
private lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero a), sub_zero]
    have hfac : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ a
    have ha_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have h1_ne : (a : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac]; field_simp
  | succ b ih =>
    rw [integral_pow_mul_one_sub_pow_step a b, ih (a + 1)]
    have h1 : (((a + 1).factorial : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ a
    have h2 : (((b + 1).factorial : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ b
    have h3 : ((a + 1 + b + 1).factorial : ℝ) = ((a + (b + 1) + 1).factorial : ℝ) := by
      exact_mod_cast congrArg Nat.factorial (by omega : a + 1 + b + 1 = a + (b + 1) + 1)
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    have hf_ne : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_mul, Nat.cast_mul, h1, h2, h3, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero ha1 hf_ne) hf_ne]
    ring

/-- The `k`-th raw moment of `betaDensity q p` on `[0, 1]`. -/
private lemma betaDensity_moment {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) (k : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ k * betaDensity q p u =
      (((2 * q - 1).factorial : ℝ) * ((p + k).factorial : ℝ)) /
        ((p.factorial : ℝ) * ((2 * q - 1 + k).factorial : ℝ)) := by
  have hfun : (fun u : ℝ => u ^ k * betaDensity q p u) =
      fun u : ℝ => ((2 * (q : ℝ) - 1) * ((2 * q - 2).choose p : ℝ)) *
        (u ^ (p + k) * (1 - u) ^ (2 * q - 2 - p)) := by
    ext u; unfold betaDensity; rw [pow_add]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
  have hchoose : ((2 * q - 2).choose p : ℝ) * (p.factorial : ℝ) * ((2 * q - 2 - p).factorial : ℝ) =
      ((2 * q - 2).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hp
  have h2q : (2 * (q : ℝ) - 1) * ((2 * q - 2).factorial : ℝ) = ((2 * q - 1).factorial : ℝ) := by
    have hnat : (2 * q - 1) * (2 * q - 2).factorial = (2 * q - 1).factorial := by
      have hsucc : 2 * q - 1 = (2 * q - 2) + 1 := by omega
      rw [hsucc, Nat.factorial_succ]
    have hcast : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← hcast]; exact_mod_cast hnat
  have hsum : p + k + (2 * q - 2 - p) + 1 = 2 * q - 1 + k := by omega
  have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd_ne : ((2 * q - 1 + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hsum, Nat.cast_mul, ← mul_div_assoc, div_eq_div_iff hd_ne (mul_ne_zero hp_ne hd_ne)]
  calc
    (2 * (q : ℝ) - 1) * ((2 * q - 2).choose p : ℝ) *
        (((p + k).factorial : ℝ) * ((2 * q - 2 - p).factorial : ℝ)) *
        ((p.factorial : ℝ) * ((2 * q - 1 + k).factorial : ℝ)) =
      (2 * (q : ℝ) - 1) * (((2 * q - 2).choose p : ℝ) * (p.factorial : ℝ) *
        ((2 * q - 2 - p).factorial : ℝ)) * ((p + k).factorial : ℝ) *
        ((2 * q - 1 + k).factorial : ℝ) := by ring
    _ = ((2 * q - 1).factorial : ℝ) * ((p + k).factorial : ℝ) *
        ((2 * q - 1 + k).factorial : ℝ) := by rw [hchoose, h2q]

/-- Expanding `(n + 1)!`, `(n + 2)!`, and `(n + 3)!` in `ℝ`. -/
private lemma factorial_shifts_cast (n : ℕ) :
    ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) ∧
    ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) ∧
    ((n + 3).factorial : ℝ) = ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
  have h1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have h2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    have : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (n + 1)
    rw [this, h1]; push_cast; ring
  have h3 : ((n + 3).factorial : ℝ) =
      ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    have : ((n + 3).factorial : ℝ) = ((n + 3 : ℕ) : ℝ) * ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (n + 2)
    rw [this, h2]; push_cast; ring
  exact ⟨h1, h2, h3⟩

/-- Zeroth and first moments of `m = q u` against `betaDensity q p`. -/
private lemma betaDensity_moment_zero_one {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    (∫ u in (0 : ℝ)..1, betaDensity q p u = 1) ∧
    (∫ u in (0 : ℝ)..1, ((q : ℝ) * u) * betaDensity q p u = ((p : ℝ) + 1) / 2) := by
  have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf_ne : ((2 * q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  constructor
  · have h := betaDensity_moment hq hp 0
    simp only [pow_zero, one_mul, add_zero] at h
    rw [h, mul_comm (p.factorial : ℝ), div_self (mul_ne_zero hf_ne hp_ne)]
  · have hfun : (fun u : ℝ => ((q : ℝ) * u) * betaDensity q p u) =
        fun u => (q : ℝ) * (u ^ 1 * betaDensity q p u) := by ext u; ring
    have hqcast : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    obtain ⟨hp1, _, _⟩ := factorial_shifts_cast p
    obtain ⟨hq1, _, _⟩ := factorial_shifts_cast (2 * q - 1)
    rw [hqcast] at hq1
    rw [hfun, intervalIntegral.integral_const_mul, betaDensity_moment hq hp 1, hp1, hq1]
    have h2q : 2 * (q : ℝ) - 1 + 1 = 2 * (q : ℝ) := by ring
    rw [h2q]; field_simp

/-- Upper bounds for the second and third moments of `m = q u` against `betaDensity q p`. -/
private lemma betaDensity_moment_two_three {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    (∫ u in (0 : ℝ)..1, ((q : ℝ) * u) ^ 2 * betaDensity q p u ≤
      ((p : ℝ) + 1) * ((p : ℝ) + 2) / 4) ∧
    (∫ u in (0 : ℝ)..1, ((q : ℝ) * u) ^ 3 * betaDensity q p u ≤
      ((p : ℝ) + 1) * ((p : ℝ) + 2) * ((p : ℝ) + 3) / 8) := by
  have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf_ne : ((2 * q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqcast : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨_, hp2, hp3⟩ := factorial_shifts_cast p
  obtain ⟨_, hq2, hq3⟩ := factorial_shifts_cast (2 * q - 1)
  rw [hqcast] at hq2 hq3
  constructor
  · have hfun : (fun u : ℝ => ((q : ℝ) * u) ^ 2 * betaDensity q p u) =
        fun u => (q : ℝ) ^ 2 * (u ^ 2 * betaDensity q p u) := by ext u; ring
    rw [hfun, intervalIntegral.integral_const_mul, betaDensity_moment hq hp 2, hp2, hq2]
    have hsimp : (2 * (q : ℝ) - 1 + 2) * (2 * (q : ℝ) - 1 + 1) = (2 * (q : ℝ) + 1) * (2 * (q : ℝ)) := by ring
    rw [hsimp]
    have heq : (q : ℝ) ^ 2 * (((2 * q - 1).factorial : ℝ) *
        (((p : ℝ) + 2) * ((p : ℝ) + 1) * (p.factorial : ℝ)) /
        ((p.factorial : ℝ) * ((2 * (q : ℝ) + 1) * (2 * (q : ℝ)) * ((2 * q - 1).factorial : ℝ)))) =
        (q : ℝ) * (((p : ℝ) + 1) * ((p : ℝ) + 2)) / (2 * (2 * (q : ℝ) + 1)) := by field_simp
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hP : 0 ≤ ((p : ℝ) + 1) * ((p : ℝ) + 2) := by positivity
    nlinarith
  · have hfun : (fun u : ℝ => ((q : ℝ) * u) ^ 3 * betaDensity q p u) =
        fun u => (q : ℝ) ^ 3 * (u ^ 3 * betaDensity q p u) := by ext u; ring
    rw [hfun, intervalIntegral.integral_const_mul, betaDensity_moment hq hp 3, hp3, hq3]
    have hsimp : (2 * (q : ℝ) - 1 + 3) * (2 * (q : ℝ) - 1 + 2) * (2 * (q : ℝ) - 1 + 1) =
        (2 * (q : ℝ) + 2) * (2 * (q : ℝ) + 1) * (2 * (q : ℝ)) := by ring
    rw [hsimp]
    have heq : (q : ℝ) ^ 3 * (((2 * q - 1).factorial : ℝ) *
        (((p : ℝ) + 3) * ((p : ℝ) + 2) * ((p : ℝ) + 1) * (p.factorial : ℝ)) /
        ((p.factorial : ℝ) * ((2 * (q : ℝ) + 2) * (2 * (q : ℝ) + 1) * (2 * (q : ℝ)) *
          ((2 * q - 1).factorial : ℝ)))) =
        (q : ℝ) ^ 2 * (((p : ℝ) + 1) * ((p : ℝ) + 2) * ((p : ℝ) + 3)) /
          (2 * (2 * (q : ℝ) + 1) * (2 * (q : ℝ) + 2)) := by field_simp
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hP : 0 ≤ ((p : ℝ) + 1) * ((p : ℝ) + 2) * ((p : ℝ) + 3) := by positivity
    nlinarith

/-- For `y ≥ 0` and `0 ≤ t ≤ 2`, `y² - (2/5) y³ ≤ y^t`. -/
private lemma quad_sub_cube_le_rpow {y t : ℝ} (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    y ^ 2 - 2 / 5 * y ^ 3 ≤ y ^ t := by
  by_cases hy1 : y ≤ 1
  · have hcube : 0 ≤ 2 / 5 * y ^ 3 := by positivity
    by_cases hy0 : y = 0
    · subst hy0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      exact Real.rpow_nonneg le_rfl t
    · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have hpow : y ^ 2 ≤ y ^ t := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge hypos hy1 ht2
      linarith
  · push_neg at hy1
    have h1 : (1 : ℝ) ≤ y ^ t := Real.one_le_rpow hy1.le ht0
    have hsq : 0 ≤ (y - 5 / 3) ^ 2 * (y + 5 / 6) := mul_nonneg (sq_nonneg _) (by linarith)
    have hid : 1 - (y ^ 2 - 2 / 5 * y ^ 3) = 2 / 5 * ((y - 5 / 3) ^ 2 * (y + 5 / 6)) + 2 / 27 := by
      ring
    linarith

/-- The Beta density `betaDensity q p` is nonnegative on `[0, 1]`. -/
private lemma betaDensity_nonneg {q p : ℕ} (hq : 1 ≤ q) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ betaDensity q p u := by
  unfold betaDensity
  have hq1 : (0 : ℝ) ≤ 2 * (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  have hu0 : 0 ≤ u := hu.1
  positivity

/-- Lower bound `A² ≤ E[(1 + m)²]` for `A = (p + 3) / 2`. -/
private lemma betaDensity_second_moment_ge {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    (((p : ℝ) + 3) / 2) ^ 2 ≤ ∫ u in (0 : ℝ)..1, (1 + (q : ℝ) * u) ^ 2 * betaDensity q p u := by
  set A : ℝ := ((p : ℝ) + 3) / 2
  obtain ⟨hm0, hm1⟩ := betaDensity_moment_zero_one hq hp
  have hint_m0 : IntervalIntegrable (betaDensity q p) volume 0 1 := by
    unfold betaDensity; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_m1 : IntervalIntegrable (fun u : ℝ => ((q : ℝ) * u) * betaDensity q p u) volume 0 1 := by
    unfold betaDensity; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_s1 : IntervalIntegrable (fun u : ℝ => (1 + (q : ℝ) * u) * betaDensity q p u) volume 0 1 := by
    unfold betaDensity; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_s2 : IntervalIntegrable (fun u : ℝ => (1 + (q : ℝ) * u) ^ 2 * betaDensity q p u) volume 0 1 := by
    unfold betaDensity; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmean : ∫ u in (0 : ℝ)..1, (1 + (q : ℝ) * u) * betaDensity q p u = A := by
    have hfun : (fun u : ℝ => (1 + (q : ℝ) * u) * betaDensity q p u) =
        fun u => betaDensity q p u + ((q : ℝ) * u) * betaDensity q p u := by ext u; ring
    rw [hfun, intervalIntegral.integral_add hint_m0 hint_m1, hm0, hm1]
    simp only [A]; ring
  have hvar : 0 ≤ ∫ u in (0 : ℝ)..1, (1 + (q : ℝ) * u - A) ^ 2 * betaDensity q p u :=
    intervalIntegral.integral_nonneg zero_le_one fun u hu =>
      mul_nonneg (sq_nonneg _) (betaDensity_nonneg hq hu)
  have hexp : (fun u : ℝ => (1 + (q : ℝ) * u - A) ^ 2 * betaDensity q p u) =
      fun u => ((1 + (q : ℝ) * u) ^ 2 * betaDensity q p u +
        (-2 * A) * ((1 + (q : ℝ) * u) * betaDensity q p u)) + A ^ 2 * betaDensity q p u := by
    ext u; ring
  rw [hexp, intervalIntegral.integral_add (hint_s2.add (hint_s1.const_mul _)) (hint_m0.const_mul _),
    intervalIntegral.integral_add hint_s2 (hint_s1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hmean, hm0] at hvar
  linarith

/-- Upper bound `E[(1 + m)³] ≤ (3/2) A³` for `A = (p + 3) / 2`. -/
private lemma betaDensity_third_moment_le {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    ∫ u in (0 : ℝ)..1, (1 + (q : ℝ) * u) ^ 3 * betaDensity q p u ≤
      3 / 2 * (((p : ℝ) + 3) / 2) ^ 3 := by
  let A : ℝ := ((p : ℝ) + 3) / 2
  let n : ℝ := (p : ℝ) + 1
  obtain ⟨hm0, hm1⟩ := betaDensity_moment_zero_one hq hp
  obtain ⟨hm2, hm3⟩ := betaDensity_moment_two_three hq hp
  have hint_m0 : IntervalIntegrable (betaDensity q p) volume 0 1 := by
    unfold betaDensity; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_m1 : IntervalIntegrable (fun u : ℝ => ((q : ℝ) * u) * betaDensity q p u) volume 0 1 := by
    unfold betaDensity; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_m2 : IntervalIntegrable (fun u : ℝ => ((q : ℝ) * u) ^ 2 * betaDensity q p u) volume 0 1 := by
    unfold betaDensity; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_m3 : IntervalIntegrable (fun u : ℝ => ((q : ℝ) * u) ^ 3 * betaDensity q p u) volume 0 1 := by
    unfold betaDensity; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hexp3 : (fun u : ℝ => (1 + (q : ℝ) * u) ^ 3 * betaDensity q p u) =
      fun u => ((betaDensity q p u + 3 * (((q : ℝ) * u) * betaDensity q p u)) +
        3 * (((q : ℝ) * u) ^ 2 * betaDensity q p u)) +
        ((q : ℝ) * u) ^ 3 * betaDensity q p u := by ext u; ring
  rw [hexp3, intervalIntegral.integral_add ((hint_m0.add (hint_m1.const_mul _)).add (hint_m2.const_mul _)) hint_m3,
    intervalIntegral.integral_add (hint_m0.add (hint_m1.const_mul _)) (hint_m2.const_mul _),
    intervalIntegral.integral_add hint_m0 (hint_m1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hm0, hm1]
  have hn : 0 ≤ n := by positivity
  have haux : 0 ≤ n * (n - 2) ^ 2 + 4 * (n - 1) ^ 2 + 4 := by positivity
  have hdiff : 3 / 2 * A ^ 3 - (1 + 3 * (n / 2) + 3 * (n * (n + 1) / 4) +
      n * (n + 1) * (n + 2) / 8) = (n * (n - 2) ^ 2 + 4 * (n - 1) ^ 2 + 4) / 16 := by
    simp only [A, n]; ring
  have h2 : ∫ u in (0 : ℝ)..1, ((q : ℝ) * u) ^ 2 * betaDensity q p u ≤ n * (n + 1) / 4 := by
    have : ((p : ℝ) + 1) * ((p : ℝ) + 2) / 4 = n * (n + 1) / 4 := by simp only [n]; ring
    linarith
  have h3 : ∫ u in (0 : ℝ)..1, ((q : ℝ) * u) ^ 3 * betaDensity q p u ≤ n * (n + 1) * (n + 2) / 8 := by
    have : ((p : ℝ) + 1) * ((p : ℝ) + 2) * ((p : ℝ) + 3) / 8 = n * (n + 1) * (n + 2) / 8 := by
      simp only [n]; ring
    linarith
  have h1 : ((p : ℝ) + 1) / 2 = n / 2 := rfl
  linarith

/-- Pointwise polynomial lower bound on the `pathKappa` integrand over `[0, 1]`. -/
private lemma pathKappa_integrand_ge {q p : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let A : ℝ := ((p : ℝ) + 3) / 2
    A ^ (2 * s) * (((1 + (q : ℝ) * u) / A) ^ 2 - 2 / 5 * ((1 + (q : ℝ) * u) / A) ^ 3) *
      betaDensity q p u ≤ (1 + (q : ℝ) * u) ^ (2 * s) * betaDensity q p u := by
  intro A
  have hA : 0 < A := by positivity
  have hy : 0 ≤ (1 + (q : ℝ) * u) / A := by have hu0 : 0 ≤ u := hu.1; positivity
  have hbase : A ^ (2 * s) * (((1 + (q : ℝ) * u) / A) ^ 2 -
      2 / 5 * ((1 + (q : ℝ) * u) / A) ^ 3) ≤ (1 + (q : ℝ) * u) ^ (2 * s) := by
    have hr : (1 + (q : ℝ) * u) ^ (2 * s) = A ^ (2 * s) * ((1 + (q : ℝ) * u) / A) ^ (2 * s) := by
      rw [← Real.mul_rpow hA.le hy, mul_div_cancel₀ _ hA.ne']
    rw [hr]
    exact mul_le_mul_of_nonneg_left
      (quad_sub_cube_le_rpow hy (by linarith [hs.1]) (by linarith [hs.2]))
      (Real.rpow_nonneg hA.le _)
  exact mul_le_mul_of_nonneg_right hbase (betaDensity_nonneg hq hu)

/-- Lower bound `κ_p ≥ (2/5) ((p + 3) / 2)^(2s)` for `p < 2q - 1` and `s ∈ [0, 1]`. -/
private lemma pathKappa_lower_bound {q p : ℕ} (hq : 1 ≤ q) (hp : p < 2 * q - 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    2 / 5 * (((p : ℝ) + 3) / 2) ^ (2 * s) ≤ pathKappa q s p := by
  have hp_le : p ≤ 2 * q - 2 := by omega
  set A : ℝ := ((p : ℝ) + 3) / 2
  have hA : 0 < A := by positivity
  rw [pathKappa_eq_integral hq s]
  have hint_lhs : IntervalIntegrable
      (fun u : ℝ => A ^ (2 * s) *
        (((1 + (q : ℝ) * u) / A) ^ 2 - 2 / 5 * ((1 + (q : ℝ) * u) / A) ^ 3) *
          betaDensity q p u) volume 0 1 := by
    unfold betaDensity; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ => (1 + (q : ℝ) * u) ^ (2 * s) * betaDensity q p u) volume 0 1 := by
    have hcont : ContinuousOn (fun u : ℝ => (1 + (q : ℝ) * u) ^ (2 * s) * betaDensity q p u)
        (Set.uIcc 0 1) := by
      refine ContinuousOn.mul ?_ (by unfold betaDensity; fun_prop)
      refine ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hu0 : 0 ≤ u := hu.1; positivity
    exact hcont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs
    fun u hu => pathKappa_integrand_ge hq hs hu
  have hsplit : (fun u : ℝ => A ^ (2 * s) *
        (((1 + (q : ℝ) * u) / A) ^ 2 - 2 / 5 * ((1 + (q : ℝ) * u) / A) ^ 3) *
          betaDensity q p u) =
      fun u => (A ^ (2 * s) / A ^ 2) * ((1 + (q : ℝ) * u) ^ 2 * betaDensity q p u) -
        (2 / 5 * A ^ (2 * s) / A ^ 3) * ((1 + (q : ℝ) * u) ^ 3 * betaDensity q p u) := by
    ext u; ring
  rw [hsplit, intervalIntegral.integral_sub
    ((by unfold betaDensity; fun_prop : Continuous _).intervalIntegrable _ _)
    ((by unfold betaDensity; fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hE2 := betaDensity_second_moment_ge hq hp_le
  have hE3 := betaDensity_third_moment_le hq hp_le
  have hpow_nn : 0 ≤ A ^ (2 * s) := Real.rpow_nonneg hA.le _
  have hc1 : A ^ (2 * s) ≤ (A ^ (2 * s) / A ^ 2) *
      ∫ u in (0 : ℝ)..1, (1 + (q : ℝ) * u) ^ 2 * betaDensity q p u := by
    calc A ^ (2 * s) = (A ^ (2 * s) / A ^ 2) * A ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hE2 (by positivity)
  have hc2 : (2 / 5 * A ^ (2 * s) / A ^ 3) *
      ∫ u in (0 : ℝ)..1, (1 + (q : ℝ) * u) ^ 3 * betaDensity q p u ≤ 3 / 5 * A ^ (2 * s) := by
    calc _ ≤ (2 / 5 * A ^ (2 * s) / A ^ 3) * (3 / 2 * A ^ 3) :=
          mul_le_mul_of_nonneg_left hE3 (by positivity)
      _ = 3 / 5 * A ^ (2 * s) := by field_simp
  linarith

/-! ## 4. Normalization of `pairCoeff` and lower bound on `northNormSq` -/

/-- Vandermonde's identity in `Finset.range` form. -/
private lemma sum_range_choose_mul_choose (m n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ) * (n.choose (k - i) : ℝ) =
      ((m + n).choose k : ℝ) := by
  induction m generalizing k with
  | zero =>
    rw [Finset.sum_range_succ']
    simp [Nat.zero_add]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ i ∈ Finset.range (k + 1),
          (m.choose i : ℝ) * (n.choose (k + 1 - (i + 1)) : ℝ) = ((m + n).choose k : ℝ) := by
        simpa [Nat.succ_sub_succ] using ih k
      have h2 : ∑ i ∈ Finset.range (k + 1),
          (m.choose (i + 1) : ℝ) * (n.choose (k + 1 - (i + 1)) : ℝ) +
          (n.choose (k + 1) : ℝ) = ((m + n).choose (k + 1) : ℝ) := by
        have h := ih (k + 1)
        rw [Finset.sum_range_succ'] at h
        simpa using h
      have h3 : (((m + 1 + n).choose (k + 1) : ℕ) : ℝ) =
          ((m + n).choose k : ℝ) + ((m + n).choose (k + 1) : ℝ) := by
        have : m + 1 + n = (m + n) + 1 := by omega
        rw [this, Nat.choose_succ_succ]
        push_cast; ring
      linarith

/-- A double sum over `Orbital q` with `i + j = n` equals the `range (n + 1)` sum when `F` vanishes above `q`. -/
private lemma sum_orbital_eq_range {q n : ℕ} (F : ℕ → ℕ → ℝ)
    (h1 : ∀ i j, q < i → F i j = 0) (h2 : ∀ i j, q < j → F i j = 0) :
    ∑ i : Orbital q, ∑ j : Orbital q, (if i.val + j.val = n then F i.val j.val else 0) =
      ∑ i ∈ Finset.range (n + 1), F i (n - i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Orbital q, if i + j.val = n then F i j.val else 0)]
  have hinner : ∀ i : ℕ,
      (∑ j : Orbital q, if i + j.val = n then F i j.val else 0) =
        if i ≤ n then F i (n - i) else 0 := fun i => by
    rw [Fin.sum_univ_eq_sum_range (fun j => if i + j = n then F i j else 0)]
    by_cases hin : i ≤ n
    · simp only [if_pos hin]
      by_cases hq' : n - i ≤ q
      · rw [Finset.sum_eq_single (n - i)]
        · simp [Nat.add_sub_of_le hin]
        · intro j _ hne
          exact if_neg (by omega)
        · intro hnot
          have hmem : n - i ∈ Finset.range (q + 1) := Finset.mem_range.mpr (by omega)
          exact absurd hmem hnot
      · rw [h2 i (n - i) (by omega)]
        exact Finset.sum_eq_zero fun j hj => by
          have hlt := Finset.mem_range.mp hj
          exact if_neg (by omega)
    · simp only [if_neg hin]
      exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  simp_rw [hinner]
  have hleft : ∑ i ∈ Finset.range (q + 1), (if i ≤ n then F i (n - i) else 0) =
      ∑ i ∈ Finset.range (min (q + 1) (n + 1)), F i (n - i) := by
    rw [← Finset.sum_subset (Finset.range_mono (min_le_left (q + 1) (n + 1)))]
    · exact Finset.sum_congr rfl fun i hi => by
        have : i ≤ n := by rw [Finset.mem_range] at hi; omega
        simp [this]
    · intro i hi hni; rw [Finset.mem_range] at hi hni
      have : ¬ i ≤ n := by omega
      simp [this]
  have hright : ∑ i ∈ Finset.range (n + 1), F i (n - i) =
      ∑ i ∈ Finset.range (min (q + 1) (n + 1)), F i (n - i) := by
    rw [← Finset.sum_subset (Finset.range_mono (min_le_right (q + 1) (n + 1)))]
    intro i hi hni; rw [Finset.mem_range] at hi hni
    exact h1 i (n - i) (by omega)
  rw [hleft, hright]

/-- Absorption identity `((k + 1) : ℝ) * C(r + 1, k + 1) = ((r + 1) : ℝ) * C(r, k)`. -/
private lemma succ_mul_choose_cast (r k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ((r + 1).choose (k + 1) : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.choose k : ℝ) := by
  by_cases hkr : k ≤ r
  · have h1 : ((r + 1).choose (k + 1) : ℝ) * (((k + 1).factorial : ℕ) : ℝ) * ((r - k).factorial : ℝ) =
        (((r + 1).factorial : ℕ) : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkr)
      rw [show r + 1 - (k + 1) = r - k by omega] at h
      exact_mod_cast h
    have h2 : (r.choose k : ℝ) * (k.factorial : ℝ) * ((r - k).factorial : ℝ) = (r.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    have hf1 : (((r + 1).factorial : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ r
    have hf2 : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hne : (k.factorial : ℝ) * ((r - k).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    apply mul_right_cancel₀ hne
    calc
      ((k + 1 : ℕ) : ℝ) * ((r + 1).choose (k + 1) : ℝ) * ((k.factorial : ℝ) * ((r - k).factorial : ℝ)) =
          ((r + 1).choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) *
            ((r - k).factorial : ℝ) := by ring
      _ = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by rw [← hf2, h1, hf1]
      _ = ((r + 1 : ℕ) : ℝ) * ((r.choose k : ℝ) * (k.factorial : ℝ) * ((r - k).factorial : ℝ)) := by
          rw [← h2]
      _ = ((r + 1 : ℕ) : ℝ) * (r.choose k : ℝ) * ((k.factorial : ℝ) * ((r - k).factorial : ℝ)) := by
          ring
  · have hrk : r < k := by omega
    rw [Nat.choose_eq_zero_of_lt hrk, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hrk)]
    simp

/-- For `q ≥ 1`, `∑_{i=0}^{m+2} i (m+2-i) C(q, i) C(q, m+2-i) = q² C(2q - 2, m)`. -/
private lemma sum_range_mul_choose {q m : ℕ} (hq : 1 ≤ q) :
    ∑ i ∈ Finset.range (m + 3),
      (i : ℝ) * ((m + 2 - i : ℕ) : ℝ) * (q.choose i : ℝ) * (q.choose (m + 2 - i) : ℝ) =
      (q : ℝ) ^ 2 * ((2 * q - 2).choose m : ℝ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ]
  have hzero : m + 2 - (m + 1 + 1) = 0 := by omega
  simp only [hzero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((k + 1 : ℕ) : ℝ) * ((m + 2 - (k + 1) : ℕ) : ℝ) *
        ((r + 1).choose (k + 1) : ℝ) * ((r + 1).choose (m + 2 - (k + 1)) : ℝ) =
      ((r + 1 : ℕ) : ℝ) ^ 2 * ((r.choose k : ℝ) * (r.choose (m - k) : ℝ)) := fun k hk => by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : m + 2 - (k + 1) = (m - k) + 1 := by omega
    rw [hsub]
    have hc1 := succ_mul_choose_cast r k
    have hc2 := succ_mul_choose_cast r (m - k)
    calc
      ((k + 1 : ℕ) : ℝ) * (((m - k) + 1 : ℕ) : ℝ) *
          ((r + 1).choose (k + 1) : ℝ) * ((r + 1).choose ((m - k) + 1) : ℝ) =
        (((k + 1 : ℕ) : ℝ) * ((r + 1).choose (k + 1) : ℝ)) *
          ((((m - k) + 1 : ℕ) : ℝ) * ((r + 1).choose ((m - k) + 1) : ℝ)) := by ring
      _ = ((r + 1 : ℕ) : ℝ) ^ 2 * ((r.choose k : ℝ) * (r.choose (m - k) : ℝ)) := by
        rw [hc1, hc2]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range_choose_mul_choose r r m]
  have hr2 : r + r = 2 * (r + 1) - 2 := by omega
  rw [hr2]

/-- Algebraic identity for the `p = m + 1` Vandermonde squared-difference sum. -/
private lemma diff_sq_choose_algebra {q m : ℕ} (hq : 1 ≤ q) (hp : m + 1 ≤ 2 * q - 2) :
    ((m : ℝ) + 2) ^ 2 * ((2 * q).choose (m + 2) : ℝ) -
      4 * ((q : ℝ) ^ 2 * ((2 * q - 2).choose m : ℝ)) =
      2 * (q : ℝ) * ((2 * q - 2).choose (m + 1) : ℝ) := by
  have hd : (0 : ℝ) < 2 * (q : ℝ) - ((m : ℝ) + 2) := by
    have : m + 2 < 2 * q := by omega
    have hcast : ((m + 2 : ℕ) : ℝ) < ((2 * q : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have h2q1 : 2 * (2 * (q : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h1 : (((m : ℝ) + 2) * (2 * (q : ℝ) - ((m : ℝ) + 2))) * ((2 * q).choose (m + 2) : ℝ) =
      2 * (2 * (q : ℝ) - 1) * (q : ℝ) * ((2 * q - 2).choose (m + 1) : ℝ) := by
    have hnorm := pairCoeff_norm hq hp
    have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hnorm
    have hmul := congrArg (· * (2 * (2 * (q : ℝ) - 1))) hnorm
    rw [mul_right_comm, div_mul_cancel₀ _ h2q1] at hmul
    calc (((m : ℝ) + 2) * (2 * (q : ℝ) - ((m : ℝ) + 2))) * ((2 * q).choose (m + 2) : ℝ)
        = (q : ℝ) * ((2 * q - 2).choose (m + 1) : ℝ) * (2 * (2 * (q : ℝ) - 1)) := hmul
      _ = 2 * (2 * (q : ℝ) - 1) * (q : ℝ) * ((2 * q - 2).choose (m + 1) : ℝ) := by ring
  have h2 : (2 * (q : ℝ) - ((m : ℝ) + 2)) * ((2 * q - 2).choose m : ℝ) =
      ((m : ℝ) + 1) * ((2 * q - 2).choose (m + 1) : ℝ) := by
    have hcast : (((2 * q - 2).choose (m + 1) * (m + 1) : ℕ) : ℝ) =
        (((2 * q - 2).choose m * (2 * q - 2 - m) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (2 * q - 2) m
    have hsub : ((2 * q - 2 - m : ℕ) : ℝ) = 2 * (q : ℝ) - ((m : ℝ) + 2) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [Nat.cast_mul, Nat.cast_mul, hsub, Nat.cast_add, Nat.cast_one] at hcast
    calc (2 * (q : ℝ) - ((m : ℝ) + 2)) * ((2 * q - 2).choose m : ℝ)
        = ((2 * q - 2).choose m : ℝ) * (2 * (q : ℝ) - ((m : ℝ) + 2)) := mul_comm _ _
      _ = ((2 * q - 2).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := hcast.symm
      _ = ((m : ℝ) + 1) * ((2 * q - 2).choose (m + 1) : ℝ) := mul_comm _ _
  apply mul_left_cancel₀ hd.ne'
  calc
    (2 * (q : ℝ) - ((m : ℝ) + 2)) *
        (((m : ℝ) + 2) ^ 2 * ((2 * q).choose (m + 2) : ℝ) -
          4 * ((q : ℝ) ^ 2 * ((2 * q - 2).choose m : ℝ))) =
      ((m : ℝ) + 2) * ((((m : ℝ) + 2) * (2 * (q : ℝ) - ((m : ℝ) + 2))) *
        ((2 * q).choose (m + 2) : ℝ)) -
      4 * (q : ℝ) ^ 2 * ((2 * (q : ℝ) - ((m : ℝ) + 2)) * ((2 * q - 2).choose m : ℝ)) := by ring
    _ = ((m : ℝ) + 2) * (2 * (2 * (q : ℝ) - 1) * (q : ℝ) * ((2 * q - 2).choose (m + 1) : ℝ)) -
      4 * (q : ℝ) ^ 2 * (((m : ℝ) + 1) * ((2 * q - 2).choose (m + 1) : ℝ)) := by rw [h1, h2]
    _ = (2 * (q : ℝ) - ((m : ℝ) + 2)) *
      (2 * (q : ℝ) * ((2 * q - 2).choose (m + 1) : ℝ)) := by ring

/-- Vandermonde identity for the squared difference: `∑_{i=0}^{p+1} (p+1-2i)² C(q,i) C(q,p+1-i) = 2q C(2q-2,p)`. -/
private lemma sum_diff_sq_choose {q p : ℕ} (hq : 1 ≤ q) (hp : p ≤ 2 * q - 2) :
    ∑ i ∈ Finset.range (p + 2),
      (((p + 1 - i : ℕ) : ℝ) - (i : ℝ)) ^ 2 * (q.choose i : ℝ) * (q.choose (p + 1 - i) : ℝ) =
      2 * (q : ℝ) * ((2 * q - 2).choose p : ℝ) := by
  have hsplit : ∀ i ∈ Finset.range (p + 2),
      (((p + 1 - i : ℕ) : ℝ) - (i : ℝ)) ^ 2 * (q.choose i : ℝ) * (q.choose (p + 1 - i) : ℝ) =
      (((p : ℝ) + 1) ^ 2) * ((q.choose i : ℝ) * (q.choose (p + 1 - i) : ℝ)) -
        4 * ((i : ℝ) * ((p + 1 - i : ℕ) : ℝ) * (q.choose i : ℝ) * (q.choose (p + 1 - i) : ℝ)) := by
    intro i hi
    have hle : i ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum : (i : ℝ) + ((p + 1 - i : ℕ) : ℝ) = (p : ℝ) + 1 := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have hsq : (((p + 1 - i : ℕ) : ℝ) - (i : ℝ)) ^ 2 =
        ((p : ℝ) + 1) ^ 2 - 4 * (i : ℝ) * ((p + 1 - i : ℕ) : ℝ) := by
      rw [← hsum]; ring
    rw [hsq]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_choose_mul_choose q q (p + 1), show q + q = 2 * q by omega]
  cases p with
  | zero =>
    simp [Finset.sum_range_succ, Nat.choose_one_right, Nat.choose_zero_right]
  | succ m =>
    rw [sum_range_mul_choose hq]
    have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    exact diff_sq_choose_algebra hq hp

/-- For `i + j = p + 1`, `(j - i)² C(q, i) C(q, j) = q C(2q - 2, p) pairCoeff(q, p, i, j)²`. -/
private lemma pairCoeff_sq_term {q p : ℕ} (hq : 1 ≤ q) (hp_le : p ≤ 2 * q - 2) {i j : Orbital q}
    (hsum : i.val + j.val = p + 1) :
    ((j.val : ℝ) - (i.val : ℝ)) ^ 2 * (q.choose i.val : ℝ) * (q.choose j.val : ℝ) =
      (q : ℝ) * ((2 * q - 2).choose p : ℝ) * (pairCoeff q p i j) ^ 2 := by
  have hsq := congrArg (· ^ 2) (pairCoeff_mul_sqrt hq hp_le hsum)
  simp only [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  have hmul : (pairCoeff q p i j) ^ 2 * ((2 * q - 2).choose p : ℝ) * (q : ℝ) =
      ((j.val : ℝ) - (i.val : ℝ)) ^ 2 * ((q.choose i.val : ℝ) * (q.choose j.val : ℝ)) := by
    calc
      (pairCoeff q p i j) ^ 2 * ((2 * q - 2).choose p : ℝ) * (q : ℝ) =
          ((j.val : ℝ) - (i.val : ℝ)) ^ 2 *
            ((q.choose i.val : ℝ) * (q.choose j.val : ℝ) / (q : ℝ)) * (q : ℝ) := by
          rw [hsq]
      _ = ((j.val : ℝ) - (i.val : ℝ)) ^ 2 *
            ((q.choose i.val : ℝ) * (q.choose j.val : ℝ) / (q : ℝ) * (q : ℝ)) := by ring
      _ = ((j.val : ℝ) - (i.val : ℝ)) ^ 2 *
            ((q.choose i.val : ℝ) * (q.choose j.val : ℝ)) := by
          rw [div_mul_cancel₀ _ hq_ne]
  calc
    ((j.val : ℝ) - (i.val : ℝ)) ^ 2 * (q.choose i.val : ℝ) * (q.choose j.val : ℝ) =
        ((j.val : ℝ) - (i.val : ℝ)) ^ 2 * ((q.choose i.val : ℝ) * (q.choose j.val : ℝ)) := by ring
    _ = (pairCoeff q p i j) ^ 2 * ((2 * q - 2).choose p : ℝ) * (q : ℝ) := hmul.symm
    _ = (q : ℝ) * ((2 * q - 2).choose p : ℝ) * (pairCoeff q p i j) ^ 2 := by ring

/-- The pair coefficients `pairCoeff q p i j` are normalized for `p < 2q - 1`. -/
private lemma sum_pairCoeff_sq {q p : ℕ} (hq : 1 ≤ q) (hp : p < 2 * q - 1) :
    (∑ i : Orbital q, ∑ j : Orbital q, if i < j then (pairCoeff q p i j) ^ 2 else 0) = 1 := by
  have hp_le : p ≤ 2 * q - 2 := by omega
  let F : Orbital q → Orbital q → ℝ := fun i j =>
    if i.val + j.val = p + 1 then
      ((j.val : ℝ) - (i.val : ℝ)) ^ 2 * (q.choose i.val : ℝ) * (q.choose j.val : ℝ)
    else 0
  have hF_diag : ∀ i : Orbital q, F i i = 0 := fun i => by simp [F]
  have hF_symm : ∀ i j : Orbital q, F j i = F i j := fun i j => by
    simp only [F, add_comm j.val i.val]; split_ifs <;> ring
  have hF_sum : ∑ i : Orbital q, ∑ j : Orbital q, F i j =
      2 * (q : ℝ) * ((2 * q - 2).choose p : ℝ) := by
    have hrange := sum_orbital_eq_range (q := q) (n := p + 1)
      (fun a b => ((b : ℝ) - (a : ℝ)) ^ 2 * (q.choose a : ℝ) * (q.choose b : ℝ))
      (fun a b ha => by simp [Nat.choose_eq_zero_of_lt ha])
      (fun a b hb => by simp [Nat.choose_eq_zero_of_lt hb])
    exact hrange.trans (sum_diff_sq_choose hq hp_le)
  have hF_lt : ∑ i : Orbital q, ∑ j : Orbital q, F i j =
      2 * (q : ℝ) * ((2 * q - 2).choose p : ℝ) *
        ∑ i : Orbital q, ∑ j : Orbital q, if i < j then (pairCoeff q p i j) ^ 2 else 0 := by
    rw [sum_sum_eq_sum_lt F hF_diag]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [hF_symm]
      by_cases hsum : i.val + j.val = p + 1
      · simp only [F, if_pos hsum]
        rw [pairCoeff_sq_term hq hp_le hsum]; ring
      · simp [F, pairCoeff, hsum]
    · rfl
  have hpos : (0 : ℝ) < 2 * (q : ℝ) * ((2 * q - 2).choose p : ℝ) := by
    have hc : 0 < (2 * q - 2).choose p := Nat.choose_pos hp_le
    positivity
  apply mul_left_cancel₀ hpos.ne'
  rw [mul_one, ← hF_lt, hF_sum]

/-- Lower bound `northNormSq q s p ≥ ((p + 3) / 2)^(-2s)` for `p < 2q - 1` and `s ≥ 0`. -/
private lemma northNormSq_ge {q p : ℕ} (hq : 1 ≤ q) (hp : p < 2 * q - 1) {s : ℝ} (hs : 0 ≤ s) :
    (((p : ℝ) + 3) / 2) ^ (-(2 * s)) ≤ northNormSq q s p := by
  set A : ℝ := ((p : ℝ) + 3) / 2
  have hA : 0 < A := by positivity
  have hterm : ∀ i j : Orbital q,
      (if i < j then A ^ (-(2 * s)) * (pairCoeff q p i j) ^ 2 else 0) ≤
        (if i < j then (pairCoeff q p i j) ^ 2 *
          ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-s) else 0) := by
    intro i j
    split_ifs with hij
    · by_cases hsum : i.val + j.val = p + 1
      · have hab : (1 + (i.val : ℝ)) * (1 + (j.val : ℝ)) ≤ A ^ 2 := by
          have hadd : (1 + (i.val : ℝ)) + (1 + (j.val : ℝ)) = 2 * A := by
            have hcast : (i.val : ℝ) + (j.val : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hsum
            simp only [A]; linarith
          nlinarith [sq_nonneg ((1 + (i.val : ℝ)) - (1 + (j.val : ℝ)))]
        have hrpow : A ^ (-(2 * s)) ≤ ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-s) := by
          have hA2 : A ^ (-(2 * s)) = (A ^ 2) ^ (-s) := by
            rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA.le]
            congr 1; push_cast; ring
          rw [hA2]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hab (by linarith)
        rw [mul_comm (A ^ (-(2 * s)))]
        exact mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
      · simp [pairCoeff, hsum]
    · exact le_rfl
  calc
    A ^ (-(2 * s)) = A ^ (-(2 * s)) *
        ∑ i : Orbital q, ∑ j : Orbital q, if i < j then (pairCoeff q p i j) ^ 2 else 0 := by
      rw [sum_pairCoeff_sq hq hp, mul_one]
    _ = ∑ i : Orbital q, ∑ j : Orbital q,
          if i < j then A ^ (-(2 * s)) * (pairCoeff q p i j) ^ 2 else 0 := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    _ ≤ northNormSq q s p := by
      unfold northNormSq
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j

/-- The Hamiltonian of the path is a sum of squares of the weighted rows, and each normalized row has at
least the weight `1/5`. -/
theorem pathHam_eq_sum {q : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ∃ κ : ℕ → ℝ,
    (∀ p < 2 * q - 1, 0 < northNormSq q s p ∧ 1 / (5 * northNormSq q s p) ≤ κ p) ∧
      pathHam q s = ∑ p ∈ Finset.range (2 * q - 1),
        (κ p : ℂ) • ((northRow q s p)ᴴ * northRow q s p) := by
  refine ⟨pathKappa q s, ?_, pathHam_eq_sum_kappa hq s⟩
  intro p hp
  set A : ℝ := ((p : ℝ) + 3) / 2
  have hA : 0 < A := by positivity
  have hN : A ^ (-(2 * s)) ≤ northNormSq q s p := northNormSq_ge hq hp hs.1
  have hN_pos : 0 < northNormSq q s p := lt_of_lt_of_le (Real.rpow_pos_of_pos hA _) hN
  have hinv : 1 / northNormSq q s p ≤ A ^ (2 * s) := by
    rw [div_le_iff₀ hN_pos]
    calc (1 : ℝ) = A ^ (2 * s) * A ^ (-(2 * s)) := by
          rw [← Real.rpow_add hA, add_neg_cancel, Real.rpow_zero]
      _ ≤ A ^ (2 * s) * northNormSq q s p :=
          mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hA.le _)
  have hK : 2 / 5 * A ^ (2 * s) ≤ pathKappa q s p := pathKappa_lower_bound hq hp hs
  have hApow_nn : 0 ≤ A ^ (2 * s) := Real.rpow_nonneg hA.le _
  have h15 : 1 / (5 * northNormSq q s p) = 1 / 5 * (1 / northNormSq q s p) := by field_simp
  exact ⟨hN_pos, by linarith⟩

/-! ## 5. Kernel intertwining with `pinDiag` -/

/-- Commuting `c_j c_i` past `pinDiag q s` multiplies by `((1 + i)(1 + j))^(s/2)`. -/
private lemma annihilate_mul_pinDiag (q : ℕ) (s : ℝ) (i j : Orbital q) :
    ((((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2)) : ℝ) : ℂ) •
      ((annihilate q j * annihilate q i) * pinDiag q s) =
        pinDiag q s * (annihilate q j * annihilate q i) := by
  ext S T
  simp only [pinDiag, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  rw [annihilate_mul_apply j i S T]
  split_ifs with h
  · rcases h with ⟨hiT, hjTi, rfl⟩
    have hprod : ∏ k ∈ T, (1 + (k.val : ℝ)) ^ (s / 2) =
        ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (s / 2) *
          ∏ k ∈ (T.erase i).erase j, (1 + (k.val : ℝ)) ^ (s / 2) := by
      rw [← Finset.mul_prod_erase T _ hiT, ← Finset.mul_prod_erase (T.erase i) _ hjTi,
        ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    have hcancel : ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2)) *
        ((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (s / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    have hmul : ((((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2)) : ℝ) : ℂ) *
        ((((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (s / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hcancel, Complex.ofReal_one]
    rw [hprod, Complex.ofReal_mul]
    calc
      ((((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2)) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ ((T.erase i).filter (fun k => k < j)).card *
            (-1 : ℂ) ^ (T.filter (fun k => k < i)).card *
              (((((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (s / 2) : ℝ) : ℂ) *
                ((∏ k ∈ (T.erase i).erase j, (1 + (k.val : ℝ)) ^ (s / 2) : ℝ) : ℂ))) =
        (((((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (-(s / 2)) : ℝ) : ℂ) *
          ((((1 + (i.val : ℝ)) * (1 + (j.val : ℝ))) ^ (s / 2) : ℝ) : ℂ)) *
            (((∏ k ∈ (T.erase i).erase j, (1 + (k.val : ℝ)) ^ (s / 2) : ℝ) : ℂ) *
              ((-1 : ℂ) ^ ((T.erase i).filter (fun k => k < j)).card *
                (-1 : ℂ) ^ (T.filter (fun k => k < i)).card)) := by ring
      _ = _ := by rw [hmul, one_mul]
  · simp

/-- `northRow q s p * pinDiag q s = pinDiag q s * pairAnnihilate q p`. -/
private lemma northRow_mul_pinDiag (q : ℕ) (s : ℝ) (p : ℕ) :
    northRow q s p * pinDiag q s = pinDiag q s * pairAnnihilate q p := by
  unfold northRow pairAnnihilate
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [Complex.ofReal_mul, ← smul_smul, smul_mul_assoc, smul_mul_assoc,
      annihilate_mul_pinDiag q s i j, ← mul_smul_comm]
  · simp

/-- `pinDiag q s` is injective on Fock vectors because its diagonal entries are strictly positive. -/
private lemma pinDiag_mulVec_eq_zero_iff (q : ℕ) (s : ℝ) (v : FockVec q) :
    pinDiag q s *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext S
    have hS : (pinDiag q s *ᵥ v) S = 0 := congrFun h S
    rw [pinDiag, Matrix.mulVec_diagonal] at hS
    have hpos : (0 : ℝ) < ∏ k ∈ S, (1 + (k.val : ℝ)) ^ (s / 2) :=
      Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (by positivity) _
    have hne : ((∏ k ∈ S, (1 + (k.val : ℝ)) ^ (s / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    exact (mul_eq_zero.mp hS).resolve_left hne
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- The real quadratic form of `Bᴴ * B` equals `sqNorm (B *ᵥ ψ)`. -/
private lemma qf_conjTranspose_mul {q : ℕ} (B : FockOp q) (ψ : FockVec q) :
    qf (Bᴴ * B) ψ = sqNorm (B *ᵥ ψ) := by
  have hstar : star ψ ᵥ* Bᴴ = star (B *ᵥ ψ) := by
    funext S
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold qf sqNorm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar]

/-- The real quadratic form distributes over finite sums of operators. -/
private lemma qf_sum {q : ℕ} {ι : Type*} (s : Finset ι) (M : ι → FockOp q) (ψ : FockVec q) :
    qf (∑ i ∈ s, M i) ψ = ∑ i ∈ s, qf (M i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qf]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qf_add, ih]

/-- A positively weighted sum of `A_iᴴ * A_i` annihilates `ψ` iff each `A_i` annihilates `ψ`. -/
private lemma sum_conjTranspose_mul_mulVec_eq_zero_iff {q : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (A : ι → FockOp q) (ψ : FockVec q) :
    (∑ i ∈ s, (w i : ℂ) • ((A i)ᴴ * A i)) *ᵥ ψ = 0 ↔ ∀ i ∈ s, A i *ᵥ ψ = 0 := by
  classical
  constructor
  · intro h
    have hqf : ∑ i ∈ s, w i * sqNorm (A i *ᵥ ψ) = 0 := by
      have h0 : qf (∑ i ∈ s, (w i : ℂ) • ((A i)ᴴ * A i)) ψ = 0 := by
        rw [qf, h]
        simp
      rw [qf_sum] at h0
      simp_rw [qf_smul, qf_conjTranspose_mul] at h0
      exact h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hw i hi).le (sqNorm_nonneg _)).mp hqf
    intro i hi
    have hsq0 : sqNorm (A i *ᵥ ψ) = 0 := (mul_eq_zero.mp (hall i hi)).resolve_left (hw i hi).ne'
    by_contra hne
    exact (sqNorm_pos hne).ne' hsq0
  · intro h
    have hsmul : ∀ (c : ℂ) (M : FockOp q) (v : FockVec q), (c • M) *ᵥ v = c • (M *ᵥ v) := fun c M v => by
      funext S
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.add_mulVec,
        ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
          (fun i hi => h i (Finset.mem_insert_of_mem hi)),
        add_zero, hsmul, ← Matrix.mulVec_mulVec,
        h a (Finset.mem_insert_self a s), Matrix.mulVec_zero, smul_zero]

/-- The kernel of the path is the image of the kernel of `H_q` under `T(s)`. -/
theorem pathHam_mulVec_pinDiag {q : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ψ : FockVec q) : pathHam q s *ᵥ (pinDiag q s *ᵥ ψ) = 0 ↔ hamiltonian q *ᵥ ψ = 0 := by
  obtain ⟨κ, hκ, hpath⟩ := pathHam_eq_sum hq hs
  have hκ_pos : ∀ p ∈ Finset.range (2 * q - 1), 0 < κ p := by
    intro p hp
    obtain ⟨hN, hle⟩ := hκ p (Finset.mem_range.mp hp)
    exact lt_of_lt_of_le (by positivity) hle
  rw [hpath, sum_conjTranspose_mul_mulVec_eq_zero_iff _ κ hκ_pos]
  have hham : hamiltonian q = ∑ p ∈ Finset.range (2 * q - 1),
      ((1 : ℝ) : ℂ) • ((pairAnnihilate q p)ᴴ * pairAnnihilate q p) := by
    simp [hamiltonian]
  rw [hham, sum_conjTranspose_mul_mulVec_eq_zero_iff _ (fun _ => (1 : ℝ)) (fun _ _ => zero_lt_one)]
  refine forall₂_congr fun p _ => ?_
  rw [Matrix.mulVec_mulVec, northRow_mul_pinDiag, ← Matrix.mulVec_mulVec,
    pinDiag_mulVec_eq_zero_iff]

end LaughlinFQHE.Sphere
