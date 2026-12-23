/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Plane.Compression
public import LaughlinFQHE.Plane.DiskNumber
public import LaughlinFQHE.Plane.FieldLocal
public import LaughlinFQHE.Plane.PathCoeffs

/-!
# The charge that the shift moves out of a disk

The compression of the particle number `N_{B_R}` along the shift is `N_{B_R}` minus an average over the circle
`|z| = R` of neutral elements of `A_LLL`, each localized around `z`. Every state with the density matrix `1/3` gives
the average the value `(1 - e^{-R²/2})/3`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract Sphere

/-- The difference of consecutive disk weights is the Poisson weight at `j + 1`. -/
private lemma diskWeight_sub_succ (R : ℝ) (j : ℕ) :
    diskWeight R j - diskWeight R (j + 1) =
      Real.exp (-(R ^ 2 / 2)) * (R ^ 2 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  simp only [diskWeight, Finset.sum_range_succ]
  ring

/-- The squared modulus of the coherent coefficient is the Poisson weight. -/
private lemma coherentCoeff_norm_sq (z : ℂ) (j : ℕ) :
    ‖coherentCoeff z j‖ ^ 2 = Real.exp (-(‖z‖ ^ 2 / 2)) * (‖z‖ ^ 2 / 2) ^ j / (j.factorial : ℝ) := by
  have hcast : Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) =
      ((Real.exp (-(‖z‖ ^ 2 / 4)) : ℝ) : ℂ) := by
    rw [show -((Complex.normSq z : ℝ) / 4 : ℂ) = ((-(‖z‖ ^ 2 / 4) : ℝ) : ℂ) by
      rw [Complex.normSq_eq_norm_sq]; push_cast; ring, ← Complex.ofReal_exp]
  have hexp : ‖Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ))‖ ^ 2 =
      Real.exp (-(‖z‖ ^ 2 / 2)) := by
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), sq, ← Real.exp_add]
    congr 1
    ring
  have hpow : ‖(z / (Real.sqrt 2 : ℂ)) ^ j‖ ^ 2 = (‖z‖ ^ 2 / 2) ^ j := by
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      ← pow_mul, mul_comm j 2, pow_mul, div_pow, Real.sq_sqrt zero_le_two]
  have hfac : ‖(Real.sqrt (j.factorial : ℝ) : ℂ)‖ ^ 2 = (j.factorial : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← RCLike.norm_conj (coherentCoeff z j), conj_coherentCoeff, expCoeff,
    norm_mul, norm_div, mul_pow, div_pow, hexp, hpow, hfac]
  ring

/-- Rotating `z` by an angle multiplies `conj (coherentCoeff z j)` by `e^{ijθ}`. -/
private lemma coherentCoeff_phase {R : ℝ} (_hR : 0 < R) (θ : ℝ) (j : ℕ) :
    conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) j) =
      Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) * conj (coherentCoeff (R : ℂ) j) := by
  have hnsq : Complex.normSq ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.normSq (R : ℂ) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpow : ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)) ^ j =
      Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) * ((R : ℂ) / (Real.sqrt 2 : ℂ)) ^ j := by
    rw [mul_div_right_comm, mul_pow, ← Complex.exp_nat_mul,
      mul_comm (((R : ℂ) / (Real.sqrt 2 : ℂ)) ^ j)]
    congr 2
    ring
  rw [conj_coherentCoeff, conj_coherentCoeff, expCoeff, expCoeff, hnsq, hpow]
  ring

/-- Shifting the orbital index multiplies `coherentCoeff` by `conj z / √(2 (j + 1))`. -/
private lemma coherentCoeff_succ (z : ℂ) (j : ℕ) :
    coherentCoeff z (j + 1) =
      (conj z / (Real.sqrt 2 : ℂ)) / (Real.sqrt (1 + (j : ℝ)) : ℂ) * coherentCoeff z j := by
  apply (starRingEnd ℂ).injective
  have hfac : Real.sqrt (((j + 1).factorial : ℕ) : ℝ) =
      Real.sqrt (1 + (j : ℝ)) * Real.sqrt (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 2
    push_cast
    ring
  rw [conj_coherentCoeff, map_mul, map_div₀, map_div₀, starRingEnd_self_apply,
    Complex.conj_ofReal, Complex.conj_ofReal, conj_coherentCoeff, expCoeff, expCoeff,
    pow_succ, hfac, Complex.ofReal_mul, div_mul_eq_div_div]
  ring

/-- The radial chart weight equals `1 + |z|² / 2`. -/
private lemma chartRho_eq (z : ℂ) : chartRho z = 1 + ‖z‖ ^ 2 / 2 := rfl

/-- Evaluating `pinVec` at `clamp 1` rescales `coherentCoeff` by `√ρ / √(1 + j)`. -/
private lemma pinVec_one_eq (z : ℂ) (j : ℕ) :
    pinVec (clamp 1) coherentCoeff z j =
      ((Real.sqrt (chartRho z) / Real.sqrt (1 + (j : ℝ)) : ℝ) : ℂ) * coherentCoeff z j := by
  have hclamp : clamp (1 : ℝ) = 1 := clamp_of_abs_le (by norm_num)
  have hρ : 0 < chartRho z := by linarith [one_le_chartRho z]
  have hj : 0 < 1 + (j : ℝ) := by positivity
  have hmult : pinMult 1 (chartRho z) j = Real.sqrt (chartRho z) / Real.sqrt (1 + (j : ℝ)) := by
    rw [pinMult, Real.rpow_neg (div_nonneg hj.le hρ.le), ← Real.sqrt_eq_rpow,
      Real.sqrt_div hj.le, inv_div]
  rw [hclamp, pinVec, hmult]

/-- Every Fock-Bargmann basis function lies in `H_LLL`. -/
private lemma isLLL_fock (j : ℕ) : IsLLL (fockBargmann j) :=
  isLLL_fockBargmann j

/-- The Fock-Bargmann orbitals are orthonormal. -/
private lemma braket_fock (k j : ℕ) :
    braket (fockBargmann k) (fockBargmann j) = if k = j then 1 else 0 :=
  braket_fockBargmann k j

/-- The squared norms of the shifted coherent coefficients sum to `1 - exp(-|z|²/2)`. -/
private lemma hasSum_norm_sq_coherentCoeff_succ (z : ℂ) :
    HasSum (fun j : ℕ => ‖coherentCoeff z (j + 1)‖ ^ 2) (1 - Real.exp (-(‖z‖ ^ 2 / 2))) := by
  by_cases hz : z = 0
  · subst hz
    have hzero : (fun j : ℕ => ‖coherentCoeff 0 (j + 1)‖ ^ 2) = fun _ => 0 := by
      ext j
      rw [coherentCoeff_norm_sq]
      simp
    rw [hzero]
    simpa using hasSum_zero
  · have hR : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hterm : ∀ j : ℕ, ‖coherentCoeff z (j + 1)‖ ^ 2 =
        diskWeight ‖z‖ j - diskWeight ‖z‖ (j + 1) := fun j => by
      rw [coherentCoeff_norm_sq, diskWeight_sub_succ]
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _)]
    simp_rw [hterm, Finset.sum_range_sub']
    have h0 : diskWeight ‖z‖ 0 = 1 - Real.exp (-(‖z‖ ^ 2 / 2)) := by
      simp [diskWeight]
    rw [h0]
    simpa using tendsto_const_nhds.sub (diskWeight_bounds hR).2.tendsto_atTop_zero

/-- Doubling the argument extracts a geometric factor `4^j` from the squared coherent coefficients. -/
private lemma four_pow_mul_coherentCoeff_norm_sq (z : ℂ) (j : ℕ) :
    (4 : ℝ) ^ j * ‖coherentCoeff z (j + 1)‖ ^ 2 =
      (Real.exp (3 * ‖z‖ ^ 2 / 2) / 4) * ‖coherentCoeff ((2 : ℂ) * z) (j + 1)‖ ^ 2 := by
  rw [coherentCoeff_norm_sq, coherentCoeff_norm_sq]
  have hnorm : ‖(2 : ℂ) * z‖ ^ 2 / 2 = 4 * (‖z‖ ^ 2 / 2) := by
    rw [norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  rw [hnorm, mul_pow, pow_succ (4 : ℝ) j]
  have hexp : Real.exp (3 * ‖z‖ ^ 2 / 2) * Real.exp (-(4 * (‖z‖ ^ 2 / 2))) =
      Real.exp (-(‖z‖ ^ 2 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (4 : ℝ) ^ j * (Real.exp (-(‖z‖ ^ 2 / 2)) * (‖z‖ ^ 2 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ))
      = (4 : ℝ) ^ j * ((Real.exp (3 * ‖z‖ ^ 2 / 2) * Real.exp (-(4 * (‖z‖ ^ 2 / 2)))) *
          (‖z‖ ^ 2 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by rw [hexp]
    _ = (Real.exp (3 * ‖z‖ ^ 2 / 2) / 4) * (Real.exp (-(4 * (‖z‖ ^ 2 / 2))) *
          ((4 : ℝ) ^ j * 4 * (‖z‖ ^ 2 / 2) ^ (j + 1)) / ((j + 1).factorial : ℝ)) := by ring

/-- The norms of the shifted coherent coefficients are summable. -/
private lemma summable_norm_coherentCoeff_succ (z : ℂ) :
    Summable fun j : ℕ => ‖coherentCoeff z (j + 1)‖ := by
  have h1 : Summable fun j : ℕ => (4 : ℝ) ^ j * ‖coherentCoeff z (j + 1)‖ ^ 2 := by
    simp_rw [four_pow_mul_coherentCoeff_norm_sq]
    exact (hasSum_norm_sq_coherentCoeff_succ ((2 : ℂ) * z)).summable.mul_left _
  have h2 : Summable fun j : ℕ => ((4 : ℝ)⁻¹) ^ j :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((h1.add h2).mul_left (1 / 2 : ℝ))
  have hprod : (2 : ℝ) ^ j * ((2 : ℝ)⁻¹) ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hsq : ((2 : ℝ) ^ j * ‖coherentCoeff z (j + 1)‖) ^ 2 =
      (4 : ℝ) ^ j * ‖coherentCoeff z (j + 1)‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  have hsq2 : (((2 : ℝ)⁻¹) ^ j) ^ 2 = ((4 : ℝ)⁻¹) ^ j := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  have ham : 2 * (((2 : ℝ) ^ j * ‖coherentCoeff z (j + 1)‖) * ((2 : ℝ)⁻¹) ^ j) ≤
      ((2 : ℝ) ^ j * ‖coherentCoeff z (j + 1)‖) ^ 2 + (((2 : ℝ)⁻¹) ^ j) ^ 2 := by
    nlinarith [sq_nonneg ((2 : ℝ) ^ j * ‖coherentCoeff z (j + 1)‖ - ((2 : ℝ)⁻¹) ^ j)]
  have hmul : ((2 : ℝ) ^ j * ‖coherentCoeff z (j + 1)‖) * ((2 : ℝ)⁻¹) ^ j =
      ‖coherentCoeff z (j + 1)‖ := by
    calc ((2 : ℝ) ^ j * ‖coherentCoeff z (j + 1)‖) * ((2 : ℝ)⁻¹) ^ j
        = ((2 : ℝ) ^ j * ((2 : ℝ)⁻¹) ^ j) * ‖coherentCoeff z (j + 1)‖ := by ring
      _ = ‖coherentCoeff z (j + 1)‖ := by rw [hprod, one_mul]
  linarith

/-- The integral of `e^{imθ}` over `[0, 2π]` is `2π` for `m = 0` and `0` otherwise. -/
private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [intervalIntegral.integral_const]
  · simp only [hm, ↓reduceIte]
    set c : ℂ := (m : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ)))
          (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 := h1.cexp.const_mul c⁻¹
      convert h2 using 1
      have hmul : c * (θ : ℂ) = (m : ℂ) * (θ : ℂ) * Complex.I := by simp only [c]; ring
      rw [hmul]
      field_simp [hc]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show c * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
        simp only [c]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- The rescaling factor `z / √(2ρ)` has norm at most one for every `z`. -/
private lemma norm_div_sqrt_two_chartRho_le_one (z : ℂ) :
    ‖z / (Real.sqrt (2 * chartRho z) : ℂ)‖ ≤ 1 := by
  have hρ : chartRho z = 1 + ‖z‖ ^ 2 / 2 := chartRho_eq z
  have hpos : 0 < Real.sqrt (2 * chartRho z) := Real.sqrt_pos.mpr (by linarith [one_le_chartRho z])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_one hpos,
    ← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Multiplying the conjugated phase at `j + 1` by the phase at `k + 1` gives `e^{i(k - j)θ}`. -/
private lemma phase_conj_mul_phase (θ : ℝ) (j k : ℕ) :
    conj (Complex.exp (((j + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
        Complex.exp (((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  push_cast
  ring

/-- The `L²` inner product of a `toLp` representative with an `Lp` element equals `braket`. -/
private lemma inner_toLp_lp_eq_braket {u : ℂ → ℂ} (hu : MemLp u 2 volume)
    (y : Lp ℂ 2 (volume : Measure ℂ)) :
    inner ℂ (hu.toLp u) y = braket u ⇑y := by
  rw [MeasureTheory.L2.inner_def, braket]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with w hwu
  rw [hwu, RCLike.inner_apply]
  ring

/-- The `L²` inner product of two `toLp` representatives equals `braket`. -/
private lemma inner_toLp_eq_braket {u v : ℂ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    inner ℂ (hu.toLp u) (hv.toLp v) = braket u v := by
  rw [inner_toLp_lp_eq_braket hu (hv.toLp v), braket, braket]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp] with w hwv
  rw [hwv]

/-- Each Fock-Bargmann orbital has `L²` norm one. -/
private lemma norm_toLp_fock (j : ℕ) :
    ‖(isLLL_fock j).2.toLp (fockBargmann j)‖ = 1 := by
  have hsq : ‖(isLLL_fock j).2.toLp (fockBargmann j)‖ ^ 2 = 1 := by
    have h1 := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
      ((isLLL_fock j).2.toLp (fockBargmann j))
    rw [inner_toLp_eq_braket, braket_fock, if_pos rfl] at h1
    simpa using h1
  nlinarith [norm_nonneg ((isLLL_fock j).2.toLp (fockBargmann j))]

/-- The `L²` vector `∑_j coherentCoeff z (j + 1) • ϕ_j`. -/
private noncomputable def shiftL2 (z : ℂ) : Lp ℂ 2 (volume : Measure ℂ) :=
  ∑' j : ℕ, coherentCoeff z (j + 1) • (isLLL_fock j).2.toLp (fockBargmann j)

/-- The `L²` series defining `shiftL2 z` is summable. -/
private lemma summable_shiftL2 (z : ℂ) :
    Summable fun j : ℕ => coherentCoeff z (j + 1) • (isLLL_fock j).2.toLp (fockBargmann j) := by
  refine Summable.of_norm ?_
  refine (summable_norm_coherentCoeff_succ z).congr fun j => ?_
  rw [norm_smul, norm_toLp_fock, mul_one]

/-- The Bergman projection of `shiftL2 z`, an element of `H_LLL` with shifted coherent coefficients. -/
private noncomputable def shiftFn (z : ℂ) : ℂ → ℂ :=
  bergProj ⇑(shiftL2 z)

/-- `shiftFn z` belongs to `H_LLL`. -/
private lemma isLLL_shiftFn (z : ℂ) : IsLLL (shiftFn z) :=
  isLLL_bergProj (Lp.memLp (shiftL2 z))

/-- The Fock-Bargmann coefficients of `shiftFn z` are `coherentCoeff z (j + 1)`. -/
private lemma braket_fock_shiftFn (z : ℂ) (k : ℕ) :
    braket (fockBargmann k) (shiftFn z) = coherentCoeff z (k + 1) := by
  rw [shiftFn, braket_bergProj (isLLL_fock k) (Lp.memLp (shiftL2 z)),
    ← inner_toLp_lp_eq_braket (isLLL_fock k).2 (shiftL2 z)]
  have hsum := (summable_shiftL2 z).hasSum.mapL
    (innerSL ℂ ((isLLL_fock k).2.toLp (fockBargmann k)))
  have hterm : ∀ j : ℕ,
      innerSL ℂ ((isLLL_fock k).2.toLp (fockBargmann k))
        (coherentCoeff z (j + 1) • (isLLL_fock j).2.toLp (fockBargmann j)) =
        if j = k then coherentCoeff z (k + 1) else 0 := fun j => by
    rw [innerSL_apply_apply, inner_smul_right, inner_toLp_eq_braket, braket_fock]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  have hsum' := hsum.congr_fun fun j => (hterm j).symm
  have hres := hsum'.unique (hasSum_ite_eq k (coherentCoeff z (k + 1)))
  rwa [innerSL_apply_apply] at hres

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- `n'_z = c*(ι* k_z) c(ι* k_z)`, where `ι* k_z = ∑_j ⟨ϕ_{j+1}, k_z⟩ ϕ_j`. -/
noncomputable def shiftNumber (η : ℝ → ℝ) (z : ℂ) : 𝔅 :=
  star (∑' j : ℕ, conj (coherentCoeff z (j + 1)) • F.field η (fockBargmann j)) *
    ∑' j : ℕ, conj (coherentCoeff z (j + 1)) • F.field η (fockBargmann j)

/-- The shifted coherent annihilation operator `C'(z) = ∑'_j conj(coherentCoeff z (j+1)) • c(ϕ_j)`. -/
private noncomputable def shiftField (η : ℝ → ℝ) (z : ℂ) : 𝔅 :=
  ∑' j : ℕ, conj (coherentCoeff z (j + 1)) • F.field η (fockBargmann j)

/-- `shiftNumber` is `C'(z)* C'(z)`. -/
private lemma shiftNumber_eq (z : ℂ) :
    F.shiftNumber η z = star (F.shiftField η z) * F.shiftField η z := rfl

/-- Each orbital field belongs to `A_LLL`. -/
private lemma field_fock_mem (_hη : IsCutoff η) (j : ℕ) :
    F.field η (fockBargmann j) ∈ F.lllAlgebra η := by
  have hsub : {A : 𝔅 | ∃ ψ, IsLLL ψ ∧ A = F.field η ψ} ⊆
      StarAlgebra.adjoin ℂ {A : 𝔅 | ∃ ψ, IsLLL ψ ∧ A = F.field η ψ} :=
    StarAlgebra.adjoin_le_iff.mp le_rfl
  exact subset_closure (hsub ⟨fockBargmann j, isLLL_fock j, rfl⟩)

/-- Each orbital field has norm at most one. -/
private lemma norm_field_fock_le (hη : IsCutoff η) (j : ℕ) :
    ‖F.field η (fockBargmann j)‖ ≤ 1 := by
  have h := F.norm_field hη (isLLL_fock j)
  rw [braket_fock, if_pos rfl, Complex.one_re] at h
  nlinarith [norm_nonneg (F.field η (fockBargmann j))]

/-- The series defining `C'(z)` is absolutely summable. -/
private lemma summable_norm_shiftField (hη : IsCutoff η) (z : ℂ) :
    Summable fun j : ℕ => ‖conj (coherentCoeff z (j + 1)) • F.field η (fockBargmann j)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (summable_norm_coherentCoeff_succ z)
  rw [norm_smul, RCLike.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_field_fock_le hη j)

/-- The series defining `C'(z)` is summable. -/
private lemma summable_shiftField (hη : IsCutoff η) (z : ℂ) :
    Summable fun j : ℕ => conj (coherentCoeff z (j + 1)) • F.field η (fockBargmann j) :=
  (F.summable_norm_shiftField hη z).of_norm

/-- The gauge action rotates `C'(z)` by `e^{-iθ}`. -/
private lemma gauge_shiftField (hη : IsCutoff η) (z : ℂ) (θ : ℝ) :
    F.gauge θ (F.shiftField η z) = Complex.exp (-(θ : ℂ) * Complex.I) • F.shiftField η z := by
  have hc : Continuous (F.gauge θ) := (StarAlgEquiv.isometry (F.gauge θ)).continuous
  have h := (F.summable_shiftField hη z).hasSum
  have h1 := h.map (F.gauge θ) hc
  have h2 := h.const_smul (Complex.exp (-(θ : ℂ) * Complex.I))
  refine h1.unique (h2.congr_fun fun j => ?_)
  rw [Function.comp_apply, map_smul, F.gauge_field hη (isLLL_fock j) θ, smul_comm]

/-- The gauge action fixes `n'_z`. -/
private lemma gauge_shiftNumber (hη : IsCutoff η) (z : ℂ) (θ : ℝ) :
    F.gauge θ (F.shiftNumber η z) = F.shiftNumber η z := by
  rw [F.shiftNumber_eq, map_mul, map_star, F.gauge_shiftField hη z θ, star_smul,
    smul_mul_smul_comm]
  have hexp : star (Complex.exp (-(θ : ℂ) * Complex.I)) *
      Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hzero : conj (-(θ : ℂ) * Complex.I) + -(θ : ℂ) * Complex.I = 0 := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hzero, Complex.exp_zero]
  rw [hexp, one_smul]

/-- `n'_z` is gauge invariant. -/
private lemma isNeutral_shiftNumber (hη : IsCutoff η) (z : ℂ) :
    F.IsNeutral (F.shiftNumber η z) :=
  F.gauge_shiftNumber hη z

/-- The shifted coherent field `C'(z)` equals the smeared field of `shiftFn z`. -/
private lemma shiftField_eq_field_shiftFn (hη : IsCutoff η) (z : ℂ) :
    F.shiftField η z = F.field η (shiftFn z) := by
  have hid : IsLLLOp id id 1 :=
    { lll := fun _ h => h
      lll' := fun _ h => h
      adj := fun _ _ _ _ => rfl
      nonneg := zero_le_one
      bound := fun _ _ => by simp
      bound' := fun _ _ => by simp }
  have hsum := F.hasSum_field_op hη hid (isLLL_shiftFn z)
  simp_rw [id_eq, braket_fock_shiftFn] at hsum
  exact hsum.tsum_eq

/-- The frame coefficient of `shiftFn z` on a slot `x` equals the finite shifted sum. -/
private lemma braket_shiftFn_atomFn (hη : IsCutoff η) (z : ℂ) (x : Slot) :
    braket (shiftFn z) (atomFn η x) =
      conj (∑ j ∈ Finset.range ((x.num + 2) ^ 2),
        conj (atomCoeff η x j) * coherentCoeff z (j + 1)) := by
  let uq : ℕ → ℂ → ℕ → ℂ := fun _ _ j => coherentCoeff z (j + 1)
  have h1 : Tendsto (fun q => northCoeff η q (uq q 0) 0 x) atTop
      (𝓝 (braket (shiftFn z) (atomFn η x))) :=
    tendsto_northCoeff hη (uq := uq) (z := 0) (isLLL_shiftFn z)
      (fun j => by rw [braket_fock_shiftFn]; exact tendsto_const_nhds) x
  have h2 : Tendsto (fun q => northCoeff η q (uq q 0) 0 x) atTop
      (𝓝 (planePin η (fun _ j => coherentCoeff z (j + 1)) 0 x)) :=
    tendsto_north_planePin hη (vq := uq) (v := fun _ j => coherentCoeff z (j + 1)) (z := 0)
      (fun _ => tendsto_const_nhds) x
  exact tendsto_nhds_unique h1 h2

/-- Expanding `C'(z)` in the slot modes gives the finite-sum coefficients over each slot. -/
private lemma shiftField_eq_tsum_slot (hη : IsCutoff η) (z : ℂ) :
    F.shiftField η z = ∑' x : Slot,
      conj (∑ j ∈ Finset.range ((x.num + 2) ^ 2),
        conj (atomCoeff η x j) * coherentCoeff z (j + 1)) • F.a x := by
  rw [F.shiftField_eq_field_shiftFn hη z, SlotFermions.field]
  exact tsum_congr fun x => by rw [braket_shiftFn_atomFn hη z x]

/-- The parity automorphism negates every orbital field. -/
private lemma parity_field_fock (hη : IsCutoff η) (j : ℕ) :
    F.parity (F.field η (fockBargmann j)) = -F.field η (fockBargmann j) := by
  change F.gauge Real.pi (F.field η (fockBargmann j)) = _
  rw [F.gauge_field hη (isLLL_fock j) Real.pi]
  have hexp : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp, neg_one_smul]

/-- `c(ϕ₀)` anticommutes with every shifted orbital field `c(ϕ_{j+1})`. -/
private lemma field_fock_anticomm (hη : IsCutoff η) (j : ℕ) :
    F.field η (fockBargmann 0) * F.field η (fockBargmann (j + 1)) =
      -(F.field η (fockBargmann (j + 1)) * F.field η (fockBargmann 0)) :=
  eq_neg_of_add_eq_zero_left (F.field_anti hη (isLLL_fock 0) (isLLL_fock (j + 1)))

/-- `c(ϕ₀)` anticommutes with every shifted creation operator `c*(ϕ_{j+1})`. -/
private lemma field_fock_car_offdiag (hη : IsCutoff η) (j : ℕ) :
    F.field η (fockBargmann 0) * star (F.field η (fockBargmann (j + 1))) =
      -(star (F.field η (fockBargmann (j + 1))) * F.field η (fockBargmann 0)) := by
  have h := F.field_car hη (isLLL_fock 0) (isLLL_fock (j + 1))
  rw [braket_fock, if_neg (Nat.zero_ne_add_one j), zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The vacuum functional kills any operator multiplied on the right by an orbital annihilation operator. -/
private lemma vac_mul_field_fock (hη : IsCutoff η) (A : 𝔅) (j : ℕ) :
    F.vac (A * F.field η (fockBargmann j)) = 0 :=
  F.vac_field hη (isLLL_fock j) A

/-- The shifted coherent field `C'(z)` belongs to `A_LLL`. -/
private lemma shiftField_mem_lllAlgebra (hη : IsCutoff η) (z : ℂ) :
    F.shiftField η z ∈ F.lllAlgebra η := by
  refine (F.isClosed_lllAlgebra η).mem_of_tendsto
    (F.summable_shiftField hη z).hasSum.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  exact sum_mem fun j _ => (F.lllAlgebra η).smul_mem (F.field_fock_mem hη j) _

/-- The shifted number density `n'_z` belongs to `A_LLL`. -/
private lemma shiftNumber_mem_lllAlgebra (hη : IsCutoff η) (z : ℂ) :
    F.shiftNumber η z ∈ F.lllAlgebra η := by
  have hmem := F.shiftField_mem_lllAlgebra hη z
  exact mul_mem (star_mem hmem) hmem

/-- Each slot coefficient of `C'(z)` is `z / √(2ρ)` times the `s = 1` pinning-path coefficient. -/
private lemma shiftField_coeff_eq_planePin (hη : IsCutoff η) (z : ℂ) (x : Slot) :
    conj (∑ j ∈ Finset.range ((x.num + 2) ^ 2),
        conj (atomCoeff η x j) * coherentCoeff z (j + 1)) =
      (z / (Real.sqrt (2 * chartRho z) : ℂ)) * (F.planePath hη).g.u 1 z x := by
  have hterm : ∀ j : ℕ, coherentCoeff z (j + 1) =
      (conj z / (Real.sqrt (2 * chartRho z) : ℂ)) * pinVec (clamp 1) coherentCoeff z j := fun j => by
    rw [coherentCoeff_succ, pinVec_one_eq]
    have hρ : 0 < chartRho z := by linarith [one_le_chartRho z]
    have hsqrt2ρ : Real.sqrt (2 * chartRho z) = Real.sqrt 2 * Real.sqrt (chartRho z) :=
      Real.sqrt_mul zero_le_two _
    have hρne : (Real.sqrt (chartRho z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hρ)
    have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hjne : (Real.sqrt (1 + (j : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [hsqrt2ρ, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hρne, h2ne, hjne]
  have hsum : ∑ j ∈ Finset.range ((x.num + 2) ^ 2),
      conj (atomCoeff η x j) * coherentCoeff z (j + 1) =
      (conj z / (Real.sqrt (2 * chartRho z) : ℂ)) *
        ∑ j ∈ Finset.range ((x.num + 2) ^ 2),
          conj (atomCoeff η x j) * pinVec (clamp 1) coherentCoeff z j := by
    simp_rw [hterm]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change conj _ = (z / (Real.sqrt (2 * chartRho z) : ℂ)) *
    planePin η (pinVec (clamp 1) coherentCoeff) z x
  unfold planePin
  rw [hsum, map_mul, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal]

include F in
/-- The slot coefficients of `C'(z)` satisfy the uniform decay bound of order `D + 4`. -/
private lemma shiftField_coeff_bound (hη : IsCutoff η) (D : ℕ) (z : ℂ) (x : Slot) :
    ‖conj (∑ j ∈ Finset.range ((x.num + 2) ^ 2),
        conj (atomCoeff η x j) * coherentCoeff z (j + 1))‖ ≤
      (pathBd hη (D + 4) + 1) * ((1 + ‖z - x.center‖) ^ (D + 4))⁻¹ := by
  rw [F.shiftField_coeff_eq_planePin hη z x, norm_mul]
  have hle : ‖(F.planePath hη).g.u 1 z x‖ ≤
      pathBd hη (D + 4) * ((1 + ‖z - x.center‖) ^ (D + 4))⁻¹ :=
    (F.planePath hη).g.le (D + 4) 1 z x
  calc ‖z / (Real.sqrt (2 * chartRho z) : ℂ)‖ * ‖(F.planePath hη).g.u 1 z x‖
      ≤ 1 * (pathBd hη (D + 4) * ((1 + ‖z - x.center‖) ^ (D + 4))⁻¹) :=
        mul_le_mul (norm_div_sqrt_two_chartRho_le_one z) hle (norm_nonneg _) zero_le_one
    _ ≤ (pathBd hη (D + 4) + 1) * ((1 + ‖z - x.center‖) ^ (D + 4))⁻¹ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- `n'_z` is a neutral element of `A_LLL`, localized around `z` to every order, uniformly in `|z| ≥ 1`. -/
theorem shiftNumber_local (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
    F.shiftNumber η z ∈ F.lllAlgebra η ∧ F.IsNeutral (F.shiftNumber η z) ∧
      (F.roof hη).LocBd z D C (F.shiftNumber η z) := by
  obtain ⟨c, hc_pos, hsmear⟩ := F.locBd_smear hη D
  set B : ℝ := pathBd hη (D + 4) + 1
  have hB : 0 < B := by linarith [pathBd_nonneg hη (D + 4)]
  refine ⟨3 * ((c * B) * (c * B)), by positivity, fun z _ => ?_⟩
  refine ⟨F.shiftNumber_mem_lllAlgebra hη z, F.isNeutral_shiftNumber hη z, ?_⟩
  have hloc : (F.roof hη).LocBd z D (c * B) (F.shiftField η z) := by
    rw [F.shiftField_eq_tsum_slot hη z]
    exact (hsmear z B _ hB (F.shiftField_coeff_bound hη D z)).2
  exact hloc.star.mul hloc

/-- The `⋆`-subalgebra of operators commuting with `c(ϕ₀)` up to parity, together with their adjoints. -/
private def parityTwistSubalgebra (η : ℝ → ℝ) : StarSubalgebra ℂ 𝔅 where
  carrier := {B : 𝔅 | F.field η (fockBargmann 0) * B = F.parity B * F.field η (fockBargmann 0) ∧
    F.field η (fockBargmann 0) * star B = F.parity (star B) * F.field η (fockBargmann 0)}
  mul_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · calc F.field η (fockBargmann 0) * (A * B)
          = (F.field η (fockBargmann 0) * A) * B := by rw [mul_assoc]
        _ = (F.parity A * F.field η (fockBargmann 0)) * B := by rw [hA.1]
        _ = F.parity A * (F.field η (fockBargmann 0) * B) := by rw [mul_assoc]
        _ = F.parity A * (F.parity B * F.field η (fockBargmann 0)) := by rw [hB.1]
        _ = F.parity (A * B) * F.field η (fockBargmann 0) := by rw [map_mul, mul_assoc]
    · calc F.field η (fockBargmann 0) * star (A * B)
          = (F.field η (fockBargmann 0) * star B) * star A := by rw [star_mul, mul_assoc]
        _ = (F.parity (star B) * F.field η (fockBargmann 0)) * star A := by rw [hB.2]
        _ = F.parity (star B) * (F.field η (fockBargmann 0) * star A) := by rw [mul_assoc]
        _ = F.parity (star B) * (F.parity (star A) * F.field η (fockBargmann 0)) := by rw [hA.2]
        _ = F.parity (star (A * B)) * F.field η (fockBargmann 0) := by
              rw [star_mul, map_mul, mul_assoc]
  add_mem' {A B} hA hB :=
    ⟨by rw [mul_add, hA.1, hB.1, map_add, add_mul],
     by rw [star_add, mul_add, hA.2, hB.2, map_add, add_mul]⟩
  algebraMap_mem' r :=
    ⟨by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, map_one,
          smul_mul_assoc, one_mul],
     by rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, mul_smul_comm, mul_one,
          map_smul, map_one, smul_mul_assoc, one_mul]⟩
  star_mem' {A} hA := ⟨hA.2, by simpa only [star_star] using hA.1⟩

/-- Elements of `A_LLL` whose shift image lies in the parity-twist subalgebra form a `⋆`-subalgebra. -/
private def twistPreimage (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) : StarSubalgebra ℂ 𝔅 where
  carrier := {B : 𝔅 | ∃ hB : B ∈ F.lllAlgebra η, (σ ⟨B, hB⟩ : 𝔅) ∈ F.parityTwistSubalgebra η}
  mul_mem' {A B} := fun ⟨hA, hA'⟩ ⟨hB, hB'⟩ =>
    ⟨mul_mem hA hB, by
      have heq : (σ ⟨A * B, mul_mem hA hB⟩ : 𝔅) = (σ ⟨A, hA⟩ : 𝔅) * (σ ⟨B, hB⟩ : 𝔅) := by
        change (σ (⟨A, hA⟩ * ⟨B, hB⟩) : 𝔅) = _
        rw [map_mul]
        rfl
      rw [heq]
      exact mul_mem hA' hB'⟩
  add_mem' {A B} := fun ⟨hA, hA'⟩ ⟨hB, hB'⟩ =>
    ⟨add_mem hA hB, by
      have heq : (σ ⟨A + B, add_mem hA hB⟩ : 𝔅) = (σ ⟨A, hA⟩ : 𝔅) + (σ ⟨B, hB⟩ : 𝔅) := by
        change (σ (⟨A, hA⟩ + ⟨B, hB⟩) : 𝔅) = _
        rw [map_add]
        rfl
      rw [heq]
      exact add_mem hA' hB'⟩
  algebraMap_mem' r :=
    ⟨algebraMap_mem (F.lllAlgebra η) r, by
      have heq : (σ ⟨algebraMap ℂ 𝔅 r, algebraMap_mem (F.lllAlgebra η) r⟩ : 𝔅) =
          algebraMap ℂ 𝔅 r := by
        change (σ (algebraMap ℂ (F.lllAlgebra η) r) : 𝔅) = _
        rw [AlgHomClass.commutes]
        rfl
      rw [heq]
      exact algebraMap_mem (F.parityTwistSubalgebra η) r⟩
  star_mem' {A} := fun ⟨hA, hA'⟩ =>
    ⟨star_mem hA, by
      have heq : (σ ⟨star A, star_mem hA⟩ : 𝔅) = star (σ ⟨A, hA⟩ : 𝔅) := by
        change (σ (star ⟨A, hA⟩) : 𝔅) = _
        rw [map_star]
        rfl
      rw [heq]
      exact star_mem hA'⟩

/-- Elements of `orbitalAlgebra` map under the shift into the parity-twist subalgebra. -/
private lemma shiftHom_orbital_mem_parityTwist (hη : IsCutoff η)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ)
    {W : F.lllAlgebra η} (hW : (W : 𝔅) ∈ F.orbitalAlgebra η) :
    (σ W : 𝔅) ∈ F.parityTwistSubalgebra η := by
  have hgen : {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} ⊆ F.twistPreimage σ := by
    rintro _ ⟨j, rfl⟩
    refine ⟨F.field_fock_mem hη j, ?_⟩
    have hmap : (σ ⟨F.field η (fockBargmann j), F.field_fock_mem hη j⟩ : 𝔅) =
        F.field η (fockBargmann (j + 1)) := hσ.map j _ rfl
    rw [hmap]
    refine ⟨?_, ?_⟩
    · rw [F.field_fock_anticomm hη j, F.parity_field_fock hη (j + 1), neg_mul]
    · rw [F.field_fock_car_offdiag hη j, map_star, F.parity_field_fock hη (j + 1), star_neg,
        neg_mul]
  obtain ⟨_, hW'⟩ := StarAlgebra.adjoin_le hgen hW
  exact hW'

/-- Approximating `Y` by an orbital polynomial bounds `|vac(Z c(ϕ₀) σ(Y))|` by `K ‖Y - W‖`. -/
private lemma vac_mul_field_zero_mul_shift_le (hη : IsCutoff η)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) (Z : 𝔅)
    (Y W : F.lllAlgebra η) (hW : (W : 𝔅) ∈ F.orbitalAlgebra η) :
    ‖F.vac (Z * F.field η (fockBargmann 0) * (σ Y : 𝔅))‖ ≤
      (‖(1 : 𝔅)‖ * Real.sqrt (F.vac (star (star (Z * F.field η (fockBargmann 0))) *
        star (Z * F.field η (fockBargmann 0)))).re) * ‖(Y : 𝔅) - (W : 𝔅)‖ := by
  have hzero : F.vac (Z * F.field η (fockBargmann 0) * (σ W : 𝔅)) = 0 := by
    have htwist := (F.shiftHom_orbital_mem_parityTwist hη hσ hW).1
    rw [mul_assoc, htwist, ← mul_assoc]
    exact F.vac_mul_field_fock hη (Z * F.parity (σ W : 𝔅)) 0
  have hdiff : F.vac (Z * F.field η (fockBargmann 0) * (σ Y : 𝔅)) =
      F.vac (star (star (Z * F.field η (fockBargmann 0))) * 1 * (σ (Y - W) : 𝔅)) := by
    rw [star_star, mul_one, map_sub]
    change F.vac (Z * F.field η (fockBargmann 0) * (σ Y : 𝔅)) =
      F.vac (Z * F.field η (fockBargmann 0) * ((σ Y : 𝔅) - (σ W : 𝔅)))
    rw [mul_sub, map_sub, hzero, sub_zero]
  have hvac_eq : F.vac (star (σ (Y - W) : 𝔅) * (σ (Y - W) : 𝔅)) =
      F.vac (star ((Y : 𝔅) - (W : 𝔅)) * ((Y : 𝔅) - (W : 𝔅))) := by
    have hmap : (σ (star (Y - W) * (Y - W)) : 𝔅) =
        star (σ (Y - W) : 𝔅) * (σ (Y - W) : 𝔅) := by
      rw [map_mul, map_star]
      rfl
    rw [← hmap, IsFieldHom.vac_map F hη hσ]
    rfl
  have hre : (F.vac (star ((Y : 𝔅) - (W : 𝔅)) * ((Y : 𝔅) - (W : 𝔅)))).re ≤
      ‖(Y : 𝔅) - (W : 𝔅)‖ ^ 2 := by
    calc (F.vac (star ((Y : 𝔅) - (W : 𝔅)) * ((Y : 𝔅) - (W : 𝔅)))).re
        ≤ ‖F.vac (star ((Y : 𝔅) - (W : 𝔅)) * ((Y : 𝔅) - (W : 𝔅)))‖ := Complex.re_le_norm _
      _ ≤ ‖star ((Y : 𝔅) - (W : 𝔅)) * ((Y : 𝔅) - (W : 𝔅))‖ :=
            norm_map_le_of_nonneg F.vac_one F.vac_nonneg _
      _ ≤ ‖star ((Y : 𝔅) - (W : 𝔅))‖ * ‖(Y : 𝔅) - (W : 𝔅)‖ := norm_mul_le _ _
      _ = ‖(Y : 𝔅) - (W : 𝔅)‖ ^ 2 := by rw [norm_star, sq]
  have hsqrt : Real.sqrt (F.vac (star (σ (Y - W) : 𝔅) * (σ (Y - W) : 𝔅))).re ≤
      ‖(Y : 𝔅) - (W : 𝔅)‖ := by
    rw [hvac_eq]
    exact (Real.sqrt_le_sqrt hre).trans_eq (Real.sqrt_sq (norm_nonneg _))
  rw [hdiff]
  exact (F.norm_vac_le 1 (star (Z * F.field η (fockBargmann 0))) (σ (Y - W) : 𝔅)).trans
    (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- Any operator `Z c(ϕ₀) σ(Y)` has zero vacuum expectation. -/
private lemma vac_mul_field_zero_mul_shift (hη : IsCutoff η)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) (Z : 𝔅) (Y : F.lllAlgebra η) :
    F.vac (Z * F.field η (fockBargmann 0) * (σ Y : 𝔅)) = 0 := by
  set K : ℝ := ‖(1 : 𝔅)‖ * Real.sqrt (F.vac (star (star (Z * F.field η (fockBargmann 0))) *
    star (Z * F.field η (fockBargmann 0)))).re
  have hK : 0 ≤ K := by positivity
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have hmem : Y ∈ closure {X : F.lllAlgebra η | (X : 𝔅) ∈ F.orbitalAlgebra η} := by
    rw [(F.dense_orbitalAlgebra hη).closure_eq]
    trivial
  obtain ⟨W, hW, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / (K + 1)) (by positivity)
  rw [Subtype.dist_eq, dist_eq_norm] at hdist
  have hbd := F.vac_mul_field_zero_mul_shift_le hη hσ Z Y W hW
  have hle : K * ‖(Y : 𝔅) - (W : 𝔅)‖ ≤ K * (ε / (K + 1)) :=
    mul_le_mul_of_nonneg_left hdist.le hK
  have hlt : K * (ε / (K + 1)) ≤ ε := by
    have hK1 : 0 < K + 1 := by linarith
    have h1 : K / (K + 1) ≤ 1 := (div_le_one hK1).mpr (by linarith)
    calc K * (ε / (K + 1)) = (K / (K + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 hε.le
      _ = ε := one_mul ε
  exact hbd.trans (hle.trans hlt)

/-- The shifted disk-weight series `∑_j χ̂_R(j+1) n_j` is summable. -/
private lemma summable_diskWeight_succ_mode (hη : IsCutoff η) {R : ℝ} (hR : 0 < R) :
    Summable fun j : ℕ => (diskWeight R (j + 1) : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((diskWeight_bounds hR).2.comp_injective Nat.succ_injective)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ((diskWeight_bounds hR).1 (j + 1)).1]
  have hmode : ‖star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)‖ ≤ 1 := by
    calc ‖star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)‖
        ≤ ‖star (F.field η (fockBargmann j))‖ * ‖F.field η (fockBargmann j)‖ := norm_mul_le _ _
      _ = ‖F.field η (fockBargmann j)‖ * ‖F.field η (fockBargmann j)‖ := by rw [norm_star]
      _ ≤ 1 * 1 := mul_le_mul (F.norm_field_fock_le hη j) (F.norm_field_fock_le hη j)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact mul_le_of_le_one_right ((diskWeight_bounds hR).1 (j + 1)).1 hmode

/-- The shifted disk-weight sum `∑_j χ̂_R(j+1) n_j` belongs to `A_LLL`. -/
private lemma compression_diskNumber_target_mem (hη : IsCutoff η) {R : ℝ} (hR : 0 < R) :
    (∑' j : ℕ, (diskWeight R (j + 1) : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) ∈ F.lllAlgebra η := by
  refine (F.isClosed_lllAlgebra η).mem_of_tendsto
    (F.summable_diskWeight_succ_mode hη hR).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => sum_mem fun j _ => ?_)
  have hj := F.field_fock_mem hη j
  have hnj : star (F.field η (fockBargmann j)) * F.field η (fockBargmann j) ∈ F.lllAlgebra η :=
    mul_mem (star_mem hj) hj
  exact (F.lllAlgebra η).smul_mem hnj _

/-- The vacuum matrix element of `n_j` equals the shifted matrix element of `n_{j+1}`. -/
private lemma vac_shift_mode_eq (hη : IsCutoff η)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ)
    (X Y : F.lllAlgebra η) (j : ℕ) :
    F.vac (star (X : 𝔅) * (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) *
        (Y : 𝔅)) =
      F.vac (star (σ X : 𝔅) * (star (F.field η (fockBargmann (j + 1))) *
        F.field η (fockBargmann (j + 1))) * (σ Y : 𝔅)) := by
  let cj : F.lllAlgebra η := ⟨F.field η (fockBargmann j), F.field_fock_mem hη j⟩
  have hmap : (σ (star X * (star cj * cj) * Y) : 𝔅) =
      star (σ X : 𝔅) * (star (F.field η (fockBargmann (j + 1))) *
        F.field η (fockBargmann (j + 1))) * (σ Y : 𝔅) := by
    simp only [map_mul, map_star]
    change star (σ X : 𝔅) * (star (σ cj : 𝔅) * (σ cj : 𝔅)) * (σ Y : 𝔅) = _
    rw [hσ.map j cj rfl]
  change F.vac ((star X * (star cj * cj) * Y : F.lllAlgebra η) : 𝔅) = _
  rw [← hmap, IsFieldHom.vac_map F hη hσ]

/-- The compression of `N_{B_R}` along the shift equals `∑_j χ̂_R(j+1) c*(ϕ_j) c(ϕ_j)`. -/
private lemma compression_diskNumber_hasSum (hη : IsCutoff η)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {R : ℝ} (hR : 0 < R)
    {O : F.lllAlgebra η} (hO : F.IsCompression η σ (F.diskNumber η R) O) :
    HasSum (fun j : ℕ => (diskWeight R (j + 1) : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) (O : 𝔅) := by
  have hsum := (F.summable_diskWeight_succ_mode hη hR).hasSum
  let O' : F.lllAlgebra η := ⟨_, F.compression_diskNumber_target_mem hη hR⟩
  have hcomp : F.IsCompression η σ (F.diskNumber η R) O' := fun X Y => by
    let Φ : 𝔅 →L[ℂ] ℂ :=
      F.vac.comp (ContinuousLinearMap.mulLeftRight ℂ 𝔅 (star (σ X : 𝔅)) (σ Y : 𝔅))
    let Ψ : 𝔅 →L[ℂ] ℂ :=
      F.vac.comp (ContinuousLinearMap.mulLeftRight ℂ 𝔅 (star (X : 𝔅)) (Y : 𝔅))
    have hRHS := (F.hasSum_diskNumber hη hR).1.mapL Φ
    have h0 : Φ ((diskWeight R 0 : ℂ) •
        (star (F.field η (fockBargmann 0)) * F.field η (fockBargmann 0))) = 0 := by
      rw [map_smul]
      change (diskWeight R 0 : ℂ) • F.vac (star (σ X : 𝔅) *
        (star (F.field η (fockBargmann 0)) * F.field η (fockBargmann 0)) * (σ Y : 𝔅)) = 0
      rw [← mul_assoc (star (σ X : 𝔅)), F.vac_mul_field_zero_mul_shift hη hσ, smul_zero]
    have hRHS' : HasSum (fun j : ℕ => Φ ((diskWeight R (j + 1) : ℂ) •
        (star (F.field η (fockBargmann (j + 1))) * F.field η (fockBargmann (j + 1)))))
        (Φ (F.diskNumber η R)) := by
      have hshift := (hasSum_nat_add_iff' 1).mpr hRHS
      rw [Finset.sum_range_one] at hshift
      change HasSum _ (Φ (F.diskNumber η R) - Φ _) at hshift
      rw [h0, sub_zero] at hshift
      exact hshift
    have heq : ∀ j : ℕ, Φ ((diskWeight R (j + 1) : ℂ) •
        (star (F.field η (fockBargmann (j + 1))) * F.field η (fockBargmann (j + 1)))) =
        Ψ ((diskWeight R (j + 1) : ℂ) •
        (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) := fun j => by
      rw [map_smul, map_smul]
      congr 1
      exact (F.vac_shift_mode_eq hη hσ X Y j).symm
    exact ((hsum.mapL Ψ).congr_fun heq).unique hRHS'
  have hOO' : O = O' := IsCompression.unique F hη hO hcomp
  rwa [hOO']

/-- Each summand of `C'(R e^{iθ})` has norm bounded by `|coherentCoeff R (j + 1)|`, uniformly in `θ`. -/
private lemma norm_shiftTerm_circle_le (hη : IsCutoff η) {R : ℝ} (hR : 0 < R) (θ : ℝ) (j : ℕ) :
    ‖conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
        F.field η (fockBargmann j)‖ ≤ ‖coherentCoeff (R : ℂ) (j + 1)‖ := by
  rw [coherentCoeff_phase hR θ (j + 1), norm_smul, norm_mul, RCLike.norm_conj]
  have hexp : ‖Complex.exp (((j + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    have hmul : ((j + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
        ((((j + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_field_fock_le hη j)

/-- The shifted coherent field is continuous along any circle `|z| = R > 0`. -/
private lemma continuous_shiftField_circle (hη : IsCutoff η) {R : ℝ} (hR : 0 < R) :
    Continuous fun θ : ℝ => F.shiftField η ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  unfold shiftField
  refine continuous_tsum (fun j => ?_) (summable_norm_coherentCoeff_succ (R : ℂ))
    (fun j θ => F.norm_shiftTerm_circle_le hη hR θ j)
  simp_rw [coherentCoeff_phase hR _ (j + 1)]
  refine ((Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
      continuous_const).smul continuous_const

/-- Expanding the squared norm of a finite partial sum of `C'(R e^{iθ})`. -/
private lemma partialShiftNumber_eq {R : ℝ} (hR : 0 < R) (n : ℕ) (θ : ℝ) :
    star (∑ j ∈ Finset.range n,
        conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
          F.field η (fockBargmann j)) *
      (∑ j ∈ Finset.range n,
        conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
          F.field η (fockBargmann j)) =
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      ((coherentCoeff (R : ℂ) (j + 1) * conj (coherentCoeff (R : ℂ) (k + 1))) *
        Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) •
          (star (F.field η (fockBargmann j)) * F.field η (fockBargmann k)) := by
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_smul, Complex.star_def, smul_mul_smul_comm]
  congr 1
  rw [coherentCoeff_phase hR θ (j + 1), coherentCoeff_phase hR θ (k + 1), map_mul,
    starRingEnd_self_apply]
  calc (conj (Complex.exp (((j + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
          coherentCoeff (R : ℂ) (j + 1)) *
        (Complex.exp (((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          conj (coherentCoeff (R : ℂ) (k + 1)))
      = (coherentCoeff (R : ℂ) (j + 1) * conj (coherentCoeff (R : ℂ) (k + 1))) *
        (conj (Complex.exp (((j + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp (((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) := by ring
    _ = _ := by rw [phase_conj_mul_phase]

/-- Integrating one off-diagonal or diagonal mode term around the circle `[0, 2π]`. -/
private lemma integral_partialShiftNumber_term (R : ℝ) (j k : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((coherentCoeff (R : ℂ) (j + 1) * conj (coherentCoeff (R : ℂ) (k + 1))) *
        Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) •
          (star (F.field η (fockBargmann j)) * F.field η (fockBargmann k))) =
    if k = j then ((2 * Real.pi : ℝ) : ℂ) •
      (((‖coherentCoeff (R : ℂ) (j + 1)‖ ^ 2 : ℝ) : ℂ) •
        (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) else 0 := by
  let L : ℂ →L[ℝ] 𝔅 :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann k))).restrictScalars ℝ
  have hint_c : IntervalIntegrable
      (fun θ : ℝ => (coherentCoeff (R : ℂ) (j + 1) * conj (coherentCoeff (R : ℂ) (k + 1))) *
        Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  refine (L.intervalIntegral_comp_comm hint_c).trans ?_
  change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (coherentCoeff (R : ℂ) (j + 1) * conj (coherentCoeff (R : ℂ) (k + 1))) *
        Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann k)) = _
  rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I ((k : ℤ) - (j : ℤ))]
  by_cases hkj : k = j
  · subst hkj
    simp only [sub_self, ↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq, smul_smul]
    congr 1
    ring
  · have hne : (k : ℤ) - (j : ℤ) ≠ 0 := by omega
    simp only [hne, hkj, ↓reduceIte, mul_zero, zero_smul]

/-- The finite partial sum of `C'(R e^{iθ})* C'(R e^{iθ})` integrates to `2π` times the diagonal sum. -/
private lemma integral_partialShiftNumber {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      star (∑ j ∈ Finset.range n,
          conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
            F.field η (fockBargmann j)) *
        (∑ j ∈ Finset.range n,
          conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
            F.field η (fockBargmann j)) =
      ((2 * Real.pi : ℝ) : ℂ) • ∑ j ∈ Finset.range n,
        ((‖coherentCoeff (R : ℂ) (j + 1)‖ ^ 2 : ℝ) : ℂ) •
          (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := by
  simp_rw [F.partialShiftNumber_eq hR n]
  have hcont_term : ∀ j k : ℕ, Continuous fun θ : ℝ =>
      ((coherentCoeff (R : ℂ) (j + 1) * conj (coherentCoeff (R : ℂ) (k + 1))) *
        Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) •
          (star (F.field η (fockBargmann j)) * F.field η (fockBargmann k)) := fun j k =>
    (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).smul continuous_const
  rw [intervalIntegral.integral_finset_sum fun j _ =>
    (continuous_finset_sum _ fun k _ => hcont_term j k).intervalIntegrable _ _]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [intervalIntegral.integral_finset_sum fun k _ => (hcont_term j k).intervalIntegrable _ _]
  simp_rw [F.integral_partialShiftNumber_term R j]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, hj, ↓reduceIte]

/-- The circle integrals of the partial shifted number densities converge to that of `n'_{R e^{iθ}}`. -/
private lemma tendsto_circle_integral_shiftNumber (hη : IsCutoff η) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        star (∑ j ∈ Finset.range n,
            conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
              F.field η (fockBargmann j)) *
          (∑ j ∈ Finset.range n,
            conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
              F.field η (fockBargmann j)))
      atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        F.shiftNumber η ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
  let S : ℕ → ℝ → 𝔅 := fun n θ => ∑ j ∈ Finset.range n,
    conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
      F.field η (fockBargmann j)
  let M : ℝ := ∑' j : ℕ, ‖coherentCoeff (R : ℂ) (j + 1)‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hSn_cont : ∀ n, Continuous (fun θ : ℝ => star (S n θ) * S n θ) := fun n => by
    have hc : Continuous (S n) := continuous_finset_sum _ fun j _ => by
      simp_rw [coherentCoeff_phase hR _ (j + 1)]
      exact ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
          continuous_const).smul continuous_const
    exact hc.star.mul hc
  have hSn_bd : ∀ n θ, ‖star (S n θ) * S n θ‖ ≤ M * M := fun n θ => by
    have hS : ‖S n θ‖ ≤ M := (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun j _ => F.norm_shiftTerm_circle_le hη hR θ j).trans
        ((summable_norm_coherentCoeff_succ (R : ℂ)).sum_le_tsum _ fun _ _ => norm_nonneg _)
    exact (norm_mul_le _ _).trans <| by rw [norm_star]; exact mul_le_mul hS hS (norm_nonneg _) hM
  have hlim_pt : ∀ θ : ℝ, Tendsto (fun n => star (S n θ) * S n θ) atTop
      (𝓝 (F.shiftNumber η ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := fun θ =>
    let hS := (F.summable_shiftField hη
      ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).hasSum.tendsto_sum_nat
    hS.star.mul hS
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M * M)
    (Eventually.of_forall fun n => (hSn_cont n).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun θ _ => hSn_bd n θ)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ => hlim_pt θ)

/-- The circle average of `n'_{R e^{iθ}}` equals `∑_j |coherentCoeff R (j + 1)|² n_j`. -/
private lemma hasSum_circle_integral_shiftNumber (hη : IsCutoff η) {R : ℝ} (hR : 0 < R) :
    HasSum (fun j : ℕ => ((‖coherentCoeff (R : ℂ) (j + 1)‖ ^ 2 : ℝ) : ℂ) •
        (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)))
      (((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F.shiftNumber η ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  have havg_lim := (F.tendsto_circle_integral_shiftNumber hη hR).const_smul ((2 * Real.pi)⁻¹ : ℝ)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpartial : ∀ n : ℕ, ((2 * Real.pi)⁻¹ : ℝ) •
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        star (∑ j ∈ Finset.range n,
            conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
              F.field η (fockBargmann j)) *
          (∑ j ∈ Finset.range n,
            conj (coherentCoeff ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (j + 1)) •
              F.field η (fockBargmann j))) =
      ∑ j ∈ Finset.range n, ((‖coherentCoeff (R : ℂ) (j + 1)‖ ^ 2 : ℝ) : ℂ) •
        (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := fun n => by
    rw [F.integral_partialShiftNumber hR n, ← smul_assoc, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpi, Complex.ofReal_one, one_smul]
  simp_rw [hpartial] at havg_lim
  have hsumm : Summable fun j : ℕ => ((‖coherentCoeff (R : ℂ) (j + 1)‖ ^ 2 : ℝ) : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      (hasSum_norm_sq_coherentCoeff_succ (R : ℂ)).summable
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hmode : ‖star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)‖ ≤ 1 := by
      calc ‖star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)‖
          ≤ ‖star (F.field η (fockBargmann j))‖ * ‖F.field η (fockBargmann j)‖ := norm_mul_le _ _
        _ = ‖F.field η (fockBargmann j)‖ * ‖F.field η (fockBargmann j)‖ := by rw [norm_star]
        _ ≤ 1 * 1 := mul_le_mul (F.norm_field_fock_le hη j) (F.norm_field_fock_le hη j)
              (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_right (sq_nonneg _) hmode
  have heq := tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat havg_lim
  rw [← heq]
  exact hsumm.hasSum

include hη in
/-- **The compression of `N_{B_R}` along the shift.** -/
theorem compression_diskNumber {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {R : ℝ} (hR : 0 < R) {O : F.lllAlgebra η}
    (hO : F.IsCompression η σ (F.diskNumber η R) O) :
    Continuous (fun θ : ℝ => F.shiftNumber η (R * Complex.exp (θ * Complex.I))) ∧
    (O : 𝔅) = F.diskNumber η R - ((2 * Real.pi)⁻¹ : ℝ) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F.shiftNumber η (R * Complex.exp (θ * Complex.I)) := by
  refine ⟨?_, ?_⟩
  · have hc := F.continuous_shiftField_circle hη hR
    exact hc.star.mul hc
  · have h1 := (F.hasSum_diskNumber hη hR).1
    have h2 := F.compression_diskNumber_hasSum hη hσ hR hO
    have h3 := h1.sub h2
    have h4 := F.hasSum_circle_integral_shiftNumber hη hR
    have hterm : ∀ j : ℕ,
        (diskWeight R j : ℂ) • (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) -
          (diskWeight R (j + 1) : ℂ) •
            (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) =
        ((‖coherentCoeff (R : ℂ) (j + 1)‖ ^ 2 : ℝ) : ℂ) •
          (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)) := fun j => by
      rw [← sub_smul, ← Complex.ofReal_sub, diskWeight_sub_succ, coherentCoeff_norm_sq,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
    simp_rw [hterm] at h3
    have hsub := h3.unique h4
    exact eq_sub_of_add_eq (by rw [← hsub, add_comm, sub_add_cancel])

/-- Evaluating a `1/3`-density state on the finite partial sum of `n'_z`. -/
private lemma map_partialShiftNumber (hη : IsCutoff η) {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hω : ∀ f g : ℂ → ℂ, IsLLL f → IsLLL g → ∀ X : F.lllAlgebra η,
      (X : 𝔅) = star (F.field η f) * F.field η g → ω X = 1 / 3 * braket g f)
    (z : ℂ) (n : ℕ) :
    let c : ℕ → F.lllAlgebra η := fun j => ⟨F.field η (fockBargmann j), F.field_fock_mem hη j⟩
    let S : F.lllAlgebra η := ∑ j ∈ Finset.range n, conj (coherentCoeff z (j + 1)) • c j
    ω (star S * S) = (1 / 3 : ℂ) * ∑ j ∈ Finset.range n, ((‖coherentCoeff z (j + 1)‖ ^ 2 : ℝ) : ℂ) := by
  intro c S
  have hexpand : star S * S = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (coherentCoeff z (j + 1) * conj (coherentCoeff z (k + 1))) • (star (c j) * c k) := by
    change star (∑ j ∈ Finset.range n, conj (coherentCoeff z (j + 1)) • c j) *
      (∑ k ∈ Finset.range n, conj (coherentCoeff z (k + 1)) • c k) = _
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_smul, Complex.star_def, starRingEnd_self_apply, smul_mul_smul_comm]
  rw [hexpand, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_sum]
  have hterm : ∀ k : ℕ, ω ((coherentCoeff z (j + 1) * conj (coherentCoeff z (k + 1))) •
      (star (c j) * c k)) =
      if k = j then (1 / 3 : ℂ) * ((‖coherentCoeff z (j + 1)‖ ^ 2 : ℝ) : ℂ) else 0 := fun k => by
    rw [map_smul, smul_eq_mul,
      hω (fockBargmann j) (fockBargmann k) (isLLL_fock j) (isLLL_fock k) (star (c j) * c k) rfl,
      braket_fock]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      ring
    · simp only [hkj, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, hj, ↓reduceIte]

include hη in
/-- The value of `n'_z` in a state with the density matrix `1/3`. -/
theorem shiftNumber_value {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hω : ∀ f g : ℂ → ℂ, IsLLL f → IsLLL g → ∀ X : F.lllAlgebra η,
      (X : 𝔅) = star (F.field η f) * F.field η g → ω X = 1 / 3 * braket g f)
    (z : ℂ) (X : F.lllAlgebra η) (hX : (X : 𝔅) = F.shiftNumber η z) :
    ω X = ((1 / 3 * (1 - Real.exp (-(‖z‖ ^ 2 / 2))) : ℝ) : ℂ) := by
  let c : ℕ → F.lllAlgebra η := fun j => ⟨F.field η (fockBargmann j), F.field_fock_mem hη j⟩
  let S : ℕ → F.lllAlgebra η := fun n =>
    ∑ j ∈ Finset.range n, conj (coherentCoeff z (j + 1)) • c j
  have hS_lim : Tendsto (fun n => star (S n) * S n) atTop (𝓝 X) := by
    rw [tendsto_subtype_rng]
    have hcoe : ∀ n, ((S n : F.lllAlgebra η) : 𝔅) =
        ∑ j ∈ Finset.range n, conj (coherentCoeff z (j + 1)) • F.field η (fockBargmann j) := fun n => by
      simp [S, c]
    have hfield : Tendsto (fun n => ((S n : F.lllAlgebra η) : 𝔅)) atTop (𝓝 (F.shiftField η z)) := by
      simp_rw [hcoe]
      exact (F.summable_shiftField hη z).hasSum.tendsto_sum_nat
    have hmul := hfield.star.mul hfield
    rw [← F.shiftNumber_eq z, ← hX] at hmul
    exact hmul
  have hlim1 : Tendsto (fun n => ω (star (S n) * S n)) atTop (𝓝 (ω X)) :=
    ω.continuous.continuousAt.tendsto.comp hS_lim
  have hlim2 : Tendsto (fun n => ω (star (S n) * S n)) atTop
      (𝓝 ((1 / 3 * (1 - Real.exp (-(‖z‖ ^ 2 / 2))) : ℝ) : ℂ)) := by
    have hreal : Tendsto (fun n => (1 / 3 : ℝ) * ∑ j ∈ Finset.range n, ‖coherentCoeff z (j + 1)‖ ^ 2)
        atTop (𝓝 (1 / 3 * (1 - Real.exp (-(‖z‖ ^ 2 / 2))))) :=
      (hasSum_norm_sq_coherentCoeff_succ z).tendsto_sum_nat.const_mul (1 / 3 : ℝ)
    have hcomplex : Tendsto
        (fun n => (((1 / 3 : ℝ) * ∑ j ∈ Finset.range n, ‖coherentCoeff z (j + 1)‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 ((1 / 3 * (1 - Real.exp (-(‖z‖ ^ 2 / 2))) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    refine hcomplex.congr fun n => ?_
    have hval : ω (star (S n) * S n) =
        (1 / 3 : ℂ) * ∑ j ∈ Finset.range n, ((‖coherentCoeff z (j + 1)‖ ^ 2 : ℝ) : ℂ) :=
      F.map_partialShiftNumber hη hω z n
    rw [hval, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_sum]
  exact tendsto_nhds_unique hlim1 hlim2

end SlotFermions

end LaughlinFQHE.Plane
