/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.ShiftDilation
public import LaughlinFQHE.Plane.Conc
public import LaughlinFQHE.Plane.Bergman

/-!
# The shift of the orbitals near a point is a translation

Near `x` the adjoint of the shift `ϕ_j ↦ ϕ_{j+1}` agrees with a phase times the magnetic translation by
`-x/|x|²`, up to `O((1+r)²/|x|²)` on the atoms at distance at most `r` from `x`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- The complex norm squared equals the square of the norm. -/
private lemma normSq_eq_sq_norm (z : ℂ) : Complex.normSq z = ‖z‖ ^ 2 := by
  have h := congrArg norm (Complex.mul_conj z)
  rw [norm_mul, RCLike.norm_conj, ← sq, Complex.norm_real,
    Real.norm_of_nonneg (Complex.normSq_nonneg z)] at h
  exact h.symm

/-- Multiplying a complex number by its conjugate gives its squared norm. -/
private lemma conj_mul_self_eq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, normSq_eq_sq_norm]

/-- The unit phase `x / ‖x‖` has modulus one for every nonzero `x`. -/
private lemma norm_phase_eq_one {x : ℂ} (hx : x ≠ 0) : ‖x / (‖x‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
    div_self (norm_ne_zero_iff.mpr hx)]

/-- Multiplying the unit phase `x / ‖x‖` by its conjugate yields one. -/
private lemma conj_phase_mul_self {x : ℂ} (hx : x ≠ 0) :
    conj (x / (‖x‖ : ℂ)) * (x / (‖x‖ : ℂ)) = 1 := by
  rw [conj_mul_self_eq, norm_phase_eq_one hx]
  norm_num

open scoped InnerProductSpace in
/-- The `L²` bracket equals the integral of `conj ψ * χ` on square-integrable functions. -/
private lemma braket_eq_integral {ψ χ : ℂ → ℂ} (hψ : MemLp ψ 2 volume) (hχ : MemLp χ 2 volume) :
    braket ψ χ = ∫ z : ℂ, conj (ψ z) * χ z := by
  rw [← inner_toLp_eq hψ hχ, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp, hχ.coeFn_toLp] with z hz1 hz2
  rw [hz1, hz2]
  simp only [RCLike.inner_apply, Complex.star_def]
  ring

/-- Scalar multiplication pulls out conjugate-linearly from the left argument of `braket`. -/
private lemma braket_const_mul_left (c : ℂ) {ψ χ : ℂ → ℂ}
    (hψ : MemLp ψ 2 volume) (hχ : MemLp χ 2 volume) :
    braket (fun z => c * ψ z) χ = conj c * braket ψ χ := by
  rw [braket_eq_integral (hψ.const_mul c) hχ, braket_eq_integral hψ hχ, ← integral_const_mul]
  congr 1; ext z
  simp [map_mul, mul_assoc]

/-- Scalar multiplication pulls out linearly from the right argument of `braket`. -/
private lemma braket_const_mul_right (c : ℂ) {ψ χ : ℂ → ℂ}
    (hψ : MemLp ψ 2 volume) (hχ : MemLp χ 2 volume) :
    braket ψ (fun z => c * χ z) = c * braket ψ χ := by
  rw [braket_eq_integral hψ (hχ.const_mul c), braket_eq_integral hψ hχ, ← integral_const_mul]
  congr 1; ext z
  ring

/-- Scalar multiples of lowest-Landau-level functions stay in `H_LLL`. -/
private lemma isLLL_const_mul (c : ℂ) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    IsLLL fun z => c * ψ z := by
  have hm : MemLp (fun z => c * ψ z) 2 volume := hψ.2.const_mul c
  have hproj : bergProj (fun z => c * ψ z) = fun z => c * ψ z := by
    funext z
    simp only [bergProj]
    have hmul : (fun w => bergmanKernel z w * (c * ψ w)) =
        fun w => c * (bergmanKernel z w * ψ w) := by ext w; ring
    rw [hmul, integral_const_mul]
    exact congrArg (c * ·) (congrFun (bergProj_self hψ) z)
  rw [← hproj]
  exact isLLL_bergProj hm

/-- Translating by `-a` and then by `a` recovers the original function. -/
private lemma magTrans_neg_cancel (a : ℂ) (ψ : ℂ → ℂ) :
    magTrans a (magTrans (-a) ψ) = ψ := by
  funext z
  simp only [magTrans, map_neg, map_sub, sub_neg_eq_add, sub_add_cancel]
  rw [← mul_assoc, ← Complex.exp_add]
  have hzero : (z * conj a - conj z * a) / 4 +
      ((z - a) * -conj a - (conj z - conj a) * -a) / 4 = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]

/-- Magnetic translations compose up to the Weyl cocycle phase factor. -/
private lemma magTrans_comp (b z : ℂ) (ψ : ℂ → ℂ) :
    magTrans b (magTrans z ψ) =
      fun u => Complex.exp ((conj b * z - b * conj z) / 4) * magTrans (z + b) ψ u := by
  funext u
  simp only [magTrans, map_sub, map_add]
  rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  have harg : u - b - z = u - (z + b) := by ring
  have hexp : (u * conj b - conj u * b) / 4 + ((u - b) * conj z - (conj u - conj b) * z) / 4 =
      (conj b * z - b * conj z) / 4 + (u * (conj z + conj b) - conj u * (z + b)) / 4 := by ring
  rw [harg, hexp]

/-- Magnetic translation by `-a` is the adjoint of magnetic translation by `a` on `H_LLL`. -/
private lemma braket_magTrans_left {φ ψ : ℂ → ℂ} (hφ : IsLLL φ) (hψ : IsLLL ψ) (a : ℂ) :
    braket (magTrans a φ) ψ = braket φ (magTrans (-a) ψ) := by
  have hcancel : magTrans a (magTrans (-a) ψ) = ψ := magTrans_neg_cancel a ψ
  conv_lhs => rw [← hcancel]
  exact braket_magTrans hφ (isLLL_magTrans hψ (-a)) a

/-- Parseval identity in the Fock-Bargmann basis on `H_LLL`. -/
private lemma hasSum_norm_sq_fock {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    HasSum (fun j => ‖braket (fockBargmann j) ψ‖ ^ 2) (braket ψ ψ).re := by
  have hre := Complex.reCLM.hasSum (hasSum_braket hψ hψ)
  simp only [Complex.reCLM_apply, conj_mul_self_eq, Complex.ofReal_re] at hre
  exact hre

/-- `(x/|x|) W_{x/|x|²} ϕ_j`, the translated orbitals that replace `ϕ_{j+1}` near `x`. -/
noncomputable def transOrbital (x : ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  x / (‖x‖ : ℂ) * magTrans (x / ((‖x‖ ^ 2 : ℝ) : ℂ)) (fockBargmann j) z

/-- Inner products with `transOrbital x j` move the magnetic translation onto `ψ`. -/
private lemma braket_transOrbital (x : ℂ) (j : ℕ) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    braket (transOrbital x j) ψ =
      conj (x / (‖x‖ : ℂ)) *
        braket (fockBargmann j) (magTrans (-(x / ((‖x‖ ^ 2 : ℝ) : ℂ))) ψ) := by
  have hmag : IsLLL (magTrans (x / ((‖x‖ ^ 2 : ℝ) : ℂ)) (fockBargmann j)) :=
    isLLL_magTrans (isLLL_fockBargmann j) _
  change braket (fun z => x / (‖x‖ : ℂ) * magTrans (x / ((‖x‖ ^ 2 : ℝ) : ℂ)) (fockBargmann j) z)
    ψ = _
  rw [braket_const_mul_left _ hmag.2 hψ.2, braket_magTrans_left (isLLL_fockBargmann j) hψ]

/-- The translated orbitals are an orthonormal basis of `H_LLL`. -/
theorem transOrbital_basis {x : ℂ} (hx : x ≠ 0) : (∀ j, IsLLL (transOrbital x j)) ∧
    (∀ i j, braket (transOrbital x i) (transOrbital x j) = if i = j then 1 else 0) ∧
    ∀ ψ, IsLLL ψ → HasSum (fun j => ‖braket (transOrbital x j) ψ‖ ^ 2) (braket ψ ψ).re := by
  set a : ℂ := x / ((‖x‖ ^ 2 : ℝ) : ℂ)
  have hlll : ∀ j, IsLLL (transOrbital x j) := fun j =>
    isLLL_const_mul (x / (‖x‖ : ℂ)) (isLLL_magTrans (isLLL_fockBargmann j) a)
  refine ⟨hlll, fun i j => ?_, fun ψ hψ => ?_⟩
  · have hi : IsLLL (magTrans a (fockBargmann i)) := isLLL_magTrans (isLLL_fockBargmann i) a
    have hj : IsLLL (magTrans a (fockBargmann j)) := isLLL_magTrans (isLLL_fockBargmann j) a
    change braket (fun z => x / (‖x‖ : ℂ) * magTrans a (fockBargmann i) z)
      (fun z => x / (‖x‖ : ℂ) * magTrans a (fockBargmann j) z) = _
    rw [braket_const_mul_left _ hi.2 (hj.2.const_mul _), braket_const_mul_right _ hi.2 hj.2,
      ← mul_assoc, conj_phase_mul_self hx, one_mul,
      braket_magTrans (isLLL_fockBargmann i) (isLLL_fockBargmann j) a, braket_fockBargmann]
  · have hsum := hasSum_norm_sq_fock (isLLL_magTrans hψ (-a))
    rw [braket_magTrans hψ hψ (-a)] at hsum
    have heq : (fun j => ‖braket (fockBargmann j) (magTrans (-a) ψ)‖ ^ 2) =
        fun j => ‖braket (transOrbital x j) ψ‖ ^ 2 := by
      funext j
      rw [braket_transOrbital x j hψ, norm_mul, RCLike.norm_conj, norm_phase_eq_one hx, one_mul]
    rwa [← heq]

/-- The `j`-th coefficient difference `⟨ϕ_{j+1}, ψ⟩ - ⟨transOrbital x j, ψ⟩`. -/
private noncomputable def shiftDiff (x : ℂ) (ψ : ℂ → ℂ) (j : ℕ) : ℂ :=
  braket (fockBargmann (j + 1)) ψ - braket (transOrbital x j) ψ

/-- On a coherent state `k_z`, the shift difference equals `shiftCoherentTerm x z`. -/
private lemma shiftDiff_coherentState (x z : ℂ) (j : ℕ) :
    shiftDiff x (coherentState z) j = shiftCoherentTerm x z j := by
  unfold shiftDiff shiftCoherentTerm
  dsimp only
  rw [coeff_coherentState, braket_transOrbital x j (isLLL_coherentState z)]
  have hax : -(x / ((‖x‖ ^ 2 : ℝ) : ℂ)) = -x / ((Complex.normSq x : ℝ) : ℂ) := by
    rw [normSq_eq_sq_norm]; ring
  rw [hax, coherentState_eq_magTrans z, magTrans_comp]
  have hcoh : (fun u => Complex.exp ((conj (-x / ((Complex.normSq x : ℝ) : ℂ)) * z -
        (-x / ((Complex.normSq x : ℝ) : ℂ)) * conj z) / 4) *
        magTrans (z + -x / ((Complex.normSq x : ℝ) : ℂ)) (fockBargmann 0) u) =
      fun u => Complex.exp ((conj (-x / ((Complex.normSq x : ℝ) : ℂ)) * z -
        (-x / ((Complex.normSq x : ℝ) : ℂ)) * conj z) / 4) *
        coherentState (z + -x / ((Complex.normSq x : ℝ) : ℂ)) u := by
    funext u; rw [coherentState_eq_magTrans]
  rw [hcoh, braket_const_mul_right _ (isLLL_fockBargmann j).2 (isLLL_coherentState _).2,
    coeff_coherentState]
  simp only [map_div₀, Complex.conj_ofReal, mul_assoc]

/-- The shift-difference sequence is square-summable with `ℓ²` norm at most `2 ‖ψ‖`. -/
private lemma shiftDiff_l2_bound {x : ℂ} (hx : x ≠ 0) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    Summable (fun j => ‖shiftDiff x ψ j‖ ^ 2) ∧
      Real.sqrt (∑' j, ‖shiftDiff x ψ j‖ ^ 2) ≤ 2 * Real.sqrt (braket ψ ψ).re := by
  have hfock : HasSum (fun j => ‖braket (fockBargmann (j + 1)) ψ‖ ^ 2)
      ((braket ψ ψ).re - ‖braket (fockBargmann 0) ψ‖ ^ 2) := by
    have h := (hasSum_nat_add_iff' (f := fun j => ‖braket (fockBargmann j) ψ‖ ^ 2) 1).mpr
      (hasSum_norm_sq_fock hψ)
    rwa [Finset.sum_range_one] at h
  have htrans : HasSum (fun j => ‖braket (transOrbital x j) ψ‖ ^ 2) (braket ψ ψ).re :=
    (transOrbital_basis hx).2.2 ψ hψ
  have hdom := (hfock.mul_left 2).add (htrans.mul_left 2)
  have hle : ∀ j, ‖shiftDiff x ψ j‖ ^ 2 ≤
      2 * ‖braket (fockBargmann (j + 1)) ψ‖ ^ 2 + 2 * ‖braket (transOrbital x j) ψ‖ ^ 2 := by
    intro j
    have htri : ‖shiftDiff x ψ j‖ ≤
        ‖braket (fockBargmann (j + 1)) ψ‖ + ‖braket (transOrbital x j) ψ‖ := norm_sub_le _ _
    nlinarith [sq_nonneg (‖braket (fockBargmann (j + 1)) ψ‖ - ‖braket (transOrbital x j) ψ‖),
      norm_nonneg (shiftDiff x ψ j), norm_nonneg (braket (fockBargmann (j + 1)) ψ),
      norm_nonneg (braket (transOrbital x j) ψ)]
  have hsum : Summable fun j => ‖shiftDiff x ψ j‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hdom.summable
  have htsum : ∑' j, ‖shiftDiff x ψ j‖ ^ 2 ≤ 4 * (braket ψ ψ).re := by
    have h1 := le_of_tendsto_of_tendsto hsum.hasSum hdom
      (Eventually.of_forall fun s => Finset.sum_le_sum fun j _ => hle j)
    linarith [sq_nonneg ‖braket (fockBargmann 0) ψ‖]
  refine ⟨hsum, (Real.sqrt_le_sqrt htsum).trans_eq ?_⟩
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Every coherent state has shift-difference `ℓ²` norm at most two. -/
private lemma shiftDiff_coherentState_le_two {x : ℂ} (hx : x ≠ 0) (w : ℂ) :
    Real.sqrt (∑' j, ‖shiftDiff x (coherentState w) j‖ ^ 2) ≤ 2 := by
  have hself : braket (coherentState w) (coherentState w) = 1 := by
    rw [coherentState_eq_magTrans w,
      braket_magTrans (isLLL_fockBargmann 0) (isLLL_fockBargmann 0) w, braket_fockBargmann]
    simp
  have h := (shiftDiff_l2_bound hx (isLLL_coherentState w)).2
  rw [hself, Complex.one_re, Real.sqrt_one, mul_one] at h
  exact h

/-- Global `ℓ²` bound on the coherent-state shift difference for all `w : ℂ` when `8 ≤ ‖x‖`. -/
private lemma shiftDiff_coherentState_global_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (x w : ℂ), 8 ≤ ‖x‖ →
      Summable (fun j => ‖shiftDiff x (coherentState w) j‖ ^ 2) ∧
      Real.sqrt (∑' j, ‖shiftDiff x (coherentState w) j‖ ^ 2) ≤
        C₀ * (1 + ‖w - x‖) ^ 2 / ‖x‖ ^ 2 := by
  obtain ⟨C_coh, hC_coh_pos, hC_coh⟩ := sec5_shift_dilation_and_isometry_algebra.2.2.1
  refine ⟨max (5 * C_coh) 32, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun x w hx => ?_⟩
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (by linarith)
  refine ⟨(shiftDiff_l2_bound hx0 (isLLL_coherentState w)).1, ?_⟩
  by_cases hnear : ‖w - x‖ ≤ ‖x‖ / 4
  · set r' : ℝ := max 2 ‖w - x‖
    have hr'_le : r' ≤ ‖x‖ / 4 := max_le (by linarith) hnear
    have hbd := (hC_coh x w r' hx (le_max_left _ _) (by linarith) (le_max_right _ _)).2
    have heq : (fun j => ‖shiftDiff x (coherentState w) j‖ ^ 2) =
        fun j => ‖shiftCoherentTerm x w j‖ ^ 2 := by
      funext j; rw [shiftDiff_coherentState]
    have hr'_sq : 1 + r' ^ 2 ≤ 5 * (1 + ‖w - x‖) ^ 2 := by
      rcases le_total 2 ‖w - x‖ with h | h
      · have hr'_eq : r' = ‖w - x‖ := max_eq_right h
        rw [hr'_eq]; nlinarith [norm_nonneg (w - x)]
      · have hr'_eq : r' = 2 := max_eq_left h
        rw [hr'_eq]; nlinarith [norm_nonneg (w - x)]
    have hC : 5 * C_coh ≤ max (5 * C_coh) 32 := le_max_left _ _
    have hnum : C_coh * (1 + r' ^ 2) ≤ max (5 * C_coh) 32 * (1 + ‖w - x‖) ^ 2 := by
      nlinarith [sq_nonneg (1 + ‖w - x‖)]
    rw [heq]
    exact hbd.trans (div_le_div_of_nonneg_right hnum hx2_pos.le)
  · push_neg at hnear
    have hfar : 2 ≤ max (5 * C_coh) 32 * (1 + ‖w - x‖) ^ 2 / ‖x‖ ^ 2 := by
      rw [le_div_iff₀ hx2_pos]
      have hsq : ‖x‖ ^ 2 ≤ 16 * (1 + ‖w - x‖) ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg (w - x)]
      have h32 : (32 : ℝ) ≤ max (5 * C_coh) 32 := le_max_right _ _
      nlinarith [sq_nonneg (1 + ‖w - x‖)]
    exact (shiftDiff_coherentState_le_two hx0 w).trans hfar

/-- Pointwise reproducing identity for the integrand of `braket u ψ`. -/
private lemma conj_mul_eq_reproducing {u : ℂ → ℂ} (hu : IsLLL u) (ψ : ℂ → ℂ) (w : ℂ) :
    conj (u w) * ψ w =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (ψ w * braket u (coherentState w)) := by
  have huw : u w = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * braket (coherentState w) u := by
    rw [← bergProj_eq_braket, bergProj_self hu]
  rw [huw, map_mul, map_inv₀, Complex.conj_ofReal, conj_braket]
  ring

/-- The reproducing integrand `w ↦ ψ w * ⟨u, k_w⟩` is integrable on `H_LLL`. -/
private lemma integrable_mul_braket_coherentState {u ψ : ℂ → ℂ} (hu : IsLLL u) (hψ : IsLLL ψ) :
    Integrable fun w => ψ w * braket u (coherentState w) := by
  have hpos : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hint : Integrable fun w => (Real.sqrt (2 * Real.pi) : ℂ) * (conj (u w) * ψ w) :=
    (integrable_conj_mul hu.2 hψ.2).const_mul _
  refine hint.congr (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [conj_mul_eq_reproducing hu ψ w, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

/-- Weak reproducing formula `⟨u, ψ⟩ = (2π)^(-1/2) ∫ ψ(w) ⟨u, k_w⟩ d²w` on `H_LLL`. -/
private lemma braket_eq_reproducing {u ψ : ℂ → ℂ} (hu : IsLLL u) (hψ : IsLLL ψ) :
    braket u ψ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ∫ w, ψ w * braket u (coherentState w) := by
  rw [braket_eq_integral hu.2 hψ.2, ← integral_const_mul]
  congr 1; ext w
  exact conj_mul_eq_reproducing hu ψ w

/-- The reproducing integrand of `shiftDiff x ψ j` is integrable. -/
private lemma integrable_mul_shiftDiff {x : ℂ} (hx : x ≠ 0) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (j : ℕ) :
    Integrable fun w => ψ w * shiftDiff x (coherentState w) j := by
  have h1 : IsLLL (fockBargmann (j + 1)) := isLLL_fockBargmann (j + 1)
  have h2 : IsLLL (transOrbital x j) := (transOrbital_basis hx).1 j
  have hsub := (integrable_mul_braket_coherentState h1 hψ).sub
    (integrable_mul_braket_coherentState h2 hψ)
  refine hsub.congr (Eventually.of_forall fun w => ?_)
  change ψ w * braket (fockBargmann (j + 1)) (coherentState w) -
      ψ w * braket (transOrbital x j) (coherentState w) =
    ψ w * (braket (fockBargmann (j + 1)) (coherentState w) -
      braket (transOrbital x j) (coherentState w))
  ring

/-- Reproducing integral representation of the `j`-th shift difference. -/
private lemma shiftDiff_eq_integral {x : ℂ} (hx : x ≠ 0) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (j : ℕ) :
    shiftDiff x ψ j =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ w, ψ w * shiftDiff x (coherentState w) j := by
  have h1 : IsLLL (fockBargmann (j + 1)) := isLLL_fockBargmann (j + 1)
  have h2 : IsLLL (transOrbital x j) := (transOrbital_basis hx).1 j
  unfold shiftDiff
  rw [braket_eq_reproducing h1 hψ, braket_eq_reproducing h2 hψ, ← mul_sub,
    ← integral_sub (integrable_mul_braket_coherentState h1 hψ)
      (integrable_mul_braket_coherentState h2 hψ)]
  congr 1; congr 1; ext w
  ring

/-- Finite pairings against `shiftDiff x ψ` pass inside the reproducing integral. -/
private lemma sum_conj_mul_shiftDiff_eq_integral {x : ℂ} (hx : x ≠ 0) {ψ : ℂ → ℂ}
    (hψ : IsLLL ψ) (s : Finset ℕ) (v : ℕ → ℂ) :
    ∑ j ∈ s, conj (v j) * shiftDiff x ψ j =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ w, ψ w * ∑ j ∈ s, conj (v j) * shiftDiff x (coherentState w) j := by
  have hterm : ∀ j ∈ s, conj (v j) * shiftDiff x ψ j =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ w, conj (v j) * (ψ w * shiftDiff x (coherentState w) j) := by
    intro j _
    rw [shiftDiff_eq_integral hx hψ j, integral_const_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← integral_finset_sum s (fun j _ => (integrable_mul_shiftDiff hx hψ j).const_mul (conj (v j)))]
  congr 1; congr 1; ext w
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Finite Cauchy-Schwarz inequality for complex inner-product sums. -/
private lemma norm_sum_conj_mul_le (s : Finset ℕ) (v d : ℕ → ℂ) :
    ‖∑ j ∈ s, conj (v j) * d j‖ ≤
      Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) * Real.sqrt (∑ j ∈ s, ‖d j‖ ^ 2) := by
  have h1 : ‖∑ j ∈ s, conj (v j) * d j‖ ≤ ∑ j ∈ s, ‖v j‖ * ‖d j‖ := by
    calc ‖∑ j ∈ s, conj (v j) * d j‖
        ≤ ∑ j ∈ s, ‖conj (v j) * d j‖ := norm_sum_le _ _
      _ = ∑ j ∈ s, ‖v j‖ * ‖d j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, RCLike.norm_conj]
  have hcs : (∑ j ∈ s, ‖v j‖ * ‖d j‖) ^ 2 ≤
      (∑ j ∈ s, ‖v j‖ ^ 2) * (∑ j ∈ s, ‖d j‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖v j‖) (fun j => ‖d j‖)
  have hnonneg : 0 ≤ ∑ j ∈ s, ‖v j‖ * ‖d j‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hv : 0 ≤ ∑ j ∈ s, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ j ∈ s, ‖v j‖ * ‖d j‖ ≤
      Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) * Real.sqrt (∑ j ∈ s, ‖d j‖ ^ 2) := by
    rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_mul hv]
    exact Real.sqrt_le_sqrt hcs
  exact h1.trans h2

/-- Any finite partial sum of a summable nonnegative sequence is bounded by its `tsum`. -/
private lemma finset_sum_le_tsum_of_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hsum : Summable f) (s : Finset ℕ) :
    ∑ j ∈ s, f j ≤ ∑' j, f j := by
  set N : ℕ := s.sup (fun j => j) + 1
  have hN : s ⊆ Finset.range N := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun j : ℕ => j) hj))
  have hle : ∑ j ∈ s, f j ≤ ∑ j ∈ Finset.range N, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg hN fun j _ _ => hf j
  have htail : HasSum (fun j => f (j + N)) ((∑' j, f j) - ∑ j ∈ Finset.range N, f j) :=
    (hasSum_nat_add_iff' (f := f) N).mpr hsum.hasSum
  have hnonneg : 0 ≤ (∑' j, f j) - ∑ j ∈ Finset.range N, f j :=
    ge_of_tendsto htail (Eventually.of_forall fun t => Finset.sum_nonneg fun j _ => hf (j + N))
  linarith

/-- Polynomial decay majorant combining sixth-order concentration with quadratic growth. -/
private lemma decay_six_mul_sq_le (x y w : ℂ) {r : ℝ} (hr : 0 ≤ r) (hyx : ‖y - x‖ ≤ r) :
    ((1 + ‖w - y‖) ^ 6)⁻¹ * (1 + ‖w - x‖) ^ 2 ≤
      (1 + r) ^ 2 * ((1 + ‖w - y‖) ^ 4)⁻¹ := by
  have htri : ‖w - x‖ ≤ ‖w - y‖ + r := by
    calc ‖w - x‖ = ‖(w - y) + (y - x)‖ := by congr 1; ring
      _ ≤ ‖w - y‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ ‖w - y‖ + r := by linarith
  have h1 : 1 + ‖w - x‖ ≤ (1 + ‖w - y‖) * (1 + r) := by
    nlinarith [norm_nonneg (w - y)]
  have hsq : (1 + ‖w - x‖) ^ 2 ≤ (1 + ‖w - y‖) ^ 2 * (1 + r) ^ 2 := by
    have h1sq : (1 + ‖w - x‖) ^ 2 ≤ ((1 + ‖w - y‖) * (1 + r)) ^ 2 :=
      pow_le_pow_left₀ (by linarith [norm_nonneg (w - x)]) h1 2
    simpa [mul_pow] using h1sq
  have hu : 0 < 1 + ‖w - y‖ := by linarith [norm_nonneg (w - y)]
  have hmul : ((1 + ‖w - y‖) ^ 6)⁻¹ * (1 + ‖w - x‖) ^ 2 ≤
      ((1 + ‖w - y‖) ^ 6)⁻¹ * ((1 + ‖w - y‖) ^ 2 * (1 + r) ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (pow_nonneg hu.le 6))
  have hsimp : ((1 + ‖w - y‖) ^ 6)⁻¹ * ((1 + ‖w - y‖) ^ 2 * (1 + r) ^ 2) =
      (1 + r) ^ 2 * ((1 + ‖w - y‖) ^ 4)⁻¹ := by
    have hune : (1 + ‖w - y‖) ≠ 0 := hu.ne'
    field_simp
  exact hmul.trans_eq hsimp

/-- Pointwise fourth-order decay majorant for the reproducing pairing integrand. -/
private lemma shiftDiff_integrand_bound {η : ℝ → ℝ}
    {C_at C₀ : ℝ} (hC_at : 0 < C_at) (hC₀ : 0 < C₀)
    (hatom : ∀ y : Slot, Conc 6 C_at y.center (atomFn η y))
    (hcoh : ∀ (x w : ℂ), 8 ≤ ‖x‖ →
      Summable (fun j => ‖shiftDiff x (coherentState w) j‖ ^ 2) ∧
      Real.sqrt (∑' j, ‖shiftDiff x (coherentState w) j‖ ^ 2) ≤
        C₀ * (1 + ‖w - x‖) ^ 2 / ‖x‖ ^ 2)
    {x : ℂ} {y : Slot} {r : ℝ} (hx : 8 ≤ ‖x‖) (hr : 0 ≤ r) (hyx : ‖y.center - x‖ ≤ r)
    (s : Finset ℕ) (v : ℕ → ℂ) (w : ℂ) :
    ‖atomFn η y w * ∑ j ∈ s, conj (v j) * shiftDiff x (coherentState w) j‖ ≤
      (C_at * C₀ * Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) * (1 + r) ^ 2 / ‖x‖ ^ 2) *
        ((1 + ‖w - y.center‖) ^ 4)⁻¹ := by
  have hcw := hcoh x w hx
  have hsqrt_le : Real.sqrt (∑ j ∈ s, ‖shiftDiff x (coherentState w) j‖ ^ 2) ≤
      C₀ * (1 + ‖w - x‖) ^ 2 / ‖x‖ ^ 2 :=
    (Real.sqrt_le_sqrt (finset_sum_le_tsum_of_nonneg (fun _ => sq_nonneg _) hcw.1 s)).trans hcw.2
  have hsum_le : ‖∑ j ∈ s, conj (v j) * shiftDiff x (coherentState w) j‖ ≤
      Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) * (C₀ * (1 + ‖w - x‖) ^ 2 / ‖x‖ ^ 2) :=
    (norm_sum_conj_mul_le s v (shiftDiff x (coherentState w))).trans
      (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
  have hprod : ‖atomFn η y w‖ * ‖∑ j ∈ s, conj (v j) * shiftDiff x (coherentState w) j‖ ≤
      (C_at * ((1 + ‖w - y.center‖) ^ 6)⁻¹) *
        (Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) * (C₀ * (1 + ‖w - x‖) ^ 2 / ‖x‖ ^ 2)) :=
    mul_le_mul (hatom y w) hsum_le (norm_nonneg _) (by positivity)
  rw [norm_mul]
  calc ‖atomFn η y w‖ * ‖∑ j ∈ s, conj (v j) * shiftDiff x (coherentState w) j‖
      ≤ (C_at * C₀ * Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) / ‖x‖ ^ 2) *
          (((1 + ‖w - y.center‖) ^ 6)⁻¹ * (1 + ‖w - x‖) ^ 2) := hprod.trans_eq (by ring)
    _ ≤ (C_at * C₀ * Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) / ‖x‖ ^ 2) *
          ((1 + r) ^ 2 * ((1 + ‖w - y.center‖) ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left (decay_six_mul_sq_le x y.center w hr hyx) (by positivity)
    _ = (C_at * C₀ * Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) * (1 + r) ^ 2 / ‖x‖ ^ 2) *
          ((1 + ‖w - y.center‖) ^ 4)⁻¹ := by ring

/-- Duality bound for finite pairings against `shiftDiff x (atomFn η y)`. -/
private lemma shiftDiff_duality_bound {η : ℝ → ℝ} (hη : IsCutoff η)
    {C_at C₀ : ℝ} (hC_at : 0 < C_at) (hC₀ : 0 < C₀)
    (hatom : ∀ y : Slot, Conc 6 C_at y.center (atomFn η y))
    (hcoh : ∀ (x w : ℂ), 8 ≤ ‖x‖ →
      Summable (fun j => ‖shiftDiff x (coherentState w) j‖ ^ 2) ∧
      Real.sqrt (∑' j, ‖shiftDiff x (coherentState w) j‖ ^ 2) ≤
        C₀ * (1 + ‖w - x‖) ^ 2 / ‖x‖ ^ 2)
    {x : ℂ} {y : Slot} {r : ℝ} (hx : 8 ≤ ‖x‖) (hr : 0 ≤ r) (hyx : ‖y.center - x‖ ≤ r)
    (s : Finset ℕ) (v : ℕ → ℂ) :
    ‖∑ j ∈ s, conj (v j) * shiftDiff x (atomFn η y) j‖ ≤
      Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) *
        (((Real.sqrt (2 * Real.pi))⁻¹ * C_at * C₀ * Abstract.decayInt) *
          (1 + r) ^ 2 / ‖x‖ ^ 2) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [sum_conj_mul_shiftDiff_eq_integral hx0 (isLLL_atomFn hη y) s v,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  set M : ℝ := C_at * C₀ * Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) * (1 + r) ^ 2 / ‖x‖ ^ 2
  have hint : ‖∫ w, atomFn η y w * ∑ j ∈ s, conj (v j) * shiftDiff x (coherentState w) j‖ ≤
      M * Abstract.decayInt := by
    calc ‖∫ w, atomFn η y w * ∑ j ∈ s, conj (v j) * shiftDiff x (coherentState w) j‖
        ≤ ∫ w, M * ((1 + ‖w - y.center‖) ^ 4)⁻¹ :=
          norm_integral_le_of_norm_le ((Abstract.integrable_decay y.center).const_mul M)
            (Eventually.of_forall fun w =>
              shiftDiff_integrand_bound hC_at hC₀ hatom hcoh hx hr hyx s v w)
      _ = M * Abstract.decayInt := by
        rw [integral_const_mul, Abstract.integral_decay]
  calc (Real.sqrt (2 * Real.pi))⁻¹ *
          ‖∫ w, atomFn η y w * ∑ j ∈ s, conj (v j) * shiftDiff x (coherentState w) j‖
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (M * Abstract.decayInt) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = Real.sqrt (∑ j ∈ s, ‖v j‖ ^ 2) *
          (((Real.sqrt (2 * Real.pi))⁻¹ * C_at * C₀ * Abstract.decayInt) *
            (1 + r) ^ 2 / ‖x‖ ^ 2) := by
        simp only [M]; ring

/-- A duality bound over finite sequences yields the corresponding `ℓ²` bound. -/
private lemma sqrt_tsum_le_of_duality {d : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hsum : Summable fun j => ‖d j‖ ^ 2)
    (hdual : ∀ s : Finset ℕ, ‖∑ j ∈ s, conj (d j) * d j‖ ≤
      Real.sqrt (∑ j ∈ s, ‖d j‖ ^ 2) * B) :
    Real.sqrt (∑' j, ‖d j‖ ^ 2) ≤ B := by
  have hfin : ∀ s : Finset ℕ, ∑ j ∈ s, ‖d j‖ ^ 2 ≤ B ^ 2 := by
    intro s
    set S : ℝ := ∑ j ∈ s, ‖d j‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm : ‖∑ j ∈ s, conj (d j) * d j‖ = S := by
      have hsum_eq : ∑ j ∈ s, conj (d j) * d j = (S : ℂ) := by
        dsimp only [S]
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun j _ => conj_mul_self_eq (d j)
      rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg hS]
    have hle : S ≤ Real.sqrt S * B := by simpa [hnorm] using hdual s
    have hsqrt : Real.sqrt S ≤ B := by
      rcases hS.eq_or_lt with h0 | hpos
      · rw [← h0, Real.sqrt_zero]; exact hB
      · have hsq : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * B := by
          rwa [Real.mul_self_sqrt hS]
        exact le_of_mul_le_mul_left hsq (Real.sqrt_pos.mpr hpos)
    calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg S) hsqrt 2
  have htsum : ∑' j, ‖d j‖ ^ 2 ≤ B ^ 2 :=
    le_of_tendsto hsum.hasSum (Eventually.of_forall hfin)
  calc Real.sqrt (∑' j, ‖d j‖ ^ 2)
      ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt htsum
    _ = B := Real.sqrt_sq hB

/-- **The shift against the translation** on the atoms near `x`. -/
theorem shift_translation_close {η : ℝ → ℝ} (hη : IsCutoff η) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x : ℂ) (y : Slot) (r : ℝ), 8 ≤ ‖x‖ → 2 ≤ r → 4 * r ≤ ‖x‖ → ‖y.center - x‖ ≤ r →
      Real.sqrt (∑' j, ‖braket (fockBargmann (j + 1)) (atomFn η y) -
        braket (transOrbital x j) (atomFn η y)‖ ^ 2) ≤ C * (1 + r) ^ 2 / ‖x‖ ^ 2 := by
  obtain ⟨C_at, hC_at, hatom⟩ := conc_atomFn hη 6
  obtain ⟨C₀, hC₀, hcoh⟩ := shiftDiff_coherentState_global_bound
  set C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * C_at * C₀ * Abstract.decayInt
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hdecay : 0 ≤ Abstract.decayInt := Abstract.decayInt_nonneg
    positivity
  refine ⟨C, hC, fun x y r hx hr _ hyx => ?_⟩
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hsum : Summable fun j => ‖shiftDiff x (atomFn η y) j‖ ^ 2 :=
    (shiftDiff_l2_bound hx0 (isLLL_atomFn hη y)).1
  have hB : 0 ≤ C * (1 + r) ^ 2 / ‖x‖ ^ 2 := by positivity
  change Real.sqrt (∑' j, ‖shiftDiff x (atomFn η y) j‖ ^ 2) ≤ C * (1 + r) ^ 2 / ‖x‖ ^ 2
  exact sqrt_tsum_le_of_duality hB hsum fun s =>
    shiftDiff_duality_bound hη hC_at hC₀ hatom hcoh hx (by linarith) hyx s
      (shiftDiff x (atomFn η y))

end LaughlinFQHE.Plane
