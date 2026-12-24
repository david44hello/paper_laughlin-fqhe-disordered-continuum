/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CleanLimitRate
public import LaughlinFQHE.Plane.CleanLimitState
public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Plane.SectorForm
public import LaughlinFQHE.Sphere.Incompressible

/-!
# Two consecutive Laughlin states

The clean ground states are the unit vectors of the zero space. Two consecutive Laughlin states
differ by `O(1/N²)` on rapidly local observables.
-/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped ENNReal Topology Matrix ComplexOrder
open Filter

/-! ## 1. The clean ground states -/

-- The clean ground-state energy with `N` particles is zero.
private lemma clean_energy {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ} (hN : NStar ≤ N) :
    Sphere.sectorEnergy (Sphere.hamiltonian (Sphere.laughlinFlux N)) N = 0 := by
  have h := Sphere.sectorEnergy_zero_disorder hS hN fun _ => 0
  simpa [Sphere.perturbed] using h

/-- The Laughlin vector is the ground state of the clean sphere, with gap `1/25`. -/
lemma exists_cleanGround {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ} (hN : NStar ≤ N) :
    ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N),
      Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω := by
  obtain ⟨Ω, h1, h2, h3, h4⟩ := hS.clean_gap N hN
  have hH := (Sphere.hamiltonian_posSemidef (q := Sphere.laughlinFlux N)).isHermitian
  refine ⟨Ω, h1, h2, ?_, fun ψ hψ hE => ?_, fun e he hne => ?_⟩
  · rw [clean_energy hS hN, h3, Complex.ofReal_zero, zero_smul]
  · rw [clean_energy hS hN, Complex.ofReal_zero, zero_smul] at hE
    refine ⟨star Ω ⬝ᵥ ψ, ?_⟩
    have h5 := h4 (ψ + (-(star Ω ⬝ᵥ ψ)) • Ω) (hψ.add (h2.smul _))
      (by rw [dotProduct_add, dotProduct_smul, h1, smul_eq_mul, mul_one, add_neg_cancel])
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hE, h3, smul_zero, add_zero, dotProduct_zero,
      Complex.zero_re] at h5
    by_contra hne
    have h6 : ψ + (-(star Ω ⬝ᵥ ψ)) • Ω ≠ 0 := fun h => hne (by
      have h7 := eq_neg_of_add_eq_zero_left h
      rwa [neg_smul, neg_neg] at h7)
    have h7 := Sphere.sqNorm_pos h6
    rw [Sphere.sqNorm] at h7
    linarith
  · rw [clean_energy hS hN] at hne ⊢
    obtain ⟨ψ, h5, h6, h7⟩ := he
    have h8 : star Ω ⬝ᵥ (Sphere.hamiltonian (Sphere.laughlinFlux N) *ᵥ ψ) =
        star (Sphere.hamiltonian (Sphere.laughlinFlux N) *ᵥ Ω) ⬝ᵥ ψ := by
      rw [Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
    rw [h7, h3, star_zero, zero_dotProduct, dotProduct_smul, smul_eq_mul] at h8
    have h9 := h4 ψ h6 ((mul_eq_zero.mp h8).resolve_left (Complex.ofReal_ne_zero.mpr hne))
    rw [h7, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h9
    rw [zero_add]
    exact le_of_mul_le_mul_right h9 (Sphere.sqNorm_pos h5)

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}

/-- All ground states of the same sphere give the same functional. -/
lemma sphereCLM_ground {N : ℕ} {Δ : ℝ} {Ω Ω' : Sphere.FockVec (Sphere.laughlinFlux N)}
    (h : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N Δ Ω)
    (h' : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N Δ Ω') (A : 𝔅) :
    F.sphereCLM η Ω' A = F.sphereCLM η Ω A := by
  obtain ⟨c, hc⟩ := h.2.2.2.1 Ω' h'.2.1 h'.2.2.1
  exact F.sphereCLM_phase h.1 h'.1 hc A

/-! ## 2. One step -/

-- The real and the imaginary part of a neutral slot observable.
private lemma exists_reIm {x : ℂ} {r : ℝ} {P : 𝔅} (hP : P ∈ F.slotAlgebra x r)
    (hPn : F.IsNeutral P) : ∃ X ∈ F.slotAlgebra x r, ∃ Y ∈ F.slotAlgebra x r,
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ F.IsNeutral X ∧ F.IsNeutral Y ∧ ‖X‖ ≤ ‖P‖ ∧
        ‖Y‖ ≤ ‖P‖ ∧ P = X + Complex.I • Y := by
  have hPs : ∀ θ, F.gauge θ (star P) = star P := fun θ => by rw [map_star, hPn θ]
  have h2n : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
  have h2I : ‖-(Complex.I * 2⁻¹)‖ = 2⁻¹ := by simp
  refine ⟨(2⁻¹ : ℂ) • (P + star P), (F.slotAlgebra x r).smul_mem (add_mem hP (star_mem hP)) _,
    (-(Complex.I * 2⁻¹)) • (P - star P), (F.slotAlgebra x r).smul_mem (sub_mem hP (star_mem hP)) _,
    ?_, ?_, fun θ => by rw [map_smul, map_add, hPs, hPn θ],
    fun θ => by rw [map_smul, map_sub, hPs, hPn θ], ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    simp
  · rw [IsSelfAdjoint, star_smul, star_sub, star_star, ← neg_sub P (star P), smul_neg, ← neg_smul]
    congr 1
    simp
  · rw [norm_smul, h2n]
    linarith [norm_add_le P (star P), norm_star P]
  · rw [norm_smul, h2I]
    linarith [norm_sub_le P (star P), norm_star P]
  · have h : Complex.I * -(Complex.I * 2⁻¹) = 2⁻¹ := by
      rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
    rw [smul_smul, h, ← smul_add, add_add_sub_cancel, ← two_smul ℂ P, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

-- An approximant from the slot algebra of a ball.
private lemma exists_approx {A : 𝔅} {D₀ M : ℝ} (hM : 0 < M)
    (hA : F.locNorm 0 D₀ A ≤ ENNReal.ofReal M) {r : ℝ} (hr : 1 ≤ r) :
    ∃ B ∈ F.slotAlgebra 0 r, ‖A - B‖ * (1 + r) ^ D₀ ≤ 2 * M := by
  have hp : 0 < (1 + r) ^ D₀ := Real.rpow_pos_of_pos (by linarith) _
  have h1 : ENNReal.ofReal ((1 + r) ^ D₀) * ⨅ B : F.slotAlgebra 0 r, ‖A - B.1‖ₑ ≤
      ENNReal.ofReal M :=
    (le_iSup (fun r : {r : ℝ // 1 ≤ r} => ENNReal.ofReal ((1 + r.1) ^ D₀) *
      ⨅ B : F.slotAlgebra 0 r.1, ‖A - B.1‖ₑ) ⟨r, hr⟩).trans (le_add_self.trans hA)
  have h2 : ⨅ B : F.slotAlgebra 0 r, ‖A - B.1‖ₑ < ENNReal.ofReal (2 * M / (1 + r) ^ D₀) := by
    by_contra hcon
    have h3 := (mul_le_mul_right (not_lt.mp hcon) (ENNReal.ofReal ((1 + r) ^ D₀))).trans h1
    rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne',
      ENNReal.ofReal_le_ofReal_iff hM.le] at h3
    linarith
  obtain ⟨B, hB⟩ := iInf_lt_iff.mp h2
  refine ⟨B.1, B.2, ?_⟩
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hB
  exact ((lt_div_iff₀ hp).mp hB).le

/-- The order of the seminorm in the rate. -/
noncomputable def rateOrder (b c : ℝ) : ℝ := max (c + 1) (2 * b)

variable (hη : IsCutoff η) {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ}
  (hN : F.NorthernInput η NZero cExp bExp C Crem) {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
  (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1)

include hN hS

-- The cited comparison, for the ground states and neutral self-adjoint slot observables.
private lemma step_neutral {N : ℕ} (h1 : NStar ≤ N) (h2 : NZero ≤ N)
    {Ω : Sphere.FockVec (Sphere.laughlinFlux N)}
    {Ω' : Sphere.FockVec (Sphere.laughlinFlux (N + 1))}
    (hΩ : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω)
    (hΩ' : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux (N + 1))) (N + 1)
      (1 / 25) Ω') {r : ℝ} (hr : 2 ≤ r) (hrN : C * r ^ bExp < 3 * N) {O : 𝔅}
    (hO : O ∈ F.slotAlgebra 0 r) (hsa : IsSelfAdjoint O) (hne : F.IsNeutral O) (hle : ‖O‖ ≤ 1) :
    ‖(F.sphereCLM η Ω' - F.sphereCLM η Ω) O‖ ≤
      C * r ^ cExp / (3 * N : ℝ) ^ 2 + Crem 2 / (3 * N : ℝ) ^ 2 := by
  have h3 : 2 ≤ N := hS.two_le_NStar.trans h1
  have hb := hN.branch N h2 h3
  have hq : 3 * N - 3 = Sphere.laughlinFlux N := by unfold Sphere.laughlinFlux; omega
  have hq' : 3 * N = Sphere.laughlinFlux (N + 1) := by unfold Sphere.laughlinFlux; omega
  rw [hq, hq'] at hb
  obtain ⟨J, hJ, hb⟩ := hb
  have hz : Ω ∈ zeroSpace (Sphere.laughlinFlux N) N := ⟨hΩ.2.1, by
    rw [hΩ.2.2.1, clean_energy hS h1, Complex.ofReal_zero, zero_smul]⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := hJ Ω hz
  obtain ⟨c, hc⟩ := hΩ'.2.2.2.1 (J Ω) h4 (by
    rw [h5, clean_energy hS (h1.trans N.le_succ), Complex.ofReal_zero, zero_smul])
  rw [_root_.sub_apply,
    ← F.sphereCLM_phase hΩ'.1 (h6.trans hΩ.1) hc O]
  exact hb r O hr hrN hO hsa hne hle 2 Ω hz hΩ.1

-- The same for self-adjoint neutral observables of any norm.
private lemma step_selfAdjoint {N : ℕ} (h1 : NStar ≤ N) (h2 : NZero ≤ N)
    {Ω : Sphere.FockVec (Sphere.laughlinFlux N)}
    {Ω' : Sphere.FockVec (Sphere.laughlinFlux (N + 1))}
    (hΩ : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω)
    (hΩ' : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux (N + 1))) (N + 1)
      (1 / 25) Ω') {r : ℝ} (hr : 2 ≤ r) (hrN : C * r ^ bExp < 3 * N) {O : 𝔅}
    (hO : O ∈ F.slotAlgebra 0 r) (hsa : IsSelfAdjoint O) (hne : F.IsNeutral O) {t : ℝ}
    (ht : 0 < t) (hle : ‖O‖ ≤ t) :
    ‖(F.sphereCLM η Ω' - F.sphereCLM η Ω) O‖ ≤
      (C + |Crem 2|) / 9 / (N : ℝ) ^ 2 * r ^ cExp * t := by
  have hN0 : (0 : ℝ) < N := by
    exact_mod_cast (by have := hS.two_le_NStar; omega : 0 < N)
  have h3 := F.step_neutral hN hS h1 h2 hΩ hΩ' hr hrN (O := ((t⁻¹ : ℝ) : ℂ) • O)
    ((F.slotAlgebra 0 r).smul_mem hO _)
    (by rw [IsSelfAdjoint, star_smul, hsa.star_eq, Complex.star_def, Complex.conj_ofReal])
    (fun θ => by rw [map_smul, hne θ])
    (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
          inv_mul_le_iff₀ ht, mul_one]; exact hle)
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
    inv_mul_le_iff₀ ht, ← add_div] at h3
  refine h3.trans ?_
  have h4 : (1 : ℝ) ≤ r ^ cExp := Real.one_le_rpow (by linarith) hN.cExp_nonneg
  have h5 : C * r ^ cExp + Crem 2 ≤ (C + |Crem 2|) * r ^ cExp := by
    nlinarith [le_abs_self (Crem 2), abs_nonneg (Crem 2)]
  calc t * ((C * r ^ cExp + Crem 2) / (3 * N : ℝ) ^ 2)
      ≤ t * ((C + |Crem 2|) * r ^ cExp / (3 * N : ℝ) ^ 2) := by gcongr
    _ = _ := by field_simp; ring

include hη

-- The same for all slot observables of the ball.
private lemma step_slot {N : ℕ} (h1 : NStar ≤ N) (h2 : NZero ≤ N)
    {Ω : Sphere.FockVec (Sphere.laughlinFlux N)}
    {Ω' : Sphere.FockVec (Sphere.laughlinFlux (N + 1))}
    (hΩ : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω)
    (hΩ' : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux (N + 1))) (N + 1)
      (1 / 25) Ω') {r : ℝ} (hr : 2 ≤ r) (hrN : C * r ^ bExp < 3 * N) {O : 𝔅}
    (hO : O ∈ F.slotAlgebra 0 r) :
    ‖(F.sphereCLM η Ω' - F.sphereCLM η Ω) O‖ ≤
      2 * ((C + |Crem 2|) / 9) / (N : ℝ) ^ 2 * r ^ cExp * ‖O‖ := by
  rcases eq_or_ne O 0 with rfl | hO0
  · simp
  have ht : 0 < ‖O‖ := norm_pos_iff.mpr hO0
  obtain ⟨P, hP, hPn, hPle, hPd⟩ := F.exists_neutralPart hO
  have hall := F.slotAlgebra_le_allSlots 0 r hO
  rw [← hPd (F.sphereCLM η Ω' - F.sphereCLM η Ω) fun θ => by
    rw [_root_.sub_apply, _root_.sub_apply,
      F.sphereCLM_gauge hη θ hΩ'.2.1 hall, F.sphereCLM_gauge hη θ hΩ.2.1 hall]]
  obtain ⟨X, hX, Y, hY, hXs, hYs, hXn, hYn, hXle, hYle, e⟩ := F.exists_reIm hP hPn
  have h3 := F.step_selfAdjoint hN hS h1 h2 hΩ hΩ' hr hrN hX hXs hXn ht (hXle.trans hPle)
  have h4 := F.step_selfAdjoint hN hS h1 h2 hΩ hΩ' hr hrN hY hYs hYn ht (hYle.trans hPle)
  generalize F.sphereCLM η Ω' - F.sphereCLM η Ω = d at h3 h4 ⊢
  have h5 := norm_add_le (d X) (Complex.I • d Y)
  rw [← map_smul, ← map_add, ← e, map_smul, norm_smul, Complex.norm_I, one_mul] at h5
  refine (h5.trans (add_le_add h3 h4)).trans (le_of_eq ?_)
  ring

/-- **One step:** two consecutive Laughlin states differ by `O(1/N²)`. -/
lemma step_rapid {N : ℕ} (h1 : NStar ≤ N) (h2 : NZero ≤ N)
    {Ω : Sphere.FockVec (Sphere.laughlinFlux N)}
    {Ω' : Sphere.FockVec (Sphere.laughlinFlux (N + 1))}
    (hΩ : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω)
    (hΩ' : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux (N + 1))) (N + 1)
      (1 / 25) Ω') {A : 𝔅} {M : ℝ} (hM : 0 < M)
    (hA : F.locNorm 0 (rateOrder bExp cExp) A ≤ ENNReal.ofReal M) :
    ‖(F.sphereCLM η Ω' - F.sphereCLM η Ω) A‖ ≤
      rateConst bExp cExp C (2 * ((C + |Crem 2|) / 9)) * M / (N : ℝ) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by
    exact_mod_cast (by have := hS.two_le_NStar; omega : 0 < N)
  have hC := hN.three_le_C
  have hb := hN.two_le_bExp
  have hAM : ‖A‖ ≤ M := by
    have h3 : ‖A‖ₑ ≤ ENNReal.ofReal M := le_self_add.trans hA
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM.le] at h3
  have hr1 : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ (k + 1) := fun k => one_le_pow₀ (by norm_num)
  choose B hB hAB using fun k : ℕ => F.exists_approx hM hA (hr1 k)
  have hpow : ∀ (k : ℕ) (l : ℝ), 0 ≤ l → l ≤ rateOrder bExp cExp →
      ((2 : ℝ) ^ (k + 1)) ^ l ≤ (1 + 2 ^ (k + 1)) ^ rateOrder bExp cExp := fun k l h0 hl =>
    (Real.rpow_le_rpow (by positivity) (by linarith) h0).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [hr1 k]) hl)
  refine F.norm_le_of_dyadic hN.cExp_nonneg (by linarith) (by linarith) (by positivity) hN0
    (fun X => ?_) (fun r X hr hrN hX => F.step_slot hη hN hS h1 h2 hΩ hΩ' hr hrN hX) hAM hB
    (fun k => ?_) (fun k => ?_)
  · rw [_root_.sub_apply]
    linarith [norm_sub_le (F.sphereCLM η Ω' X) (F.sphereCLM η Ω X),
      F.norm_sphereCLM_le hη hΩ'.1 X, F.norm_sphereCLM_le hη hΩ.1 X]
  · have h3 := hpow k (cExp + 1) (by linarith [hN.cExp_nonneg]) (le_max_left _ _)
    rw [Real.rpow_add_one (by positivity)] at h3
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans (hAB k)
  · have h3 := hpow k (2 * bExp) (by linarith) (le_max_right _ _)
    rw [mul_comm 2 bExp, Real.rpow_mul (by positivity), Real.rpow_two] at h3
    exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans (hAB k)

end LaughlinFQHE.Plane.SlotFermions
