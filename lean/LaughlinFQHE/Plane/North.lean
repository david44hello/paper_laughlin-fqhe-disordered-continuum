/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Approximant
public import LaughlinFQHE.Abstract.PairCompare
public import LaughlinFQHE.Plane.Roof

/-!
# The spheres approximate the plane

On observables localized around the north pole, the commutators with the Hamiltonian of the disordered
sphere agree with the derivation of its northern part up to every power of `1/q`. So the spheres
approximate the plane in the sense of `Approximant`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract

variable {η : ℝ → ℝ} {𝔅 : Type} [CStarAlgebra 𝔅]

/-! ## 1. Coefficients near the pole -/

/-- `conj⟨z_x, J_q u⟩` on all slots. -/
noncomputable def allCoeff (η : ℝ → ℝ) (q : ℕ) (u : ℕ → ℂ) (x : Slot) : ℂ :=
  conj (sphereFrameCoeff η q u x)

lemma norm_allCoeff (q : ℕ) (u : ℕ → ℂ) (x : Slot) :
    ‖allCoeff η q u x‖ = ‖sphereFrameCoeff η q u x‖ := RCLike.norm_conj _

lemma norm_northCoeff_le (q : ℕ) (u : ℕ → ℂ) (z : ℂ) (x : Slot) :
    ‖northCoeff η q u z x‖ ≤ ‖allCoeff η q u x‖ := by
  by_cases h : 4 * x.num ^ 2 ≤ q ∧ InDisk q z
  · rw [northCoeff_pos h, allCoeff]
  · rw [northCoeff_neg h, norm_zero]
    exact norm_nonneg _

lemma sum_northCoeff_le {q : ℕ} {u : ℕ → ℂ} (z : ℂ) {c : ℝ} (s : Finset Slot)
    (h : ∑ x ∈ s, ‖allCoeff η q u x‖ ^ 2 ≤ c) : ∑ x ∈ s, ‖northCoeff η q u z x‖ ^ 2 ≤ c :=
  (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_northCoeff_le q u z x) 2).trans h

/-- The part outside the northern slots. -/
lemma sum_sub_northCoeff_le {q : ℕ} {u : ℕ → ℂ} {z : ℂ} (hz : InDisk q z) {c : ℝ}
    (h : ∀ s : Finset Slot, (∀ x ∈ s, q < 4 * x.num ^ 2) →
      ∑ x ∈ s, ‖sphereFrameCoeff η q u x‖ ^ 2 ≤ c) (s : Finset Slot) :
    ∑ x ∈ s, ‖allCoeff η q u x - northCoeff η q u z x‖ ^ 2 ≤ c := by
  refine le_trans (le_of_eq ?_) (h (s.filter fun x => q < 4 * x.num ^ 2)
    fun x hx => (Finset.mem_filter.mp hx).2)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : q < 4 * x.num ^ 2
  · rw [northCoeff_neg fun h => absurd h.1 (not_le.mpr hx), sub_zero, norm_allCoeff]
    simp only [hx, if_true]
  · rw [northCoeff_pos ⟨not_lt.mp hx, hz⟩, allCoeff, sub_self, norm_zero, zero_pow two_ne_zero]
    simp only [hx, if_false]

lemma norm_center (x : Slot) : ‖x.center‖ = Real.sqrt (2 * ((x.num : ℝ) ^ 2 - 1)) := by
  rw [Slot.center_eq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The slots in the disk of radius `√q/8` are northern. -/
lemma north_of_center_le {q : ℕ} (hq : 5 ≤ q) {x : Slot} (hx : ‖x.center‖ ≤ Real.sqrt q / 8) :
    4 * x.num ^ 2 ≤ q := by
  have h0 := num_sq_sub_one_nonneg x.one_le_num
  rw [norm_center] at hx
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  rw [Real.sq_sqrt (by linarith), div_pow, Real.sq_sqrt (Nat.cast_nonneg q)] at h1
  have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (4 : ℝ) * (x.num : ℝ) ^ 2 ≤ q := by nlinarith
  exact_mod_cast h2

namespace SlotFermions

variable (F : SlotFermions 𝔅) (hη : IsCutoff η)

/-- The weight of a decaying vector on the slots around the pole, seen from a far point. -/
lemma sum_near_le {q : ℕ} (hq : 5 ≤ q) {u : ℕ → ℂ} {z : ℂ} (hz2 : (q : ℝ) / 16 < ‖z‖ ^ 2) {m : ℕ}
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ x : Slot, 4 * x.num ^ 2 ≤ q →
      ‖sphereFrameCoeff η q u x‖ ≤ b * ((1 + ‖z - x.center‖) ^ (m + 1))⁻¹) :
    ∑ x ∈ (F.roof hη).sites 0 (Real.sqrt q / 8), ‖allCoeff η q u x‖ ^ 2 ≤
      (Real.sqrt (F.roof hη).density * b * ((1 + Real.sqrt q / 8) ^ m)⁻¹) ^ 2 := by
  set r := Real.sqrt q / 8 with hr
  have hr0 : 0 ≤ r := by positivity
  have hzr : 2 * r ≤ ‖z‖ := by
    have h1 : (2 * r) ^ 2 ≤ ‖z‖ ^ 2 := by
      have h2 : (2 * r) ^ 2 = q / 16 := by
        rw [hr]
        have h3 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
        nlinarith
      rw [h2]
      exact hz2.le
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h1
  have hd := (F.roof hη).density_nonneg
  have h1 : ∀ x ∈ (F.roof hη).sites 0 r, ‖allCoeff η q u x‖ ^ 2 ≤
      (b * ((1 + r) ^ (m + 1))⁻¹) ^ 2 := fun x hx => by
    have h2 : ‖x.center‖ ≤ r := by
      have h3 := LatticeSystem.mem_sites.mp hx
      rwa [sub_zero] at h3
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_allCoeff]
    refine (h x (north_of_center_le hq h2)).trans (mul_le_mul_of_nonneg_left ?_ hb)
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
    have h4 := norm_sub_norm_le z x.center
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  have h3 := (F.roof hη).card_le 0 r hr0 ((F.roof hη).sites 0 r)
    fun x hx => LatticeSystem.mem_sites.mp hx
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
  have hR : (1 + r) ≠ 0 := by positivity
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd, pow_succ (1 + r) m]
  field_simp

/-! ## 2. The energy densities near the pole -/

variable {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)

/-- The one-body weight of the sphere. -/
noncomputable def sphereWeight (q : ℕ) (s : ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  s * (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ))) * φ z

lemma sphereEnergy_eq (q : ℕ) (s : ℝ) (z : ℂ) : F.sphereEnergy η q s φ z =
    pairEnergy ((2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))) (sphereWeight q s φ z)
      (smearOf F.a (allCoeff η q (Sphere.excitedVec q z)))
      (smearOf F.a (allCoeff η q (Sphere.coherentVec q z))) := rfl

lemma northEnergy_eq (q : ℕ) {s : ℝ} (hs : |s| ≤ 1) (z : ℂ) :
    ((F.northCoeffs hη hφ q).model s).energy z =
    pairEnergy ((2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))) (sphereWeight q s φ z)
      (smearOf F.a (northCoeff η q (Sphere.excitedVec q z) z))
      (smearOf F.a (northCoeff η q (Sphere.coherentVec q z) z)) := by
  have h1 : sphereWeight q s φ z =
      clamp s * (((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ)) * φ z) := by
    rw [sphereWeight, clamp_of_abs_le hs, mul_assoc]
  rw [h1]
  rfl

lemma abs_sphereWeights_le (hφ : Sphere.IsDisorder φ) (q : ℕ) {s : ℝ} (hs : |s| ≤ 1) (z : ℂ) :
    |(2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))| ≤ 1 ∧ |sphereWeight q s φ z| ≤ 1 := by
  have hpi := Real.pi_gt_three
  have h1 : |((q : ℝ) + 1) / (2 * Real.pi * (q : ℝ))| ≤ 1 ∧
      |(2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))| ≤ 1 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      refine ⟨abs_ratio_le (by positivity) ?_, abs_ratio_le (by positivity) ?_⟩ <;>
      · rw [abs_of_nonneg (by linarith)]
        nlinarith
  refine ⟨h1.2, ?_⟩
  rw [sphereWeight, abs_mul, abs_mul]
  exact mul_le_one₀ (mul_le_one₀ hs (abs_nonneg _) h1.1) (abs_nonneg _) (hφ.2 z)

/-- **The energy densities of the sphere and of its northern part have the same commutators** with
observables localized around the pole, up to `O(q^{-k-1})`, uniformly in the disorder. -/
theorem exists_density_close (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)
    (q : ℕ), 1 ≤ q → ∀ s : ℝ, |s| ≤ 1 → ∀ z : ℂ, InDisk q z → ∀ (C : ℝ) (B : 𝔅),
      (F.roof hη).LocBd 0 (2 * (k + 1)) C B →
      ‖(F.sphereEnergy η q s φ z * B - B * F.sphereEnergy η q s φ z) -
        (((F.northCoeffs hη hφ q).model s).energy z * B -
          B * ((F.northCoeffs hη hφ q).model s).energy z)‖ ≤ c * C * ((q : ℝ) ^ (k + 1))⁻¹ := by
  haveI := F.nontrivial_alg
  have hCAR := F.isCAR
  obtain ⟨Ct, hCt, htail⟩ := sphere_tail hη (2 * (k + 1))
  obtain ⟨b, hb, hdec⟩ := north_decay hη (2 * (k + 1) + 1)
  set dn := (F.roof hη).density with hdn
  refine ⟨8 * 4 ^ (k + 1) + 12 * Real.sqrt Ct + (72 * (Real.sqrt dn * b) + 16) * 64 ^ (k + 1),
    by positivity, fun {φ} hφ q hq s hs z hz C B hB => ?_⟩
  have hC := hB.pos
  have hBC := hB.norm_le
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨hw₂, hw₁⟩ := abs_sphereWeights_le hφ q hs z
  obtain ⟨hbv, hbu⟩ : (∀ s : Finset Slot, ∑ x ∈ s,
      ‖allCoeff η q (Sphere.coherentVec q z) x‖ ^ 2 ≤ 1) ∧ ∀ s : Finset Slot, ∑ x ∈ s,
        ‖allCoeff η q (Sphere.excitedVec q z) x‖ ^ 2 ≤ 1 := by
    simp only [norm_allCoeff]
    exact ⟨fun s => (sphere_bessel hη hq hz s).1, fun s => (sphere_bessel hη hq hz s).2⟩
  have hbv' := fun s => sum_northCoeff_le z s (hbv s)
  have hbu' := fun s => sum_northCoeff_le z s (hbu s)
  have hone : (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
  have n1 := norm_smearOf_le hCAR zero_le_one (u := allCoeff η q (Sphere.excitedVec q z))
    (by rwa [← hone])
  have n2 := norm_smearOf_le hCAR zero_le_one (u := allCoeff η q (Sphere.coherentVec q z))
    (by rwa [← hone])
  have n3 := norm_smearOf_le hCAR zero_le_one (u := northCoeff η q (Sphere.excitedVec q z) z)
    (by rwa [← hone])
  have n4 := norm_smearOf_le hCAR zero_le_one (u := northCoeff η q (Sphere.coherentVec q z) z)
    (by rwa [← hone])
  rw [F.northEnergy_eq hη hφ q hs z, F.sphereEnergy_eq]
  set E := pairEnergy ((2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))) (sphereWeight q s φ z)
    (smearOf F.a (allCoeff η q (Sphere.excitedVec q z)))
    (smearOf F.a (allCoeff η q (Sphere.coherentVec q z))) with hE
  set E' := pairEnergy ((2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ))) (sphereWeight q s φ z)
    (smearOf F.a (northCoeff η q (Sphere.excitedVec q z) z))
    (smearOf F.a (northCoeff η q (Sphere.coherentVec q z) z)) with hE'
  have hE2 : ‖E‖ ≤ 2 := norm_pairEnergy_le hw₂ hw₁ n1 n2
  have hE2' : ‖E'‖ ≤ 2 := norm_pairEnergy_le hw₂ hw₁ n3 n4
  have hcomm : ∀ (X M : 𝔅) (e m : ℝ), ‖X‖ ≤ e → ‖M‖ ≤ m → 0 ≤ e → ‖X * M - M * X‖ ≤ 2 * (e * m) := by
    intro X M e m h1 h2 he
    have h3 := (norm_mul_le X M).trans (mul_le_mul h1 h2 (norm_nonneg _) he)
    have h4 := (norm_mul_le M X).trans (mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2))
    refine (norm_sub_le _ _).trans ?_
    linarith [mul_comm e m]
  have hdiff : (E * B - B * E) - (E' * B - B * E') = (E - E') * B - B * (E - E') := by
    rw [sub_mul, mul_sub]
    abel
  have hqk : 0 < ((q : ℝ) ^ (k + 1))⁻¹ := by positivity
  set v := ((q : ℝ) ^ (k + 1))⁻¹ with hv
  have hsum : ∀ {x : ℝ}, x ≤ 8 * 4 ^ (k + 1) * C * v ∨ x ≤ 12 * Real.sqrt Ct * C * v ∨
      x ≤ (72 * (Real.sqrt dn * b) + 16) * 64 ^ (k + 1) * C * v →
      x ≤ (8 * 4 ^ (k + 1) + 12 * Real.sqrt Ct + (72 * (Real.sqrt dn * b) + 16) * 64 ^ (k + 1)) *
        C * v := by
    intro x hx
    have p1 : 0 ≤ 8 * 4 ^ (k + 1) * C * v := by positivity
    have p2 : 0 ≤ 12 * Real.sqrt Ct * C * v := by positivity
    have p3 : 0 ≤ (72 * (Real.sqrt dn * b) + 16) * 64 ^ (k + 1) * C * v := by positivity
    have p4 : (8 * 4 ^ (k + 1) + 12 * Real.sqrt Ct + (72 * (Real.sqrt dn * b) + 16) * 64 ^ (k + 1)) *
        C * v = 8 * 4 ^ (k + 1) * C * v + 12 * Real.sqrt Ct * C * v +
          (72 * (Real.sqrt dn * b) + 16) * 64 ^ (k + 1) * C * v := by ring
    rcases hx with hx | hx | hx <;> linarith
  refine hsum ?_
  by_cases hq5 : 5 ≤ q
  swap
  · -- small flux
    left
    rw [hdiff]
    refine (hcomm _ _ 4 C ((norm_sub_le _ _).trans (by linarith)) hBC (by norm_num)).trans ?_
    have h1 : (1 : ℝ) ≤ 4 ^ (k + 1) * v := by
      rw [hv, ← div_eq_mul_inv, one_le_div (by positivity)]
      have h2 : (q : ℝ) ≤ 4 := by exact_mod_cast (by omega : q ≤ 4)
      exact pow_le_pow_left₀ (by linarith) h2 _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * C)
    linarith
  by_cases hz2 : ‖z‖ ^ 2 ≤ (q : ℝ) / 16
  · -- points near the pole
    right; left
    have hδ : (Real.sqrt Ct * v) ^ 2 = Ct * ((q : ℝ) ^ (2 * (k + 1)))⁻¹ := by
      rw [mul_pow, Real.sq_sqrt hCt, hv, inv_pow, ← pow_mul, mul_comm (k + 1) 2]
    have h1 := norm_pairEnergy_sub_le hw₂ hw₁ n1 n2 n3 n4 (δ := Real.sqrt Ct * v)
      (norm_smearOf_sub_le hCAR (by positivity) hbu hbu' fun s => by
        rw [hδ]
        exact sum_sub_northCoeff_le hz (fun s hs => (htail q z s hq hz2 hs).2) s)
      (norm_smearOf_sub_le hCAR (by positivity) hbv hbv' fun s => by
        rw [hδ]
        exact sum_sub_northCoeff_le hz (fun s hs => (htail q z s hq hz2 hs).1) s)
    rw [hdiff]
    refine (hcomm _ _ _ C h1 hBC (by positivity)).trans (le_of_eq (by ring))
  · -- points far from the pole
    right; right
    have hz2' := not_le.mp hz2
    set r := Real.sqrt q / 8 with hr
    have hr0 : 0 ≤ r := by positivity
    set t := ((1 + r) ^ (2 * (k + 1)))⁻¹ with ht
    have ht0 : 0 < t := by positivity
    have htv : t ≤ 64 ^ (k + 1) * v := by
      have h1 : (q : ℝ) / 64 ≤ (1 + r) ^ 2 := by
        have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
        have h3 : r ^ 2 = q / 64 := by
          rw [hr]
          nlinarith
        nlinarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 (k + 1)
      rw [← pow_mul, div_pow] at h2
      rw [ht, hv, ← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
      exact h2
    obtain ⟨B₀, hB₀, hBB⟩ := hB.exists_near hr0
    rw [← ht] at hBB
    have hB₀n : ‖B₀‖ ≤ 3 * C := by
      have h1 : ‖B₀‖ ≤ ‖B‖ + ‖B - B₀‖ := by
        have := norm_sub_le B (B - B₀)
        rwa [sub_sub_cancel] at this
      have h2 : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      have h3 := mul_le_mul_of_nonneg_left h2 hC.le
      linarith
    have hu1 := F.sum_near_le hη hq5 hz2' (m := 2 * (k + 1)) hb fun x hx => (hdec q z x hq hz hx).2
    have hv1 := F.sum_near_le hη hq5 hz2' (m := 2 * (k + 1)) hb fun x hx => (hdec q z x hq hz hx).1
    rw [← hr, ← ht, ← hdn] at hu1 hv1
    have hδ0 : 0 ≤ Real.sqrt dn * b * t := by positivity
    have h1 := norm_comm_pairEnergy_le hw₂ hw₁ hCAR hδ0 hbu hbv hu1 hv1 hB₀
    have h2 := norm_comm_pairEnergy_le hw₂ hw₁ hCAR hδ0 hbu' hbv' (sum_northCoeff_le z _ hu1)
      (sum_northCoeff_le z _ hv1) hB₀
    rw [← hE] at h1
    rw [← hE'] at h2
    have h3 := hcomm (E - E') (B - B₀) 4 _ ((norm_sub_le _ _).trans (by linarith)) hBB (by norm_num)
    have h4 : (E * B - B * E) - (E' * B - B * E') = (E * B₀ - B₀ * E) - (E' * B₀ - B₀ * E') +
        ((E - E') * (B - B₀) - (B - B₀) * (E - E')) := by
      simp only [sub_mul, mul_sub]
      abel
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    have h5 := norm_sub_le (E * B₀ - B₀ * E) (E' * B₀ - B₀ * E')
    have h6 : 12 * (Real.sqrt dn * b * t) * ‖B₀‖ ≤ 12 * (Real.sqrt dn * b * t) * (3 * C) :=
      mul_le_mul_of_nonneg_left hB₀n (by positivity)
    have h7 : (72 * (Real.sqrt dn * b) + 16) * C * t ≤
        (72 * (Real.sqrt dn * b) + 16) * C * (64 ^ (k + 1) * v) :=
      mul_le_mul_of_nonneg_left htv (by positivity)
    calc _ ≤ 12 * (Real.sqrt dn * b * t) * (3 * C) + 12 * (Real.sqrt dn * b * t) * (3 * C) +
          2 * (4 * (2 * (C * t))) := by linarith
      _ = (72 * (Real.sqrt dn * b) + 16) * C * t := by ring
      _ ≤ _ := h7
      _ = _ := by ring

end SlotFermions

end LaughlinFQHE.Plane
