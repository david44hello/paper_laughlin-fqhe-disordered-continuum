/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Main11
public import LaughlinFQHE.Plane.Parity
public import LaughlinFQHE.Abstract.LocalIntegral

/-!
# Locality of products, integrals and smeared fields, and commutators at a distance
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

namespace Abstract.LatticeSystem

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι] {Λ : LatticeSystem ι I 𝔅}
  {p : ℂ} {D : ℕ} {C K : ℝ} {A B : 𝔅}

/-- The distance to a disk algebra can be approached with any positive tolerance. -/
private lemma exists_disk_approximation (center : ℂ) (radius : ℝ) (observable : 𝔅)
    {tolerance : ℝ} (htolerance : 0 < tolerance) :
    ∃ approximant ∈ Λ.loc (Λ.sites center radius),
      ‖observable - approximant‖ < Λ.far center radius observable + tolerance := by
  have hnonempty : (Λ.loc (Λ.sites center radius) : Set 𝔅).Nonempty :=
    ⟨0, (Λ.loc _).zero_mem⟩
  have hnear :
      Metric.infDist observable (Λ.loc (Λ.sites center radius) : Set 𝔅) <
        Λ.far center radius observable + tolerance := by
    change Λ.far center radius observable < _
    exact lt_add_of_pos_right _ htolerance
  have hexists :
      ∃ approximant ∈ Λ.loc (Λ.sites center radius),
        dist observable approximant < Λ.far center radius observable + tolerance := by
    first
    | exact (Metric.infDist_lt_iff hnonempty).mp hnear
    | exact Metric.infDist_lt_iff.mp hnear
  simpa only [dist_eq_norm] using hexists

/-- Taking adjoints cannot increase the distance to a disk algebra. -/
private lemma far_star_le (center : ℂ) (radius : ℝ) (observable : 𝔅) :
    Λ.far center radius (star observable) ≤ Λ.far center radius observable := by
  apply le_of_forall_pos_le_add
  intro tolerance htolerance
  obtain ⟨approximant, hmem, hnear⟩ :=
    exists_disk_approximation (Λ := Λ) center radius observable htolerance
  have hstarMem : star approximant ∈ Λ.loc (Λ.sites center radius) :=
    star_mem hmem
  calc
    Λ.far center radius (star observable) ≤
        dist (star observable) (star approximant) := by
      change Metric.infDist (star observable)
        (Λ.loc (Λ.sites center radius) : Set 𝔅) ≤ _
      exact Metric.infDist_le_dist_of_mem hstarMem
    _ = ‖observable - approximant‖ := by
      rw [dist_eq_norm, ← star_sub, norm_star]
    _ ≤ Λ.far center radius observable + tolerance := hnear.le

/-- The adjoint of a localized observable is localized. -/
theorem LocBd.star (h : Λ.LocBd p D C A) : Λ.LocBd p D C (star A) := by
  refine ⟨h.1, ?_, ?_⟩
  · simpa only [norm_star] using h.norm_le
  · intro radius hradius
    exact (far_star_le (Λ := Λ) p radius A).trans (h.3 radius hradius)

/-- The product error is controlled by the two approximation errors. -/
private lemma norm_mul_difference_bound (left right leftApprox rightApprox : 𝔅) :
    ‖left * right - leftApprox * rightApprox‖ ≤
      ‖left‖ * ‖right - rightApprox‖ +
        ‖left - leftApprox‖ * (‖right‖ + ‖right - rightApprox‖) := by
  have hrightApprox :
      ‖rightApprox‖ ≤ ‖right‖ + ‖right - rightApprox‖ := by
    calc
      ‖rightApprox‖ = ‖right - (right - rightApprox)‖ := by
        congr 1 <;> abel
      _ ≤ _ := norm_sub_le _ _
  have hdecomposition :
      left * right - leftApprox * rightApprox =
        left * (right - rightApprox) + (left - leftApprox) * rightApprox := by
    noncomm_ring
  calc
    ‖left * right - leftApprox * rightApprox‖ =
        ‖left * (right - rightApprox) + (left - leftApprox) * rightApprox‖ := by
      rw [hdecomposition]
    _ ≤ ‖left * (right - rightApprox)‖ +
        ‖(left - leftApprox) * rightApprox‖ := norm_add_le _ _
    _ ≤ ‖left‖ * ‖right - rightApprox‖ +
        ‖left - leftApprox‖ * ‖rightApprox‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ _ :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hrightApprox (norm_nonneg _))

/-- Approximating both factors gives a distance estimate with a positive tolerance. -/
private lemma far_mul_le_tolerance (center : ℂ) (radius : ℝ) (left right : 𝔅)
    {tolerance : ℝ} (htolerance : 0 < tolerance) :
    Λ.far center radius (left * right) ≤
      ‖left‖ * (Λ.far center radius right + tolerance) +
        (Λ.far center radius left + tolerance) *
          (‖right‖ + (Λ.far center radius right + tolerance)) := by
  obtain ⟨leftApprox, hleftMem, hleftError⟩ :=
    exists_disk_approximation (Λ := Λ) center radius left htolerance
  obtain ⟨rightApprox, hrightMem, hrightError⟩ :=
    exists_disk_approximation (Λ := Λ) center radius right htolerance
  have hleftNonneg : 0 ≤ Λ.far center radius left + tolerance :=
    (norm_nonneg _).trans hleftError.le
  calc
    Λ.far center radius (left * right) ≤
        ‖left * right - leftApprox * rightApprox‖ := by
      change Metric.infDist (left * right)
        (Λ.loc (Λ.sites center radius) : Set 𝔅) ≤ _
      simpa only [dist_eq_norm] using
        (Metric.infDist_le_dist_of_mem
          ((Λ.loc _).mul_mem hleftMem hrightMem) :
          Metric.infDist (left * right)
              (Λ.loc (Λ.sites center radius) : Set 𝔅) ≤
            dist (left * right) (leftApprox * rightApprox))
    _ ≤ ‖left‖ * ‖right - rightApprox‖ +
        ‖left - leftApprox‖ * (‖right‖ + ‖right - rightApprox‖) :=
      norm_mul_difference_bound left right leftApprox rightApprox
    _ ≤ _ :=
      add_le_add
        (mul_le_mul_of_nonneg_left hrightError.le (norm_nonneg left))
        (mul_le_mul hleftError.le (add_le_add le_rfl hrightError.le)
          (by positivity) hleftNonneg)

/-- Letting the approximation tolerance tend to zero gives the product distance bound. -/
private lemma far_mul_le_polynomial (center : ℂ) (radius : ℝ) (left right : 𝔅) :
    Λ.far center radius (left * right) ≤
      ‖left‖ * Λ.far center radius right +
        Λ.far center radius left * (‖right‖ + Λ.far center radius right) := by
  have hcontinuous :
      Continuous (fun tolerance : ℝ =>
        ‖left‖ * (Λ.far center radius right + tolerance) +
          (Λ.far center radius left + tolerance) *
            (‖right‖ + (Λ.far center radius right + tolerance))) := by
    fun_prop
  have hlimit :
      Tendsto (fun tolerance : ℝ =>
        ‖left‖ * (Λ.far center radius right + tolerance) +
          (Λ.far center radius left + tolerance) *
            (‖right‖ + (Λ.far center radius right + tolerance)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (‖left‖ * Λ.far center radius right +
          Λ.far center radius left * (‖right‖ + Λ.far center radius right))) := by
    simpa only [add_zero] using
      ((hcontinuous.tendsto (0 : ℝ)).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlimit ?_
  filter_upwards [self_mem_nhdsWithin] with tolerance htolerance
  exact far_mul_le_tolerance (Λ := Λ) center radius left right htolerance

/-- The product distance bound has the required localization constant. -/
private lemma product_localization_far_bound
    (h : Λ.LocBd p D C A) (h' : Λ.LocBd p D K B)
    {radius : ℝ} (hradius : 0 ≤ radius) :
    Λ.far p radius (A * B) ≤ 3 * (C * K) * ((1 + radius) ^ D)⁻¹ := by
  have hC : 0 < C := h.1
  have hpower : 1 ≤ (1 + radius) ^ D := by
    first
    | exact one_le_pow₀ (by linarith)
    | exact one_le_pow₀ (by linarith) D
  have hdecay : ((1 + radius) ^ D)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpower)
  have hdecayNonneg : 0 ≤ ((1 + radius) ^ D)⁻¹ := by positivity
  have hfarRightNonneg : 0 ≤ Λ.far p radius B := by
    rw [far_eq_norm]
    exact norm_nonneg _
  have hfarRight : Λ.far p radius B ≤ K :=
    (h'.3 radius hradius).trans (mul_le_of_le_one_right h'.1.le hdecay)
  calc
    Λ.far p radius (A * B) ≤
        ‖A‖ * Λ.far p radius B +
          Λ.far p radius A * (‖B‖ + Λ.far p radius B) :=
      far_mul_le_polynomial (Λ := Λ) p radius A B
    _ ≤ C * (K * ((1 + radius) ^ D)⁻¹) +
        (C * ((1 + radius) ^ D)⁻¹) * (K + K) :=
      add_le_add
        (mul_le_mul h.norm_le (h'.3 radius hradius) hfarRightNonneg hC.le)
        (mul_le_mul (h.3 radius hradius) (add_le_add h'.norm_le hfarRight)
          (add_nonneg (norm_nonneg B) hfarRightNonneg)
          (mul_nonneg hC.le hdecayNonneg))
    _ = 3 * (C * K) * ((1 + radius) ^ D)⁻¹ := by ring

/-- The product of two localized observables is localized. -/
theorem LocBd.mul (h : Λ.LocBd p D C A) (h' : Λ.LocBd p D K B) :
    Λ.LocBd p D (3 * (C * K)) (A * B) := by
  have hC : 0 < C := h.1
  have hK : 0 < K := h'.1
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      ‖A * B‖ ≤ C * K :=
        (norm_mul_le _ _).trans
          (mul_le_mul h.norm_le h'.norm_le (norm_nonneg B) hC.le)
      _ ≤ 3 * (C * K) := by nlinarith [mul_pos hC hK]
  · intro radius hradius
    exact product_localization_far_bound h h' hradius

/-- The integral of a family of localized observables is localized. -/
theorem LocBd.integral_family {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → 𝔅} {c : X → ℝ}
    (hf : Integrable f μ) (hc : Integrable c μ) (h : ∀ x, ‖f x‖ ≤ c x)
    (h' : ∀ x r, 0 ≤ r → Λ.far p r (f x) ≤ c x * ((1 + r) ^ D)⁻¹) {M : ℝ} (hM : 0 < M)
    (hle : ∫ x, c x ∂μ ≤ M) : Λ.LocBd p D M (∫ x, f x ∂μ) := by
  refine ⟨hM, ?_, ?_⟩
  · calc
      ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, c x ∂μ := integral_mono hf.norm hc h
      _ ≤ M := hle
  · intro radius hradius
    let quotientMap := (Λ.diskSpace p radius).mkQL
    have hquotientIntegrable : Integrable (fun x => quotientMap (f x)) μ :=
      quotientMap.integrable_comp hf
    have hmap :
        quotientMap (∫ x, f x ∂μ) = ∫ x, quotientMap (f x) ∂μ := by
      first
      | exact (quotientMap.integral_comp_comm hf).symm
      | exact quotientMap.integral_comp_comm hf
    have hpointwise :
        ∀ x, ‖quotientMap (f x)‖ ≤ c x * ((1 + radius) ^ D)⁻¹ := by
      intro x
      simpa only [far_eq_norm, quotientMap] using h' x radius hradius
    calc
      Λ.far p radius (∫ x, f x ∂μ) =
          ‖∫ x, quotientMap (f x) ∂μ‖ := by
        rw [far_eq_norm]
        change ‖quotientMap (∫ x, f x ∂μ)‖ = _
        rw [hmap]
      _ ≤ ∫ x, ‖quotientMap (f x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, c x * ((1 + radius) ^ D)⁻¹ ∂μ :=
        integral_mono hquotientIntegrable.norm (hc.mul_const _) hpointwise
      _ = (∫ x, c x ∂μ) * ((1 + radius) ^ D)⁻¹ := by rw [integral_mul_const]
      _ ≤ M * ((1 + radius) ^ D)⁻¹ :=
        mul_le_mul_of_nonneg_right hle (by positivity)

/-- Localization supplies a disk approximant with controlled error and norm. -/
private lemma localized_disk_approximation (h : Λ.LocBd p D C A)
    {radius : ℝ} (hradius : 0 ≤ radius) :
    ∃ approximant ∈ Λ.loc (Λ.sites p radius),
      ‖A - approximant‖ ≤ 2 * (C * ((1 + radius) ^ D)⁻¹) ∧
        ‖approximant‖ ≤ 3 * C := by
  have hC : 0 < C := h.1
  have hpower : 1 ≤ (1 + radius) ^ D := by
    first
    | exact one_le_pow₀ (by linarith)
    | exact one_le_pow₀ (by linarith) D
  have hdecay : ((1 + radius) ^ D)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpower)
  have htolerance : 0 < C * ((1 + radius) ^ D)⁻¹ := by positivity
  obtain ⟨approximant, hmem, hnear⟩ :=
    exists_disk_approximation (Λ := Λ) p radius A htolerance
  have herror : ‖A - approximant‖ ≤ 2 * (C * ((1 + radius) ^ D)⁻¹) := by
    linarith [h.3 radius hradius]
  refine ⟨approximant, hmem, herror, ?_⟩
  calc
    ‖approximant‖ = ‖A - (A - approximant)‖ := by
      congr 1 <;> abel
    _ ≤ ‖A‖ + ‖A - approximant‖ := norm_sub_le _ _
    _ ≤ C + 2 * (C * ((1 + radius) ^ D)⁻¹) :=
      add_le_add h.norm_le herror
    _ ≤ 3 * C := by
      nlinarith [mul_le_of_le_one_right hC.le hdecay]

end Abstract.LatticeSystem

namespace Plane.SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- A scalar multiple of a slot mode has norm at most the coefficient norm. -/
private lemma norm_smear_term_le (coefficient : ℂ) (site : Slot) :
    ‖coefficient • F.a site‖ ≤ ‖coefficient‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg coefficient) (F.isCAR.norm_mode_le site)

/-- Outside a disk, inverse decay splits into a radius factor and a fourth-power weight. -/
private lemma smear_inverse_decay_split {radius distance : ℝ}
    (hradius : 0 ≤ radius) (hdistance : radius ≤ distance) (order : ℕ) :
    ((1 + distance) ^ (order + 4))⁻¹ ≤
      ((1 + radius) ^ order)⁻¹ * ((1 + distance) ^ 4)⁻¹ := by
  have hpower : (1 + radius) ^ order ≤ (1 + distance) ^ order :=
    pow_le_pow_left₀ (by linarith) (by linarith) order
  calc
    ((1 + distance) ^ (order + 4))⁻¹ =
        ((1 + distance) ^ order)⁻¹ * ((1 + distance) ^ 4)⁻¹ := by
      simp only [pow_add, mul_inv_rev]
      ring
    _ ≤ ((1 + radius) ^ order)⁻¹ * ((1 + distance) ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos (by linarith) order) hpower) (by positivity)

/-- Each smeared mode outside a disk satisfies the split decay estimate. -/
private lemma norm_smear_term_decay (order : ℕ) {center : ℂ} {bound : ℝ}
    {coefficients : Slot → ℂ} (hbound : 0 ≤ bound)
    (hcoefficients : ∀ site, ‖coefficients site‖ ≤
      bound * ((1 + ‖center - site.center‖) ^ (order + 4))⁻¹)
    {radius : ℝ} (hradius : 0 ≤ radius) (site : Slot)
    (hsite : radius ≤ ‖center - site.center‖) :
    ‖coefficients site • F.a site‖ ≤
      (bound * ((1 + radius) ^ order)⁻¹) *
        ((1 + ‖center - site.center‖) ^ 4)⁻¹ := by
  calc
    ‖coefficients site • F.a site‖ ≤ ‖coefficients site‖ :=
      norm_smear_term_le F (coefficients site) site
    _ ≤ bound * ((1 + ‖center - site.center‖) ^ (order + 4))⁻¹ :=
      hcoefficients site
    _ ≤ bound * (((1 + radius) ^ order)⁻¹ *
        ((1 + ‖center - site.center‖) ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (smear_inverse_decay_split hradius hsite order) hbound
    _ = _ := by ring

/-- A fourth-power pointwise bound controls every finite sum of term norms. -/
private lemma smear_finite_norm_sum_le (center : ℂ) (indices : Finset Slot)
    {bound : ℝ} (hbound : 0 ≤ bound) {terms : Slot → 𝔅}
    (hterms : ∀ site, ‖terms site‖ ≤
      bound * ((1 + ‖center - site.center‖) ^ 4)⁻¹) :
    ∑ site ∈ indices, ‖terms site‖ ≤ bound * (F.roof hη).latticeConst := by
  have hlattice := (F.roof hη).sum_inv_four_le center indices
  change (∑ site ∈ indices, ((1 + ‖center - site.center‖) ^ 4)⁻¹) ≤
    (F.roof hη).latticeConst at hlattice
  calc
    ∑ site ∈ indices, ‖terms site‖ ≤
        ∑ site ∈ indices, bound * ((1 + ‖center - site.center‖) ^ 4)⁻¹ :=
      Finset.sum_le_sum fun site _ => hterms site
    _ = bound * ∑ site ∈ indices, ((1 + ‖center - site.center‖) ^ 4)⁻¹ := by
      rw [Finset.mul_sum]
    _ ≤ bound * (F.roof hη).latticeConst :=
      mul_le_mul_of_nonneg_left hlattice hbound

/-- The coefficient decay bounds all finite partial sums of the smeared-mode norms. -/
private lemma smear_norms_partial_sum_le (order : ℕ) {center : ℂ} {bound : ℝ}
    {coefficients : Slot → ℂ} (hbound : 0 ≤ bound)
    (hcoefficients : ∀ site, ‖coefficients site‖ ≤
      bound * ((1 + ‖center - site.center‖) ^ (order + 4))⁻¹)
    (indices : Finset Slot) :
    ∑ site ∈ indices, ‖coefficients site • F.a site‖ ≤
      bound * (F.roof hη).latticeConst := by
  apply smear_finite_norm_sum_le F hη center indices hbound
  intro site
  simpa only [add_zero, one_pow, inv_one, mul_one] using
    (norm_smear_term_decay F order hbound hcoefficients
      (radius := 0) le_rfl site (norm_nonneg _))

/-- The part of a finite smeared sum supported in a disk belongs to its local algebra. -/
private lemma smear_disk_part_mem (center : ℂ) (radius : ℝ)
    (coefficients : Slot → ℂ) (indices : Finset Slot) :
    (∑ site ∈ indices, if site ∈ (F.roof hη).sites center radius then
      coefficients site • F.a site else 0) ∈
        (F.roof hη).loc ((F.roof hη).sites center radius) := by
  classical
  refine ((F.roof hη).loc _).sum_mem fun site _ => ?_
  by_cases hsite : site ∈ (F.roof hη).sites center radius
  · rw [if_pos hsite]
    refine ((F.roof hη).loc _).smul_mem ?_ _
    change F.a site ∈ Abstract.modeAlgebra F.a ((F.roof hη).sites center radius)
    first
    | exact Abstract.mode_mem F.a hsite
    | exact Abstract.mode_mem F.a site hsite
    | apply Abstract.mode_mem
      exact hsite
  · rw [if_neg hsite]
    exact ((F.roof hη).loc _).zero_mem

/-- Removing the disk part of a finite smeared sum leaves a uniformly decaying tail. -/
private lemma smear_partial_tail_le (order : ℕ) {center : ℂ} {bound : ℝ}
    {coefficients : Slot → ℂ} (hbound : 0 ≤ bound)
    (hcoefficients : ∀ site, ‖coefficients site‖ ≤
      bound * ((1 + ‖center - site.center‖) ^ (order + 4))⁻¹)
    (indices : Finset Slot) {radius : ℝ} (hradius : 0 ≤ radius) :
    ‖(∑ site ∈ indices, coefficients site • F.a site) -
      (∑ site ∈ indices, if site ∈ (F.roof hη).sites center radius then
        coefficients site • F.a site else 0)‖ ≤
      (bound * ((1 + radius) ^ order)⁻¹) * (F.roof hη).latticeConst := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans
    (smear_finite_norm_sum_le F hη center indices (by positivity) ?_)
  intro site
  by_cases hsite : site ∈ (F.roof hη).sites center radius
  · simp only [if_pos hsite, sub_self, norm_zero]
    positivity
  · rw [if_neg hsite, sub_zero]
    have houtside : ¬ ‖site.center - center‖ ≤ radius := by
      intro hdistance
      apply hsite
      exact Abstract.LatticeSystem.mem_sites.mpr hdistance
    rw [norm_sub_rev] at houtside
    exact norm_smear_term_decay F order hbound hcoefficients hradius site
      (lt_of_not_ge houtside).le

/-- The disk part witnesses the distance bound for a finite smeared sum. -/
private lemma smear_partial_far_le (order : ℕ) {center : ℂ} {bound : ℝ}
    {coefficients : Slot → ℂ} (hbound : 0 ≤ bound)
    (hcoefficients : ∀ site, ‖coefficients site‖ ≤
      bound * ((1 + ‖center - site.center‖) ^ (order + 4))⁻¹)
    (indices : Finset Slot) {radius : ℝ} (hradius : 0 ≤ radius) :
    (F.roof hη).far center radius (∑ site ∈ indices, coefficients site • F.a site) ≤
      (bound * ((1 + radius) ^ order)⁻¹) * (F.roof hη).latticeConst := by
  refine le_trans ?_
    (smear_partial_tail_le F hη order hbound hcoefficients indices hradius)
  change Metric.infDist (∑ site ∈ indices, coefficients site • F.a site)
    ((F.roof hη).loc ((F.roof hη).sites center radius) : Set 𝔅) ≤ _
  simpa only [dist_eq_norm] using
    (Metric.infDist_le_dist_of_mem
      (smear_disk_part_mem F hη center radius coefficients indices) :
      Metric.infDist (∑ site ∈ indices, coefficients site • F.a site)
        ((F.roof hη).loc ((F.roof hη).sites center radius) : Set 𝔅) ≤ _)

/-- Every finite partial smeared sum has the same localization constant. -/
private lemma smear_partial_locBd (order : ℕ) {center : ℂ} {bound : ℝ}
    {coefficients : Slot → ℂ} (hbound : 0 < bound)
    (hcoefficients : ∀ site, ‖coefficients site‖ ≤
      bound * ((1 + ‖center - site.center‖) ^ (order + 4))⁻¹)
    (indices : Finset Slot) :
    (F.roof hη).LocBd center order (((F.roof hη).latticeConst + 1) * bound)
      (∑ site ∈ indices, coefficients site • F.a site) := by
  have hlatticeNonneg : 0 ≤ (F.roof hη).latticeConst := by
    simpa using (F.roof hη).sum_inv_four_le (0 : ℂ) (∅ : Finset Slot)
  refine ⟨mul_pos (by linarith) hbound, ?_, ?_⟩
  · calc
      ‖∑ site ∈ indices, coefficients site • F.a site‖ ≤
          ∑ site ∈ indices, ‖coefficients site • F.a site‖ := norm_sum_le _ _
      _ ≤ bound * (F.roof hη).latticeConst :=
        smear_norms_partial_sum_le F hη order hbound.le hcoefficients indices
      _ ≤ ((F.roof hη).latticeConst + 1) * bound := by nlinarith
  · intro radius hradius
    calc
      (F.roof hη).far center radius
          (∑ site ∈ indices, coefficients site • F.a site) ≤
          (bound * ((1 + radius) ^ order)⁻¹) * (F.roof hη).latticeConst :=
        smear_partial_far_le F hη order hbound.le hcoefficients indices hradius
      _ ≤ (((F.roof hη).latticeConst + 1) * bound) *
          ((1 + radius) ^ order)⁻¹ := by
        have hnonneg : 0 ≤ bound * ((1 + radius) ^ order)⁻¹ := by positivity
        nlinarith only [hnonneg]

/-- A smeared field with decaying coefficients is localized. -/
theorem locBd_smear (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (z : ℂ) (C : ℝ) (u : Slot → ℂ), 0 < C →
    (∀ x, ‖u x‖ ≤ C * ((1 + ‖z - x.center‖) ^ (D + 4))⁻¹) →
      (Summable fun x => u x • F.a x) ∧ (F.roof hη).LocBd z D (c * C) (∑' x, u x • F.a x) := by
  classical
  have hlatticeNonneg : 0 ≤ (F.roof hη).latticeConst := by
    simpa using (F.roof hη).sum_inv_four_le (0 : ℂ) (∅ : Finset Slot)
  refine ⟨(F.roof hη).latticeConst + 1, by linarith, ?_⟩
  intro center bound coefficients hbound hcoefficients
  have hnorm : Summable fun site => ‖coefficients site • F.a site‖ :=
    summable_of_sum_le (fun site => norm_nonneg _)
      (fun indices =>
        smear_norms_partial_sum_le F hη D hbound.le hcoefficients indices)
  have hsum : Summable fun site => coefficients site • F.a site := hnorm.of_norm
  refine ⟨hsum, ?_⟩
  exact Abstract.LatticeSystem.LocBd.of_tendsto
    (fun indices : Finset Slot =>
      smear_partial_locBd F hη D hbound hcoefficients indices)
    hsum.hasSum

/-- A neutral observable equals its even part. -/
private lemma evenPart_of_neutral {observable : 𝔅} (hneutral : F.IsNeutral observable) :
    F.evenPart observable = observable := by
  have hparity : F.parity observable = observable := hneutral Real.pi
  rw [evenPart, hparity, ← two_smul ℂ observable, smul_smul]
  norm_num

/-- Disks of radius one third of the center distance have disjoint sites. -/
private lemma roof_third_sites_disjoint {firstCenter secondCenter : ℂ}
    (hcenters : firstCenter ≠ secondCenter) :
    Disjoint
      ((F.roof hη).sites firstCenter (‖firstCenter - secondCenter‖ / 3))
      ((F.roof hη).sites secondCenter (‖firstCenter - secondCenter‖ / 3)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro site hfirst hsecond
  rw [Abstract.LatticeSystem.mem_sites] at hfirst hsecond
  change ‖site.center - firstCenter‖ ≤ ‖firstCenter - secondCenter‖ / 3 at hfirst
  change ‖site.center - secondCenter‖ ≤ ‖firstCenter - secondCenter‖ / 3 at hsecond
  have htriangle :=
    norm_sub_le_norm_sub_add_norm_sub firstCenter site.center secondCenter
  rw [norm_sub_rev firstCenter site.center] at htriangle
  have hdistance : 0 < ‖firstCenter - secondCenter‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hcenters)
  linarith

/-- Decay at one third of the distance costs at most a factor of four per order. -/
private lemma third_decay_le_four {distance : ℝ} (hdistance : 0 ≤ distance) (order : ℕ) :
    ((1 + distance / 3) ^ order)⁻¹ ≤
      4 ^ order * ((1 + distance) ^ order)⁻¹ := by
  have hbase : 1 + distance ≤ 4 * (1 + distance / 3) := by linarith
  have hpower :=
    pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + distance) hbase order
  have hdivision :
      (1 : ℝ) / ((1 + distance / 3) ^ order) ≤
        (4 : ℝ) ^ order / ((1 + distance) ^ order) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).2
      (by simpa only [one_mul, mul_pow] using hpower)
  simpa only [one_div, div_eq_mul_inv, one_mul] using hdivision

/-- The elementary commutator bound uses only the localization norm bounds. -/
private lemma norm_commutator_le_localization {order : ℕ} {firstCenter secondCenter : ℂ}
    {leftBound rightBound : ℝ} {left right : 𝔅}
    (hleft : (F.roof hη).LocBd firstCenter order leftBound left)
    (hright : (F.roof hη).LocBd secondCenter order rightBound right) :
    ‖left * right - right * left‖ ≤ 2 * (leftBound * rightBound) := by
  have hforward : ‖left * right‖ ≤ leftBound * rightBound :=
    (norm_mul_le _ _).trans
      (mul_le_mul hleft.norm_le hright.norm_le (norm_nonneg right) hleft.1.le)
  have hbackward : ‖right * left‖ ≤ rightBound * leftBound :=
    (norm_mul_le _ _).trans
      (mul_le_mul hright.norm_le hleft.norm_le (norm_nonneg left) hright.1.le)
  calc
    ‖left * right - right * left‖ ≤ ‖left * right‖ + ‖right * left‖ :=
      norm_sub_le _ _
    _ ≤ leftBound * rightBound + rightBound * leftBound :=
      add_le_add hforward hbackward
    _ = 2 * (leftBound * rightBound) := by ring

/-- Local approximants and parity give the commutator estimate at the third radius. -/
private lemma neutral_comm_third {order : ℕ} {firstCenter secondCenter : ℂ}
    (hcenters : firstCenter ≠ secondCenter) {leftBound rightBound : ℝ} {left right : 𝔅}
    (hleft : (F.roof hη).LocBd firstCenter order leftBound left)
    (hright : (F.roof hη).LocBd secondCenter order rightBound right)
    (hleftNeutral : F.IsNeutral left) (hrightNeutral : F.IsNeutral right) :
    ‖left * right - right * left‖ ≤
      24 * (leftBound * rightBound) *
        ((1 + ‖firstCenter - secondCenter‖ / 3) ^ order)⁻¹ := by
  have hradius : 0 ≤ ‖firstCenter - secondCenter‖ / 3 := by positivity
  obtain ⟨leftApprox, hleftMem, hleftError, hleftNorm⟩ :=
    Abstract.LatticeSystem.localized_disk_approximation hleft hradius
  obtain ⟨rightApprox, hrightMem, hrightError, hrightNorm⟩ :=
    Abstract.LatticeSystem.localized_disk_approximation hright hradius
  have hleftBound : ‖left‖ ≤ 3 * leftBound := by
    linarith [hleft.norm_le, hleft.1]
  have hrightBound : ‖right‖ ≤ 3 * rightBound := by
    linarith [hright.norm_le, hright.1]
  have hcomm :=
    (F.parity_comm_le (roof_third_sites_disjoint F hη hcenters)
      hleftMem hrightMem hleftError hrightError
      hleftBound hleftNorm hrightBound hrightNorm).1
  rw [evenPart_of_neutral F hleftNeutral, evenPart_of_neutral F hrightNeutral] at hcomm
  calc
    ‖left * right - right * left‖ ≤
        2 * ((2 * (leftBound *
          ((1 + ‖firstCenter - secondCenter‖ / 3) ^ order)⁻¹)) * (3 * rightBound) +
          (3 * leftBound) * (2 * (rightBound *
            ((1 + ‖firstCenter - secondCenter‖ / 3) ^ order)⁻¹))) := hcomm
    _ = 24 * (leftBound * rightBound) *
        ((1 + ‖firstCenter - secondCenter‖ / 3) ^ order)⁻¹ := by ring

/-- Commutators of neutral localized observables at a distance. -/
theorem norm_comm_le_of_neutral (D : ℕ) {z w : ℂ} {C K : ℝ} {A B : 𝔅}
    (hA : (F.roof hη).LocBd z D C A) (hB : (F.roof hη).LocBd w D K B)
    (hA' : F.IsNeutral A) (hB' : F.IsNeutral B) :
    ‖A * B - B * A‖ ≤ 32 * 4 ^ D * (C * K) * ((1 + ‖z - w‖) ^ D)⁻¹ := by
  have hC : 0 < C := hA.1
  have hK : 0 < K := hB.1
  have hproduct : 0 ≤ C * K := by positivity
  by_cases hcenters : z = w
  · have hnorm := norm_commutator_le_localization F hη hA hB
    have hpower : 1 ≤ (4 : ℝ) ^ D := by
      first
      | exact one_le_pow₀ (by norm_num)
      | exact one_le_pow₀ (by norm_num) D
    have hscale := mul_le_mul_of_nonneg_right hpower hproduct
    have hbound : ‖A * B - B * A‖ ≤ 32 * 4 ^ D * (C * K) := by
      nlinarith
    simpa only [hcenters, sub_self, norm_zero, add_zero, one_pow, inv_one, mul_one]
      using hbound
  · have hlocal := neutral_comm_third F hη hcenters hA hB hA' hB'
    have hdecay := third_decay_le_four (norm_nonneg (z - w)) D
    calc
      ‖A * B - B * A‖ ≤
          24 * (C * K) * ((1 + ‖z - w‖ / 3) ^ D)⁻¹ := hlocal
      _ ≤ 24 * (C * K) * (4 ^ D * ((1 + ‖z - w‖) ^ D)⁻¹) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ ≤ 32 * 4 ^ D * (C * K) * ((1 + ‖z - w‖) ^ D)⁻¹ := by
        have hnonneg :
            0 ≤ (4 : ℝ) ^ D * (C * K) * ((1 + ‖z - w‖) ^ D)⁻¹ := by
          positivity
        nlinarith

end Plane.SlotFermions

end LaughlinFQHE
