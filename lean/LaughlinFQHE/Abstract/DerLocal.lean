/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Converge

/-! # The derivation of a lattice system keeps localized observables -/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology

namespace LatticeSystem

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι] [Nonempty I]

/-- Nonnegative radii give powers bounded below by one. -/
private lemma radius_pow_one_le {radius : ℝ} (hradius : 0 ≤ radius) (order : ℕ) :
    1 ≤ (1 + radius) ^ order := by
  induction order with
  | zero => simp
  | succ order inductionHypothesis =>
      rw [pow_succ]
      have hproduct :=
        mul_nonneg (le_trans zero_le_one inductionHypothesis) hradius
      nlinarith

/-- The inverse decay factor is at most one. -/
private lemma radius_inv_pow_le_one {radius : ℝ} (hradius : 0 ≤ radius) (order : ℕ) :
    ((1 + radius) ^ order)⁻¹ ≤ 1 := by
  have hpositive : 0 < (1 + radius) ^ order := by positivity
  rw [← one_div, div_le_iff₀ hpositive, one_mul]
  exact radius_pow_one_le hradius order

/-- Increasing a disk radius increases its finite set of sites. -/
private lemma disk_sites_mono (system : LatticeSystem ι I 𝔅)
    {center : ℂ} {innerRadius outerRadius : ℝ}
    (hradii : innerRadius ≤ outerRadius) :
    system.sites center innerRadius ⊆ system.sites center outerRadius := by
  intro site hsite
  exact mem_sites.mpr ((mem_sites.mp hsite).trans hradii)

/-- An observable supported in a disk has an explicit localization constant. -/
private lemma disk_locBd (system : LatticeSystem ι I 𝔅)
    {center : ℂ} {radius bound : ℝ} {observable : 𝔅}
    (hradius : 0 ≤ radius) (hbound : 0 < bound) (hnorm : ‖observable‖ ≤ bound)
    (hlocal : observable ∈ system.loc (system.sites center radius)) (order : ℕ) :
    system.LocBd center order (bound * (1 + radius) ^ order) observable := by
  have hpower := radius_pow_one_le hradius order
  refine ⟨by positivity, hnorm.trans ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left hpower hbound.le
  · intro queryRadius hqueryRadius
    by_cases hlarge : radius ≤ queryRadius
    · have hmem := system.loc_mono _ _ (disk_sites_mono system hlarge) hlocal
      have hfar : system.far center queryRadius observable ≤ 0 := by
        simpa only [sub_self, norm_zero] using
          (system.far_le_of_mem (A := observable) hmem)
      exact hfar.trans (by positivity)
    · have hfar : system.far center queryRadius observable ≤ ‖observable‖ := by
        simpa only [sub_zero] using
          (system.far_le_of_mem (A := observable)
            (show (0 : 𝔅) ∈ system.loc (system.sites center queryRadius) from zero_mem _))
      have hpowers : (1 + queryRadius) ^ order ≤ (1 + radius) ^ order := by
        gcongr <;> linarith
      have hqueryPower : 0 < (1 + queryRadius) ^ order := by positivity
      have hscale :
          bound ≤ (bound * (1 + radius) ^ order) * ((1 + queryRadius) ^ order)⁻¹ := by
        apply (le_mul_inv_iff₀ hqueryPower).2
        exact mul_le_mul_of_nonneg_left hpowers hbound.le
      exact hfar.trans (hnorm.trans hscale)

/-- The near observable supplied by localization has norm at most three times the constant. -/
private lemma near_norm_le_three (system : LatticeSystem ι I 𝔅)
    {center : ℂ} {order : ℕ} {bound radius : ℝ} {observable localObservable : 𝔅}
    (hlocalized : system.LocBd center order bound observable) (hradius : 0 ≤ radius)
    (herror : ‖observable - localObservable‖ ≤
      2 * (bound * ((1 + radius) ^ order)⁻¹)) :
    ‖localObservable‖ ≤ 3 * bound := by
  have hscale := mul_le_mul_of_nonneg_left
    (radius_inv_pow_le_one hradius order) hlocalized.pos.le
  have htriangle := norm_sub_le observable (observable - localObservable)
  have hidentity : observable - (observable - localObservable) = localObservable := by
    abel
  rw [hidentity] at htriangle
  linarith [hlocalized.norm_le]

/-- The product of the small norm and the order-eight constant is a perfect square. -/
private lemma interpolation_product {radius : ℝ} (hradius : 0 ≤ radius)
    (order : ℕ) (bound : ℝ) :
    (2 * (bound * ((1 + radius) ^ (2 * order + 8))⁻¹)) *
        (8 * bound * (1 + radius) ^ 8) =
      (4 * bound * ((1 + radius) ^ order)⁻¹) ^ 2 := by
  have hbase : 1 + radius ≠ 0 := ne_of_gt (by linarith)
  rw [show 2 * order + 8 = order * 2 + 8 by omega, pow_add, pow_mul]
  field_simp [hbase] <;> ring

/-- Interpolation gives a small order-four constant for the approximation error. -/
private lemma difference_locBd_four (system : LatticeSystem ι I 𝔅)
    (order : ℕ) {center : ℂ} {bound radius : ℝ} {observable localObservable : 𝔅}
    (hlocalized : system.LocBd center (2 * order + 8) bound observable)
    (hradius : 0 ≤ radius)
    (hlocal : localObservable ∈ system.loc (system.sites center radius))
    (hnorm : ‖localObservable‖ ≤ 3 * bound)
    (herror : ‖observable - localObservable‖ ≤
      2 * (bound * ((1 + radius) ^ (2 * order + 8))⁻¹)) :
    system.LocBd center 4 (4 * bound * ((1 + radius) ^ order)⁻¹)
      (observable - localObservable) := by
  have hbound := hlocalized.pos
  have hpower := radius_pow_one_le hradius 8
  have hbaseEight : system.LocBd center 8 bound observable :=
    hlocalized.mono (by omega) le_rfl
  have hlocalEight := disk_locBd system hradius
    (by positivity : 0 < 3 * bound) hnorm hlocal 8
  have hsubEight :
      system.LocBd center 8 (8 * bound * (1 + radius) ^ 8)
        (observable - localObservable) :=
    (hbaseEight.sub hlocalEight).mono le_rfl (by
      have hscale := mul_le_mul_of_nonneg_left hpower hbound.le
      nlinarith)
  have hepsilon : 0 < 2 * (bound * ((1 + radius) ^ (2 * order + 8))⁻¹) := by
    positivity
  have hinterpolated := hsubEight.interpolate (D := 4) hepsilon herror
  have hidentity := interpolation_product hradius order bound
  simpa only [hidentity,
    Real.sqrt_sq (by positivity : 0 ≤ 4 * bound * ((1 + radius) ^ order)⁻¹)]
    using hinterpolated

/-- A local approximation also approximates the derivation with the desired decay. -/
private lemma localized_der_approximation (system : LatticeSystem ι I 𝔅)
    (order : ℕ) {center : ℂ} {bound radius : ℝ} {observable : 𝔅}
    (hlocalized : system.LocBd center (2 * order + 8) bound observable)
    (hradius : 0 ≤ radius) :
    ∃ localObservable ∈ system.loc (system.sites center radius),
      ‖localObservable‖ ≤ 3 * bound ∧
      ‖system.der observable - system.der localObservable‖ ≤
        4 * system.commConst * bound * ((1 + radius) ^ order)⁻¹ := by
  have hbound := hlocalized.pos
  obtain ⟨localObservable, hlocal, herror⟩ := hlocalized.exists_near hradius
  have hnorm := near_norm_le_three system hlocalized hradius herror
  have hsmall :=
    difference_locBd_four system order hlocalized hradius hlocal hnorm herror
  have hbaseFour : system.LocBd center 4 bound observable :=
    hlocalized.mono (by omega) le_rfl
  have hlocalFour := disk_locBd system hradius
    (by positivity : 0 < 3 * bound) hnorm hlocal 4
  refine ⟨localObservable, hlocal, hnorm, ?_⟩
  rw [← hbaseFour.der_sub hlocalFour]
  calc
    ‖system.der (observable - localObservable)‖ ≤
        system.commConst * (4 * bound * ((1 + radius) ^ order)⁻¹) :=
      hsmall.norm_der_le
    _ = 4 * system.commConst * bound * ((1 + radius) ^ order)⁻¹ := by ring

/-- A term that is not disjoint from a disk contains a site in that disk. -/
private lemma touching_disk_site (system : LatticeSystem ι I 𝔅)
    {center : ℂ} {radius : ℝ} {index : I}
    (htouch : ¬ Disjoint (system.supp index) (system.sites center radius)) :
    ∃ site ∈ system.sites center radius, site ∈ system.supp index := by
  by_contra hnone
  apply htouch
  apply Finset.disjoint_left.mpr
  intro site hsupp hsite
  exact hnone ⟨site, hsite, hsupp⟩

/-- A term meeting the inner disk and leaving the doubled disk has large diameter. -/
private lemma boundary_radius_le_diam (system : LatticeSystem ι I 𝔅)
    {center : ℂ} {radius : ℝ} {index : I}
    (htouch : ¬ Disjoint (system.supp index) (system.sites center radius))
    (houtside : ¬ system.supp index ⊆ system.sites center (2 * radius)) :
    radius ≤ system.diam index := by
  obtain ⟨nearSite, hnear, hnearSupp⟩ := touching_disk_site system htouch
  have houtsideWitness :
      ∃ site ∈ system.supp index, site ∉ system.sites center (2 * radius) := by
    by_contra hnone
    apply houtside
    intro site hsite
    by_contra hnot
    exact hnone ⟨site, hsite, hnot⟩
  obtain ⟨farSite, hfarSupp, hfar⟩ := houtsideWitness
  have hnearDistance : ‖system.pos nearSite - center‖ ≤ radius := mem_sites.mp hnear
  have hfarDistance : 2 * radius < ‖system.pos farSite - center‖ := by
    apply lt_of_not_ge
    intro hle
    exact hfar (mem_sites.mpr hle)
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (system.pos farSite) (system.pos nearSite) center
  have hdiam := system.dist_le index farSite hfarSupp nearSite hnearSupp
  linarith

/-- Summing moment sizes of terms touching a finite site set costs its cardinality. -/
private lemma touching_moment_sum_le (system : LatticeSystem ι I 𝔅)
    (degree : ℕ) (indices : Finset I) (siteSet : Finset ι)
    (hcover : ∀ index ∈ indices, ∃ site ∈ siteSet, site ∈ system.supp index) :
    ∑ index ∈ indices,
      ‖system.term index‖ * (system.supp index).card * (1 + system.diam index) ^ degree ≤
        (siteSet.card : ℝ) * system.moment degree := by
  classical
  let termSize : I → ℝ := fun index =>
    ‖system.term index‖ * (system.supp index).card * (1 + system.diam index) ^ degree
  have hsize : ∀ index, 0 ≤ termSize index := by
    intro index
    dsimp [termSize]
    have hdiam := system.diam_nonneg index
    positivity
  calc
    _ ≤ ∑ index ∈ indices, ∑ site ∈ siteSet,
        if site ∈ system.supp index then termSize index else 0 := by
      apply Finset.sum_le_sum
      intro index hindex
      obtain ⟨site, hsite, hsupp⟩ := hcover index hindex
      simpa only [if_pos hsupp] using
        (Finset.single_le_sum
          (f := fun candidate =>
            if candidate ∈ system.supp index then termSize index else 0)
          (fun candidate _ => by
            split_ifs
            · exact hsize index
            · exact le_rfl) hsite)
    _ = ∑ site ∈ siteSet,
        ∑ index ∈ indices with site ∈ system.supp index, termSize index := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _site ∈ siteSet, system.moment degree := by
      apply Finset.sum_le_sum
      intro site _
      exact system.moment_le degree site indices
    _ = _ := by simp [nsmul_eq_mul]

/-- A large diameter lets the moment size dominate a term with a uniform decay factor. -/
private lemma norm_term_le_scaled_moment (system : LatticeSystem ι I 𝔅)
    (degree : ℕ) {radius : ℝ} (hradius : 0 ≤ radius) (index : I)
    (hlong : radius ≤ system.diam index) :
    ‖system.term index‖ ≤
      (‖system.term index‖ * (system.supp index).card *
        (1 + system.diam index) ^ degree) * ((1 + radius) ^ degree)⁻¹ := by
  have hdiam := system.diam_nonneg index
  have hcard : (1 : ℝ) ≤ (system.supp index).card := by
    exact_mod_cast
      (Nat.succ_le_of_lt (Finset.card_pos.mpr (system.supp_nonempty index)))
  have hpower : (1 + radius) ^ degree ≤ (1 + system.diam index) ^ degree := by
    gcongr <;> linarith
  have hunit := mul_le_mul_of_nonneg_left hcard (norm_nonneg (system.term index))
  apply (le_mul_inv_iff₀ (by positivity : 0 < (1 + radius) ^ degree)).2
  calc
    ‖system.term index‖ * (1 + radius) ^ degree ≤
        ‖system.term index‖ * (1 + system.diam index) ^ degree :=
      mul_le_mul_of_nonneg_left hpower (norm_nonneg _)
    _ ≤ (‖system.term index‖ * (system.supp index).card) *
        (1 + system.diam index) ^ degree :=
      mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hunit) (by positivity)

/-- The quadratic disk factor cancels two powers of inverse decay. -/
private lemma radius_cancel_two {radius : ℝ} (hradius : 0 ≤ radius) (order : ℕ) :
    (1 + radius) ^ 2 * ((1 + radius) ^ (order + 2))⁻¹ =
      ((1 + radius) ^ order)⁻¹ := by
  have hbase : 1 + radius ≠ 0 := ne_of_gt (by linarith)
  rw [pow_add]
  field_simp [hbase] <;> ring

/-- Long terms touching a disk have a polynomially decaying total norm. -/
private lemma long_touching_terms_sum_le (system : LatticeSystem ι I 𝔅)
    (order : ℕ) {center : ℂ} {radius : ℝ} (hradius : 0 ≤ radius)
    (indices : Finset I)
    (htouch : ∀ index ∈ indices,
      ∃ site ∈ system.sites center radius, site ∈ system.supp index)
    (hlong : ∀ index ∈ indices, radius ≤ system.diam index) :
    ∑ index ∈ indices, ‖system.term index‖ ≤
      system.density * system.moment (order + 2) * ((1 + radius) ^ order)⁻¹ := by
  have hmoment := system.moment_nonneg' (order + 2)
  have hsum := touching_moment_sum_le system (order + 2) indices
    (system.sites center radius) htouch
  have hcard := system.card_le center radius hradius (system.sites center radius)
    (fun site hsite => mem_sites.mp hsite)
  calc
    _ ≤ ∑ index ∈ indices,
        (‖system.term index‖ * (system.supp index).card *
          (1 + system.diam index) ^ (order + 2)) *
            ((1 + radius) ^ (order + 2))⁻¹ := by
      apply Finset.sum_le_sum
      intro index hindex
      exact norm_term_le_scaled_moment system (order + 2) hradius index (hlong index hindex)
    _ = (∑ index ∈ indices,
        ‖system.term index‖ * (system.supp index).card *
          (1 + system.diam index) ^ (order + 2)) *
            ((1 + radius) ^ (order + 2))⁻¹ := by rw [Finset.sum_mul]
    _ ≤ ((system.sites center radius).card * system.moment (order + 2)) *
        ((1 + radius) ^ (order + 2))⁻¹ :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ ((system.density * (1 + radius) ^ 2) * system.moment (order + 2)) *
        ((1 + radius) ^ (order + 2))⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard hmoment) (by positivity)
    _ = (system.density * system.moment (order + 2)) *
        ((1 + radius) ^ 2 * ((1 + radius) ^ (order + 2))⁻¹) := by ring
    _ = _ := by rw [radius_cancel_two hradius order]

/-- Terms crossing from a disk to outside its double satisfy the long-term estimate. -/
private lemma boundary_terms_norm_sum_le (system : LatticeSystem ι I 𝔅)
    (order : ℕ) {center : ℂ} {radius : ℝ} (hradius : 0 ≤ radius)
    (indices : Finset I) :
    ∑ index ∈ indices with
      ¬ Disjoint (system.supp index) (system.sites center radius) ∧
        ¬ system.supp index ⊆ system.sites center (2 * radius),
      ‖system.term index‖ ≤
        system.density * system.moment (order + 2) * ((1 + radius) ^ order)⁻¹ := by
  classical
  apply long_touching_terms_sum_le system order hradius
  · intro index hindex
    exact touching_disk_site system (Finset.mem_filter.mp hindex).2.1
  · intro index hindex
    exact boundary_radius_le_diam system
      (Finset.mem_filter.mp hindex).2.1 (Finset.mem_filter.mp hindex).2.2

/-- Multiplication by `i` preserves the usual elementary commutator norm bound. -/
private lemma norm_i_commutator_le (system : LatticeSystem ι I 𝔅)
    {bound : ℝ} {localObservable : 𝔅} (hnorm : ‖localObservable‖ ≤ bound)
    (index : I) :
    ‖Complex.I •
      (system.term index * localObservable - localObservable * system.term index)‖ ≤
        2 * bound * ‖system.term index‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]
  calc
    ‖system.term index * localObservable - localObservable * system.term index‖ ≤
        ‖system.term index * localObservable‖ + ‖localObservable * system.term index‖ :=
      norm_sub_le _ _
    _ ≤ ‖system.term index‖ * ‖localObservable‖ +
        ‖localObservable‖ * ‖system.term index‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm (norm_nonneg (system.term index))]

/-- A finite sum of commutators is bounded by the total norm of its interaction terms. -/
private lemma commutator_sum_norm_le (system : LatticeSystem ι I 𝔅)
    {bound : ℝ} {localObservable : 𝔅} (hnorm : ‖localObservable‖ ≤ bound)
    (indices : Finset I) :
    ‖∑ index ∈ indices, Complex.I •
      (system.term index * localObservable - localObservable * system.term index)‖ ≤
        2 * bound * ∑ index ∈ indices, ‖system.term index‖ := by
  calc
    _ ≤ ∑ index ∈ indices, ‖Complex.I •
        (system.term index * localObservable - localObservable * system.term index)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ index ∈ indices, 2 * bound * ‖system.term index‖ :=
      Finset.sum_le_sum (fun index _ => norm_i_commutator_le system hnorm index)
    _ = _ := by rw [Finset.mul_sum]

/-- The commutators of the terms contained in the outer disk belong to its local algebra. -/
private lemma interior_commutator_sum_mem (system : LatticeSystem ι I 𝔅)
    {center : ℂ} {radius : ℝ} {localObservable : 𝔅}
    (hradius : 0 ≤ radius)
    (hlocal : localObservable ∈ system.loc (system.sites center radius))
    (indices : Finset I) :
    (∑ index ∈ indices with system.supp index ⊆ system.sites center (2 * radius),
      Complex.I •
        (system.term index * localObservable - localObservable * system.term index)) ∈
      system.loc (system.sites center (2 * radius)) := by
  classical
  have hlocalOuter := system.loc_mono _ _
    (disk_sites_mono system (show radius ≤ 2 * radius by linarith)) hlocal
  refine (system.loc _).sum_mem ?_
  intro index hindex
  have hterm := system.loc_mono _ _ (Finset.mem_filter.mp hindex).2
    (system.term_mem index)
  exact (system.loc _).smul_mem
    (sub_mem (mul_mem hterm hlocalOuter) (mul_mem hlocalOuter hterm)) _

/-- Removing the interior commutators leaves only the boundary-crossing terms. -/
private lemma finite_commutator_split (system : LatticeSystem ι I 𝔅)
    {center : ℂ} {radius : ℝ} {localObservable : 𝔅}
    (hlocal : localObservable ∈ system.loc (system.sites center radius))
    (indices : Finset I) :
    (∑ index ∈ indices, Complex.I •
      (system.term index * localObservable - localObservable * system.term index)) -
    (∑ index ∈ indices with system.supp index ⊆ system.sites center (2 * radius),
      Complex.I •
        (system.term index * localObservable - localObservable * system.term index)) =
    ∑ index ∈ indices with
      ¬ Disjoint (system.supp index) (system.sites center radius) ∧
        ¬ system.supp index ⊆ system.sites center (2 * radius),
      Complex.I •
        (system.term index * localObservable - localObservable * system.term index) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro index _
  by_cases hinside : system.supp index ⊆ system.sites center (2 * radius)
  · simp [hinside]
  · by_cases hdisjoint : Disjoint (system.supp index) (system.sites center radius)
    · have hcomm := system.comm index _ hdisjoint _ hlocal
      simp [hinside, hdisjoint, hcomm.eq]
    · simp [hinside, hdisjoint]

/-- Each finite partial derivation has a local approximant with the uniform boundary-tail bound. -/
private lemma finite_local_der_approximation (system : LatticeSystem ι I 𝔅)
    (order : ℕ) {center : ℂ} {radius bound : ℝ} {localObservable : 𝔅}
    (hradius : 0 ≤ radius)
    (hlocal : localObservable ∈ system.loc (system.sites center radius))
    (hnorm : ‖localObservable‖ ≤ bound) (indices : Finset I) :
    ∃ approximant ∈ system.loc (system.sites center (2 * radius)),
      ‖Complex.I • (system.gen indices * localObservable -
        localObservable * system.gen indices) - approximant‖ ≤
          (2 * bound * system.density * system.moment (order + 2)) *
            ((1 + radius) ^ order)⁻¹ := by
  classical
  let crossing := indices.filter fun index =>
    ¬ Disjoint (system.supp index) (system.sites center radius) ∧
      ¬ system.supp index ⊆ system.sites center (2 * radius)
  let approximant : 𝔅 :=
    ∑ index ∈ indices with system.supp index ⊆ system.sites center (2 * radius),
      Complex.I •
        (system.term index * localObservable - localObservable * system.term index)
  have hnonnegative : 0 ≤ bound := (norm_nonneg _).trans hnorm
  have htail := boundary_terms_norm_sum_le system order hradius indices (center := center)
  refine ⟨approximant, interior_commutator_sum_mem system hradius hlocal indices, ?_⟩
  have hsplit : Complex.I • (system.gen indices * localObservable -
      localObservable * system.gen indices) - approximant =
      ∑ index ∈ crossing, Complex.I •
        (system.term index * localObservable - localObservable * system.term index) := by
    dsimp only [approximant, crossing]
    rw [system.gen_comm, Finset.smul_sum]
    exact finite_commutator_split system hlocal indices
  rw [hsplit]
  calc
    _ ≤ 2 * bound * ∑ index ∈ crossing, ‖system.term index‖ :=
      commutator_sum_norm_le system hnorm crossing
    _ ≤ 2 * bound *
        (system.density * system.moment (order + 2) * ((1 + radius) ^ order)⁻¹) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring

/-- The boundary-crossing interaction tail controls the derivation of a local observable. -/
private lemma local_der_approximation (system : LatticeSystem ι I 𝔅)
    (order : ℕ) {center : ℂ} {radius bound : ℝ} {localObservable : 𝔅}
    (hradius : 0 ≤ radius)
    (hlocal : localObservable ∈ system.loc (system.sites center radius))
    (hnorm : ‖localObservable‖ ≤ bound) (tolerance : ℝ) (htolerance : 0 < tolerance) :
    ∃ approximant ∈ system.loc (system.sites center (2 * radius)),
      ‖system.der localObservable - approximant‖ ≤
        (2 * bound * system.density * system.moment (order + 2)) *
          ((1 + radius) ^ order)⁻¹ + tolerance := by
  classical
  have hnonnegative : 0 ≤ bound := (norm_nonneg _).trans hnorm
  have hlocalFour := disk_locBd system hradius
    (show 0 < bound + 1 by linarith)
    (hnorm.trans (by linarith)) hlocal 4
  obtain ⟨indices, hindices⟩ :=
    (Metric.tendsto_nhds.mp hlocalFour.tendsto_der tolerance htolerance).exists
  have hclose : ‖system.der localObservable -
      Complex.I • (system.gen indices * localObservable -
        localObservable * system.gen indices)‖ < tolerance := by
    simpa only [dist_eq_norm, norm_sub_rev] using hindices
  obtain ⟨approximant, hmem, herror⟩ :=
    finite_local_der_approximation system order hradius hlocal hnorm indices
  refine ⟨approximant, hmem, ?_⟩
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (system.der localObservable)
    (Complex.I • (system.gen indices * localObservable -
      localObservable * system.gen indices)) approximant
  linarith

/-- Local approximants transfer the boundary-tail estimate to a nearby derivation. -/
private lemma local_der_far_compare (system : LatticeSystem ι I 𝔅)
    (order : ℕ) {center : ℂ} {radius bound : ℝ}
    {observable localObservable : 𝔅} (hradius : 0 ≤ radius)
    (hlocal : localObservable ∈ system.loc (system.sites center radius))
    (hnorm : ‖localObservable‖ ≤ bound) :
    system.far center (2 * radius) (system.der observable) ≤
      ‖system.der observable - system.der localObservable‖ +
        (2 * bound * system.density * system.moment (order + 2)) *
          ((1 + radius) ^ order)⁻¹ := by
  let errorBound : ℝ :=
    ‖system.der observable - system.der localObservable‖ +
      (2 * bound * system.density * system.moment (order + 2)) *
        ((1 + radius) ^ order)⁻¹
  change system.far center (2 * radius) (system.der observable) ≤ errorBound
  by_contra hfailure
  have hgap :
      0 < system.far center (2 * radius) (system.der observable) - errorBound :=
    sub_pos.mpr (lt_of_not_ge hfailure)
  obtain ⟨approximant, hmem, herror⟩ :=
    local_der_approximation system order hradius hlocal hnorm
      ((system.far center (2 * radius) (system.der observable) - errorBound) / 2)
      (by linarith)
  have hfar := system.far_le_of_mem (A := system.der observable) hmem
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (system.der observable) (system.der localObservable) approximant
  dsimp [errorBound] at hgap herror
  linarith

/-- Combining the local tail and interpolation gives the uniform distance estimate. -/
private lemma localized_der_far_bound (system : LatticeSystem ι I 𝔅)
    (order : ℕ) {center : ℂ} {bound radius : ℝ} {observable : 𝔅}
    (hlocalized : system.LocBd center (2 * order + 8) bound observable)
    (hradius : 0 ≤ radius) :
    system.far center radius (system.der observable) ≤
      ((2 : ℝ) ^ order *
        (4 * system.commConst + 6 * system.density * system.moment (order + 2))) *
          bound * ((1 + radius) ^ order)⁻¹ := by
  have hbound := hlocalized.pos
  have hcomm := system.commConst_nonneg
  have hdensity := system.density_nonneg
  have hmoment := system.moment_nonneg' (order + 2)
  have hhalfRadius : 0 ≤ radius / 2 := by positivity
  obtain ⟨localObservable, hlocal, hnorm, hdifference⟩ :=
    localized_der_approximation system order hlocalized hhalfRadius
  have hfar := local_der_far_compare system order hhalfRadius hlocal hnorm
    (observable := observable)
  rw [show 2 * (radius / 2) = radius by ring] at hfar
  have hrough :
      system.far center radius (system.der observable) ≤
        (4 * system.commConst + 6 * system.density * system.moment (order + 2)) *
          bound * ((1 + radius / 2) ^ order)⁻¹ := by
    nlinarith only [hfar, hdifference]
  have hweight :
      ((1 + radius / 2) ^ order)⁻¹ ≤
        (2 : ℝ) ^ order * ((1 + radius) ^ order)⁻¹ :=
    inv_pow_le_of_le_mul (by linarith) (by linarith) (by linarith) order
  calc
    system.far center radius (system.der observable) ≤
        (4 * system.commConst + 6 * system.density * system.moment (order + 2)) *
          bound * ((1 + radius / 2) ^ order)⁻¹ := hrough
    _ ≤ (4 * system.commConst + 6 * system.density * system.moment (order + 2)) *
        bound * ((2 : ℝ) ^ order * ((1 + radius) ^ order)⁻¹) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by ring

end LatticeSystem

/-- The derivation maps observables localized around `p` to order `2D + 8` to observables localized
around `p` to order `D`. -/
theorem LatticeSystem.exists_locBd_der {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι]
    [Nonempty I] (Λ : LatticeSystem ι I 𝔅) (D : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (p : ℂ) (C : ℝ) (A : 𝔅),
      Λ.LocBd p (2 * D + 8) C A → Λ.LocBd p D (c * C) (Λ.der A) := by
  have hcomm := Λ.commConst_nonneg
  have hdensity := Λ.density_nonneg
  have hmoment := Λ.moment_nonneg' (D + 2)
  let tailCoefficient : ℝ :=
    (2 : ℝ) ^ D * (4 * Λ.commConst + 6 * Λ.density * Λ.moment (D + 2))
  have htail : 0 ≤ tailCoefficient := by
    dsimp [tailCoefficient]
    positivity
  refine ⟨1 + Λ.commConst + tailCoefficient, by positivity, ?_⟩
  intro center bound observable hlocalized
  have hbound := hlocalized.pos
  refine ⟨by positivity, ?_, ?_⟩
  · have hfour : Λ.LocBd center 4 bound observable :=
      hlocalized.mono (by omega) le_rfl
    exact hfour.norm_der_le.trans
      (mul_le_mul_of_nonneg_right (by linarith) hbound.le)
  · intro radius hradius
    have hfar := LatticeSystem.localized_der_far_bound Λ D hlocalized hradius
    calc
      Λ.far center radius (Λ.der observable) ≤
          tailCoefficient * bound * ((1 + radius) ^ D)⁻¹ := by
        simpa only [tailCoefficient] using hfar
      _ ≤ (1 + Λ.commConst + tailCoefficient) * bound * ((1 + radius) ^ D)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hbound.le) (by positivity)

end LaughlinFQHE.Abstract
