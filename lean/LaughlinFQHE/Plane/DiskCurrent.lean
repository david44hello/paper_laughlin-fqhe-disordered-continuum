/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.DiskNumber
public import LaughlinFQHE.Plane.FieldHom
public import LaughlinFQHE.Plane.FieldLocal
public import LaughlinFQHE.Plane.GroundLimit
public import LaughlinFQHE.Plane.NumberPhase
public import LaughlinFQHE.Plane.RadialIntegrals
public import LaughlinFQHE.Plane.CleanLimitState

/-!
# Commutators with the particle number of a disk

A neutral element of `A_LLL` that is localized around `z` nearly commutes with the evolved particle number of the
disk `B_R`, up to a localized element whose size decays in the distance of `z` from the circle `|w| = R`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

section Helpers

variable (F : SlotFermions 𝔅)

-- Each Fock-Bargmann orbital belongs to `H_LLL`.
private lemma isLLL_fockBargmann' (orbital : ℕ) : IsLLL (fockBargmann orbital) := by
  have h := isLLL_sum_fock {orbital} (fun _ => 1)
  simpa using h

-- Every coherent state belongs to `H_LLL`.
private lemma isLLL_coherentState' (center : ℂ) : IsLLL (coherentState center) := by
  rw [coherentState_eq_magTrans]
  exact (isLLL_fockBargmann' 0).magTrans center

-- The identity operator on `H_LLL` is bounded with norm at most `1`.
private lemma isLLLOp_id : IsLLLOp (fun u : ℂ → ℂ => u) (fun u => u) 1 where
  lll _ hu := hu
  lll' _ hu := hu
  adj _ _ _ _ := rfl
  nonneg := zero_le_one
  bound _ _ := by simp
  bound' _ _ := by simp

-- For each fixed orbital, the disk weight converges to `1` as the radius grows.
private lemma tendsto_diskWeight (orbital : ℕ) :
    Tendsto (fun radius : ℝ => diskWeight radius orbital) atTop (𝓝 1) := by
  have hsq : Tendsto (fun radius : ℝ => radius ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hterm : ∀ index : ℕ, Tendsto
      (fun radius : ℝ => Real.exp (-(radius ^ 2 / 2)) *
        ((radius ^ 2 / 2) ^ index / (index.factorial : ℝ))) atTop (𝓝 0) := by
    intro index
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero index).comp hsq
    have h2 : Tendsto (fun radius : ℝ => ((radius ^ 2 / 2) ^ index *
        Real.exp (-(radius ^ 2 / 2))) / (index.factorial : ℝ)) atTop (𝓝 0) := by
      simpa [zero_div] using h1.div_const (index.factorial : ℝ)
    exact h2.congr fun radius => by ring
  have hsum : Tendsto (fun radius : ℝ =>
      ∑ index ∈ Finset.range (orbital + 1), Real.exp (-(radius ^ 2 / 2)) *
        ((radius ^ 2 / 2) ^ index / (index.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.range (orbital + 1)) (fun index _ => hterm index)
  have hsub : Tendsto (fun radius : ℝ =>
      1 - ∑ index ∈ Finset.range (orbital + 1), Real.exp (-(radius ^ 2 / 2)) *
        ((radius ^ 2 / 2) ^ index / (index.factorial : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hsum
  exact hsub.congr fun radius => by simp [diskWeight, Finset.mul_sum]

-- The sum of disk weights along a list converges to the list length.
private lemma tendsto_list_diskWeight_sum (orbitals : List ℕ) :
    Tendsto (fun radius : ℝ =>
        (orbitals.map fun orbital => (diskWeight radius orbital : ℂ)).sum)
      atTop (𝓝 (orbitals.length : ℂ)) := by
  induction orbitals with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hhead : Tendsto (fun radius : ℝ => (diskWeight radius head : ℂ)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).comp (tendsto_diskWeight head)
    simpa [add_comm] using hhead.add ih

-- Inverse powers `(1 + |z - w|)^{-k}` for `k ≥ 4` are integrable on `ℂ`.
private lemma integrable_decay_pow (center : ℂ) {coeff : ℝ} (hcoeff : 0 ≤ coeff)
    {order : ℕ} (horder : 4 ≤ order) :
    Integrable fun w : ℂ => coeff * ((1 + ‖center - w‖) ^ order)⁻¹ := by
  have hbase : Integrable fun w : ℂ => coeff * ((1 + ‖w - center‖) ^ 4)⁻¹ :=
    (Abstract.integrable_decay center).const_mul coeff
  have hcont : Continuous fun w : ℂ => coeff * ((1 + ‖center - w‖) ^ order)⁻¹ := by
    refine continuous_const.mul (Continuous.inv₀ ?_ ?_)
    · exact (continuous_const.add (continuous_const.sub continuous_id).norm).pow order
    · intro w; positivity
  refine hbase.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have hnonneg : 0 ≤ coeff * ((1 + ‖center - w‖) ^ order)⁻¹ := by positivity
  rw [Real.norm_of_nonneg hnonneg, norm_sub_rev]
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  exact inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by linarith [norm_nonneg (w - center)]) horder)

-- A function on `ℝ` whose increments are controlled by a vanishing tail converges at infinity.
private lemma exists_tendsto_of_tail_bound {fn : ℝ → 𝔅} {tail : ℝ → ℝ}
    (htail : Tendsto tail atTop (𝓝 0))
    (hbound : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → ‖fn r₂ - fn r₁‖ ≤ tail r₁) :
    ∃ limit : 𝔅, Tendsto fn atTop (𝓝 limit) := by
  have hcauchy : Cauchy (Filter.map fn atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    have hsmall : ∀ᶠ radius in atTop, tail radius < ε / 2 :=
      htail.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨r₀, hr₀small, hr₀pos⟩ := (hsmall.and (eventually_gt_atTop (0 : ℝ))).exists
    refine ⟨fn '' Set.Ici r₀, Filter.image_mem_map (Ici_mem_atTop r₀), ?_⟩
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
    rw [dist_eq_norm]
    calc ‖fn r₁ - fn r₂‖ = ‖(fn r₁ - fn r₀) - (fn r₂ - fn r₀)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖fn r₁ - fn r₀‖ + ‖fn r₂ - fn r₀‖ := norm_sub_le _ _
      _ ≤ tail r₀ + tail r₀ := add_le_add (hbound r₀ r₁ hr₀pos hr₁) (hbound r₀ r₂ hr₀pos hr₂)
      _ < ε / 2 + ε / 2 := add_lt_add hr₀small hr₀small
      _ = ε := add_halves ε
  exact CompleteSpace.complete hcauchy

-- Polynomial times Gaussian decay bound for concentration estimates.
private lemma poly_mul_exp_neg_sq_div_four_le (order : ℕ) {radius : ℝ} (hradius : 0 ≤ radius) :
    (1 + radius) ^ order * Real.exp (-(radius ^ 2 / 4)) ≤
      (order.factorial : ℝ) * Real.exp 2 := by
  have hfact : 0 < (order.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos order
  have hexp : (1 + radius) ^ order / (order.factorial : ℝ) ≤ Real.exp (1 + radius) := by
    apply Real.pow_div_factorial_le_exp <;> positivity
  have hpoly : (1 + radius) ^ order ≤ (order.factorial : ℝ) * Real.exp (1 + radius) := by
    simpa only [mul_comm] using (div_le_iff₀ hfact).mp hexp
  calc (1 + radius) ^ order * Real.exp (-(radius ^ 2 / 4))
      ≤ ((order.factorial : ℝ) * Real.exp (1 + radius)) * Real.exp (-(radius ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = (order.factorial : ℝ) * Real.exp ((1 + radius) + -(radius ^ 2 / 4)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ (order.factorial : ℝ) * Real.exp 2 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hfact.le
        nlinarith [sq_nonneg (radius - 2)]

-- Norm of a coherent state expressed as a scaled Gaussian.
private lemma norm_coherentState_eq (center w : ℂ) :
    ‖coherentState center w‖ =
      Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹ * Real.exp (-(‖w - center‖ ^ 2 / 4)) := by
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hker := congrArg norm (bergmanKernel_eq center w)
  rw [norm_bergmanKernel, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hsq.le, RCLike.norm_conj] at hker
  have hmul := congrArg (Real.sqrt (2 * Real.pi) * ·) hker
  have hcancel : Real.sqrt (2 * Real.pi) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * ‖coherentState center w‖) =
      ‖coherentState center w‖ := by
    rw [← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]
  rw [hcancel, ← mul_assoc, norm_sub_rev] at hmul
  exact hmul.symm

-- Coherent states are uniformly concentrated at every order.
private lemma exists_conc_coherentState (order : ℕ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ center : ℂ, Conc order bound center (coherentState center) := by
  have hscale : 0 < Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹ := by positivity
  refine ⟨Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹ * ((order.factorial : ℝ) * Real.exp 2),
    by positivity, fun center w => ?_⟩
  rw [norm_coherentState_eq center w]
  have hbase : 0 < (1 + ‖w - center‖) ^ order := by positivity
  rw [le_mul_inv_iff₀ hbase]
  have hdecay := poly_mul_exp_neg_sq_div_four_le order (norm_nonneg (w - center))
  calc Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹ * Real.exp (-(‖w - center‖ ^ 2 / 4)) *
        (1 + ‖w - center‖) ^ order
      = Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹ *
          ((1 + ‖w - center‖) ^ order * Real.exp (-(‖w - center‖ ^ 2 / 4))) := by ring
    _ ≤ Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹ * ((order.factorial : ℝ) * Real.exp 2) :=
        mul_le_mul_of_nonneg_left hdecay hscale.le

-- The coherent-state number density `n_w = c*(k_w) c(k_w)`.
private noncomputable def coherentDensity (η : ℝ → ℝ) (center : ℂ) : 𝔅 :=
  star (F.field η (coherentState center)) * F.field η (coherentState center)

-- Each coherent-state density belongs to `A_LLL`.
private lemma coherentDensity_mem (η : ℝ → ℝ) (center : ℂ) :
    F.coherentDensity η center ∈ F.lllAlgebra η :=
  mul_mem (star_mem (F.field_mem (isLLL_coherentState' center)))
    (F.field_mem (isLLL_coherentState' center))

-- The coherent-state annihilation field as a map into `A_LLL`.
private noncomputable def coherentFieldSub (η : ℝ → ℝ) (center : ℂ) : F.lllAlgebra η :=
  ⟨F.field η (coherentState center), F.field_mem (isLLL_coherentState' center)⟩

-- The coherent-state density as an element of `A_LLL`.
private noncomputable def coherentDensitySub (η : ℝ → ℝ) (center : ℂ) : F.lllAlgebra η :=
  ⟨F.coherentDensity η center, F.coherentDensity_mem η center⟩

-- The coherent-state annihilation field `w ↦ c(k_w)` is strongly measurable in `A_LLL`.
private lemma stronglyMeasurable_coherentFieldSub {η : ℝ → ℝ} (hη : IsCutoff η) :
    StronglyMeasurable (F.coherentFieldSub η) := by
  let orbitalSub : ℕ → F.lllAlgebra η := fun j =>
    ⟨F.field η (fockBargmann j), F.field_mem (isLLL_fockBargmann' j)⟩
  let approx : ℕ → ℂ → F.lllAlgebra η := fun n w =>
    ∑ j ∈ Finset.range n, braket (coherentState w) (fockBargmann j) • orbitalSub j
  have hcont : ∀ n : ℕ, Continuous (approx n) := fun n =>
    continuous_finsetSum _ fun j _ =>
      (continuous_braket_coherentState (isLLL_fockBargmann' j)).smul continuous_const
  have hlim : ∀ w : ℂ, Tendsto (fun n => approx n w) atTop (𝓝 (F.coherentFieldSub η w)) := by
    intro w
    rw [tendsto_subtype_rng]
    have hsum := F.hasSum_field_op hη isLLLOp_id (isLLL_coherentState' w)
    have hcoe : (fun n => (approx n w : 𝔅)) = fun n =>
        ∑ j ∈ Finset.range n,
          conj (braket (fockBargmann j) (coherentState w)) • F.field η (fockBargmann j) := by
      funext n
      simp [approx, orbitalSub, conj_braket]
    rw [hcoe]
    exact hsum.tendsto_sum_nat
  exact stronglyMeasurable_of_tendsto atTop (fun n => (hcont n).stronglyMeasurable) (tendsto_pi_nhds.mpr hlim)

-- The coherent-state density map `w ↦ n_w` is strongly measurable in `A_LLL`.
private lemma stronglyMeasurable_coherentDensitySub {η : ℝ → ℝ} (hη : IsCutoff η) :
    StronglyMeasurable (F.coherentDensitySub η) := by
  have hfield := F.stronglyMeasurable_coherentFieldSub hη
  have hstar : Continuous (star : F.lllAlgebra η → F.lllAlgebra η) :=
    continuous_induced_rng.mpr (continuous_star.comp continuous_subtype_val)
  have heq : F.coherentDensitySub η = fun w =>
      star (F.coherentFieldSub η w) * F.coherentFieldSub η w := by
    funext w
    apply Subtype.ext
    rfl
  rw [heq]
  exact (hstar.comp_stronglyMeasurable hfield).mul hfield

-- The coherent-state density is integrable on every disk as a map into `A_LLL`.
private lemma integrableOn_coherentDensitySub {η : ℝ → ℝ} (hη : IsCutoff η)
    {radius : ℝ} (hradius : 0 < radius) :
    IntegrableOn (F.coherentDensitySub η) {w : ℂ | ‖w‖ ≤ radius} := by
  have hbase : IntegrableOn (fun w : ℂ => ‖F.coherentDensity η w‖) {w : ℂ | ‖w‖ ≤ radius} :=
    (F.diskNumber_eq_integral hη hradius).1.norm
  exact hbase.mono' (F.stronglyMeasurable_coherentDensitySub hη).aestronglyMeasurable
    (Eventually.of_forall fun _ => le_rfl)

-- Product of orbital creation operators along a list of orbitals.
private noncomputable def createList (η : ℝ → ℝ) (orbitals : List ℕ) : 𝔅 :=
  (orbitals.map fun orbital => star (F.field η (fockBargmann orbital))).prod

-- Every product of orbital creation operators belongs to `allSlots`.
private lemma createList_mem_allSlots {η : ℝ → ℝ} (hη : IsCutoff η) (orbitals : List ℕ) :
    F.createList η orbitals ∈ F.allSlots := by
  induction orbitals with
  | nil => simp [createList]
  | cons head tail ih =>
    simp only [createList, List.map_cons, List.prod_cons]
    exact mul_mem (star_mem (F.field_fockBargmann_mem_allSlots hη head)) ih

-- The disk number operator as an element of `A_LLL` for positive radii.
private noncomputable def diskNumberSub {η : ℝ → ℝ} (hη : IsCutoff η) (radius : ℝ) :
    F.lllAlgebra η :=
  if h : 0 < radius then ⟨F.diskNumber η radius, (F.hasSum_diskNumber hη h).2.1⟩ else 0

-- For positive radius, `diskNumberSub` coerces to `diskNumber`.
private lemma diskNumberSub_coe {η : ℝ → ℝ} (hη : IsCutoff η) {radius : ℝ} (hradius : 0 < radius) :
    (F.diskNumberSub hη radius : 𝔅) = F.diskNumber η radius := by
  simp [diskNumberSub, hradius]

-- Localization bounds are preserved under norm limits along `atTop`.
private lemma locBd_of_tendsto {η : ℝ → ℝ} (hη : IsCutoff η) {center : ℂ}
    {order : ℕ} {bound : ℝ} {family : ℝ → 𝔅} {limit : 𝔅}
    (hlim : Tendsto family atTop (𝓝 limit))
    (hloc : ∀ᶠ radius in atTop, (F.roof hη).LocBd center order bound (family radius)) :
    (F.roof hη).LocBd center order bound limit := by
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp hloc
  have hshift : Tendsto (fun n : ℕ => r₀ + (n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge (b - r₀)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact LatticeSystem.LocBd.of_tendsto
    (fun n : ℕ => hr₀ (r₀ + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (hlim.comp hshift)

/-! ### Automorphisms, the vacuum and creation operators -/

-- Every `*`-automorphism of `A_LLL` is continuous.
private lemma continuous_lllEquiv {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) : Continuous τ :=
  (StarAlgEquiv.isometry τ).continuous

-- Neutrality means invariance under the gauge action.
private lemma isNeutral_iff_gauge (observable : 𝔅) :
    F.IsNeutral observable ↔ ∀ θ : ℝ, F.gauge θ observable = observable :=
  Iff.rfl

-- The gauge action on an LLL annihilation field multiplies by `e^{-iθ}`.
private lemma gauge_field_isLLL {η : ℝ → ℝ} (hη : IsCutoff η) (θ : ℝ)
    {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.gauge θ (F.field η ψ) = Complex.exp (-(θ : ℂ) * Complex.I) • F.field η ψ :=
  F.gauge_field hη hψ θ

-- The vacuum annihilates orbital annihilation fields on the right.
private lemma vac_mul_field_fockBargmann {η : ℝ → ℝ} (hη : IsCutoff η)
    (observable : 𝔅) (orbital : ℕ) :
    F.vac (observable * F.field η (fockBargmann orbital)) = 0 :=
  F.vac_field hη (isLLL_fockBargmann _) observable

-- The vacuum annihilates orbital creation fields on the left.
private lemma vac_star_field_fockBargmann_mul {η : ℝ → ℝ} (hη : IsCutoff η)
    (observable : 𝔅) (orbital : ℕ) :
    F.vac (star (F.field η (fockBargmann orbital)) * observable) = 0 := by
  have h1 := map_star_of_nonneg F.vac_one F.vac_nonneg (star observable * F.field η (fockBargmann orbital))
  rw [star_mul, star_star, F.vac_field hη (isLLL_fockBargmann _), map_zero] at h1
  exact h1

-- Every occupation creation operator equals a creation-list product of the same length.
private lemma exists_createList_eq_createSet {η : ℝ → ℝ} (hη : IsCutoff η)
    {q : ℕ} (occ : Sphere.Occ q) :
    ∃ orbitals : List ℕ, orbitals.length = occ.card ∧
      F.createList η orbitals = F.createSet η occ := by
  refine ⟨(occ.sort (· ≤ ·)).map Fin.val, by simp, ?_⟩
  unfold createList createSet
  rw [List.map_map]
  rfl

-- An element of `A_LLL` whose vacuum matrix elements between occupation states vanish is zero.
private lemma eq_zero_of_vac_createSet_zero {η : ℝ → ℝ} (hη : IsCutoff η)
    {observable : 𝔅} (hmem : observable ∈ F.lllAlgebra η)
    (hvac : ∀ (q : ℕ) (S T : Sphere.Occ q),
      F.vac (star (F.createSet η S) * observable * F.createSet η T) = 0) :
    observable = 0 := by
  choose ρ hρ _ using fun q => F.exists_embedding hη q
  -- the diagonal matrix elements in orbital vectors
  have h1 : ∀ Y ∈ F.orbitalAlgebra η, F.vac (star Y * observable * Y) = 0 := fun Y hY => by
    obtain ⟨q, hq⟩ := F.exists_embed hρ hY
    obtain ⟨M, rfl⟩ := hq q le_rfl
    set v : Sphere.FockVec q := fun S => if S = ∅ then 1 else 0 with hv
    have e0 : ∑ S, v S • F.createSet η S = 1 := by
      rw [Finset.sum_eq_single ∅ (fun S _ hS => by simp [hv, hS]) (by simp)]
      simp [hv, createSet]
    have e1 : F.sphereState η v (star (ρ q M) * observable * ρ q M) =
        F.vac (star (ρ q M) * observable * ρ q M) := by
      rw [sphereState, e0, star_one, one_mul, mul_one]
    rw [← e1, ← F.sphereState_mulVec hη (hρ q), sphereState, star_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hvac q S T, smul_zero,
      smul_zero]
  -- all diagonal matrix elements
  have h2 : ∀ Y : F.lllAlgebra η, F.vac (star (Y : 𝔅) * observable * Y) = 0 := fun Y => by
    have hc : IsClosed {Y : F.lllAlgebra η | F.vac (star (Y : 𝔅) * observable * Y) = 0} :=
      isClosed_eq (F.vac.continuous.comp (((continuous_star.comp continuous_subtype_val).mul
        continuous_const).mul continuous_subtype_val)) continuous_const
    have hsub : {Z : F.lllAlgebra η | (Z : 𝔅) ∈ F.orbitalAlgebra η} ⊆
        {Y : F.lllAlgebra η | F.vac (star (Y : 𝔅) * observable * Y) = 0} := fun Z hZ => h1 Z hZ
    exact closure_minimal hsub hc (F.dense_orbitalAlgebra hη Y)
  -- polarization
  have h3 : ∀ X Y : F.lllAlgebra η, F.vac (star (X : 𝔅) * observable * Y) = 0 := fun X Y => by
    have p1 := h2 (X + Y)
    have p2 := h2 (X + Complex.I • Y)
    have pX := h2 X
    have pY := h2 Y
    have e1 : star ((X + Y : F.lllAlgebra η) : 𝔅) * observable * ((X + Y : F.lllAlgebra η) : 𝔅) =
        star (X : 𝔅) * observable * X + star (X : 𝔅) * observable * Y + star (Y : 𝔅) * observable * X +
          star (Y : 𝔅) * observable * Y := by
      change star ((X : 𝔅) + Y) * observable * ((X : 𝔅) + Y) = _
      rw [star_add]
      noncomm_ring
    have e2 : star ((X + Complex.I • Y : F.lllAlgebra η) : 𝔅) * observable *
        ((X + Complex.I • Y : F.lllAlgebra η) : 𝔅) =
        star (X : 𝔅) * observable * X + Complex.I • (star (X : 𝔅) * observable * Y) -
          Complex.I • (star (Y : 𝔅) * observable * X) + star (Y : 𝔅) * observable * Y := by
      change star ((X : 𝔅) + Complex.I • (Y : 𝔅)) * observable * ((X : 𝔅) + Complex.I • (Y : 𝔅)) = _
      rw [star_add, star_smul, Complex.star_def, Complex.conj_I]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, neg_smul, neg_mul, smul_neg,
        smul_add, Complex.I_mul_I, neg_neg, one_smul]
      abel
    rw [e1, map_add, map_add, map_add, pX, pY, zero_add, add_zero] at p1
    rw [e2, map_add, map_sub, map_add, map_smul, map_smul, pX, pY, zero_add, add_zero, smul_eq_mul,
      smul_eq_mul, ← mul_sub] at p2
    have p3 := (mul_eq_zero.mp p2).resolve_left Complex.I_ne_zero
    linear_combination (p1 + p3) / 2
  have h4 : ‖(⟨observable, hmem⟩ : F.lllAlgebra η)‖ ≤ 0 := F.norm_le_of_vac hη le_rfl fun X Y => by
    have h5 := h3 X Y
    change ‖F.vac (star (X : 𝔅) * observable * Y)‖ ≤ _
    rw [h5, norm_zero, zero_mul, zero_mul]
  exact congrArg Subtype.val (norm_le_zero_iff.mp h4)

/-! ### Part 1: Commutator algebra and vacuum matrix elements -/

-- The gauge action on an orbital creation operator multiplies by `e^{iθ}`.
private lemma gauge_star_field_fockBargmann {η : ℝ → ℝ} (hη : IsCutoff η)
    (θ : ℝ) (orbital : ℕ) :
    F.gauge θ (star (F.field η (fockBargmann orbital))) =
      Complex.exp ((θ : ℂ) * Complex.I) • star (F.field η (fockBargmann orbital)) := by
  rw [map_star, F.gauge_field_isLLL hη θ (isLLL_fockBargmann' orbital), star_smul,
    Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp

-- The coherent-state density is neutral.
private lemma coherentDensity_neutral {η : ℝ → ℝ} (hη : IsCutoff η) (center : ℂ) :
    F.IsNeutral (F.coherentDensity η center) := by
  rw [F.isNeutral_iff_gauge]
  intro θ
  unfold coherentDensity
  rw [map_mul, map_star, F.gauge_field_isLLL hη θ (isLLL_coherentState' center),
    star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add]
  have hzero : starRingEnd ℂ (-(θ : ℂ) * Complex.I) + -(θ : ℂ) * Complex.I = 0 := by
    simp
  rw [hzero, Complex.exp_zero, one_smul]

-- The disk particle number operator is self-adjoint.
private lemma diskNumber_star {η : ℝ → ℝ} (hη : IsCutoff η) {radius : ℝ} (hradius : 0 < radius) :
    star (F.diskNumber η radius) = F.diskNumber η radius := by
  have hsum := (F.hasSum_diskNumber hη hradius).1
  have hstar : HasSum (fun j => star ((diskWeight radius j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))))
      (star (F.diskNumber η radius)) :=
    hsum.map (starAddEquiv : 𝔅 ≃+ 𝔅).toAddMonoidHom continuous_star
  have heq : (fun j => star ((diskWeight radius j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j)))) =
      (fun j => (diskWeight radius j : ℂ) •
        (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) := by
    funext j
    simp [star_smul, star_mul, Complex.star_def]
  rw [heq] at hstar
  exact hstar.unique hsum

-- Commuting the disk number with an orbital creation operator multiplies by the disk weight.
private lemma diskNumber_comm_star_orbital {η : ℝ → ℝ} (hη : IsCutoff η)
    {radius : ℝ} (hradius : 0 < radius) (orbital : ℕ) :
    F.diskNumber η radius * star (F.field η (fockBargmann orbital)) -
      star (F.field η (fockBargmann orbital)) * F.diskNumber η radius =
    (diskWeight radius orbital : ℂ) • star (F.field η (fockBargmann orbital)) := by
  have hsum := (F.hasSum_diskNumber hη hradius).1
  let commMap : 𝔅 →L[ℝ] 𝔅 := Abstract.commL (star (F.field η (fockBargmann orbital)))
  have hcomm : HasSum (fun j => commMap ((diskWeight radius j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))))
      (commMap (F.diskNumber η radius)) :=
    hsum.map commMap.toLinearMap.toAddMonoidHom commMap.continuous
  have hterm : ∀ j : ℕ, commMap ((diskWeight radius j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) =
      if j = orbital then
        (diskWeight radius orbital : ℂ) • star (F.field η (fockBargmann orbital))
      else 0 := by
    intro j
    have hrow := F.row_comm_star hη (isLLL_fockBargmann' orbital)
      (isLLL_fockBargmann' j) (isLLL_fockBargmann' j)
    rw [braket_fock_fock] at hrow
    have hsub : commMap ((diskWeight radius j : ℂ) •
        (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) =
        (diskWeight radius j : ℂ) •
          (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j) *
            star (F.field η (fockBargmann orbital)) -
          star (F.field η (fockBargmann orbital)) *
            (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) := by
      simp only [commMap, Abstract.commL_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [hsub, hrow]
    split_ifs with hj
    · subst hj; simp
    · simp
  simp_rw [hterm] at hcomm
  simp only [commMap, Abstract.commL_apply] at hcomm
  exact hcomm.unique (hasSum_ite_eq orbital _)

-- The commutator of the disk number with a product of orbital creation operators.
private lemma diskNumber_comm_createList {η : ℝ → ℝ} (hη : IsCutoff η)
    {radius : ℝ} (hradius : 0 < radius) (orbitals : List ℕ) :
    F.diskNumber η radius * F.createList η orbitals -
      F.createList η orbitals * F.diskNumber η radius =
    ((orbitals.map fun orbital => (diskWeight radius orbital : ℂ)).sum) •
      F.createList η orbitals := by
  induction orbitals with
  | nil => simp [createList]
  | cons head tail ih =>
    simp only [createList, List.map_cons, List.prod_cons, List.sum_cons]
    have hhead := F.diskNumber_comm_star_orbital hη hradius head
    have hsplit :
        F.diskNumber η radius *
            (star (F.field η (fockBargmann head)) * F.createList η tail) -
          star (F.field η (fockBargmann head)) * F.createList η tail * F.diskNumber η radius =
        (F.diskNumber η radius * star (F.field η (fockBargmann head)) -
            star (F.field η (fockBargmann head)) * F.diskNumber η radius) *
          F.createList η tail +
        star (F.field η (fockBargmann head)) *
          (F.diskNumber η radius * F.createList η tail -
            F.createList η tail * F.diskNumber η radius) := by
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    change F.diskNumber η radius *
        (star (F.field η (fockBargmann head)) * F.createList η tail) -
      star (F.field η (fockBargmann head)) * F.createList η tail * F.diskNumber η radius = _
    rw [hsplit, hhead, ih]
    simp only [createList, smul_mul_assoc, mul_smul_comm, add_smul]

-- The commutator of a product of orbital annihilation operators with the disk number.
private lemma star_createList_comm_diskNumber {η : ℝ → ℝ} (hη : IsCutoff η)
    {radius : ℝ} (hradius : 0 < radius) (orbitals : List ℕ) :
    star (F.createList η orbitals) * F.diskNumber η radius -
      F.diskNumber η radius * star (F.createList η orbitals) =
    ((orbitals.map fun orbital => (diskWeight radius orbital : ℂ)).sum) •
      star (F.createList η orbitals) := by
  have hreal : star ((orbitals.map fun orbital => (diskWeight radius orbital : ℂ)).sum) =
      (orbitals.map fun orbital => (diskWeight radius orbital : ℂ)).sum := by
    induction orbitals with
    | nil => simp
    | cons head tail ih =>
      rw [List.map_cons, List.sum_cons, star_add, ih, Complex.star_def, Complex.conj_ofReal]
  have h := congrArg star (F.diskNumber_comm_createList hη hradius orbitals)
  simpa [star_sub, star_mul, star_smul, F.diskNumber_star hη hradius, hreal] using h

-- The vacuum annihilates the disk number operator on the right.
private lemma vac_mul_diskNumber {η : ℝ → ℝ} (hη : IsCutoff η)
    {radius : ℝ} (hradius : 0 < radius) (observable : 𝔅) :
    F.vac (observable * F.diskNumber η radius) = 0 := by
  have hsum := (F.hasSum_diskNumber hη hradius).1
  let mapL : 𝔅 →L[ℂ] ℂ := F.vac.comp (ContinuousLinearMap.mul ℂ 𝔅 observable)
  have hmap : HasSum (fun j => mapL ((diskWeight radius j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))))
      (mapL (F.diskNumber η radius)) :=
    hsum.map mapL.toLinearMap.toAddMonoidHom mapL.continuous
  have hzero : ∀ j : ℕ, mapL ((diskWeight radius j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) = 0 := by
    intro j
    simp only [mapL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      map_smul, ← mul_assoc, F.vac_mul_field_fockBargmann hη, smul_zero]
  simp_rw [hzero] at hmap
  exact hmap.unique hasSum_zero

-- The vacuum annihilates the disk number operator on the left.
private lemma vac_diskNumber_mul {η : ℝ → ℝ} (hη : IsCutoff η)
    {radius : ℝ} (hradius : 0 < radius) (observable : 𝔅) :
    F.vac (F.diskNumber η radius * observable) = 0 := by
  have hsum := (F.hasSum_diskNumber hη hradius).1
  let mapL : 𝔅 →L[ℂ] ℂ := F.vac.comp ((ContinuousLinearMap.mul ℂ 𝔅).flip observable)
  have hmap : HasSum (fun j => mapL ((diskWeight radius j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))))
      (mapL (F.diskNumber η radius)) :=
    hsum.map mapL.toLinearMap.toAddMonoidHom mapL.continuous
  have hzero : ∀ j : ℕ, mapL ((diskWeight radius j : ℂ) •
      (star (F.field η (fockBargmann j)) * F.field η (fockBargmann j))) = 0 := by
    intro j
    simp only [mapL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', map_smul, mul_assoc,
      F.vac_star_field_fockBargmann_mul hη, smul_zero]
  simp_rw [hzero] at hmap
  exact hmap.unique hasSum_zero

-- Vacuum matrix element of `[A, N_R]` between two creation-list products.
private lemma vac_createList_comm_diskNumber {η : ℝ → ℝ} (hη : IsCutoff η)
    {radius : ℝ} (hradius : 0 < radius) (observable : 𝔅) (left right : List ℕ) :
    F.vac (star (F.createList η left) *
        (observable * F.diskNumber η radius - F.diskNumber η radius * observable) *
        F.createList η right) =
      ((right.map fun j => (diskWeight radius j : ℂ)).sum -
        (left.map fun j => (diskWeight radius j : ℂ)).sum) *
        F.vac (star (F.createList η left) * observable * F.createList η right) := by
  set wLeft := (left.map fun j => (diskWeight radius j : ℂ)).sum
  set wRight := (right.map fun j => (diskWeight radius j : ℂ)).sum
  have hright : F.diskNumber η radius * F.createList η right =
      F.createList η right * F.diskNumber η radius + wRight • F.createList η right :=
    eq_add_of_sub_eq' (F.diskNumber_comm_createList hη hradius right)
  have hleft : star (F.createList η left) * F.diskNumber η radius =
      F.diskNumber η radius * star (F.createList η left) + wLeft • star (F.createList η left) :=
    eq_add_of_sub_eq' (F.star_createList_comm_diskNumber hη hradius left)
  have hexpand : star (F.createList η left) *
        (observable * F.diskNumber η radius - F.diskNumber η radius * observable) *
        F.createList η right =
      (star (F.createList η left) * observable * F.createList η right) * F.diskNumber η radius +
        wRight • (star (F.createList η left) * observable * F.createList η right) -
      (F.diskNumber η radius * (star (F.createList η left) * observable * F.createList η right) +
        wLeft • (star (F.createList η left) * observable * F.createList η right)) := by
    calc star (F.createList η left) *
            (observable * F.diskNumber η radius - F.diskNumber η radius * observable) *
            F.createList η right
        = star (F.createList η left) * observable *
            (F.diskNumber η radius * F.createList η right) -
          (star (F.createList η left) * F.diskNumber η radius) *
            observable * F.createList η right := by
          simp only [mul_sub, sub_mul, mul_assoc]
      _ = _ := by
          rw [hright, hleft]
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [hexpand, map_sub, map_add, map_add, map_smul, map_smul,
    F.vac_mul_diskNumber hη hradius, F.vac_diskNumber_mul hη hradius]
  simp only [zero_add, smul_eq_mul]
  ring

-- The gauge action on a creation-list product multiplies by `e^{i n θ}`.
private lemma gauge_createList {η : ℝ → ℝ} (hη : IsCutoff η) (θ : ℝ) (orbitals : List ℕ) :
    F.gauge θ (F.createList η orbitals) =
      Complex.exp ((orbitals.length : ℂ) * Complex.I * (θ : ℂ)) • F.createList η orbitals := by
  induction orbitals with
  | nil => simp [createList]
  | cons head tail ih =>
    simp only [createList, List.map_cons, List.prod_cons, List.length_cons, map_mul]
    rw [F.gauge_star_field_fockBargmann hη θ head]
    change (Complex.exp ((θ : ℂ) * Complex.I) • star (F.field η (fockBargmann head))) *
      F.gauge θ (F.createList η tail) = _
    rw [ih]
    simp only [createList, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

-- Neutral elements of `A_LLL` have zero vacuum matrix elements between unequal particle numbers.
private lemma vac_createList_eq_zero_of_ne {η : ℝ → ℝ} (hη : IsCutoff η)
    {observable : 𝔅} (hmem : observable ∈ F.lllAlgebra η) (hneut : F.IsNeutral observable)
    {left right : List ℕ} (hne : left.length ≠ right.length) :
    F.vac (star (F.createList η left) * observable * F.createList η right) = 0 := by
  set diff : ℝ := (right.length : ℝ) - (left.length : ℝ)
  have hdiff : diff ≠ 0 := fun h0 => hne (Nat.cast_injective (sub_eq_zero.mp h0)).symm
  let θ : ℝ := Real.pi / diff
  have hstar : F.gauge θ (star (F.createList η left)) =
      Complex.exp (-((left.length : ℂ) * Complex.I * (θ : ℂ))) •
        star (F.createList η left) := by
    rw [map_star, F.gauge_createList hη θ left, star_smul, Complex.star_def, ← Complex.exp_conj]
    congr 2; simp [mul_assoc]
  have hgauge : F.gauge θ (star (F.createList η left) * observable * F.createList η right) =
      (-1 : ℂ) • (star (F.createList η left) * observable * F.createList η right) := by
    rw [map_mul, map_mul, hstar, (F.isNeutral_iff_gauge observable).mp hneut θ,
      F.gauge_createList hη θ right]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add]
    have hexp : (right.length : ℂ) * Complex.I * (θ : ℂ) +
        -((left.length : ℂ) * Complex.I * (θ : ℂ)) = (Real.pi : ℂ) * Complex.I := by
      have hdiffC : (diff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdiff
      have hθ : (θ : ℂ) = (Real.pi : ℂ) / (diff : ℂ) := by simp [θ]
      have hsub : (right.length : ℂ) - (left.length : ℂ) = (diff : ℂ) := by simp [diff]
      rw [hθ]
      calc (right.length : ℂ) * Complex.I * ((Real.pi : ℂ) / (diff : ℂ)) +
            -((left.length : ℂ) * Complex.I * ((Real.pi : ℂ) / (diff : ℂ)))
          = ((right.length : ℂ) - (left.length : ℂ)) * Complex.I *
              ((Real.pi : ℂ) / (diff : ℂ)) := by ring
        _ = (diff : ℂ) * Complex.I * ((Real.pi : ℂ) / (diff : ℂ)) := by rw [hsub]
        _ = (Real.pi : ℂ) * Complex.I := by field_simp
    rw [hexp, Complex.exp_pi_mul_I]
  have hall : star (F.createList η left) * observable * F.createList η right ∈ F.allSlots :=
    mul_mem (mul_mem (star_mem (F.createList_mem_allSlots hη left))
      (F.lllAlgebra_le_allSlots hη hmem)) (F.createList_mem_allSlots hη right)
  have hinv := F.vac_gauge θ hall
  rw [hgauge, map_smul, neg_one_smul] at hinv
  have h2 : F.vac (star (F.createList η left) * observable * F.createList η right) +
      F.vac (star (F.createList η left) * observable * F.createList η right) = 0 := by
    have h0 := congrArg
      (· + F.vac (star (F.createList η left) * observable * F.createList η right)) hinv
    simpa [neg_add_cancel] using h0.symm
  exact add_self_eq_zero.mp h2

-- If `[A, N_R]` converges in norm as `R → ∞` for a neutral `A ∈ A_LLL`, the limit is `0`.
private lemma eq_zero_of_tendsto_comm_disk {η : ℝ → ℝ} (hη : IsCutoff η)
    {observable limit : 𝔅} (hmem : observable ∈ F.lllAlgebra η) (hneut : F.IsNeutral observable)
    (hlim : Tendsto (fun radius => observable * F.diskNumber η radius -
      F.diskNumber η radius * observable) atTop (𝓝 limit)) :
    limit = 0 := by
  have hlimit_mem : limit ∈ F.lllAlgebra η := by
    refine (F.isClosed_lllAlgebra η).mem_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with radius hradius
    have hN := (F.hasSum_diskNumber hη hradius).2.1
    exact sub_mem (mul_mem hmem hN) (mul_mem hN hmem)
  refine F.eq_zero_of_vac_createSet_zero hη hlimit_mem fun q S T => ?_
  obtain ⟨left, _, hleft⟩ := F.exists_createList_eq_createSet hη S
  obtain ⟨right, _, hright⟩ := F.exists_createList_eq_createSet hη T
  rw [← hleft, ← hright]
  let evalL : 𝔅 →L[ℂ] ℂ := F.vac.comp
    (ContinuousLinearMap.mulLeftRight ℂ 𝔅 (star (F.createList η left)) (F.createList η right))
  have h1 : Tendsto (fun radius => evalL (observable * F.diskNumber η radius -
      F.diskNumber η radius * observable)) atTop (𝓝 (evalL limit)) :=
    (evalL.continuous.tendsto limit).comp hlim
  have h2 : Tendsto (fun radius => evalL (observable * F.diskNumber η radius -
      F.diskNumber η radius * observable)) atTop (𝓝 0) := by
    have hev : (fun radius => evalL (observable * F.diskNumber η radius -
        F.diskNumber η radius * observable)) =ᶠ[atTop]
        fun radius => ((right.map fun j => (diskWeight radius j : ℂ)).sum -
          (left.map fun j => (diskWeight radius j : ℂ)).sum) *
          F.vac (star (F.createList η left) * observable * F.createList η right) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with radius hradius
      simpa [evalL, mul_assoc] using
        F.vac_createList_comm_diskNumber hη hradius observable left right
    refine Tendsto.congr' hev.symm ?_
    by_cases hlen : left.length = right.length
    · have hsub := (tendsto_list_diskWeight_sum right).sub (tendsto_list_diskWeight_sum left)
      rw [hlen, sub_self] at hsub
      simpa using hsub.mul_const _
    · simp [F.vac_createList_eq_zero_of_ne hη hmem hneut hlen]
  simpa [evalL, mul_assoc] using tendsto_nhds_unique h1 h2

/-! ### Part 2: Uniform localization, integrals, and convergence of `[B, τ(N_R)]` -/

-- Coherent-state densities are uniformly localized at every order.
private lemma exists_locBd_coherentDensity {η : ℝ → ℝ} (hη : IsCutoff η) (order : ℕ) :
    ∃ bound : ℝ, 0 < bound ∧
      ∀ center : ℂ, (F.roof hη).LocBd center order bound (F.coherentDensity η center) := by
  obtain ⟨cField, hcField, hField⟩ := F.locBd_field_conc hη order
  obtain ⟨cConc, hcConc, hConc⟩ := exists_conc_coherentState (order + 8)
  refine ⟨3 * (cField * cConc * (cField * cConc)), by positivity, fun center => ?_⟩
  have h := hField center cConc (coherentState center) hcConc (hConc center)
  exact h.star.mul h

-- An automorphism commuting with the gauge action preserves neutrality in both directions.
private lemma isNeutral_of_gauge_comm {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η)
    (hτgauge : ∀ (θ : ℝ) (A A' : F.lllAlgebra η),
      (A' : 𝔅) = F.gauge θ A → (τ A' : 𝔅) = F.gauge θ (τ A))
    {A : F.lllAlgebra η} (hneut : F.IsNeutral (A : 𝔅)) :
    F.IsNeutral (τ A : 𝔅) ∧ F.IsNeutral (τ.symm A : 𝔅) := by
  constructor
  · rw [F.isNeutral_iff_gauge]
    intro θ
    exact (hτgauge θ A A ((F.isNeutral_iff_gauge (A : 𝔅)).mp hneut θ).symm).symm
  · rw [F.isNeutral_iff_gauge]
    intro θ
    let A' : F.lllAlgebra η := ⟨F.gauge θ (τ.symm A : 𝔅),
      F.gauge_mem_lll hη θ (τ.symm A : 𝔅) (τ.symm A).property⟩
    have h1 : (τ A' : 𝔅) = F.gauge θ (τ (τ.symm A) : 𝔅) := hτgauge θ (τ.symm A) A' rfl
    have h2 : (τ A' : 𝔅) = (A : 𝔅) := by
      rw [h1, StarAlgEquiv.apply_symm_apply]
      exact (F.isNeutral_iff_gauge (A : 𝔅)).mp hneut θ
    have h3 : τ A' = τ (τ.symm A) := Subtype.ext (by simpa using h2)
    have h4 : A' = τ.symm A := τ.injective h3
    exact congrArg Subtype.val h4

-- The automorphism `τ` carries the disk number integral into the integral of `τ(n_w)`.
private lemma map_diskNumber_eq_integral {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) {radius : ℝ} (hradius : 0 < radius)
    (diskOp : F.lllAlgebra η) (hdiskOp : (diskOp : 𝔅) = F.diskNumber η radius) :
    IntegrableOn (fun w : ℂ => (τ (F.coherentDensitySub η w) : 𝔅)) {w : ℂ | ‖w‖ ≤ radius} ∧
      (τ diskOp : 𝔅) = ((2 * Real.pi)⁻¹ : ℝ) •
        ∫ w in {w : ℂ | ‖w‖ ≤ radius}, (τ (F.coherentDensitySub η w) : 𝔅) := by
  haveI : CompleteSpace (F.lllAlgebra η) := (F.isClosed_lllAlgebra η).completeSpace_coe
  let valL : F.lllAlgebra η →L[ℝ] 𝔅 :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_subtype_val }
  let tauL : F.lllAlgebra η →L[ℝ] 𝔅 :=
    { toFun := fun x => (τ x : 𝔅)
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        rw [← Complex.coe_smul r x, map_smul, ← Complex.coe_smul r (τ x : 𝔅)]
        simp
      cont := continuous_subtype_val.comp (F.continuous_lllEquiv hη τ) }
  have hint := F.integrableOn_coherentDensitySub hη hradius
  have hval_int : ∫ w in {w : ℂ | ‖w‖ ≤ radius}, (F.coherentDensitySub η w : 𝔅) =
      valL (∫ w in {w : ℂ | ‖w‖ ≤ radius}, F.coherentDensitySub η w) :=
    valL.integral_comp_comm hint
  have hdisk_sub : diskOp = ((2 * Real.pi)⁻¹ : ℝ) •
      ∫ w in {w : ℂ | ‖w‖ ≤ radius}, F.coherentDensitySub η w := by
    apply Subtype.ext
    rw [hdiskOp, (F.diskNumber_eq_integral hη hradius).2]
    change ((2 * Real.pi)⁻¹ : ℝ) • ∫ w in {w : ℂ | ‖w‖ ≤ radius},
        (F.coherentDensitySub η w : 𝔅) =
      valL (((2 * Real.pi)⁻¹ : ℝ) • ∫ w in {w : ℂ | ‖w‖ ≤ radius}, F.coherentDensitySub η w)
    rw [hval_int, map_smul]
  refine ⟨tauL.integrable_comp hint, ?_⟩
  have htau_int := tauL.integral_comp_comm hint
  change tauL diskOp = ((2 * Real.pi)⁻¹ : ℝ) •
    ∫ w in {w : ℂ | ‖w‖ ≤ radius}, tauL (F.coherentDensitySub η w)
  rw [hdisk_sub, map_smul, htau_int]

-- Commutator with `τ(N_R)` equals `(2π)⁻¹` times the disk integral of `[B, τ(n_w)]`.
private lemma comm_map_diskNumber_eq_integral {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) {radius : ℝ} (hradius : 0 < radius)
    (observable : 𝔅) (diskOp : F.lllAlgebra η) (hdiskOp : (diskOp : 𝔅) = F.diskNumber η radius) :
    IntegrableOn (fun w : ℂ => observable * (τ (F.coherentDensitySub η w) : 𝔅) -
        (τ (F.coherentDensitySub η w) : 𝔅) * observable) {w : ℂ | ‖w‖ ≤ radius} ∧
      observable * (τ diskOp : 𝔅) - (τ diskOp : 𝔅) * observable = ((2 * Real.pi)⁻¹ : ℝ) •
        ∫ w in {w : ℂ | ‖w‖ ≤ radius},
          (observable * (τ (F.coherentDensitySub η w) : 𝔅) -
            (τ (F.coherentDensitySub η w) : 𝔅) * observable) := by
  obtain ⟨hint, heq⟩ := F.map_diskNumber_eq_integral hη τ hradius diskOp hdiskOp
  let commOp : 𝔅 →L[ℝ] 𝔅 := -Abstract.commL observable
  have hcomm_apply : ∀ X : 𝔅, commOp X = observable * X - X * observable := fun X => by
    simp [commOp]
  refine ⟨?_, ?_⟩
  · change Integrable _ _
    simpa only [hcomm_apply] using commOp.integrable_comp hint
  · have hcomp := commOp.integral_comp_comm hint
    have hval : commOp (τ diskOp : 𝔅) = ((2 * Real.pi)⁻¹ : ℝ) •
        ∫ w in {w : ℂ | ‖w‖ ≤ radius}, commOp (τ (F.coherentDensitySub η w) : 𝔅) := by
      rw [heq, map_smul, hcomp]
    simpa only [hcomm_apply] using hval

-- The increment of `[B, τ(N_R)]` between radii `r₁ ≤ r₂` is the annulus integral of `[B, τ(n_w)]`.
private lemma comm_map_diskNumber_sub_eq_annulus {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (observable : 𝔅) (disk₁ disk₂ : F.lllAlgebra η)
    (hd₁ : (disk₁ : 𝔅) = F.diskNumber η r₁) (hd₂ : (disk₂ : 𝔅) = F.diskNumber η r₂) :
    (observable * (τ disk₂ : 𝔅) - (τ disk₂ : 𝔅) * observable) -
      (observable * (τ disk₁ : 𝔅) - (τ disk₁ : 𝔅) * observable) =
      ((2 * Real.pi)⁻¹ : ℝ) • ∫ w in {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ r₂},
        (observable * (τ (F.coherentDensitySub η w) : 𝔅) -
          (τ (F.coherentDensitySub η w) : 𝔅) * observable) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  obtain ⟨hint₁, heq₁⟩ := F.comm_map_diskNumber_eq_integral hη τ hr₁ observable disk₁ hd₁
  obtain ⟨hint₂, heq₂⟩ := F.comm_map_diskNumber_eq_integral hη τ hr₂ observable disk₂ hd₂
  let ann : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ r₂}
  have hunion : {w : ℂ | ‖w‖ ≤ r₂} = {w : ℂ | ‖w‖ ≤ r₁} ∪ ann := by
    ext w
    simp only [ann, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h
      by_cases h1 : ‖w‖ ≤ r₁
      · exact Or.inl h1
      · exact Or.inr ⟨lt_of_not_ge h1, h⟩
    · rintro (h | ⟨_, h⟩)
      · exact h.trans hle
      · exact h
  have hdisj : Disjoint {w : ℂ | ‖w‖ ≤ r₁} ann :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1 h2.1
  have hmeas : MeasurableSet ann :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hintA : IntegrableOn (fun w : ℂ => observable * (τ (F.coherentDensitySub η w) : 𝔅) -
      (τ (F.coherentDensitySub η w) : 𝔅) * observable) ann :=
    hint₂.mono_set fun _ hw => hw.2
  rw [heq₂, heq₁, hunion, setIntegral_union hdisj hmeas hint₁ hintA, smul_add,
    add_sub_cancel_left]

-- Real scalar multiplication scales the distance to a disk algebra by the absolute value.
private lemma far_real_smul {η : ℝ → ℝ} (hη : IsCutoff η) (center : ℂ) (radius scalar : ℝ)
    (observable : 𝔅) :
    (F.roof hη).far center radius (scalar • observable) =
      |scalar| * (F.roof hη).far center radius observable := by
  rw [LatticeSystem.far_eq_norm, LatticeSystem.far_eq_norm, ← Complex.coe_smul, map_smul,
    norm_smul, Complex.norm_real, Real.norm_eq_abs]

-- Pointwise fourth-power norm decay for `[B, τ(n_w)]` from order-40 localization.
private lemma norm_comm_map_density_decay_four {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) {g c40 K : ℝ} (hg : 1 ≤ g) (hc40 : 0 < c40)
    (hτgauge : ∀ (θ : ℝ) (A A' : F.lllAlgebra η),
      (A' : 𝔅) = F.gauge θ A → (τ A' : 𝔅) = F.gauge θ (τ A))
    (hτloc : ∀ (p : ℂ) (C : ℝ) (A : F.lllAlgebra η),
      (F.roof hη).LocBd p 40 C (A : 𝔅) → (F.roof hη).LocBd p 40 (g * C) (τ A : 𝔅))
    (hloc40 : ∀ w : ℂ, (F.roof hη).LocBd w 40 c40 (F.coherentDensity η w))
    {B : F.lllAlgebra η} (hneut : F.IsNeutral (B : 𝔅)) {z : ℂ}
    (hloc : (F.roof hη).LocBd z 40 K (B : 𝔅)) (w : ℂ) :
    ‖(B : 𝔅) * (τ (F.coherentDensitySub η w) : 𝔅) -
        (τ (F.coherentDensitySub η w) : 𝔅) * B‖ ≤
      (32 * 4 ^ 40 * (K * (g * c40))) * ((1 + ‖w - z‖) ^ 4)⁻¹ := by
  have hK : 0 < K := hloc.pos
  have hnw_neut := (F.isNeutral_of_gauge_comm hη τ hτgauge
    (A := F.coherentDensitySub η w) (F.coherentDensity_neutral hη w)).1
  have hnw_loc := hτloc w c40 (F.coherentDensitySub η w) (hloc40 w)
  refine (F.norm_comm_le_of_neutral hη 40 hloc hnw_loc hneut hnw_neut).trans ?_
  rw [norm_sub_rev]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith [norm_nonneg (w - z)]) (by norm_num : 4 ≤ 40)))
    (by positivity)

-- The annulus increment of `[B, τ(N_R)]` is bounded by the decay tail outside `B_{r₁}`.
private lemma comm_map_diskNumber_tail_bound {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) {g c40 K : ℝ} (hg : 1 ≤ g) (hc40 : 0 < c40)
    (hτgauge : ∀ (θ : ℝ) (A A' : F.lllAlgebra η),
      (A' : 𝔅) = F.gauge θ A → (τ A' : 𝔅) = F.gauge θ (τ A))
    (hτloc : ∀ (p : ℂ) (C : ℝ) (A : F.lllAlgebra η),
      (F.roof hη).LocBd p 40 C (A : 𝔅) → (F.roof hη).LocBd p 40 (g * C) (τ A : 𝔅))
    (hloc40 : ∀ w : ℂ, (F.roof hη).LocBd w 40 c40 (F.coherentDensity η w))
    {B : F.lllAlgebra η} (hneut : F.IsNeutral (B : 𝔅)) {z : ℂ}
    (hloc : (F.roof hη).LocBd z 40 K (B : 𝔅)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    ‖((B : 𝔅) * (τ (F.diskNumberSub hη r₂) : 𝔅) - (τ (F.diskNumberSub hη r₂) : 𝔅) * B) -
      ((B : 𝔅) * (τ (F.diskNumberSub hη r₁) : 𝔅) - (τ (F.diskNumberSub hη r₁) : 𝔅) * B)‖ ≤
      ((2 * Real.pi)⁻¹ * (32 * 4 ^ 40 * (K * (g * c40)))) *
        ∫ w in (Metric.closedBall (0 : ℂ) r₁)ᶜ, ((1 + ‖w - z‖) ^ 4)⁻¹ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  have hK : 0 < K := hloc.pos
  rw [F.comm_map_diskNumber_sub_eq_annulus hη τ hr₁ hle (B : 𝔅)
    (F.diskNumberSub hη r₁) (F.diskNumberSub hη r₂)
    (F.diskNumberSub_coe hη hr₁) (F.diskNumberSub_coe hη hr₂),
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  have hpt := F.norm_comm_map_density_decay_four hη τ hg hc40 hτgauge hτloc hloc40 hneut hloc
  have hset : {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ r₂} ⊆ (Metric.closedBall (0 : ℂ) r₁)ᶜ := fun w hw => by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; exact hw.1
  calc (2 * Real.pi)⁻¹ * ‖∫ w in {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ r₂},
          ((B : 𝔅) * (τ (F.coherentDensitySub η w) : 𝔅) -
            (τ (F.coherentDensitySub η w) : 𝔅) * B)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ w in {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ r₂},
          ‖(B : 𝔅) * (τ (F.coherentDensitySub η w) : 𝔅) -
            (τ (F.coherentDensitySub η w) : 𝔅) * B‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ w in {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ r₂},
          (32 * 4 ^ 40 * (K * (g * c40))) * ((1 + ‖w - z‖) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun _ => norm_nonneg _)
          ((Abstract.integrable_decay z).const_mul _).integrableOn
          (Eventually.of_forall hpt)) (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (32 * 4 ^ 40 * (K * (g * c40)))) *
          ∫ w in {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ r₂}, ((1 + ‖w - z‖) ^ 4)⁻¹ := by
        rw [integral_const_mul, ← mul_assoc]
    _ ≤ ((2 * Real.pi)⁻¹ * (32 * 4 ^ 40 * (K * (g * c40)))) *
          ∫ w in (Metric.closedBall (0 : ℂ) r₁)ᶜ, ((1 + ‖w - z‖) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set (Abstract.integrable_decay z).integrableOn
          (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hset)) (by positivity)

-- For any automorphism `τ` preserving neutrality and order-40 localization, `[B, τ(N_R)] → 0`.
private lemma tendsto_comm_map_disk {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) {g : ℝ} (hg : 1 ≤ g)
    (hτgauge : ∀ (θ : ℝ) (A A' : F.lllAlgebra η),
      (A' : 𝔅) = F.gauge θ A → (τ A' : 𝔅) = F.gauge θ (τ A))
    (hτloc : ∀ (p : ℂ) (C : ℝ) (A : F.lllAlgebra η),
      (F.roof hη).LocBd p 40 C (A : 𝔅) → (F.roof hη).LocBd p 40 (g * C) (τ A : 𝔅))
    {B : F.lllAlgebra η} (hneut : F.IsNeutral (B : 𝔅)) {z : ℂ} {K : ℝ}
    (hloc : (F.roof hη).LocBd z 40 K (B : 𝔅)) :
    Tendsto (fun radius => (B : 𝔅) * (τ (F.diskNumberSub hη radius) : 𝔅) -
      (τ (F.diskNumberSub hη radius) : 𝔅) * B) atTop (𝓝 0) := by
  obtain ⟨c40, hc40, hloc40⟩ := F.exists_locBd_coherentDensity hη 40
  set cNorm : ℝ := (2 * Real.pi)⁻¹ * (32 * 4 ^ 40 * (K * (g * c40)))
  have htail_lim : Tendsto (fun radius : ℝ => cNorm *
      ∫ w in (Metric.closedBall (0 : ℂ) radius)ᶜ, ((1 + ‖w - z‖) ^ 4)⁻¹) atTop (𝓝 0) := by
    simpa using (Abstract.DensityFamily.tendsto_decay_compl z).const_mul cNorm
  obtain ⟨limit, hlim⟩ := exists_tendsto_of_tail_bound htail_lim fun r₁ r₂ hr₁ hle =>
    F.comm_map_diskNumber_tail_bound hη τ hg hc40 hτgauge hτloc hloc40 hneut hloc hr₁ hle
  have hlimit_mem : limit ∈ F.lllAlgebra η := by
    refine (F.isClosed_lllAlgebra η).mem_of_tendsto hlim (Eventually.of_forall fun radius => ?_)
    exact sub_mem (mul_mem B.property (τ (F.diskNumberSub hη radius)).property)
      (mul_mem (τ (F.diskNumberSub hη radius)).property B.property)
  let limitSub : F.lllAlgebra η := ⟨limit, hlimit_mem⟩
  let commSub : ℝ → F.lllAlgebra η := fun radius =>
    B * τ (F.diskNumberSub hη radius) - τ (F.diskNumberSub hη radius) * B
  have hlim_sub : Tendsto commSub atTop (𝓝 limitSub) := tendsto_subtype_rng.mpr hlim
  have hlim_symm : Tendsto (fun radius => (τ.symm (commSub radius) : 𝔅))
      atTop (𝓝 (τ.symm limitSub : 𝔅)) :=
    (continuous_subtype_val.comp (F.continuous_lllEquiv hη τ.symm)).continuousAt.tendsto.comp
      hlim_sub
  have hlim_pull : Tendsto (fun radius => (τ.symm B : 𝔅) * F.diskNumber η radius -
      F.diskNumber η radius * (τ.symm B : 𝔅)) atTop (𝓝 (τ.symm limitSub : 𝔅)) := by
    refine hlim_symm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with radius hradius
    simp [commSub, F.diskNumberSub_coe hη hradius]
  have hsymm_zero : (τ.symm limitSub : 𝔅) = 0 :=
    F.eq_zero_of_tendsto_comm_disk hη (τ.symm B).property
      (F.isNeutral_of_gauge_comm hη τ hτgauge hneut).2 hlim_pull
  have hlimit_zero : limit = 0 := by
    have h1 : τ.symm limitSub = 0 := Subtype.ext hsymm_zero
    have h2 : limitSub = 0 := by simpa using congrArg τ h1
    exact congrArg Subtype.val h2
  rwa [hlimit_zero] at hlim

/-! ### Part 3: Pointwise order-8 localization and integral family estimate -/

-- Pointwise order-8 localization of `[B, τ(n_w)]` obtained by interpolating order-40 and order-16 bounds.
private lemma locBd_eight_comm_pointwise {η : ℝ → ℝ} (hη : IsCutoff η)
    {z w : ℂ} {K g c40 c16 : ℝ} {B nw : 𝔅}
    (hK : 0 < K) (hg : 0 < g) (hc40 : 0 < c40) (hc16 : 0 < c16)
    (hBneut : F.IsNeutral B) (hnwneut : F.IsNeutral nw)
    (hBloc : (F.roof hη).LocBd z 40 K B)
    (hnw40 : (F.roof hη).LocBd w 40 (g * c40) nw)
    (hnw16 : (F.roof hη).LocBd w 16 (g * c16) nw) :
    (F.roof hη).LocBd z 8
      (Real.sqrt ((32 * 4 ^ 40 * c40) * (12 * c16)) * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹)
      (B * nw - nw * B) := by
  have hnorm : ‖B * nw - nw * B‖ ≤
      (32 * 4 ^ 40 * c40) * g * K * ((1 + ‖z - w‖) ^ 40)⁻¹ :=
    (F.norm_comm_le_of_neutral hη 40 hBloc hnw40 hBneut hnwneut).trans_eq (by ring)
  have hB16 : (F.roof hη).LocBd z 16 K B := hBloc.mono (by norm_num) le_rfl
  have hnw_rec : (F.roof hη).LocBd z 16 (g * c16 * (1 + ‖z - w‖) ^ 16) nw := by
    simpa [norm_sub_rev] using hnw16.recenter z
  have hsub_loc : (F.roof hη).LocBd z 16
      ((12 * c16) * g * K * (1 + ‖z - w‖) ^ 16) (B * nw - nw * B) := by
    have hsub := (hB16.mul hnw_rec).sub (hnw_rec.mul hB16)
    have heq : 2 * (3 * (K * (g * c16 * (1 + ‖z - w‖) ^ 16)) +
        3 * (g * c16 * (1 + ‖z - w‖) ^ 16 * K)) =
        (12 * c16) * g * K * (1 + ‖z - w‖) ^ 16 := by ring
    rwa [heq] at hsub
  have hinterp := LatticeSystem.LocBd.interpolate (D := 8) (by positivity) hnorm hsub_loc
  have hsqrt : Real.sqrt (((32 * 4 ^ 40 * c40) * g * K * ((1 + ‖z - w‖) ^ 40)⁻¹) *
      ((12 * c16) * g * K * (1 + ‖z - w‖) ^ 16)) =
      Real.sqrt ((32 * 4 ^ 40 * c40) * (12 * c16)) * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹ := by
    have hu : (0 : ℝ) < 1 + ‖z - w‖ := by positivity
    have hsq : (((32 * 4 ^ 40 * c40) * g * K * ((1 + ‖z - w‖) ^ 40)⁻¹) *
        ((12 * c16) * g * K * (1 + ‖z - w‖) ^ 16)) =
        (Real.sqrt ((32 * 4 ^ 40 * c40) * (12 * c16)) * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [hsq, Real.sqrt_sq (by positivity)]
  rwa [hsqrt] at hinterp

-- Integrating `±(2π)⁻¹ [B, τ(n_w)]` over a subset `S` with a decay-12 integral bound is order-8 local.
private lemma locBd_integral_comm_subset {η : ℝ → ℝ} (hη : IsCutoff η)
    {z : ℂ} {K g c8 sideBound : ℝ}
    (hK : 0 < K) (hg : 0 < g) (hc8 : 0 < c8) (hside : 0 < sideBound)
    {Y : ℂ → 𝔅} (hYsm : StronglyMeasurable Y)
    (hYloc : ∀ w, (F.roof hη).LocBd z 8 (c8 * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹) (Y w))
    {S : Set ℂ} {scalar : ℝ} (hscalar : |scalar| = (2 * Real.pi)⁻¹)
    (hInt : ∫ w in S, ((1 + ‖z - w‖) ^ 12)⁻¹ ≤ sideBound) :
    (F.roof hη).LocBd z 8 ((2 * Real.pi)⁻¹ * c8 * g * K * sideBound)
      (scalar • ∫ w in S, Y w) := by
  let env : ℂ → ℝ := fun w => (2 * Real.pi)⁻¹ * c8 * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹
  have henv_int : IntegrableOn env S :=
    (integrable_decay_pow z (by positivity) (by norm_num : 4 ≤ 12)).integrableOn
  have hYnorm : ∀ w, ‖scalar • Y w‖ ≤ env w := by
    intro w
    rw [norm_smul, Real.norm_eq_abs, hscalar]
    calc (2 * Real.pi)⁻¹ * ‖Y w‖
        ≤ (2 * Real.pi)⁻¹ * (c8 * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹) :=
          mul_le_mul_of_nonneg_left (hYloc w).norm_le (by positivity)
      _ = env w := by simp only [env]; ring
  have hYint : IntegrableOn (fun w => scalar • Y w) S :=
    henv_int.mono' (hYsm.const_smul scalar).aestronglyMeasurable (Eventually.of_forall hYnorm)
  have hYfar : ∀ (w : ℂ) (r : ℝ), 0 ≤ r →
      (F.roof hη).far z r (scalar • Y w) ≤ env w * ((1 + r) ^ 8)⁻¹ := by
    intro w r hr
    rw [F.far_real_smul hη z r scalar (Y w), hscalar]
    calc (2 * Real.pi)⁻¹ * (F.roof hη).far z r (Y w)
        ≤ (2 * Real.pi)⁻¹ * (c8 * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹ * ((1 + r) ^ 8)⁻¹) :=
          mul_le_mul_of_nonneg_left ((hYloc w).far_le r hr) (by positivity)
      _ = env w * ((1 + r) ^ 8)⁻¹ := by simp only [env]; ring
  have hle : ∫ w in S, env w ≤ (2 * Real.pi)⁻¹ * c8 * g * K * sideBound := by
    have heq : ∫ w in S, env w =
        ((2 * Real.pi)⁻¹ * c8 * g * K) * ∫ w in S, ((1 + ‖z - w‖) ^ 12)⁻¹ :=
      integral_const_mul _ _
    rw [heq]
    exact mul_le_mul_of_nonneg_left hInt (by positivity)
  rw [← integral_smul]
  exact LatticeSystem.LocBd.integral_family hYint henv_int hYnorm hYfar (by positivity) hle

-- The commutator `[B, τ(n_w)]` is strongly measurable in `w`.
private lemma stronglyMeasurable_comm_map_density {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) (observable : 𝔅) :
    StronglyMeasurable fun w : ℂ =>
      observable * (τ (F.coherentDensitySub η w) : 𝔅) -
        (τ (F.coherentDensitySub η w) : 𝔅) * observable := by
  have hsub := F.stronglyMeasurable_coherentDensitySub hη
  have htau : StronglyMeasurable fun w : ℂ => (τ (F.coherentDensitySub η w) : 𝔅) :=
    (continuous_subtype_val.comp (F.continuous_lllEquiv hη τ)).comp_stronglyMeasurable hsub
  exact (continuous_const.mul continuous_id |>.comp_stronglyMeasurable htau).sub
    ((continuous_id.mul continuous_const).comp_stronglyMeasurable htau)

-- Outer case (`|z| > R`): integrate `[B, τ(n_w)]` directly over the disk `|w| ≤ R`.
private lemma comm_disk_local_outer {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) {R K g c8 cSide : ℝ} {z : ℂ}
    {B N : F.lllAlgebra η} (hR : 0 < R) (hK : 0 < K) (hg : 0 < g) (hc8 : 0 < c8)
    (hcSide : 0 < cSide) (hN : (N : 𝔅) = F.diskNumber η R)
    (hYloc : ∀ w : ℂ, (F.roof hη).LocBd z 8 (c8 * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹)
      ((B : 𝔅) * (τ (F.coherentDensitySub η w) : 𝔅) -
        (τ (F.coherentDensitySub η w) : 𝔅) * B))
    (hSideOut : ∫ w in {w : ℂ | ‖w‖ ≤ R}, ((1 + ‖z - w‖) ^ 12)⁻¹ ≤
      cSide * ((1 + |‖z‖ - R|) ^ 8)⁻¹) :
    (F.roof hη).LocBd z 8
      (((2 * Real.pi)⁻¹ * c8 * cSide) * g * K * ((1 + |‖z‖ - R|) ^ 4)⁻¹)
      ((B : 𝔅) * (τ N : 𝔅) - (τ N : 𝔅) * B) := by
  have hpow : ((1 + |‖z‖ - R|) ^ 8)⁻¹ ≤ ((1 + |‖z‖ - R|) ^ 4)⁻¹ :=
    inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith [abs_nonneg (‖z‖ - R)]) (by norm_num : 4 ≤ 8))
  have hInt : ∫ w in {w : ℂ | ‖w‖ ≤ R}, ((1 + ‖z - w‖) ^ 12)⁻¹ ≤
      cSide * ((1 + |‖z‖ - R|) ^ 4)⁻¹ :=
    hSideOut.trans (mul_le_mul_of_nonneg_left hpow hcSide.le)
  have hlocInt := F.locBd_integral_comm_subset hη hK hg hc8 (by positivity)
    (F.stronglyMeasurable_comm_map_density hη τ (B : 𝔅)) hYloc
    (S := {w : ℂ | ‖w‖ ≤ R}) (scalar := (2 * Real.pi)⁻¹) (abs_of_pos (by positivity)) hInt
  have hconst : (2 * Real.pi)⁻¹ * c8 * g * K * (cSide * ((1 + |‖z‖ - R|) ^ 4)⁻¹) =
      ((2 * Real.pi)⁻¹ * c8 * cSide) * g * K * ((1 + |‖z‖ - R|) ^ 4)⁻¹ := by ring
  rw [hconst] at hlocInt
  rwa [(F.comm_map_diskNumber_eq_integral hη τ hR (B : 𝔅) N hN).2]

-- Inner case (`|z| ≤ R`): pass to the limit `R' → ∞` on annulus complements.
private lemma comm_disk_local_inner {η : ℝ → ℝ} (hη : IsCutoff η)
    (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) {R K g c8 cSide : ℝ} {z : ℂ}
    {B N : F.lllAlgebra η} (hR : 0 < R) (hg : 1 ≤ g) (hc8 : 0 < c8) (hcSide : 0 < cSide)
    (hN : (N : 𝔅) = F.diskNumber η R) (hBneut : F.IsNeutral (B : 𝔅))
    (hBloc : (F.roof hη).LocBd z 40 K (B : 𝔅))
    (hτgauge : ∀ (θ : ℝ) (A A' : F.lllAlgebra η),
      (A' : 𝔅) = F.gauge θ A → (τ A' : 𝔅) = F.gauge θ (τ A))
    (hτloc40 : ∀ (p : ℂ) (C : ℝ) (A : F.lllAlgebra η),
      (F.roof hη).LocBd p 40 C (A : 𝔅) → (F.roof hη).LocBd p 40 (g * C) (τ A : 𝔅))
    (hYloc : ∀ w : ℂ, (F.roof hη).LocBd z 8 (c8 * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹)
      ((B : 𝔅) * (τ (F.coherentDensitySub η w) : 𝔅) -
        (τ (F.coherentDensitySub η w) : 𝔅) * B))
    (hSideIn : ∫ w in {w : ℂ | R < ‖w‖}, ((1 + ‖z - w‖) ^ 12)⁻¹ ≤
      cSide * ((1 + |‖z‖ - R|) ^ 8)⁻¹) :
    (F.roof hη).LocBd z 8
      (((2 * Real.pi)⁻¹ * c8 * cSide) * g * K * ((1 + |‖z‖ - R|) ^ 4)⁻¹)
      ((B : 𝔅) * (τ N : 𝔅) - (τ N : 𝔅) * B) := by
  have hlim0 := F.tendsto_comm_map_disk hη τ hg hτgauge hτloc40 hBneut hBloc
  have hlim : Tendsto (fun R' =>
      ((B : 𝔅) * (τ N : 𝔅) - (τ N : 𝔅) * B) -
        ((B : 𝔅) * (τ (F.diskNumberSub hη R') : 𝔅) -
          (τ (F.diskNumberSub hη R') : 𝔅) * B))
      atTop (𝓝 ((B : 𝔅) * (τ N : 𝔅) - (τ N : 𝔅) * B)) := by
    simpa using tendsto_const_nhds.sub hlim0
  refine F.locBd_of_tendsto hη hlim ?_
  filter_upwards [eventually_gt_atTop R] with R' hRR'
  have hR' : 0 < R' := hR.trans hRR'
  have hdiff := F.comm_map_diskNumber_sub_eq_annulus hη τ hR hRR'.le (B : 𝔅)
    N (F.diskNumberSub hη R') hN (F.diskNumberSub_coe hη hR')
  have hneg_diff : ((B : 𝔅) * (τ N : 𝔅) - (τ N : 𝔅) * B) -
      ((B : 𝔅) * (τ (F.diskNumberSub hη R') : 𝔅) -
        (τ (F.diskNumberSub hη R') : 𝔅) * B) =
      (-((2 * Real.pi)⁻¹ : ℝ)) • ∫ w in {w : ℂ | R < ‖w‖ ∧ ‖w‖ ≤ R'},
        ((B : 𝔅) * (τ (F.coherentDensitySub η w) : 𝔅) -
          (τ (F.coherentDensitySub η w) : 𝔅) * B) := by
    rw [neg_smul, ← hdiff, neg_sub]
  have hpow : ((1 + |‖z‖ - R|) ^ 8)⁻¹ ≤ ((1 + |‖z‖ - R|) ^ 4)⁻¹ :=
    inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith [abs_nonneg (‖z‖ - R)]) (by norm_num : 4 ≤ 8))
  have hmono : ∫ w in {w : ℂ | R < ‖w‖ ∧ ‖w‖ ≤ R'}, ((1 + ‖z - w‖) ^ 12)⁻¹ ≤
      ∫ w in {w : ℂ | R < ‖w‖}, ((1 + ‖z - w‖) ^ 12)⁻¹ :=
    setIntegral_mono_set
      ((integrable_decay_pow z zero_le_one (by norm_num : 4 ≤ 12)).congr
        (Eventually.of_forall fun _ => by simp)).integrableOn
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ hw => hw.1)
  have hInt := hmono.trans (hSideIn.trans (mul_le_mul_of_nonneg_left hpow hcSide.le))
  have hlocInt := F.locBd_integral_comm_subset hη hBloc.pos (lt_of_lt_of_le zero_lt_one hg) hc8
    (by positivity) (F.stronglyMeasurable_comm_map_density hη τ (B : 𝔅)) hYloc
    (S := {w : ℂ | R < ‖w‖ ∧ ‖w‖ ≤ R'}) (scalar := -((2 * Real.pi)⁻¹ : ℝ))
    (by rw [abs_neg, abs_of_pos (by positivity)]) hInt
  have hconst : (2 * Real.pi)⁻¹ * c8 * g * K * (cSide * ((1 + |‖z‖ - R|) ^ 4)⁻¹) =
      ((2 * Real.pi)⁻¹ * c8 * cSide) * g * K * ((1 + |‖z‖ - R|) ^ 4)⁻¹ := by ring
  rw [hconst] at hlocInt
  rwa [hneg_diff]

end Helpers

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- Localized neutral elements of `A_LLL` commute with the particle number of large disks in the limit. -/
theorem tendsto_comm_disk {B : 𝔅} (hB : B ∈ F.lllAlgebra η) (hn : F.IsNeutral B) {z : ℂ} {K : ℝ}
    (hloc : (F.roof hη).LocBd z 40 K B) :
    Tendsto (fun R => B * F.diskNumber η R - F.diskNumber η R * B) atTop (𝓝 0) := by
  have h := F.tendsto_comm_map_disk hη (StarAlgEquiv.refl (R := ℂ) (A := F.lllAlgebra η))
    le_rfl (fun _ _ _ hA => hA) (fun _ _ _ hL => by simpa using hL)
    (B := ⟨B, hB⟩) hn hloc
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with radius hradius
  simp [F.diskNumberSub_coe hη hradius]

/-- **The commutator with the evolved particle number of a disk is localized at the circle.** `τ` is an
automorphism of `A_LLL` that commutes with the gauge action and keeps localization of the orders 16 and 40 up
to the factor `g`. -/
theorem exists_comm_disk_local : ∃ c : ℝ, 0 < c ∧
    ∀ (τ : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) (g : ℝ), 1 ≤ g →
      (∀ (θ : ℝ) (A A' : F.lllAlgebra η), (A' : 𝔅) = F.gauge θ A → (τ A' : 𝔅) = F.gauge θ (τ A)) →
      (∀ (D : ℕ) (p : ℂ) (C : ℝ) (A : F.lllAlgebra η), D = 16 ∨ D = 40 →
        (F.roof hη).LocBd p D C (A : 𝔅) → (F.roof hη).LocBd p D (g * C) (τ A : 𝔅)) →
      ∀ (R : ℝ) (z : ℂ) (K : ℝ) (B N : F.lllAlgebra η), 0 < R → (N : 𝔅) = F.diskNumber η R →
        F.IsNeutral (B : 𝔅) → (F.roof hη).LocBd z 40 K (B : 𝔅) →
          (F.roof hη).LocBd z 8 (c * g * K * ((1 + |‖z‖ - R|) ^ 4)⁻¹)
            ((B : 𝔅) * (τ N : 𝔅) - (τ N : 𝔅) * B) := by
  obtain ⟨c40, hc40, hloc40⟩ := F.exists_locBd_coherentDensity hη 40
  obtain ⟨c16, hc16, hloc16⟩ := F.exists_locBd_coherentDensity hη 16
  obtain ⟨cSide, hcSide, hSide⟩ := exists_integral_side_le 8
  set c8 : ℝ := Real.sqrt ((32 * 4 ^ 40 * c40) * (12 * c16))
  refine ⟨(2 * Real.pi)⁻¹ * c8 * cSide, by positivity, ?_⟩
  intro τ g hg hτgauge hτloc R z K B N hR hN hBneut hBloc
  have hgpos : 0 < g := lt_of_lt_of_le zero_lt_one hg
  have hYloc : ∀ w : ℂ, (F.roof hη).LocBd z 8 (c8 * g * K * ((1 + ‖z - w‖) ^ 12)⁻¹)
      ((B : 𝔅) * (τ (F.coherentDensitySub η w) : 𝔅) -
        (τ (F.coherentDensitySub η w) : 𝔅) * B) := fun w =>
    F.locBd_eight_comm_pointwise hη hBloc.pos hgpos hc40 hc16 hBneut
      (F.isNeutral_of_gauge_comm hη τ hτgauge
        (A := F.coherentDensitySub η w) (F.coherentDensity_neutral hη w)).1 hBloc
      (hτloc 40 w c40 (F.coherentDensitySub η w) (Or.inr rfl) (hloc40 w))
      (hτloc 16 w c16 (F.coherentDensitySub η w) (Or.inl rfl) (hloc16 w))
  obtain ⟨hSideIn, hSideOut⟩ := hSide R z hR.le
  by_cases hz : R < ‖z‖
  · exact F.comm_disk_local_outer hη τ hR hBloc.pos hgpos (by positivity) hcSide hN hYloc
      (hSideOut hz)
  · exact F.comm_disk_local_inner hη τ hR hg (by positivity) hcSide hN hBneut hBloc hτgauge
      (fun p C A hA => hτloc 40 p C A (Or.inr rfl) hA) hYloc (hSideIn (le_of_not_gt hz))

end SlotFermions

end LaughlinFQHE.Plane
