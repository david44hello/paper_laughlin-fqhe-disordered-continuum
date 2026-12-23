/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Plane.CoherentSeries
public import LaughlinFQHE.Plane.FieldLocal
public import LaughlinFQHE.Plane.PathCoeffs

/-! # The densities of the pinning path lie in `A_LLL` and are localized -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract Sphere

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- Every fixed point and slot eventually satisfy the northern and Lambert-disk conditions. -/
private lemma eventually_north_and_inDisk (z : ℂ) (x : Slot) :
    ∀ᶠ q : ℕ in atTop, 4 * x.num ^ 2 ≤ q ∧ InDisk q z := by
  refine Filter.eventually_atTop.mpr
    ⟨max (4 * x.num ^ 2) (Nat.floor (‖z‖ ^ 2) + 1), fun q hq => ?_⟩
  have hnorth : 4 * x.num ^ 2 ≤ q := (le_max_left _ _).trans hq
  have hfloor : (Nat.floor (‖z‖ ^ 2) : ℝ) + 1 ≤ (q : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hq
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hz_sq : ‖z‖ ^ 2 < 2 * (q : ℝ) := by
    linarith [Nat.lt_floor_add_one (‖z‖ ^ 2)]
  refine ⟨hnorth, ?_⟩
  show ‖z‖ < Real.sqrt (2 * (q : ℝ))
  rw [← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hz_sq

/-- The curvature-weighted planar coefficient gains a factor of `(chartRho z)⁻¹` over `pathBd`. -/
private lemma chartRho_mul_planePin_curv_le {u : ℂ → ℕ → ℂ} {uq : ℕ → ℂ → ℕ → ℂ}
    (huq : ∀ q, IsOrbitalPair q (uq q)) (D : ℕ) (s : ℝ) (z : ℂ) (x : Slot)
    (hlim : ∀ j, Tendsto (fun q => uq q z j) atTop (𝓝 (u z j))) :
    chartRho z * ‖planePin η (pinVecCurv (clamp s) u) z x‖ ≤
      pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  have hconv : Tendsto (fun q => northCoeff η q (pinVecCurv (clamp s) (uq q) z) z x) atTop
      (𝓝 (planePin η (pinVecCurv (clamp s) u) z x)) :=
    tendsto_north_planePin hη (fun j => tendsto_pinVecCurv hlim (clamp s) j) x
  refine le_of_tendsto (tendsto_const_nhds.mul hconv.norm) ?_
  filter_upwards [eventually_north_and_inDisk z x] with q ⟨hnorth, hdisk⟩
  rw [northCoeff_pos ⟨hnorth, hdisk⟩, RCLike.norm_conj]
  exact ((north_pin_decay hη D).choose_spec.2 q z x (clamp s) (clamp s) (uq q)
    (one_le_of_north hnorth) hdisk hnorth (abs_clamp_le s) (abs_clamp_le s) (huq q)).2.2.1

/-- Dividing a `chartRho z`-weighted decay bound yields a pointwise bound with `(chartRho z)⁻¹`. -/
private lemma norm_le_inv_chartRho_mul {D : ℕ} {z : ℂ} {x : Slot} {a : ℂ}
    (h : chartRho z * ‖a‖ ≤ pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹) :
    ‖a‖ ≤ ((pathBd hη D + 1) * (chartRho z)⁻¹) * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  have hρ : 0 < chartRho z := lt_of_lt_of_le zero_lt_one (one_le_chartRho z)
  have h1 : ‖a‖ ≤ (chartRho z)⁻¹ * (pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹) := by
    calc ‖a‖ = (chartRho z)⁻¹ * (chartRho z * ‖a‖) := by rw [inv_mul_cancel_left₀ hρ.ne']
      _ ≤ (chartRho z)⁻¹ * (pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hρ.le)
  have h2 : (chartRho z)⁻¹ * (pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹) =
      (pathBd hη D * (chartRho z)⁻¹) * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by ring
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hρ.le)

/-- Every coefficient family of `pathModel` satisfies the positive-constant decay bound. -/
private lemma coefFam_norm_le_succ (c : (F.pathModel hη).CoefFam) (D : ℕ) (s : ℝ) (z : ℂ) (x : Slot) :
    ‖c.u s z x‖ ≤ (pathBd hη D + 1) * ((1 + ‖z - x.center‖) ^ D)⁻¹ := by
  have hle : ‖c.u s z x‖ ≤ pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹ := c.le D s z x
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Every coefficient family of `pathModel` yields a summable smeared field. -/
private lemma summable_smear_coefFam (c : (F.pathModel hη).CoefFam) (s : ℝ) (z : ℂ) :
    Summable fun x => c.u s z x • F.a x := by
  obtain ⟨k, _, hk⟩ := F.locBd_smear hη 0
  have hB : 0 < pathBd hη 4 + 1 := by linarith [pathBd_nonneg hη 4]
  exact (hk z (pathBd hη 4 + 1) (c.u s z) hB (fun x => F.coefFam_norm_le_succ hη c 4 s z x)).1

/-- Multiplying `exp(-θ I)` by its conjugate equals one. -/
private lemma star_exp_neg_mul_I_mul (θ : ℝ) :
    star (Complex.exp (-(θ : ℂ) * Complex.I)) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_I, neg_mul_neg, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]

/-- A product of two fields with charge `-1` transforms by `exp(-θ I)²` under `F.gauge θ`. -/
private lemma gauge_mul_charge_neg_one {A B : 𝔅} {θ : ℝ}
    (hA : F.gauge θ A = Complex.exp (-(θ : ℂ) * Complex.I) • A)
    (hB : F.gauge θ B = Complex.exp (-(θ : ℂ) * Complex.I) • B) :
    F.gauge θ (A * B) =
      (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) • (A * B) := by
  rw [map_mul, hA, hB, smul_mul_smul_comm]

/-- A sum of two products of charge `-1` fields transforms by `exp(-θ I)²` under `F.gauge θ`. -/
private lemma gauge_add_mul_charge_neg_one {A B A' B' : 𝔅} {θ : ℝ}
    (hA : F.gauge θ A = Complex.exp (-(θ : ℂ) * Complex.I) • A)
    (hB : F.gauge θ B = Complex.exp (-(θ : ℂ) * Complex.I) • B)
    (hA' : F.gauge θ A' = Complex.exp (-(θ : ℂ) * Complex.I) • A')
    (hB' : F.gauge θ B' = Complex.exp (-(θ : ℂ) * Complex.I) • B') :
    F.gauge θ (A' * B + A * B') =
      (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) •
        (A' * B + A * B') := by
  rw [map_add, F.gauge_mul_charge_neg_one hA' hB, F.gauge_mul_charge_neg_one hA hB', ← smul_add]

/-- If `A` and `B` transform with phase `exp(-θ I)²` under `F.gauge θ`, then `star A * B` is invariant. -/
private lemma gauge_star_mul_eq {A B : 𝔅} {θ : ℝ}
    (hA : F.gauge θ A =
      (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) • A)
    (hB : F.gauge θ B =
      (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) • B) :
    F.gauge θ (star A * B) = star A * B := by
  set e : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have he : star e * e = 1 := star_exp_neg_mul_I_mul θ
  have h1 : star (e * e) * (e * e) = 1 := by
    rw [star_mul']
    calc star e * star e * (e * e) = (star e * e) * (star e * e) := by ring
      _ = 1 := by rw [he, mul_one]
  rw [map_mul, map_star, hA, hB, star_smul, smul_mul_smul_comm, h1, one_smul]

/-- The gauge action multiplies a summable smeared slot field by `exp(-θ I)`. -/
private lemma gauge_smear {u : Slot → ℂ} (hsum : Summable fun x => u x • F.a x) (θ : ℝ) :
    F.gauge θ (∑' x, u x • F.a x) = Complex.exp (-(θ : ℂ) * Complex.I) • (∑' x, u x • F.a x) := by
  have hc : Continuous (F.gauge θ) := (StarAlgEquiv.isometry (F.gauge θ)).continuous
  have h := hsum.hasSum
  have h1 := h.map (F.gauge θ) hc
  have h2 := h.const_smul (Complex.exp (-(θ : ℂ) * Complex.I))
  refine h1.unique (h2.congr_fun fun x => ?_)
  rw [Function.comp_apply, map_smul, F.gauge_apply, smul_comm]

/-- Every Fock-Bargmann orbital field belongs to `F.lllAlgebra η`. -/
private lemma field_fockBargmann_mem_lll (j : ℕ) :
    F.field η (fockBargmann j) ∈ F.lllAlgebra η := by
  unfold lllAlgebra
  refine StarSubalgebra.le_topologicalClosure _ ?_
  apply StarAlgebra.subset_adjoin
  exact ⟨fockBargmann j, isLLL_fockBargmann j, rfl⟩

include hη in
/-- Every Fock-Bargmann orbital field has norm one. -/
private lemma norm_field_fockBargmann (j : ℕ) : ‖F.field η (fockBargmann j)‖ = 1 := by
  have hsq : ‖F.field η (fockBargmann j)‖ ^ 2 = 1 := by
    rw [F.norm_field hη (isLLL_fockBargmann j), braket_fockBargmann, if_pos rfl, Complex.one_re]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact h
  · linarith [norm_nonneg (F.field η (fockBargmann j))]

/-- Expanding conjugation writes `planePin` as a linear combination of `atomCoeff`. -/
private lemma planePin_eq_sum (v : ℂ → ℕ → ℂ) (z : ℂ) (x : Slot) :
    planePin η v z x = ∑ j ∈ Finset.range ((x.num + 2) ^ 2), conj (v z j) * atomCoeff η x j := by
  unfold planePin
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcc : conj (conj (atomCoeff η x j)) = atomCoeff η x j := by
    rw [← Complex.star_def, star_star]
  rw [map_mul, hcc, mul_comm]

include hη in
/-- Subtracting the `J`-th partial sum from `planePin` leaves the `range M \ range J` sum. -/
private lemma planePin_sub_range_eq_sdiff (v : ℂ → ℕ → ℂ) (z : ℂ) (x : Slot) {J M : ℕ}
    (hJM : J ≤ M) (hxM : (x.num + 2) ^ 2 ≤ M) :
    planePin η v z x - ∑ j ∈ Finset.range J, conj (v z j) * atomCoeff η x j =
      ∑ j ∈ Finset.range M \ Finset.range J, conj (v z j) * atomCoeff η x j := by
  have hM : planePin η v z x = ∑ j ∈ Finset.range M, conj (v z j) * atomCoeff η x j := by
    rw [planePin_eq_sum]
    refine Finset.sum_subset (Finset.range_mono hxM) fun j _ hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [atomCoeff_support hη x j hj, mul_zero]
  rw [hM, eq_comm]
  exact eq_sub_of_add_eq (Finset.sum_sdiff (Finset.range_mono hJM))

include hη in
/-- A finite linear combination of Fock-Bargmann fields equals the corresponding smeared slot field. -/
private lemma hasSum_smear_finset (v : ℂ → ℕ → ℂ) (z : ℂ) (s : Finset ℕ) :
    HasSum (fun x : Slot => (∑ j ∈ s, conj (v z j) * atomCoeff η x j) • F.a x)
      (∑ j ∈ s, conj (v z j) • F.field η (fockBargmann j)) := by
  have h1 := hasSum_sum (s := s) fun j _ =>
    (F.summable_field hη (isLLL_fockBargmann j)).hasSum.const_smul (conj (v z j))
  refine h1.congr_fun fun x => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_atomFn hη, mul_smul]

/-- A finite sum of square-summable slot functions is square-summable. -/
private lemma summable_sq_finset_sum {s : Finset ℕ} {f : ℕ → Slot → ℂ}
    (hf : ∀ j ∈ s, Summable fun x : Slot => ‖f j x‖ ^ 2) :
    Summable fun x : Slot => ‖∑ j ∈ s, f j x‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    simp [summable_zero]
  | insert a s ha ih =>
    have ha_sum : Summable fun x : Slot => ‖f a x‖ ^ 2 := hf a (Finset.mem_insert_self a s)
    have hs_sum : Summable fun x : Slot => ‖∑ j ∈ s, f j x‖ ^ 2 :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_)
      ((ha_sum.add hs_sum).mul_left 2)
    rw [Finset.sum_insert ha]
    have htri : ‖f a x + ∑ j ∈ s, f j x‖ ≤ ‖f a x‖ + ‖∑ j ∈ s, f j x‖ := norm_add_le _ _
    have hnn : 0 ≤ ‖f a x + ∑ j ∈ s, f j x‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖f a x‖ - ‖∑ j ∈ s, f j x‖),
      norm_nonneg (f a x), norm_nonneg (∑ j ∈ s, f j x)]

include hη in
/-- Finite linear combinations of `atomCoeff` are square-summable over slots. -/
private lemma summable_sq_finset_atomCoeff (v : ℂ → ℕ → ℂ) (z : ℂ) (s : Finset ℕ) :
    Summable fun x : Slot => ‖∑ j ∈ s, conj (v z j) * atomCoeff η x j‖ ^ 2 := by
  refine summable_sq_finset_sum fun j _ => ?_
  have hframe : Summable fun x : Slot => ‖atomCoeff η x j‖ ^ 2 :=
    (summable_frame hη (isLLL_fockBargmann j)).congr fun x => by
      rw [coeff_atomFn hη]
  refine (hframe.mul_left (‖v z j‖ ^ 2)).congr fun x => ?_
  rw [norm_mul, RCLike.norm_conj, mul_pow]

include F hη in
/-- The `ℓ²` slot energy of a finite orbital sum is bounded by the squared `ℓ¹` norm of its coefficients. -/
private lemma tsum_sq_finset_atomCoeff_le (v : ℂ → ℕ → ℂ) (z : ℂ) (s : Finset ℕ) :
    (∑' x : Slot, ‖∑ j ∈ s, conj (v z j) * atomCoeff η x j‖ ^ 2) ≤
      (∑ j ∈ s, ‖v z j‖) ^ 2 := by
  have := F.nontrivial_alg
  rw [← F.isCAR.norm_smear (summable_sq_finset_atomCoeff hη v z s),
    (F.hasSum_smear_finset hη v z s).tsum_eq]
  have hnorm : ‖∑ j ∈ s, conj (v z j) • F.field η (fockBargmann j)‖ ≤ ∑ j ∈ s, ‖v z j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, RCLike.norm_conj, F.norm_field_fockBargmann hη j, mul_one]
  nlinarith [norm_nonneg (∑ j ∈ s, conj (v z j) • F.field η (fockBargmann j))]

/-- The tail sums of a nonnegative summable sequence on `ℕ` tend to zero. -/
private lemma tendsto_tsum_tail {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a) :
    Tendsto (fun J : ℕ => ∑' j : ℕ, if J ≤ j then a j else 0) atTop (𝓝 0) := by
  have htail : ∀ J : ℕ, Summable fun j : ℕ => if J ≤ j then a j else 0 := fun J =>
    Summable.of_nonneg_of_le (fun j => by split_ifs; exact ha0 j; exact le_rfl)
      (fun j => by split_ifs; exact le_rfl; exact ha0 j) ha
  have heq : ∀ J : ℕ, (∑' j : ℕ, if J ≤ j then a j else 0) =
      (∑' j, a j) - ∑ j ∈ Finset.range J, a j := by
    intro J
    have hhead : HasSum (fun j : ℕ => if j < J then a j else 0)
        (∑ j ∈ Finset.range J, a j) := by
      have h0 : HasSum (fun j : ℕ => if j < J then a j else 0)
          (∑ j ∈ Finset.range J, if j < J then a j else 0) :=
        hasSum_sum_of_ne_finset_zero fun j hj => by
          rw [Finset.mem_range] at hj
          exact if_neg hj
      have hsum_eq : ∑ j ∈ Finset.range J, (if j < J then a j else 0) =
          ∑ j ∈ Finset.range J, a j :=
        Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
      rwa [hsum_eq] at h0
    have hadd : HasSum a
        ((∑ j ∈ Finset.range J, a j) + ∑' j : ℕ, if J ≤ j then a j else 0) := by
      refine (hhead.add (htail J).hasSum).congr_fun fun j => ?_
      by_cases hj : j < J
      · simp [hj, not_le.mpr hj]
      · simp [hj, not_lt.mp hj]
    linarith [hadd.unique ha.hasSum]
  simp_rw [heq]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' j, a j)).sub ha.hasSum.tendsto_sum_nat

include F hη in
/-- Every finite sum of squared slot errors for `planePin` is bounded by the squared `ℓ¹` tail of `v`. -/
private lemma sum_sq_planePin_sub_range_le {v : ℂ → ℕ → ℂ} (z : ℂ)
    (hv : Summable fun j => ‖v z j‖) (J : ℕ) (σ : Finset Slot) :
    ∑ x ∈ σ, ‖planePin η v z x - ∑ j ∈ Finset.range J, conj (v z j) * atomCoeff η x j‖ ^ 2 ≤
      (∑' j : ℕ, if J ≤ j then ‖v z j‖ else 0) ^ 2 := by
  set tail : ℝ := ∑' j : ℕ, if J ≤ j then ‖v z j‖ else 0
  have htail_sum : Summable fun j : ℕ => if J ≤ j then ‖v z j‖ else 0 :=
    Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
      (fun j => by split_ifs; exact le_rfl; exact norm_nonneg _) hv
  set M : ℕ := max J (σ.sup fun x => (x.num + 2) ^ 2)
  have hJM : J ≤ M := le_max_left _ _
  set s : Finset ℕ := Finset.range M \ Finset.range J
  have hEq : ∑ x ∈ σ, ‖planePin η v z x -
        ∑ j ∈ Finset.range J, conj (v z j) * atomCoeff η x j‖ ^ 2 =
      ∑ x ∈ σ, ‖∑ j ∈ s, conj (v z j) * atomCoeff η x j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxM : (x.num + 2) ^ 2 ≤ M :=
      (Finset.le_sup (f := fun y : Slot => (y.num + 2) ^ 2) hx).trans (le_max_right _ _)
    rw [planePin_sub_range_eq_sdiff hη v z x hJM hxM]
  have h1 : ∑ x ∈ σ, ‖∑ j ∈ s, conj (v z j) * atomCoeff η x j‖ ^ 2 ≤
      ∑' x : Slot, ‖∑ j ∈ s, conj (v z j) * atomCoeff η x j‖ ^ 2 :=
    (summable_sq_finset_atomCoeff hη v z s).sum_le_tsum σ (fun _ _ => sq_nonneg _)
  have h2 : ∑ j ∈ s, ‖v z j‖ ≤ tail := by
    have hs_eq : ∑ j ∈ s, ‖v z j‖ = ∑ j ∈ s, if J ≤ j then ‖v z j‖ else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hge : J ≤ j := by
        have hnot := (Finset.mem_sdiff.mp hj).2
        rwa [Finset.mem_range, not_lt] at hnot
      rw [if_pos hge]
    rw [hs_eq]
    exact htail_sum.sum_le_tsum s (fun _ _ => by split_ifs <;> positivity)
  have h3 : (∑ j ∈ s, ‖v z j‖) ^ 2 ≤ tail ^ 2 := by
    have hs0 : 0 ≤ ∑ j ∈ s, ‖v z j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith
  exact hEq.le.trans (h1.trans ((F.tsum_sq_finset_atomCoeff_le hη v z s).trans h3))

include hη in
/-- The norm error between a smeared `planePin` field and its `J`-th orbital partial sum is bounded by the `ℓ¹` tail. -/
private lemma norm_smear_planePin_sub_partial_le {v : ℂ → ℕ → ℂ} (z : ℂ)
    (hv : Summable fun j => ‖v z j‖) (hsum : Summable fun x => planePin η v z x • F.a x) (J : ℕ) :
    ‖(∑' x, planePin η v z x • F.a x) -
        ∑ j ∈ Finset.range J, conj (v z j) • F.field η (fockBargmann j)‖ ≤
      ∑' j : ℕ, if J ≤ j then ‖v z j‖ else 0 := by
  have := F.nontrivial_alg
  set tail : ℝ := ∑' j : ℕ, if J ≤ j then ‖v z j‖ else 0
  have htail_nonneg : 0 ≤ tail := tsum_nonneg fun j => by split_ifs <;> positivity
  set d : Slot → ℂ := fun x =>
    planePin η v z x - ∑ j ∈ Finset.range J, conj (v z j) * atomCoeff η x j
  have hfin : ∀ σ : Finset Slot, ∑ x ∈ σ, ‖d x‖ ^ 2 ≤ tail ^ 2 :=
    F.sum_sq_planePin_sub_range_le hη z hv J
  have hd_sum : Summable fun x : Slot => ‖d x‖ ^ 2 :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  have hd_tsum : (∑' x : Slot, ‖d x‖ ^ 2) ≤ tail ^ 2 :=
    le_of_tendsto' hd_sum.hasSum hfin
  have hdiff : HasSum (fun x : Slot => d x • F.a x)
      ((∑' x, planePin η v z x • F.a x) -
        ∑ j ∈ Finset.range J, conj (v z j) • F.field η (fockBargmann j)) := by
    refine (hsum.hasSum.sub (F.hasSum_smear_finset hη v z (Finset.range J))).congr_fun fun x => ?_
    simp only [d, sub_smul]
  have hsq : ‖(∑' x, planePin η v z x • F.a x) -
      ∑ j ∈ Finset.range J, conj (v z j) • F.field η (fockBargmann j)‖ ^ 2 ≤ tail ^ 2 := by
    rw [← hdiff.tsum_eq, F.isCAR.norm_smear hd_sum]
    exact hd_tsum
  nlinarith [norm_nonneg ((∑' x, planePin η v z x • F.a x) -
      ∑ j ∈ Finset.range J, conj (v z j) • F.field η (fockBargmann j))]

include hη in
/-- A smeared `planePin` field of an `ℓ¹` coefficient sequence belongs to `F.lllAlgebra η`. -/
private lemma smear_planePin_mem_lll {v : ℂ → ℕ → ℂ} (z : ℂ)
    (hv : Summable fun j => ‖v z j‖) (hsum : Summable fun x => planePin η v z x • F.a x) :
    (∑' x, planePin η v z x • F.a x) ∈ F.lllAlgebra η := by
  set S : ℕ → 𝔅 := fun J => ∑ j ∈ Finset.range J, conj (v z j) • F.field η (fockBargmann j)
  have hS_mem : ∀ J, S J ∈ F.lllAlgebra η := fun J =>
    sum_mem fun j _ => SMulMemClass.smul_mem _ (F.field_fockBargmann_mem_lll j)
  have hnorm_tendsto : Tendsto (fun J => ‖S J - ∑' x, planePin η v z x • F.a x‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun J => ?_)
      (tendsto_tsum_tail (fun _ => norm_nonneg _) hv)
    rw [norm_sub_rev]
    exact F.norm_smear_planePin_sub_partial_le hη z hv hsum J
  have hS_tendsto : Tendsto S atTop (𝓝 (∑' x, planePin η v z x • F.a x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto
  exact (isClosed_lllAlgebra F η).mem_of_tendsto hS_tendsto (Filter.Eventually.of_forall hS_mem)

/-- For every natural number `j`, `1 + j ≤ 2 ^ j`. -/
private lemma one_add_nat_le_two_pow (j : ℕ) : (1 : ℝ) + (j : ℝ) ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    rw [pow_succ]
    linarith

/-- For `|s| ≤ 1` and `1 ≤ ρ`, the pinning multiplier is bounded by `ρ * 2 ^ j`. -/
private lemma abs_pinMult_le_mul_two_pow {s ρ : ℝ} (hs : |s| ≤ 1) (hρ : 1 ≤ ρ) (j : ℕ) :
    |pinMult s ρ j| ≤ ρ * (2 : ℝ) ^ j := by
  unfold pinMult
  set v : ℝ := (1 + (j : ℝ)) / ρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hv_pos : 0 < v := div_pos (by positivity) hρ0
  have hs_le : -1 ≤ -(s / 2) ∧ -(s / 2) ≤ 1 := by
    have h := abs_le.mp hs
    constructor <;> linarith
  have hj1 : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hbound : v ^ (-(s / 2)) ≤ ρ * (1 + (j : ℝ)) := by
    by_cases hv : 1 ≤ v
    · have h1 : v ^ (-(s / 2)) ≤ v ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hv hs_le.2
      rw [Real.rpow_one] at h1
      have h2 : v ≤ 1 + (j : ℝ) := div_le_self (by positivity) hρ
      nlinarith
    · have hv_le : v ≤ 1 := le_of_not_ge hv
      have h1 : v ^ (-(s / 2)) ≤ v ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hv_pos hv_le hs_le.1
      rw [Real.rpow_neg_one] at h1
      have h2 : v⁻¹ = ρ / (1 + (j : ℝ)) := inv_div (1 + (j : ℝ)) ρ
      have h3 : ρ / (1 + (j : ℝ)) ≤ ρ := div_le_self hρ0.le hj1
      nlinarith
  rw [abs_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
  exact hbound.trans (mul_le_mul_of_nonneg_left (one_add_nat_le_two_pow j) hρ0.le)

/-- For `1 ≤ ρ`, the Taylor remainder `pinCurv` is bounded by `ρ * 2 ^ j`. -/
private lemma abs_pinCurv_le_mul_two_pow {ρ : ℝ} (hρ : 1 ≤ ρ) (j : ℕ) :
    |pinCurv ρ j| ≤ ρ * (2 : ℝ) ^ j := by
  unfold pinCurv
  set v : ℝ := (1 + (j : ℝ)) / ρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hv_pos : 0 < v := div_pos (by positivity) hρ0
  have hj1 : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlog1 : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv_pos
  have hlog2 : -Real.log v ≤ v⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hv_pos)
  have hv_le : v ≤ 1 + (j : ℝ) := div_le_self (by positivity) hρ
  have hvinv_le : v⁻¹ ≤ ρ := by
    rw [inv_div]
    exact div_le_self hρ0.le hj1
  have hnonpos : 1 / 2 * (Real.log v - (v - 1)) ≤ 0 := by linarith
  rw [abs_of_nonpos hnonpos]
  have h1 : -(1 / 2 * (Real.log v - (v - 1))) ≤ ρ * (1 + (j : ℝ)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr hj1)]
  exact h1.trans (mul_le_mul_of_nonneg_left (one_add_nat_le_two_pow j) hρ0.le)

/-- Any coefficient sequence bounded by `C * R ^ j / √(j!)` stays `ℓ¹`-summable under `pinVec` and `pinVecCurv`. -/
private lemma summable_pin_of_bound {s : ℝ} (hs : |s| ≤ 1) (z : ℂ) {u : ℂ → ℕ → ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hu : ∀ j : ℕ, ‖u z j‖ ≤ C * R ^ j / Real.sqrt (j.factorial : ℝ)) :
    (Summable fun j => ‖pinVec s u z j‖) ∧ (Summable fun j => ‖pinVecCurv s u z j‖) := by
  have hρ : 1 ≤ chartRho z := one_le_chartRho z
  have hρ0 : 0 ≤ chartRho z := by linarith
  have h1 : Summable fun j => ‖pinVec s u z j‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_pow_div_sqrt (2 * R)).mul_left (chartRho z * C))
    rw [pinVec, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul := mul_le_mul (abs_pinMult_le_mul_two_pow hs hρ j) (hu j)
      (norm_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    rw [mul_pow]
    ring
  have h2 : Summable fun j => ‖pinVecCurv s u z j‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_pow_div_sqrt (4 * R)).mul_left (chartRho z ^ 2 * C))
    rw [pinVecCurv, pinVec, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hprod : |pinCurv (chartRho z) j| * |pinMult s (chartRho z) j| ≤
        (chartRho z * (2 : ℝ) ^ j) * (chartRho z * (2 : ℝ) ^ j) :=
      mul_le_mul (abs_pinCurv_le_mul_two_pow hρ j) (abs_pinMult_le_mul_two_pow hs hρ j)
        (abs_nonneg _) (by positivity)
    have hmul := mul_le_mul hprod (hu j) (norm_nonneg _) (by positivity)
    rw [← mul_assoc]
    refine hmul.trans_eq ?_
    have h4 : (4 * R) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j * R ^ j := by
      calc (4 * R) ^ j = (2 * 2 * R) ^ j := by norm_num
        _ = (2 : ℝ) ^ j * (2 : ℝ) ^ j * R ^ j := by rw [mul_pow, mul_pow]
    rw [h4]
    ring
  exact ⟨h1, h2⟩

/-- The first excited magnetic-translation coefficient has an explicit two-term formula. -/
private lemma magTransMatrixElem_one_closed (z : ℂ) (j : ℕ) :
    magTransMatrixElem 1 j z =
      Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ)) *
        (Real.sqrt (j.factorial : ℝ) : ℂ) *
        ((j : ℂ) * (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ (j - 1) -
          (z / (Real.sqrt 2 : ℂ)) * (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ j) /
        (j.factorial : ℂ) := by
  cases j with
  | zero =>
    simp [magTransMatrixElem, Finset.sum_range_succ, neg_div]
  | succ k =>
    have hmin : min 1 (k + 1) = 1 := by omega
    have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hfacSucc : ((k + 1).factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k + 1)
    simp only [magTransMatrixElem, hmin, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, pow_zero, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one, zero_add]
    simp only [neg_div]
    generalize (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) = raising
    generalize (z / (Real.sqrt 2 : ℂ)) = lowering
    field_simp [hfac, hfacSucc] <;>
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_succ] <;>
      ring

/-- The polynomial-monomial factor in `magTransMatrixElem 1 j z` grows at most geometrically. -/
private lemma norm_planeExc_factor_le (z : ℂ) (j : ℕ) :
    ‖(j : ℂ) * (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ (j - 1) -
      (z / (Real.sqrt 2 : ℂ)) * (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ j‖ ≤
      (1 + max 1 (‖z‖ / Real.sqrt 2)) * (2 * max 1 (‖z‖ / Real.sqrt 2)) ^ j := by
  set r : ℝ := max 1 (‖z‖ / Real.sqrt 2)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := by linarith
  have hzr : ‖z‖ / Real.sqrt 2 ≤ r := le_max_right _ _
  have hbase : ‖z / (Real.sqrt 2 : ℂ)‖ ≤ r := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hzr
  have hconj : ‖starRingEnd ℂ z / (Real.sqrt 2 : ℂ)‖ ≤ r := by
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hzr
  have hj_norm : ‖(j : ℂ)‖ = (j : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have ht1 : ‖(j : ℂ) * (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ (j - 1)‖ ≤ (2 * r) ^ j := by
    rw [norm_mul, hj_norm, norm_pow]
    have h1 : (j : ℝ) ≤ (2 : ℝ) ^ j := by linarith [one_add_nat_le_two_pow j]
    have h2 : ‖starRingEnd ℂ z / (Real.sqrt 2 : ℂ)‖ ^ (j - 1) ≤ r ^ j :=
      (pow_le_pow_left₀ (norm_nonneg _) hconj (j - 1)).trans
        (pow_le_pow_right₀ hr1 (Nat.sub_le j 1))
    calc (j : ℝ) * ‖starRingEnd ℂ z / (Real.sqrt 2 : ℂ)‖ ^ (j - 1)
        ≤ (2 : ℝ) ^ j * r ^ j := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 * r) ^ j := (mul_pow 2 r j).symm
  have ht2 : ‖(z / (Real.sqrt 2 : ℂ)) * (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ j‖ ≤
      r * (2 * r) ^ j := by
    rw [norm_mul, norm_pow]
    have h2 : ‖starRingEnd ℂ z / (Real.sqrt 2 : ℂ)‖ ^ j ≤ (2 * r) ^ j :=
      pow_le_pow_left₀ (norm_nonneg _) (hconj.trans (by linarith)) j
    exact mul_le_mul hbase h2 (by positivity) hr0
  exact (norm_sub_le _ _).trans (by linarith)

/-- The planar first-excited coefficients satisfy a factorial-square-root bound. -/
private lemma norm_planeExc_le (z : ℂ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ j : ℕ, ‖planeExc z j‖ ≤ C * R ^ j / Real.sqrt (j.factorial : ℝ) := by
  set E : ℝ := ‖Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ))‖
  set r : ℝ := max 1 (‖z‖ / Real.sqrt 2)
  have hr0 : 0 ≤ r := le_trans zero_le_one (le_max_left _ _)
  refine ⟨E * (1 + r), 2 * r, by positivity, by positivity, fun j => ?_⟩
  rw [planeExc, magTransMatrixElem_one_closed, norm_div, norm_mul, norm_mul]
  have hE : ‖Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ))‖ = E := rfl
  have hsqrt_norm : ‖(Real.sqrt (j.factorial : ℝ) : ℂ)‖ = Real.sqrt (j.factorial : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hfac_norm : ‖(j.factorial : ℂ)‖ = (j.factorial : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hsq_pos : 0 < Real.sqrt (j.factorial : ℝ) := sqrt_factorial_pos j
  have hsq_mul : Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ) = (j.factorial : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  rw [hE, hsqrt_norm, hfac_norm]
  set fNorm : ℝ := ‖(j : ℂ) * (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ (j - 1) -
    (z / (Real.sqrt 2 : ℂ)) * (starRingEnd ℂ z / (Real.sqrt 2 : ℂ)) ^ j‖
  have hsimp : E * Real.sqrt (j.factorial : ℝ) * fNorm / (j.factorial : ℝ) =
      E * fNorm / Real.sqrt (j.factorial : ℝ) := by
    rw [div_eq_div_iff hfac_pos.ne' hsq_pos.ne']
    calc E * Real.sqrt (j.factorial : ℝ) * fNorm * Real.sqrt (j.factorial : ℝ)
        = E * fNorm * (Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ)) := by ring
      _ = E * fNorm * (j.factorial : ℝ) := by rw [hsq_mul]
  rw [hsimp]
  have hE0 : 0 ≤ E := norm_nonneg _
  have hnum : E * fNorm ≤ E * (1 + r) * (2 * r) ^ j := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_planeExc_factor_le z j) hE0
  exact div_le_div_of_nonneg_right hnum hsq_pos.le

/-- The planar coherent-state coefficients satisfy a factorial-square-root bound. -/
private lemma norm_coherentCoeff_le (z : ℂ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ j : ℕ, ‖coherentCoeff z j‖ ≤ C * R ^ j / Real.sqrt (j.factorial : ℝ) := by
  refine ⟨‖Complex.exp (-((Complex.normSq z : ℝ) / 4 : ℂ))‖, ‖z‖ / Real.sqrt 2,
    norm_nonneg _, div_nonneg (norm_nonneg z) (Real.sqrt_nonneg 2), fun j => ?_⟩
  rw [coherentCoeff, norm_mul, norm_div, norm_pow, norm_div, RCLike.norm_conj]
  have hsq2 : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsqf : ‖(Real.sqrt (j.factorial : ℝ) : ℂ)‖ = Real.sqrt (j.factorial : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hsq2, hsqf]
  exact le_of_eq (by ring)

/-- The four planar pinning coefficient sequences are `ℓ¹`-summable for `|s| ≤ 1` and every point. -/
private lemma summable_norm_pin_family {s : ℝ} (hs : |s| ≤ 1) (z : ℂ) :
    (Summable fun j => ‖pinVec s planeExc z j‖) ∧
    (Summable fun j => ‖pinVec s coherentCoeff z j‖) ∧
    (Summable fun j => ‖pinVecCurv s planeExc z j‖) ∧
    (Summable fun j => ‖pinVecCurv s coherentCoeff z j‖) := by
  obtain ⟨Ce, Re, hCe, hRe, he⟩ := norm_planeExc_le z
  obtain ⟨Cc, Rc, hCc, hRc, hc⟩ := norm_coherentCoeff_le z
  obtain ⟨he1, he2⟩ := summable_pin_of_bound hs z hCe hRe he
  obtain ⟨hc1, hc2⟩ := summable_pin_of_bound hs z hCc hRc hc
  exact ⟨he1, hc1, he2, hc2⟩

/-- The potential density of the pinning path of the plane is a neutral element of `A_LLL`. -/
theorem path_dens_mem (s : ℝ) (z : ℂ) : (F.planePath hη).potFam.dens s z ∈ F.lllAlgebra η ∧
    F.IsNeutral ((F.planePath hη).potFam.dens s z) := by
  obtain ⟨hvf, hvg, hvf', hvg'⟩ := summable_norm_pin_family (abs_clamp_le s) z
  have hsf := F.summable_smear_coefFam hη (F.planePath hη).f s z
  have hsg := F.summable_smear_coefFam hη (F.planePath hη).g s z
  have hsf' := F.summable_smear_coefFam hη (F.planePath hη).f' s z
  have hsg' := F.summable_smear_coefFam hη (F.planePath hη).g' s z
  have hf_mem : (F.pathModel hη).smear ((F.planePath hη).f.u s z) ∈ F.lllAlgebra η :=
    F.smear_planePin_mem_lll hη z hvf hsf
  have hg_mem : (F.pathModel hη).smear ((F.planePath hη).g.u s z) ∈ F.lllAlgebra η :=
    F.smear_planePin_mem_lll hη z hvg hsg
  have hf'_mem : (F.pathModel hη).smear ((F.planePath hη).f'.u s z) ∈ F.lllAlgebra η :=
    F.smear_planePin_mem_lll hη z hvf' hsf'
  have hg'_mem : (F.pathModel hη).smear ((F.planePath hη).g'.u s z) ∈ F.lllAlgebra η :=
    F.smear_planePin_mem_lll hη z hvg' hsg'
  have hpr_mem : (F.planePath hη).pr s z ∈ F.lllAlgebra η := mul_mem hf_mem hg_mem
  have hprv_mem : (F.planePath hη).prv s z ∈ F.lllAlgebra η :=
    add_mem (mul_mem hf'_mem hg_mem) (mul_mem hf_mem hg'_mem)
  refine ⟨?_, ?_⟩
  · rw [(F.planePath hη).potFam_dens s z]
    exact SMulMemClass.smul_mem _
      (sub_mem (mul_mem (star_mem hpr_mem) hprv_mem) (mul_mem (star_mem hprv_mem) hpr_mem))
  · intro θ
    rw [(F.planePath hη).potFam_dens s z, map_smul, map_sub]
    have hpr_g : F.gauge θ ((F.planePath hη).pr s z) =
        (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) •
          (F.planePath hη).pr s z :=
      F.gauge_mul_charge_neg_one (F.gauge_smear hsf θ) (F.gauge_smear hsg θ)
    have hprv_g : F.gauge θ ((F.planePath hη).prv s z) =
        (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) •
          (F.planePath hη).prv s z :=
      F.gauge_add_mul_charge_neg_one (F.gauge_smear hsf θ) (F.gauge_smear hsg θ)
        (F.gauge_smear hsf' θ) (F.gauge_smear hsg' θ)
    rw [F.gauge_star_mul_eq hpr_g hprv_g, F.gauge_star_mul_eq hprv_g hpr_g]

/-- The four smeared fields of the planar pinning path are localized around `z`, with gain `(chartRho z)⁻¹` on variations. -/
private lemma planePath_factors_locBd (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℝ) (z : ℂ),
      (F.roof hη).LocBd z D K ((F.pathModel hη).smear ((F.planePath hη).f.u s z)) ∧
      (F.roof hη).LocBd z D K ((F.pathModel hη).smear ((F.planePath hη).g.u s z)) ∧
      (F.roof hη).LocBd z D (K * (chartRho z)⁻¹) ((F.pathModel hη).smear ((F.planePath hη).f'.u s z)) ∧
      (F.roof hη).LocBd z D (K * (chartRho z)⁻¹) ((F.pathModel hη).smear ((F.planePath hη).g'.u s z)) := by
  obtain ⟨c, hc_pos, hc⟩ := F.locBd_smear hη D
  set B : ℝ := pathBd hη (D + 4) + 1
  have hB_pos : 0 < B := by linarith [pathBd_nonneg hη (D + 4)]
  refine ⟨c * B, mul_pos hc_pos hB_pos, fun s z => ?_⟩
  have hρ_pos : 0 < (chartRho z)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_chartRho z))
  have hBρ_pos : 0 < B * (chartRho z)⁻¹ := mul_pos hB_pos hρ_pos
  have hf := (hc z B ((F.planePath hη).f.u s z) hB_pos
    (fun x => F.coefFam_norm_le_succ hη (F.planePath hη).f (D + 4) s z x)).2
  have hg := (hc z B ((F.planePath hη).g.u s z) hB_pos
    (fun x => F.coefFam_norm_le_succ hη (F.planePath hη).g (D + 4) s z x)).2
  have hf' := (hc z (B * (chartRho z)⁻¹) ((F.planePath hη).f'.u s z) hBρ_pos fun x =>
    norm_le_inv_chartRho_mul hη (chartRho_mul_planePin_curv_le hη (fun _ => Or.inr rfl)
      (D + 4) s z x (tendsto_excitedVec z))).2
  have hg' := (hc z (B * (chartRho z)⁻¹) ((F.planePath hη).g'.u s z) hBρ_pos fun x =>
    norm_le_inv_chartRho_mul hη (chartRho_mul_planePin_curv_le hη (fun _ => Or.inl rfl)
      (D + 4) s z x (tendsto_coherentVec z))).2
  exact ⟨hf, hg, hf'.mono le_rfl (le_of_eq (by ring)), hg'.mono le_rfl (le_of_eq (by ring))⟩

/-- The potential density of the pinning path of the plane at `z` is localized around `z` to every order, with the
factor `1/(1 + |z|²/2)`. -/
theorem exists_path_dens_local (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (z : ℂ),
    (F.roof hη).LocBd z D (C * (chartRho z)⁻¹) ((F.planePath hη).potFam.dens s z) := by
  obtain ⟨K, hK_pos, hK⟩ := F.planePath_factors_locBd hη D
  set w : ℂ := ((F.planePath hη).w : ℂ) * Complex.I
  refine ⟨(‖w‖ + 1) * (216 * K ^ 4), by positivity, fun s z => ?_⟩
  obtain ⟨hf, hg, hf', hg'⟩ := hK s z
  have hpr : (F.roof hη).LocBd z D (3 * (K * K)) ((F.planePath hη).pr s z) := hf.mul hg
  have hprv : (F.roof hη).LocBd z D (6 * K ^ 2 * (chartRho z)⁻¹) ((F.planePath hη).prv s z) :=
    ((hf'.mul hg).add (hf.mul hg')).mono le_rfl (le_of_eq (by ring))
  have h1 : (F.roof hη).LocBd z D (54 * K ^ 4 * (chartRho z)⁻¹)
      (star ((F.planePath hη).pr s z) * (F.planePath hη).prv s z) :=
    (hpr.star.mul hprv).mono le_rfl (le_of_eq (by ring))
  have h2 : (F.roof hη).LocBd z D (54 * K ^ 4 * (chartRho z)⁻¹)
      (star ((F.planePath hη).prv s z) * (F.planePath hη).pr s z) :=
    (hprv.star.mul hpr).mono le_rfl (le_of_eq (by ring))
  rw [(F.planePath hη).potFam_dens s z]
  exact ((h1.sub h2).smul w).mono le_rfl (le_of_eq (by ring))

end SlotFermions

end LaughlinFQHE.Plane
