/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Abstract.PinFamily
public import LaughlinFQHE.Plane.PinDecay
public import LaughlinFQHE.Plane.Roof

/-!
# The pinning path of the plane and of the northern slots of the spheres

The coefficients of the weighted orbitals on the northern slots of the sphere of flux `q`, and their limits for
`q → ∞`, which are the coefficients of the weighted orbitals of the plane. All obey the same bounds, so they are
systems under one roof.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract Sphere

variable {η : ℝ → ℝ} {𝔅 : Type} [CStarAlgebra 𝔅]

lemma one_le_chartRho (z : ℂ) : 1 ≤ chartRho z := by
  unfold chartRho
  linarith [sq_nonneg ‖z‖, div_nonneg (sq_nonneg ‖z‖) zero_le_two]

/-- The coefficient of a weighted orbital of the plane on the slot `x`, a finite sum. -/
noncomputable def planePin (η : ℝ → ℝ) (v : ℂ → ℕ → ℂ) (z : ℂ) (x : Slot) : ℂ :=
  conj (∑ j ∈ Finset.range ((x.num + 2) ^ 2), conj (atomCoeff η x j) * v z j)

/-- The northern coefficient of a vector whose entries converge tends to the coefficient of the plane. -/
lemma tendsto_north_planePin (hη : IsCutoff η) {vq : ℕ → ℂ → ℕ → ℂ} {v : ℂ → ℕ → ℂ} {z : ℂ}
    (hv : ∀ j, Tendsto (fun q => vq q z j) atTop (𝓝 (v z j))) (x : Slot) :
    Tendsto (fun q => northCoeff η q (vq q z) z x) atTop (𝓝 (planePin η v z x)) := by
  have h2 : Tendsto (fun q => conj (∑ j ∈ Finset.range ((x.num + 2) ^ 2),
      conj (atomCoeff η x j) * vq q z j)) atTop (𝓝 (planePin η v z x)) :=
    (Complex.continuous_conj.tendsto _).comp (tendsto_finsetSum _ fun j _ => (hv j).const_mul _)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (4 * x.num ^ 2), eventually_ge_atTop ((x.num + 2) ^ 2),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (‖z‖ ^ 2)] with q hq1 hq2 hq3
  have hz : InDisk q z := (Real.lt_sqrt (norm_nonneg z)).mpr (by linarith [sq_nonneg ‖z‖])
  rw [northCoeff_pos ⟨hq1, hz⟩, sphereFrameCoeff]
  congr 1
  refine Finset.sum_subset (Finset.range_subset_range.mpr (hq2.trans (Nat.le_succ q)))
    fun j _ hj => ?_
  rw [atomCoeff_support hη x j (by simpa using hj), map_zero, zero_mul]

/-- The planar orbitals by their coefficients: `ϕ_{1,z}` and `k_z`. -/
noncomputable def planeExc (z : ℂ) (j : ℕ) : ℂ := magTransMatrixElem 1 j z

/-- The common decay constants of the weighted coefficients. -/
noncomputable def pathBd (hη : IsCutoff η) (D : ℕ) : ℝ := (north_pin_decay hη D).choose

lemma pathBd_nonneg (hη : IsCutoff η) (D : ℕ) : 0 ≤ pathBd hη D := (north_pin_decay hη D).choose_spec.1

lemma continuous_chartRho : Continuous chartRho := by
  unfold chartRho
  fun_prop

lemma continuous_pinVec (s : ℝ) {u : ℂ → ℕ → ℂ} (hu : ∀ j, Continuous fun z => u z j) (j : ℕ) :
    Continuous fun z => pinVec s u z j := by
  refine (Complex.continuous_ofReal.comp ?_).mul (hu j)
  unfold pinMult
  refine Continuous.rpow_const (continuous_const.div continuous_chartRho fun z =>
    (zero_lt_one.trans_le (one_le_chartRho z)).ne') fun z => Or.inl ?_
  have h1 := one_le_chartRho z
  positivity

lemma continuous_pinVecCurv (s : ℝ) {u : ℂ → ℕ → ℂ} (hu : ∀ j, Continuous fun z => u z j) (j : ℕ) :
    Continuous fun z => pinVecCurv s u z j := by
  refine (Complex.continuous_ofReal.comp ?_).mul (continuous_pinVec s hu j)
  have h0 : ∀ z, chartRho z ≠ 0 := fun z => (zero_lt_one.trans_le (one_le_chartRho z)).ne'
  have h1 : Continuous fun z => (1 + (j : ℝ)) / chartRho z := continuous_const.div continuous_chartRho h0
  unfold pinCurv
  refine continuous_const.mul ((h1.log fun z => ?_).sub (h1.sub continuous_const))
  have h2 := one_le_chartRho z
  positivity

namespace SlotFermions

variable (F : SlotFermions 𝔅) (hη : IsCutoff η)

/-- The pair model that carries the bounds of the pinning path. -/
noncomputable def pathModel : PairModel Slot 𝔅 where
  pos := Slot.center
  density := slot_count.choose
  card_le := slot_card_le
  a := F.a
  car := F.isCAR
  f _ _ := 0
  g _ _ := 0
  measurable_f _ := measurable_const
  measurable_g _ := measurable_const
  bd := pathBd hη
  bd_nonneg := pathBd_nonneg hη
  f_le D z x := by
    rw [norm_zero]
    exact mul_nonneg (pathBd_nonneg hη D) (by positivity)
  g_le D z x := by
    rw [norm_zero]
    exact mul_nonneg (pathBd_nonneg hη D) (by positivity)
  w₂ _ := 0
  w₁ _ := 0
  measurable_w₂ := measurable_const
  measurable_w₁ := measurable_const
  wt := 16
  w₂_le _ := by simp
  w₁_le _ := by simp

/-- The roof of the pinning path. -/
noncomputable def pathRoof : LatticeSystem Slot (PairModel.Index Slot) 𝔅 := (F.pathModel hη).roof

/-- Localization under the roof of the path and under the roof of the disordered systems is the same. -/
lemma locBd_pathRoof {p : ℂ} {D : ℕ} {C : ℝ} {A : 𝔅} :
    (F.pathRoof hη).LocBd p D C A ↔ (F.roof hη).LocBd p D C A :=
  ⟨fun h => ⟨h.pos, h.norm_le, h.far_le⟩, fun h => ⟨h.pos, h.norm_le, h.far_le⟩⟩

lemma pathRoof_quasi : (F.pathRoof hη).quasi = (F.roof hη).quasi := rfl

/-- The coefficients of `v(s)` on the northern slots of the sphere, for a family of vectors with the bounds of
`north_pin_decay`. -/
noncomputable def northFam (q : ℕ) (v : ℝ → ℂ → ℕ → ℂ) (hv : ∀ s j, Continuous fun z => v s z j)
    (h : ∀ (D : ℕ) (z : ℂ) (x : Slot) (s s' : ℝ), 1 ≤ q → InDisk q z → 4 * x.num ^ 2 ≤ q → |s| ≤ 1 →
      |s'| ≤ 1 → ‖sphereFrameCoeff η q (v s z) x‖ ≤ pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
      ‖sphereFrameCoeff η q (v s z) x - sphereFrameCoeff η q (v s' z) x‖ ≤
        |s - s'| * (pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹)) :
    (F.pathModel hη).CoefFam where
  u s z x := northCoeff η q (v (clamp s) z) z x
  measurable_u s x := measurable_northCoeff q x (hv (clamp s))
  le D s z x := by
    by_cases hx : 4 * x.num ^ 2 ≤ q ∧ InDisk q z
    · rw [northCoeff_pos hx, RCLike.norm_conj]
      exact (h D z x _ _ (one_le_of_north hx.1) hx.2 hx.1 (abs_clamp_le s) (abs_clamp_le s)).1
    · rw [northCoeff_neg hx, norm_zero]
      exact mul_nonneg (pathBd_nonneg hη D) (by positivity)
  lip D s s' z x := by
    have h0 : 0 ≤ pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹ :=
      mul_nonneg (pathBd_nonneg hη D) (by positivity)
    by_cases hx : 4 * x.num ^ 2 ≤ q ∧ InDisk q z
    · rw [northCoeff_pos hx, northCoeff_pos hx, ← map_sub, RCLike.norm_conj]
      exact (h D z x _ _ (one_le_of_north hx.1) hx.2 hx.1 (abs_clamp_le s) (abs_clamp_le s')).2.trans
        (mul_le_mul_of_nonneg_right (abs_clamp_sub_le s s') h0)
    · rw [northCoeff_neg hx, northCoeff_neg hx, sub_zero, norm_zero]
      exact mul_nonneg (abs_nonneg _) h0

/-- The coefficients of the limits in the plane. -/
noncomputable def planeFam (v : ℝ → ℂ → ℕ → ℂ) (hv : ∀ s j, Continuous fun z => v s z j)
    {uq : ℕ → (F.pathModel hη).CoefFam}
    (h : ∀ s z x, Tendsto (fun q => (uq q).u s z x) atTop (𝓝 (planePin η (v (clamp s)) z x))) :
    (F.pathModel hη).CoefFam where
  u s z x := planePin η (v (clamp s)) z x
  measurable_u s x := by
    unfold planePin
    exact (Complex.continuous_conj.comp (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hv (clamp s) j))).measurable
  le D s z x := le_of_tendsto' (h s z x).norm fun q => (uq q).le D s z x
  lip D s s' z x := le_of_tendsto' ((h s z x).sub (h s' z x)).norm fun q => (uq q).lip D s s' z x

/-- The bounds for a weighted orbital. -/
lemma pinVec_bounds (q : ℕ) {u : ℂ → ℕ → ℂ} (hu : IsOrbitalPair q u) (D : ℕ) (z : ℂ) (x : Slot) (s s' : ℝ)
    (hq : 1 ≤ q) (hz : InDisk q z) (hx : 4 * x.num ^ 2 ≤ q) (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) :
    ‖sphereFrameCoeff η q (pinVec s u z) x‖ ≤ pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
      ‖sphereFrameCoeff η q (pinVec s u z) x - sphereFrameCoeff η q (pinVec s' u z) x‖ ≤
        |s - s'| * (pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹) := by
  obtain ⟨h1, h2, _, _⟩ := (north_pin_decay hη D).choose_spec.2 q z x s s' u hq hz hx hs hs' hu
  exact ⟨h1, h2⟩

/-- The bounds for a weighted orbital times the Taylor remainder. -/
lemma pinVecCurv_bounds (q : ℕ) {u : ℂ → ℕ → ℂ} (hu : IsOrbitalPair q u) (D : ℕ) (z : ℂ) (x : Slot)
    (s s' : ℝ) (hq : 1 ≤ q) (hz : InDisk q z) (hx : 4 * x.num ^ 2 ≤ q) (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) :
    ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖ ≤ pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹ ∧
      ‖sphereFrameCoeff η q (pinVecCurv s u z) x - sphereFrameCoeff η q (pinVecCurv s' u z) x‖ ≤
        |s - s'| * (pathBd hη D * ((1 + ‖z - x.center‖) ^ D)⁻¹) := by
  obtain ⟨_, _, h3, h4⟩ := (north_pin_decay hη D).choose_spec.2 q z x s s' u hq hz hx hs hs' hu
  have h5 := one_le_chartRho z
  exact ⟨(le_mul_of_one_le_left (norm_nonneg _) h5).trans h3,
    (le_mul_of_one_le_left (norm_nonneg _) h5).trans h4⟩

lemma pairNorm_nonneg (q : ℕ) : 0 ≤ pairNorm q := by
  unfold pairNorm
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by positivity)

lemma pairNorm_le_one (q : ℕ) : pairNorm q ≤ 1 := by
  unfold pairNorm
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]

lemma tendsto_pairNorm : Tendsto pairNorm atTop (𝓝 (1 / Real.pi)) := by
  have hinv : Tendsto (fun q : ℕ => ((q : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h1 : Tendsto (fun q : ℕ => 1 / Real.pi - 1 / (2 * Real.pi) * ((q : ℝ))⁻¹) atTop
      (𝓝 (1 / Real.pi - 1 / (2 * Real.pi) * 0)) := tendsto_const_nhds.sub (hinv.const_mul _)
  rw [mul_zero, sub_zero] at h1
  refine h1.congr' ((eventually_ge_atTop 1).mono fun q hq => ?_)
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hpi := Real.pi_pos.ne'
  unfold pairNorm
  field_simp

/-- **The pinning path on the northern slots of the sphere of flux `q`.** -/
noncomputable def northPath (q : ℕ) : (F.pathModel hη).PinCoeffs where
  f := F.northFam hη q (fun s => pinVec s (excitedVec q))
    (fun s => continuous_pinVec s (continuous_excitedVec' q))
    fun D z x s s' => pinVec_bounds hη q (Or.inr rfl) D z x s s'
  g := F.northFam hη q (fun s => pinVec s (coherentVec q))
    (fun s => continuous_pinVec s (continuous_coherentVec' q))
    fun D z x s s' => pinVec_bounds hη q (Or.inl rfl) D z x s s'
  f' := F.northFam hη q (fun s => pinVecCurv s (excitedVec q))
    (fun s => continuous_pinVecCurv s (continuous_excitedVec' q))
    fun D z x s s' => pinVecCurv_bounds hη q (Or.inr rfl) D z x s s'
  g' := F.northFam hη q (fun s => pinVecCurv s (coherentVec q))
    (fun s => continuous_pinVecCurv s (continuous_coherentVec' q))
    fun D z x s s' => pinVecCurv_bounds hη q (Or.inl rfl) D z x s s'
  w := pairNorm q
  w_nonneg := pairNorm_nonneg q
  w_le := by
    change 16 * pairNorm q ≤ 16
    linarith [pairNorm_le_one q]

lemma tendsto_pinVec {uq : ℕ → ℂ → ℕ → ℂ} {u : ℂ → ℕ → ℂ} {z : ℂ}
    (hu : ∀ j, Tendsto (fun q => uq q z j) atTop (𝓝 (u z j))) (s : ℝ) (j : ℕ) :
    Tendsto (fun q => pinVec s (uq q) z j) atTop (𝓝 (pinVec s u z j)) := (hu j).const_mul _

lemma tendsto_pinVecCurv {uq : ℕ → ℂ → ℕ → ℂ} {u : ℂ → ℕ → ℂ} {z : ℂ}
    (hu : ∀ j, Tendsto (fun q => uq q z j) atTop (𝓝 (u z j))) (s : ℝ) (j : ℕ) :
    Tendsto (fun q => pinVecCurv s (uq q) z j) atTop (𝓝 (pinVecCurv s u z j)) :=
  (tendsto_pinVec hu s j).const_mul _

/-- **The pinning path of the plane.** -/
noncomputable def planePath : (F.pathModel hη).PinCoeffs where
  f := F.planeFam hη (fun s => pinVec s planeExc)
    (fun s => continuous_pinVec s continuous_excitedCoeff) (uq := fun q => (F.northPath hη q).f)
    fun s z x => tendsto_north_planePin hη (fun j => tendsto_pinVec (tendsto_excitedVec z) _ j) x
  g := F.planeFam hη (fun s => pinVec s coherentCoeff)
    (fun s => continuous_pinVec s continuous_coherentCoeff) (uq := fun q => (F.northPath hη q).g)
    fun s z x => tendsto_north_planePin hη (fun j => tendsto_pinVec (tendsto_coherentVec z) _ j) x
  f' := F.planeFam hη (fun s => pinVecCurv s planeExc)
    (fun s => continuous_pinVecCurv s continuous_excitedCoeff) (uq := fun q => (F.northPath hη q).f')
    fun s z x => tendsto_north_planePin hη (fun j => tendsto_pinVecCurv (tendsto_excitedVec z) _ j) x
  g' := F.planeFam hη (fun s => pinVecCurv s coherentCoeff)
    (fun s => continuous_pinVecCurv s continuous_coherentCoeff) (uq := fun q => (F.northPath hη q).g')
    fun s z x => tendsto_north_planePin hη (fun j => tendsto_pinVecCurv (tendsto_coherentVec z) _ j) x
  w := 1 / Real.pi
  w_nonneg := by positivity
  w_le := by
    change 16 * (1 / Real.pi) ≤ 16
    have h1 : 1 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    linarith

/-- **The systems of the spheres converge to the system of the plane.** -/
theorem northPath_converges :
    TimeSystem.Converges (fun q => (F.northPath hη q).energyFam.sys) (F.planePath hη).energyFam.sys ∧
      TimeSystem.Converges (fun q => (F.northPath hη q).potFam.sys) (F.planePath hη).potFam.sys := by
  haveI := F.nontrivial_alg
  have hc : ∀ s, clamp (clamp s) = clamp s := fun s => clamp_of_abs_le (abs_clamp_le s)
  refine PairModel.PinCoeffs.converges (fun v hv s => ?_)
    (fun s z x => tendsto_north_planePin hη (fun j => tendsto_pinVec (tendsto_excitedVec z) _ j) x)
    (fun s z x => tendsto_north_planePin hη (fun j => tendsto_pinVec (tendsto_coherentVec z) _ j) x)
    (fun s z x => tendsto_north_planePin hη (fun j => tendsto_pinVecCurv (tendsto_excitedVec z) _ j) x)
    (fun s z x => tendsto_north_planePin hη (fun j => tendsto_pinVecCurv (tendsto_coherentVec z) _ j) x)
    tendsto_pairNorm
  rcases hv with rfl | ⟨q, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext z x <;>
      simp only [planePath, planeFam, hc]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext z x <;>
      simp only [northPath, northFam, hc]

/-- The variations of the plane are smaller by a factor `1/ρ`. -/
theorem planePath_gain (s : ℝ) (z : ℂ) (x : Slot) :
    ‖(F.planePath hη).f'.u s z x‖ ≤ (chartRho z)⁻¹ * (F.pathModel hη).env z x ∧
      ‖(F.planePath hη).g'.u s z x‖ ≤ (chartRho z)⁻¹ * (F.pathModel hη).env z x := by
  have hρ := zero_lt_one.trans_le (one_le_chartRho z)
  have key : ∀ {uq : ℕ → ℂ → ℕ → ℂ} {u : ℂ → ℕ → ℂ}, (∀ q, IsOrbitalPair q (uq q)) →
      (∀ j, Tendsto (fun q => uq q z j) atTop (𝓝 (u z j))) →
      ‖planePin η (pinVecCurv (clamp s) u) z x‖ ≤ (chartRho z)⁻¹ * (F.pathModel hη).env z x :=
    fun {uq u} hu hlim => by
      rw [← div_le_iff₀' (inv_pos.mpr hρ), div_inv_eq_mul, mul_comm]
      refine le_ciInf fun D => ?_
      have h1 := (tendsto_north_planePin hη (fun j => tendsto_pinVecCurv hlim (clamp s) j) x).norm.const_mul
        (chartRho z)
      refine le_of_tendsto' h1 fun q => ?_
      by_cases hx : 4 * x.num ^ 2 ≤ q ∧ InDisk q z
      · rw [northCoeff_pos hx, RCLike.norm_conj]
        exact ((north_pin_decay hη D).choose_spec.2 q z x (clamp s) (clamp s) (uq q)
          (one_le_of_north hx.1) hx.2 hx.1 (abs_clamp_le s) (abs_clamp_le s) (hu q)).2.2.1
      · rw [northCoeff_neg hx, norm_zero, mul_zero]
        exact mul_nonneg (pathBd_nonneg hη D) (by positivity)
  exact ⟨key (uq := fun q => excitedVec q) (fun q => Or.inr rfl) (tendsto_excitedVec z),
    key (uq := fun q => coherentVec q) (fun q => Or.inl rfl) (tendsto_coherentVec z)⟩

end SlotFermions

end LaughlinFQHE.Plane
