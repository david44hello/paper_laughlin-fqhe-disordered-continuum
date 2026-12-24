/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.HoleEnergy
public import LaughlinFQHE.Plane.HoleLimit
public import LaughlinFQHE.Plane.Main11
public import LaughlinFQHE.Plane.ScreenOut

/-! # Theorem 1.3 -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix Topology
open MeasureTheory Filter Abstract Sphere

/-- The pinning term is positive. -/
lemma pinning_posSemidef (q k : ℕ) : (pinning q k).PosSemidef := by
  unfold pinning
  refine Matrix.posSemidef_sum _ fun j _ => ?_
  split_ifs
  · exact Matrix.posSemidef_conjTranspose_mul_self _
  · exact Matrix.PosSemidef.zero

/-- Both parts of the pinned Hamiltonian vanish on a quasihole vector. -/
lemma IsQuasihole.zero {N k : ℕ} {Ψ : FockVec (holeFlux N k)} (h : IsQuasihole N k Ψ) :
    hamiltonian (holeFlux N k) *ᵥ Ψ = 0 ∧ pinning (holeFlux N k) k *ᵥ Ψ = 0 := by
  have hH := hamiltonian_posSemidef (q := holeFlux N k)
  have hP := pinning_posSemidef (holeFlux N k) k
  have h1 := hH.dotProduct_mulVec_nonneg Ψ
  have h2 := hP.dotProduct_mulVec_nonneg Ψ
  have h3 : star Ψ ⬝ᵥ (hamiltonian (holeFlux N k) *ᵥ Ψ) + star Ψ ⬝ᵥ (pinning (holeFlux N k) k *ᵥ Ψ) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, h.2.2, dotProduct_zero]
  have h4 := (add_eq_zero_iff_of_nonneg h1 h2).mp h3
  exact ⟨hH.dotProduct_mulVec_zero_iff.mp h4.1, hP.dotProduct_mulVec_zero_iff.mp h4.2⟩

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- The pinning term of the sphere is the pinning term of the plane. -/
lemma embed_pinning {q k : ℕ} (hk : k ≤ q + 1) {ρ : FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ) :
    ρ (pinning q k) = F.planePinning η k := by
  unfold pinning planePinning
  rw [map_sum, Finset.sum_range_eq_sum_ite hk]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, hρ j]
  · exact map_zero ρ
where
  Finset.sum_range_eq_sum_ite {M : Type} [AddCommMonoid M] {n k : ℕ} (hk : k ≤ n) {f : ℕ → M} :
      ∑ j ∈ Finset.range k, f j = ∑ j : Fin n, if j.val < k then f j.val else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then f j else 0) n, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    simp only [Finset.mem_range, Finset.mem_filter]
    omega

/-- The pinning term lies in `A_LLL`. -/
lemma planePinning_mem (k : ℕ) : F.planePinning η k ∈ F.lllAlgebra η :=
  sum_mem fun j _ => mul_mem (star_mem (F.field_mem (isLLL_fockBargmann j))) (F.field_mem (isLLL_fockBargmann j))

include hη in
/-- The clean derivation maps rapidly local elements of `A_LLL` to `A_LLL`. -/
lemma derivation_mem {A : F.lllAlgebra η} (hA : F.IsRapid η (A : 𝔅)) :
    F.derivation η 0 (fun _ => 0) A ∈ F.lllAlgebra η := by
  have h1 := (F.isDynamics hη (lam := 0) (by simp) isDisorder_zero 0).hasDerivAt A hA
  obtain ⟨d, hd, -⟩ := hasDerivAt_subalgebra (isClosed_lllAlgebra F η) h1
  have h2 : F.grandDerivation η 0 (fun _ => 0) 0 (A : 𝔅) = F.derivation η 0 (fun _ => 0) A := by
    simp [grandDerivation]
  rw [← h2, ← hd]
  exact d.2

/-- The automorphisms of `A_LLL` keep states. -/
lemma isState_transported {ω : F.lllAlgebra η →L[ℂ] ℂ} (h : IsState ω)
    (α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η) : IsState (F.transported η ω α) := by
  refine ⟨?_, fun A => ?_⟩
  · change ω (α 1) = 1
    rw [map_one, h.one]
  · change 0 ≤ (ω (α (star A * A))).re ∧ (ω (α (star A * A))).im = 0
    rw [map_mul, map_star]
    exact h.nonneg _

lemma IsScreened.mono {C C' : ℝ} (hC : C ≤ C') {ω' ω : F.lllAlgebra η →L[ℂ] ℂ} (h : F.IsScreened η C ω' ω) :
    F.IsScreened η C' ω' ω := by
  refine ⟨fun x r A O hr hx hA hn h1 hO => (h.1 x r A O hr hx hA hn h1 hO).trans ?_,
    fun x O hx hO hn => (h.2 x O hx hO hn).trans ?_⟩
  · have hr0 : 0 ≤ 1 + r := by linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC (by positivity))) _

lemma HasExcessCharge.mono {C C' κ : ℝ} (hC : C ≤ C') {ω' ω : F.lllAlgebra η →L[ℂ] ℂ}
    (h : F.HasExcessCharge η C κ ω' ω) : F.HasExcessCharge η C' κ ω' ω := fun n hn =>
  ⟨fun R hR => ((h n hn).1 R hR).trans (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg R)), (h n hn).2⟩

include hη in
/-- The particle numbers of the disks of radius at most one are bounded. -/
lemma exists_norm_disk_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ R, 0 < R → R ≤ 1 → ‖F.diskNumber η R‖ ≤ M := by
  refine ⟨(2 * Real.pi)⁻¹ * (volume : Measure ℂ).real (Metric.closedBall 0 1), by positivity, fun R hR hR1 => ?_⟩
  obtain ⟨-, heq⟩ := F.diskNumber_eq_integral hη hR
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : {z : ℂ | ‖z‖ ≤ R} = Metric.closedBall 0 R := by
    ext z
    simp
  rw [h1]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ)) (s := Metric.closedBall 0 R)
    (f := fun z => star (F.field η (coherentState z)) * F.field η (coherentState z)) (C := 1)
    measure_closedBall_lt_top fun z _ => by
      rw [CStarRing.norm_star_mul_self]
      have h3 := F.norm_field_coherentState_le hη z
      nlinarith [norm_nonneg (F.field η (coherentState z))]
  rw [one_mul] at h2
  exact h2.trans (measureReal_mono (Metric.closedBall_subset_closedBall hR1) measure_closedBall_lt_top.ne)

include hη in
/-- The excess charge from a bound `C/R` for `R ≥ 1`. -/
lemma exists_excessCharge (C κ : ℝ) : ∃ C' : ℝ, ∀ ω' ω : F.lllAlgebra η →L[ℂ] ℂ, IsState ω' → IsState ω →
    (∀ R, 1 ≤ R → ∀ n : F.lllAlgebra η, (n : 𝔅) = F.diskNumber η R → ‖ω' n - ω n + κ‖ ≤ C / R) →
      F.HasExcessCharge η C' κ ω' ω := by
  obtain ⟨M, hM, hdisk⟩ := F.exists_norm_disk_le hη
  refine ⟨|C| + (2 * M + |κ|), fun ω' ω h' h0 h n hn => ⟨fun R hR => ?_, ?_⟩⟩
  · have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    by_cases hR1 : 1 ≤ R
    · refine (h R hR1 (n R) (hn R hR)).trans ?_
      have h1 : Real.sqrt R ≤ R := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      calc C / R ≤ |C| / R := div_le_div_of_nonneg_right (le_abs_self C) hR.le
        _ ≤ |C| / Real.sqrt R := div_le_div_of_nonneg_left (abs_nonneg C) hs h1
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith [abs_nonneg κ]) hs.le
    · rw [not_le] at hR1
      have h1 : ‖n R‖ ≤ M := by
        change ‖(n R : 𝔅)‖ ≤ M
        rw [hn R hR]
        exact hdisk R hR hR1.le
      have h2 : ‖ω' (n R) - ω (n R) + κ‖ ≤ 2 * M + |κ| := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
        · linarith [isState_norm_le h' (n R), isState_norm_le h0 (n R)]
        · rw [Complex.norm_real, Real.norm_eq_abs]
      refine h2.trans ((le_div_iff₀ hs).mpr ?_)
      have h3 : Real.sqrt R ≤ 1 := by
        rw [Real.sqrt_le_left zero_le_one, one_pow]
        exact hR1.le
      have h4 : 0 ≤ 2 * M + |κ| := by positivity
      nlinarith [abs_nonneg C]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun R hR => ?_) (tendsto_const_nhds.div_atTop tendsto_id (a := C))
    rw [sub_neg_eq_add]
    exact h R hR (n R) (hn R (by linarith))

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ} (hS : StabilityInput lamStar NStar mu0 Cnum C1)

include hη hS in
/-- **The first part of Theorem 1.3:** the limit state with `k` quasiholes. -/
theorem isQuasiholeLimit {ω₀ ω : F.lllAlgebra η →L[ℂ] ℂ} {k : ℕ} (h : F.IsHoleState hη NStar k ω₀ ω) :
    F.IsQuasiholeLimit η NStar k ω := by
  choose! Ψ hΨ using fun N (hN : NStar ≤ N) => exists_quasihole hS hN k
  have hlim := h.limit Ψ hΨ
  have hn : ∀ N, NStar ≤ N → star (Ψ N) ⬝ᵥ Ψ N = 1 := fun N hN => (hΨ N hN).1
  have h0 : ∀ N, NStar ≤ N → hamiltonian (holeFlux N k) *ᵥ Ψ N = 0 := fun N hN => (hΨ N hN).zero.1
  refine ⟨fun N hN => exists_quasihole hS hN k, fun N hN Θ Θ' h1 h2 => quasihole_unique hS hN k h1 h2,
    fun N Θ h1 => h1.zero.1, h.pure, h.limit, fun z => F.density_mem 0 _ z, fun z A hA => ?_,
    fun A hA => mul_mem (star_mem A.2) (F.derivation_mem hη hA), fun A B hA hB => ?_, F.planePinning_mem k,
    fun A hA => ?_⟩
  · exact F.density_eq_zero_of_zeroMode hη (tendsto_holeFlux k) hn h0 hlim z hA
  · exact F.ground_of_zeroMode hη (tendsto_holeFlux k) hn h0 hlim hA hB
  · refine tendsto_nhds_unique (hlim A) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop NStar, (tendsto_holeFlux k).eventually_ge_atTop k] with N hN hq
    obtain ⟨ρ, hρ, -⟩ := F.exists_embedding hη (holeFlux N k)
    rw [hA, ← F.embed_pinning (hq.trans (Nat.le_succ _)) hρ, F.sphereState_carHom hη ρ hρ, (hΨ N hN).zero.2,
      dotProduct_zero]

include hη hS in
/-- **Theorem 1.3** follows from the stability of the clean spheres, the estimate of the northern branch and the
gap of the pinning path. -/
theorem theorem13 {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ} (hN : F.NorthernInput η NZero cExp bExp C Crem)
    {qPin : ℕ} {gammaPin : ℝ} (hP : PinningInput qPin gammaPin) : F.Theorem13 η lamStar NStar := by
  have hid : F.IsFieldHom η fockBargmann (StarAlgHom.id ℂ _) := ⟨isLLL_fockBargmann, fun j A hA => hA⟩
  refine ⟨fun x r A hA => ?_, fun R hR => ⟨rowSummable_disk hR, (F.hasSum_diskNumber hη hR).2.1⟩, ?_⟩
  · obtain ⟨O, hO⟩ := F.exists_compression hη hid (F.slotAlgebra_le_allSlots x r hA)
    exact ⟨O, hO, fun O' hO' =>
      IsCompression.unique F hη (show F.IsCompression η (StarAlgHom.id ℂ _) A O' from hO') hO⟩
  obtain ⟨ω₀, -, h₀, -⟩ := F.theorem11 hη hS hN
  refine ⟨ω₀, h₀, fun k _ => ?_⟩
  obtain ⟨ωk, hω⟩ := F.exists_isHoleState hη hS hP h₀ k
  obtain ⟨C, hC, hs⟩ := hω.screened
  obtain ⟨Cq, hCq, hq⟩ := hω.charge
  have hstk := hω.pure.1
  have hst0 := h₀.state
  have hcast : (((k : ℝ) / 3 : ℝ) : ℂ) = (k : ℂ) / 3 := by push_cast; rfl
  refine ⟨ωk, F.isQuasiholeLimit hη hS hω, ?_, exists_isFilter (by norm_num), fun Fil W hW => ?_⟩
  · -- the states without disorder
    obtain ⟨C₁, -, hC₁⟩ := F.isScreened_of_near hη C 1
    obtain ⟨C₂, hC₂⟩ := F.exists_excessCharge hη Cq (k / 3)
    have h1 := hC₁ ωk ω₀ id (StarAlgEquiv.refl ℂ _) hs
      (fun A hA => ⟨hA, fun h => h, fun x K h => by rwa [one_mul]⟩) fun A _ O hO => hO
    refine ⟨max C₁ C₂, IsScreened.mono F (le_max_left _ _) h1,
      HasExcessCharge.mono F (le_max_right _ _) (hC₂ ωk ω₀ hstk hst0 fun R hR n hn => ?_)⟩
    rw [hcast]
    exact hq R hR n hn
  -- the states with disorder
  obtain ⟨C₁, -, hC₁⟩ := F.isScreened_of_near hη C (TimeSystem.pieceGrowth (F.roof hη) W 8)
  obtain ⟨Cd, hCd, hdis⟩ := F.exists_disorder_disk_le hη hW.moments hC
  obtain ⟨C₂, hC₂⟩ := F.exists_excessCharge hη (Cd + Cq) (k / 3)
  refine ⟨max C₁ C₂, fun e => ?_⟩
  have hlam1 : |e.1.1| ≤ 1 := e.2.1.trans hS.lamStar_le_one
  obtain ⟨α₀, hα₀, -⟩ := F.exists_flow hη hW e.2.2 hlam1
  obtain ⟨w, αs, hα, hwm, hwn, hβ, huniq⟩ := F.exists_slotFlow hη hW e.2.2
  have hlll : F.lllAlgebra η ≤ (F.roof hη).quasi := by
    rw [roof_quasi]
    exact F.lllAlgebra_le_allSlots hη
  refine ⟨⟨α₀, hα₀⟩, fun α hαf => ?_⟩
  have hαs := huniq e.1.1 hlam1 α hαf
  refine ⟨F.isGroundLimit_of_flow hη hS hst0 h₀.limit hW e.2.2 e.2.1 hαf, fun A hA => ?_, ?_, ?_⟩
  · change ωk (α (α.symm A)) = 0
    rw [StarAlgEquiv.apply_symm_apply]
    exact (F.isQuasiholeLimit hη hS hω).pinned A hA
  · refine IsScreened.mono F (le_max_left _ _) (hC₁ ωk ω₀ (αs e.1.1) α hs (fun A hA => ?_) fun A hA O hO => ?_)
    · have hA' : A ∈ (F.roof hη).quasi := by rwa [roof_quasi]
      refine ⟨?_, fun hn => F.neutral_limitFlow hα hlam1 (hwn _) hA' hn, fun x K hK =>
        hα.locBd _ hlam1 8 x K A hA' hK⟩
      have h1 : αs e.1.1 A ∈ (F.roof hη).quasi := hα.mem _ hlam1 A hA'
      rwa [roof_quasi] at h1
    · exact F.compression_limitFlow hα hlam1 (fun q => hwm q _) hlll hαs
        (show A ∈ (F.roof hη).quasi by rwa [roof_quasi]) hO
  · refine HasExcessCharge.mono F (le_max_right _ _) (hC₂ _ _ (F.isState_transported hstk α)
      (F.isState_transported hst0 α) fun R hR n hn => ?_)
    have h1 := hdis e.2.2 w αs hα hwn hβ (ωk - ω₀) (fun A => by
      rw [ContinuousLinearMap.sub_apply]
      linarith [norm_sub_le (ωk A) (ω₀ A), isState_norm_le hstk A, isState_norm_le hst0 A])
      (fun x K O hx hOn hOl => hs x K O O hx (F.lllAlgebra_le_allSlots hη O.2) hOn hOl (F.isCompression_id O))
      e.1.1 hlam1 α hαs R (by linarith) n hn
    have h2 := hq R hR n hn
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply] at h1
    have e1 : F.transported η ωk α n - F.transported η ω₀ α n + (((k : ℝ) / 3 : ℝ) : ℂ) =
        (ωk (α n) - ω₀ (α n) - (ωk n - ω₀ n)) + (ωk n - ω₀ n + (k : ℂ) / 3) := by
      rw [hcast]
      change ωk (α n) - ω₀ (α n) + (k : ℂ) / 3 = _
      ring
    rw [e1, add_div]
    exact (norm_add_le _ _).trans (add_le_add
      (h1.trans (div_le_div_of_nonneg_left hCd (by linarith) (by linarith))) h2)

end SlotFermions

end LaughlinFQHE.Plane
