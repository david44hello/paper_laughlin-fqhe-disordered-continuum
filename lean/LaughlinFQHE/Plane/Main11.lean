/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.BulkGap
public import LaughlinFQHE.Plane.Clustering
public import LaughlinFQHE.Plane.FilterExists
public import LaughlinFQHE.Plane.GroundLimit
public import LaughlinFQHE.Plane.Invariance

/-!
# Theorem 1.1

The parts are put together: the clean limit state with its symmetries, the spectral flow, the limits
of the ground states, purity, bulk gap and uniform clustering.
-/

@[expose] public section

namespace LaughlinFQHE

open Filter Topology

/-- Localization does not depend on the center, up to the constant. -/
lemma Abstract.LatticeSystem.LocBd.recenter {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*}
    [DecidableEq ι] {Λ : Abstract.LatticeSystem ι I 𝔅} {p : ℂ} {D : ℕ} {C : ℝ} {A : 𝔅}
    (h : Λ.LocBd p D C A) (y : ℂ) : Λ.LocBd y D (C * (1 + ‖p - y‖) ^ D) A := by
  have hC := h.pos
  set d := ‖p - y‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h1 : (1 : ℝ) ≤ (1 + d) ^ D := one_le_pow₀ (by linarith)
  refine ⟨by positivity, h.norm_le.trans (le_mul_of_one_le_right hC.le h1), fun r hr => ?_⟩
  by_cases hrd : r ≤ d
  · have h2 := Λ.far_le_of_mem (p := y) (r := r) (A := A) (zero_mem _)
    rw [sub_zero] at h2
    refine (h2.trans h.norm_le).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hC.le ?_
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) D
  · have hrd' := not_le.mp hrd
    have hsub : Λ.sites p (r - d) ⊆ Λ.sites y r := fun x hx => by
      have h3 := Abstract.LatticeSystem.mem_sites.mp hx
      refine Abstract.LatticeSystem.mem_sites.mpr ?_
      have h4 := norm_sub_le_norm_sub_add_norm_sub (Λ.pos x) p y
      linarith
    have h2 : Λ.far y r A ≤ Λ.far p (r - d) A :=
      Metric.infDist_le_infDist_of_subset (fun _ hB => Λ.loc_mono _ _ hsub hB) ⟨0, zero_mem _⟩
    refine (h2.trans (h.far_le (r - d) (by linarith))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    refine Abstract.inv_pow_le_of_le_mul (by linarith) (by linarith) ?_ D
    nlinarith

namespace Plane.SlotFermions

open scoped ENNReal

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
  {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
  (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1)

include hη in
/-- A finite seminorm gives localization over the roof. -/
lemma roof_locBd_of_locNorm {x : ℂ} {D : ℕ} {M : ℝ} (hM : 0 < M) {A : 𝔅}
    (h : F.locNorm x D A ≤ ENNReal.ofReal M) : (F.roof hη).LocBd x D (2 ^ D * M) A := by
  have hφ : Sphere.IsDisorder fun _ => (0 : ℝ) := ⟨measurable_const, fun _ => by simp⟩
  have h1 := F.locBd_of_locNorm hη (lam := 0) (by simp) hφ hM h
  exact ⟨h1.pos, h1.norm_le, h1.far_le⟩

include hη in
lemma roof_locBd_of_isRapid {A : 𝔅} (h : F.IsRapid η A) (y : ℂ) (D : ℕ) :
    ∃ C, (F.roof hη).LocBd y D C A := by
  have hφ : Sphere.IsDisorder fun _ => (0 : ℝ) := ⟨measurable_const, fun _ => by simp⟩
  obtain ⟨C, hC⟩ := ((F.isRapid_iff hη (lam := 0) (by simp) hφ).mp h).2 D
  have h1 : (F.roof hη).LocBd 0 D C A := ⟨hC.pos, hC.norm_le, hC.far_le⟩
  exact ⟨_, h1.recenter y⟩

include hη in
/-- Clustering of the clean state gives clustering of all transported states, with the same constants,
because the flows keep localized observables uniformly. -/
theorem uniformClustering_of_clean {ω₀ : F.lllAlgebra η →L[ℂ] ℂ}
    (hclean : ∀ D : ℕ, ∃ (D' : ℕ) (K : ℝ), 0 < K ∧ ∀ (x y : ℂ) (CA CB : ℝ) (A B : F.lllAlgebra η),
      (∀ E, ∃ C, (F.roof hη).LocBd y E C (B : 𝔅)) →
      (F.roof hη).LocBd x D' CA (A : 𝔅) → (F.roof hη).LocBd y D' CB (B : 𝔅) →
        ‖ω₀ (A * B) - ω₀ A * ω₀ B‖ ≤ K * CA * CB * ((1 + ‖x - y‖) ^ D)⁻¹)
    {J : Type*} {ω : J → F.lllAlgebra η →L[ℂ] ℂ} {G : ℕ → ℝ}
    (hω : ∀ j, ∃ α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η, ω j = F.transported η ω₀ α ∧
      (∀ A : F.lllAlgebra η, F.IsRapid η A → F.IsRapid η (α A)) ∧
      ∀ (D : ℕ) (p : ℂ) (C : ℝ) (A : F.lllAlgebra η), (F.roof hη).LocBd p D C (A : 𝔅) →
        (F.roof hη).LocBd p D (G D * C) (α A : 𝔅)) :
    F.HasUniformClustering η ω := by
  intro D hD
  obtain ⟨D₁, hD₁⟩ := exists_nat_ge D
  obtain ⟨D', K, hK, hle⟩ := hclean D₁
  set c : ℝ := K * (|G (D' + 1)| * 2 ^ (D' + 1)) * (|G (D' + 1)| * 2 ^ (D' + 1)) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c + 1, ((D' + 1 : ℕ) : ℝ), by positivity, by positivity, fun j x y A B hA hB => ?_⟩
  obtain ⟨α, hα, hrap, hloc⟩ := hω j
  have hr0 : (0 : ℝ) ≤ ‖x - y‖ := norm_nonneg _
  by_cases hA0 : (A : 𝔅) = 0
  · have h1 : A = 0 := Subtype.ext hA0
    rw [h1, zero_mul, map_zero, zero_mul, sub_zero, enorm_zero]
    exact zero_le
  by_cases hB0 : (B : 𝔅) = 0
  · have h1 : B = 0 := Subtype.ext hB0
    rw [h1, mul_zero, map_zero, mul_zero, sub_zero, enorm_zero]
    exact zero_le
  have hne : ∀ {X : 𝔅} (p : ℂ), X ≠ 0 → F.locNorm p ((D' + 1 : ℕ) : ℝ) X ≠ 0 := fun {X} p hX h => by
    have h1 : ‖X‖ₑ ≤ 0 := (le_self_add).trans h.le
    exact hX (enorm_eq_zero.mp (le_antisymm h1 zero_le))
  have hpos : ENNReal.ofReal ((c + 1) * (1 + ‖x - y‖) ^ (-D)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  by_cases hAt : F.locNorm x ((D' + 1 : ℕ) : ℝ) A = ⊤
  · rw [hAt, ENNReal.mul_top hpos, ENNReal.top_mul (hne y hB0)]
    exact le_top
  by_cases hBt : F.locNorm y ((D' + 1 : ℕ) : ℝ) B = ⊤
  · rw [hBt, ENNReal.mul_top (mul_ne_zero hpos (hne x hA0))]
    exact le_top
  obtain ⟨a, ha⟩ : ∃ a, a = (F.locNorm x ((D' + 1 : ℕ) : ℝ) A).toReal := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (F.locNorm y ((D' + 1 : ℕ) : ℝ) B).toReal := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ ENNReal.toReal_pos (hne x hA0) hAt
  have hb0 : 0 < b := hb ▸ ENNReal.toReal_pos (hne y hB0) hBt
  have hea : F.locNorm x ((D' + 1 : ℕ) : ℝ) A = ENNReal.ofReal a := by
    rw [ha, ENNReal.ofReal_toReal hAt]
  have heb : F.locNorm y ((D' + 1 : ℕ) : ℝ) B = ENNReal.ofReal b := by
    rw [hb, ENNReal.ofReal_toReal hBt]
  have hA1 := hloc _ _ _ _ (F.roof_locBd_of_locNorm hη ha0 hea.le)
  have hB1 := hloc _ _ _ _ (F.roof_locBd_of_locNorm hη hb0 heb.le)
  have hg : G (D' + 1) * (2 ^ (D' + 1) * a) ≤ |G (D' + 1)| * 2 ^ (D' + 1) * a := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hg' : G (D' + 1) * (2 ^ (D' + 1) * b) ≤ |G (D' + 1)| * 2 ^ (D' + 1) * b := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h1 := hle x y _ _ (α A) (α B)
    (fun E => F.roof_locBd_of_isRapid hη (hrap B hB) y E)
    (hA1.mono (Nat.le_succ D') hg) (hB1.mono (Nat.le_succ D') hg')
  have h2 : ω j (A * B) - ω j A * ω j B = ω₀ (α A * α B) - ω₀ (α A) * ω₀ (α B) := by
    rw [hα]
    change ω₀ (α (A * B)) - ω₀ (α A) * ω₀ (α B) = _
    rw [map_mul]
  have h3 : ((1 + ‖x - y‖) ^ D₁)⁻¹ ≤ (1 + ‖x - y‖) ^ (-D) := by
    rw [Real.rpow_neg (by linarith), ← Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith) hD₁)
  rw [h2, hea, heb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  calc K * (|G (D' + 1)| * 2 ^ (D' + 1) * a) * (|G (D' + 1)| * 2 ^ (D' + 1) * b) *
        ((1 + ‖x - y‖) ^ D₁)⁻¹ = c * a * b * ((1 + ‖x - y‖) ^ D₁)⁻¹ := by rw [hc]; ring
    _ ≤ (c + 1) * a * b * (1 + ‖x - y‖) ^ (-D) := by gcongr; linarith
    _ = _ := by ring

include hη hS in
/-- **Theorem 1.1.** For every realization of the slot fermions (one exists: `exists_slotFermions`) and
every cutoff `η` of (B.1) (one exists: `exists_isCutoff`), from the cited results of [OAI26a] and [OAI26b]:
`StabilityInput` (Lemma A.1 (1) to (3)) and `NorthernInput` (Lemma A.1 (4) with (B.4)). The constants
`λ_*`, `N_*`, `μ₀` are those of the input, `a = min(μ₀, [2(1 + C_num)]⁻¹)` is `Sphere.coercivity`. All of them
are fixed before `λ`, `φ` and `N`. -/
theorem theorem11 {NZero : ℕ} {cExp bExp C : ℝ} {Crem : ℕ → ℝ}
    (hN : F.NorthernInput η NZero cExp bExp C Crem) :
    F.Theorem11 η lamStar NStar mu0 (Sphere.coercivity mu0 Cnum) := by
  obtain ⟨ω₀, hst, hex, hlim, hrate, hgauge⟩ := F.exists_cleanLimit hη hN hS
  obtain ⟨Fil₀, W₀, hW₀⟩ := exists_isFilter (Δ := 1 / 50) (by norm_num)
  have hflow : ∀ {Fil W : ℝ → ℝ}, IsFilter (1 / 50) Fil W → ∀ e : Parameters lamStar,
      ∃ α : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η, F.IsFlowLimit η W e.1.1 e.1.2 α ∧
        ∀ (D : ℕ) (p : ℂ) (C : ℝ) (A : F.lllAlgebra η), (F.roof hη).LocBd p D C (A : 𝔅) →
          (F.roof hη).LocBd p D (F.flowConst hη W D * C) (α A : 𝔅) := fun hW e => by
    obtain ⟨α, h1, h2⟩ := F.exists_flow hη hW e.2.2 (e.2.1.trans hS.lamStar_le_one)
    exact ⟨α, h1, fun D p C A hA => (h2 D p C A hA).1⟩
  choose α₀ hα₀ hloc₀ using hflow hW₀
  have hground := fun e : Parameters lamStar =>
    F.isGroundLimit_of_flow hη hS hst hlim hW₀ e.2.2 e.2.1 (hα₀ e)
  have ha : 0 < Sphere.coercivity mu0 Cnum := Sphere.coercivity_pos hS.mu0_pos hS.Cnum_nonneg
  have ha2 : Sphere.coercivity mu0 Cnum ≤ 1 / 2 := by
    refine (min_le_right _ _).trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith [hS.Cnum_nonneg])
  refine ⟨ω₀, fun e => F.transported η ω₀ (α₀ e), ⟨hst, hex, hlim, hrate, hgauge,
    F.cleanLimit_rotation hη hS hlim, F.cleanLimit_translation hη hS hlim,
    fun f g hf hg A hA => F.cleanLimit_densityMatrix hη hS hlim hf hg A hA⟩, hground,
    ⟨⟨Fil₀, W₀, hW₀⟩, fun Fil W hW e => ?_⟩, fun e => F.hasBulkGap hη hS e.2.2 e.2.1 (hground e),
    ⟨by positivity, le_min (by linarith) (by linarith)⟩, ?_⟩
  · -- the states do not depend on the filter
    obtain ⟨α, hα, _⟩ := hflow hW e
    refine ⟨α, hα, ?_⟩
    have h1 := F.isGroundLimit_of_flow hη hS hst hlim hW e.2.2 e.2.1 hα
    have h2 : ∀ N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
        Sphere.IsSectorGround (Sphere.perturbed (Sphere.laughlinFlux N) e.1.1 e.1.2) N (1 / 50) Ω :=
      fun N => by
        by_cases hN : NStar ≤ N
        · obtain ⟨Ω, hΩ⟩ := h1.exists_ground N hN
          exact ⟨Ω, fun _ => hΩ⟩
        · exact ⟨0, fun h => absurd h hN⟩
    choose Ω hΩ using h2
    exact ContinuousLinearMap.ext fun A =>
      tendsto_nhds_unique ((hground e).limit Ω hΩ A) (h1.limit Ω hΩ A)
  · exact F.uniformClustering_of_clean hη (fun D => F.clean_clustering hη hS hst hlim D)
      (G := fun D => F.flowConst hη W₀ D) fun e =>
        ⟨α₀ e, rfl, fun A hA => ((hα₀ e).rapid A hA).1, hloc₀ e⟩

end Plane.SlotFermions

end LaughlinFQHE
