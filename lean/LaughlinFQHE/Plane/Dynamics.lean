/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Model

/-!
# The dynamics of the disordered plane (Theorem 3.1 (1))

For `|λ| ≤ 1`, every disorder potential `φ` and every `μ` the derivation `δ_{λ,φ}^{(μ)}` generates a
dynamics of `A_LLL`: `τ_t^{(μ)} = τ_t ∘ γ_{-μt}`, `τ_t` the infinite-volume dynamics of the density
`h_z(λ, φ)`.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract.LatticeSystem

open Filter Topology

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι] [Nonempty I]
  (Λ : LatticeSystem ι I 𝔅)

/-- The product rule for `t ↦ τ_t(g(t))` at `t = 0`. -/
lemma hasDerivAt_flow_comp {g : ℝ → 𝔅} {b d : 𝔅} (hg : ∀ t, g t ∈ Λ.quasi)
    (hb : HasDerivAt g b 0) (hd : HasDerivAt (fun t => Λ.flow t (g 0)) d 0) :
    HasDerivAt (fun t => Λ.flow t (g t)) (d + b) 0 := by
  have hbq : b ∈ Λ.quasi := by
    have h1 := hb.tendsto_slope_zero
    refine Λ.quasi_closed.mem_of_tendsto h1 (Eventually.of_forall fun t => ?_)
    rw [← Complex.coe_smul]
    exact Λ.quasi.smul_mem (sub_mem (hg _) (hg _)) _
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hb hd ⊢
  have h3 : (fun t : ℝ => t • (Λ.flow t b - b)) =o[𝓝 0] fun t => t := by
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := Λ.exists_flow_near hbq hε
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with t ht
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg _)
  have h1 : (fun t : ℝ => Λ.flow t (g t - g 0 - t • b)) =o[𝓝 0] fun t => t := by
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [Asymptotics.isLittleO_iff.mp hb hε] with t ht
    rw [zero_add] at ht
    rw [Λ.norm_flow]
    · exact ht
    · refine sub_mem (sub_mem (hg _) (hg _)) ?_
      rw [← Complex.coe_smul]
      exact Λ.quasi.smul_mem hbq _
  refine ((h1.add h3).add hd).congr_left fun t => ?_
  have hs : t • b ∈ Λ.quasi := by
    rw [← Complex.coe_smul]
    exact Λ.quasi.smul_mem hbq _
  rw [Λ.flow_sub (sub_mem (hg _) (hg _)) hs, Λ.flow_sub (hg _) (hg _), zero_add]
  have h2 : Λ.flow t (t • b) = t • Λ.flow t b := by
    rw [← Complex.coe_smul, Λ.flow_smul hbq, Complex.coe_smul]
  rw [h2, Λ.flow_zero (hg 0), smul_sub, smul_add]
  abel

/-- `t ↦ τ_t(g(t))` is continuous for continuous `g`. -/
lemma continuous_flow_comp {g : ℝ → 𝔅} (hg : ∀ t, g t ∈ Λ.quasi) (hc : Continuous g) :
    Continuous fun t => Λ.flow t (g t) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h1 := (Λ.continuous_flow (hg t)).tendsto t
  have h2 : Tendsto (fun s => Λ.flow s (g s - g t)) (𝓝 t) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : ∀ s, ‖Λ.flow s (g s - g t)‖ = ‖g s - g t‖ := fun s =>
      Λ.norm_flow (sub_mem (hg _) (hg _)) s
    simp only [h3]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hc.tendsto t)
  have h4 := h2.add h1
  rw [zero_add] at h4
  refine h4.congr fun s => ?_
  rw [Λ.flow_sub (hg _) (hg _), sub_add_cancel]

end LaughlinFQHE.Abstract.LatticeSystem

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory Filter Abstract

variable {η : ℝ → ℝ} {𝔅 : Type} [CStarAlgebra 𝔅]

/-! ## 1. Local fields -/

/-- The slots with window number at most `M`. -/
def slotsUpTo (M : ℕ) : Finset Slot := (Finset.range M).sigma fun _ => Finset.univ

lemma mem_slotsUpTo {M : ℕ} {x : Slot} : x ∈ slotsUpTo M ↔ x.num ≤ M := by
  simp only [slotsUpTo, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true, Slot.num]
  omega

/-- Windows with a number above `j + 3` vanish at the orbital `j`. -/
lemma window_eq_zero_of_lt (hη : IsCutoff η) {k j : ℕ} (h : j + 3 < k) : window η k j = 0 := by
  have h1 : η (Real.sqrt (1 + (j : ℝ)) - k) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h2 => ?_
    have h3 := (hη.support h2).1
    have h4 : Real.sqrt (1 + (j : ℝ)) ≤ 1 + j := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h5 : (j : ℝ) + 3 < k := by exact_mod_cast h
    linarith
  rw [window, h1, zero_div]

namespace SlotFermions

variable (F : SlotFermions 𝔅)

/-- `c(ϕ_j)` is a finite combination of the slot modes. -/
lemma field_fockBargmann_mem (hη : IsCutoff η) (j : ℕ) :
    F.field η (fockBargmann j) ∈ modeAlgebra F.a (slotsUpTo (j + 3)) := by
  have h1 : F.field η (fockBargmann j) =
      ∑ x ∈ slotsUpTo (j + 3), braket (fockBargmann j) (atomFn η x) • F.a x := by
    refine tsum_eq_sum fun x hx => ?_
    rw [mem_slotsUpTo, not_le] at hx
    rw [coeff_atomFn hη, atomCoeff, window_eq_zero_of_lt hη hx, zero_div, Complex.ofReal_zero,
      zero_mul, zero_smul]
  rw [h1]
  exact sum_mem fun x hx => (modeAlgebra F.a _).smul_mem (mode_mem hx) _

lemma field_mem {ψ : ℂ → ℂ} (hψ : IsLLL ψ) : F.field η ψ ∈ F.lllAlgebra η :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨ψ, hψ, rfl⟩)

lemma density_mem (lam : ℝ) (φ : ℂ → ℝ) (z : ℂ) : F.density η lam φ z ∈ F.lllAlgebra η := by
  have h1 := F.field_mem (η := η) (isLLL_magTrans (isLLL_fockBargmann 1) z)
  have h0 := F.field_mem (η := η) (isLLL_magTrans (isLLL_fockBargmann 0) z)
  have hk := F.field_mem (η := η) (isLLL_coherentState z)
  have hp : F.pairField η z ∈ F.lllAlgebra η := mul_mem h1 h0
  exact add_mem ((F.lllAlgebra η).smul_mem (mul_mem (star_mem hp) hp) _)
    ((F.lllAlgebra η).smul_mem (mul_mem (star_mem hk) hk) _)

variable (hη : IsCutoff η) {lam : ℝ} (hlam : |lam| ≤ 1) {φ : ℂ → ℝ} (hφ : Sphere.IsDisorder φ)

/-- The polynomials in the `c(ϕ_j)` are local. -/
lemma adjoin_le_locals : StarAlgebra.adjoin ℂ {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} ≤
    (F.planeLattice hη hlam hφ).locals := by
  refine StarAlgebra.adjoin_le ?_
  rintro A ⟨j, rfl⟩
  exact ⟨_, F.field_fockBargmann_mem hη j⟩

lemma lll_le_quasi : F.lllAlgebra η ≤ (F.planeLattice hη hlam hφ).quasi := by
  rw [F.lllAlgebra_eq hη]
  exact StarSubalgebra.topologicalClosure_mono (F.adjoin_le_locals hη hlam hφ)

include hη in
/-- Rapidly local observables are dense in `A_LLL`. -/
lemma exists_rapid_near {A : 𝔅} (hA : A ∈ F.lllAlgebra η) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, F.IsRapid η B ∧ ‖A - B‖ < ε := by
  have h1 : A ∈ closure ((StarAlgebra.adjoin ℂ
      {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} : StarSubalgebra ℂ 𝔅) : Set 𝔅) := by
    rw [← StarSubalgebra.topologicalClosure_coe, ← F.lllAlgebra_eq hη]
    exact hA
  obtain ⟨B, hB, hAB⟩ := Metric.mem_closure_iff.mp h1 ε hε
  have hφ0 : Sphere.IsDisorder fun _ => (0 : ℝ) := ⟨measurable_const, fun _ => by simp⟩
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  refine ⟨B, (F.isRapid_iff hη h0 hφ0).mpr ⟨?_, fun D => ?_⟩, by rwa [← dist_eq_norm]⟩
  · rw [F.lllAlgebra_eq hη]
    exact StarSubalgebra.le_topologicalClosure _ hB
  · obtain ⟨X, hX⟩ := F.adjoin_le_locals hη h0 hφ0 hB
    exact (F.planeLattice hη h0 hφ0).exists_locBd_of_mem_loc hX 0 D

/-! ## 2. Invariance of `A_LLL` -/

lemma planeLattice_dens (z : ℂ) :
    (F.planeModel hη hlam hφ).family.dens z = F.density η lam φ z := by
  rw [PairModel.family_dens, planeModel_energy]

/-- `A_LLL` is invariant under the dynamics. -/
lemma flow_mem_lll (t : ℝ) (A : 𝔅) (hA : A ∈ F.lllAlgebra η) :
    (F.planeLattice hη hlam hφ).flow t A ∈ F.lllAlgebra η := by
  have hclosed := isClosed_lllAlgebra F η
  have hq := F.lll_le_quasi hη hlam hφ
  have h1 : (F.planeLattice hη hlam hφ).flow t A ∈ closure (F.lllAlgebra η : Set 𝔅) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨B, hB, hAB⟩ := F.exists_rapid_near hη hA hε
    obtain ⟨hB1, hB2⟩ := (F.isRapid_iff hη hlam hφ).mp hB
    obtain ⟨C, hC⟩ := hB2 4
    refine ⟨_, DensityFamily.flow_mem_of_dens_mem (F := (F.planeModel hη hlam hφ).family) hclosed
      (fun z => ?_) hB1 hC t, ?_⟩
    · rw [planeLattice_dens]
      exact F.density_mem lam φ z
    · rw [dist_eq_norm]
      change ‖(F.planeLattice hη hlam hφ).flow t A - (F.planeLattice hη hlam hφ).flow t B‖ < ε
      rw [← (F.planeLattice hη hlam hφ).flow_sub (hq hA) (hq hB1),
        (F.planeLattice hη hlam hφ).norm_flow (sub_mem (hq hA) (hq hB1))]
      exact hAB
  rwa [hclosed.closure_eq] at h1

include hη in
/-- `A_LLL` is invariant under the gauge action. -/
lemma gauge_mem_lll (θ : ℝ) (A : 𝔅) (hA : A ∈ F.lllAlgebra η) : F.gauge θ A ∈ F.lllAlgebra η := by
  let S : StarSubalgebra ℂ 𝔅 :=
    { carrier := {B | F.gauge θ B ∈ F.lllAlgebra η}
      mul_mem' := fun {B B'} hB hB' => by
        change F.gauge θ (B * B') ∈ F.lllAlgebra η
        rw [map_mul]
        exact mul_mem hB hB'
      add_mem' := fun {B B'} hB hB' => by
        change F.gauge θ (B + B') ∈ F.lllAlgebra η
        rw [map_add]
        exact add_mem hB hB'
      algebraMap_mem' := fun r => by
        change F.gauge θ (algebraMap ℂ 𝔅 r) ∈ F.lllAlgebra η
        rw [AlgHomClass.commutes]
        exact algebraMap_mem _ r
      star_mem' := fun {B} hB => by
        change F.gauge θ (star B) ∈ F.lllAlgebra η
        rw [map_star]
        exact star_mem hB }
  have hS : IsClosed (S : Set 𝔅) :=
    (isClosed_lllAlgebra F η).preimage (StarAlgEquiv.isometry (F.gauge θ)).continuous
  have hle : F.lllAlgebra η ≤ S := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hS
    rintro B ⟨ψ, hψ, rfl⟩
    change F.gauge θ (F.field η ψ) ∈ F.lllAlgebra η
    rw [F.gauge_field hη hψ]
    exact (F.lllAlgebra η).smul_mem (F.field_mem hψ) _
  exact hle hA

/-! ## 3. The gauge action and the dynamics commute -/

/-- The number system of the slots. -/
noncomputable def slotNumber : LatticeSystem Slot Slot 𝔅 := (F.planeModel hη hlam hφ).numberSystem

lemma gauge_eq (θ : ℝ) {A : 𝔅} (hA : A ∈ (F.planeLattice hη hlam hφ).quasi) :
    F.gauge θ A = (F.slotNumber hη hlam hφ).flow θ A :=
  PairModel.gauge_eq_flow (P := F.planeModel hη hlam hφ) (F.gauge_apply θ) hA

lemma gauge_mono (θ : ℝ) (X : PairModel.Index Slot) :
    F.gauge θ ((F.planeModel hη hlam hφ).mono X) = (F.planeModel hη hlam hφ).mono X := by
  have h1 : conj (Complex.exp (-(θ : ℂ) * Complex.I)) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  have h2 : ∀ x, F.gauge θ (star (F.a x)) =
      conj (Complex.exp (-(θ : ℂ) * Complex.I)) • star (F.a x) := fun x => by
    rw [map_star, F.gauge_apply, star_smul]
    rfl
  generalize he : Complex.exp (-(θ : ℂ) * Complex.I) = e at h1 h2
  have h3 : ∀ x, F.gauge θ (F.a x) = e • F.a x := fun x => by rw [F.gauge_apply, he]
  rcases X with X | X
  · change F.gauge θ (star (F.a X.1.1 * F.a X.1.2) * (F.a X.2.1 * F.a X.2.2)) =
      star (F.a X.1.1 * F.a X.1.2) * (F.a X.2.1 * F.a X.2.2)
    simp only [star_mul, map_mul, h2, h3, smul_mul_assoc, mul_smul_comm, smul_smul]
    convert one_smul ℂ _ using 2
    linear_combination (conj e * e + 1) * h1
  · change F.gauge θ (star (F.a X.1) * F.a X.2) = star (F.a X.1) * F.a X.2
    simp only [map_mul, h2, h3, smul_mul_assoc, mul_smul_comm, smul_smul]
    convert one_smul ℂ _ using 2
    linear_combination h1

lemma gauge_gen (θ : ℝ) (J : Finset (PairModel.Index Slot)) :
    F.gauge θ ((F.planeLattice hη hlam hφ).gen J) = (F.planeLattice hη hlam hφ).gen J := by
  rw [LatticeSystem.gen, map_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  change F.gauge θ ((F.planeModel hη hlam hφ).family.sym _ X) =
    (F.planeModel hη hlam hφ).family.sym _ X
  have h1 : F.gauge θ ((F.planeModel hη hlam hφ).family.mono X) =
      (F.planeModel hη hlam hφ).family.mono X := F.gauge_mono hη hlam hφ θ X
  simp only [DensityFamily.sym, map_smul, map_add, map_star, h1]

lemma gauge_evolve {θ : ℝ} {K : 𝔅} (hK : F.gauge θ K = K) (t : ℝ) (A : 𝔅) :
    F.gauge θ (evolve K t A) = evolve K t (F.gauge θ A) := by
  have hc : Continuous (F.gauge θ) := (StarAlgEquiv.isometry (F.gauge θ)).continuous
  have h1 : ∀ s : ℝ, F.gauge θ (expI K s) = expI K s := fun s => by
    letI : NormedAlgebra ℚ 𝔅 := NormedAlgebra.restrictScalars ℚ ℝ 𝔅
    have h2 : F.gauge θ (NormedSpace.exp (s • (Complex.I • K))) =
        NormedSpace.exp (F.gauge θ (s • (Complex.I • K))) := NormedSpace.map_exp (F.gauge θ) hc _
    rw [expI, h2, ← Complex.coe_smul, map_smul, map_smul, hK]
  rw [evolve, map_mul, map_mul, h1, h1, evolve]

/-- The gauge action commutes with the dynamics. -/
lemma gauge_flow (θ t : ℝ) {A : 𝔅} (hA : A ∈ F.lllAlgebra η) :
    F.gauge θ ((F.planeLattice hη hlam hφ).flow t A) =
      (F.planeLattice hη hlam hφ).flow t (F.gauge θ A) := by
  have hq := F.lll_le_quasi hη hlam hφ
  have hc : Continuous (F.gauge θ) := (StarAlgEquiv.isometry (F.gauge θ)).continuous
  refine tendsto_nhds_unique ((hc.tendsto _).comp
    ((F.planeLattice hη hlam hφ).tendsto_flow (hq hA) t)) ?_
  refine ((F.planeLattice hη hlam hφ).tendsto_flow (hq (F.gauge_mem_lll hη θ A hA)) t).congr
    fun J => ?_
  rw [Function.comp_apply, F.gauge_evolve (F.gauge_gen hη hlam hφ θ J)]

/-! ## 4. The dynamics -/

/-- The dynamics `τ_t^{(μ)} = τ_t ∘ γ_{-μt}` on `A_LLL`. -/
noncomputable def dynamics (mu t : ℝ) : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η :=
  ((F.slotNumber hη hlam hφ).flowEquiv (F.lllAlgebra η) (F.lll_le_quasi hη hlam hφ)
    (fun s A hA => by
      rw [← F.gauge_eq hη hlam hφ s (F.lll_le_quasi hη hlam hφ hA)]
      exact F.gauge_mem_lll hη s A hA) (-(mu * t))).trans
  ((F.planeLattice hη hlam hφ).flowEquiv (F.lllAlgebra η) (F.lll_le_quasi hη hlam hφ)
    (F.flow_mem_lll hη hlam hφ) t)

lemma dynamics_apply (mu t : ℝ) (A : F.lllAlgebra η) :
    (F.dynamics hη hlam hφ mu t A : 𝔅) =
      (F.planeLattice hη hlam hφ).flow t (F.gauge (-(mu * t)) A) := by
  rw [F.gauge_eq hη hlam hφ _ (F.lll_le_quasi hη hlam hφ A.2)]
  rfl

/-- Localization for the number system and for the dynamics is the same notion. -/
lemma locBd_number {p : ℂ} {D : ℕ} {C : ℝ} {A : 𝔅}
    (h : (F.planeLattice hη hlam hφ).LocBd p D C A) : (F.slotNumber hη hlam hφ).LocBd p D C A :=
  ⟨h.pos, h.norm_le, h.far_le⟩

lemma locBd_of_number {p : ℂ} {D : ℕ} {C : ℝ} {A : 𝔅}
    (h : (F.slotNumber hη hlam hφ).LocBd p D C A) : (F.planeLattice hη hlam hφ).LocBd p D C A :=
  ⟨h.pos, h.norm_le, h.far_le⟩

/-- **Theorem 3.1 (1):** the derivation `δ_{λ,φ}^{(μ)}` generates a dynamics of `A_LLL`, for all
`|λ| ≤ 1`, every disorder potential `φ` and every `μ`. -/
theorem isDynamics (mu : ℝ) : F.IsDynamics η lam φ mu (F.dynamics hη hlam hφ mu) := by
  set Λ := F.planeLattice hη hlam hφ with hΛ
  set Ν := F.slotNumber hη hlam hφ with hN
  have hq := F.lll_le_quasi hη hlam hφ
  have hg : ∀ θ : ℝ, ∀ A ∈ F.lllAlgebra η, F.gauge θ A = Ν.flow θ A := fun θ A hA =>
    F.gauge_eq hη hlam hφ θ (hq hA)
  have hgmem := F.gauge_mem_lll hη
  have hgadd : ∀ s t : ℝ, ∀ A ∈ F.lllAlgebra η, F.gauge (s + t) A = F.gauge s (F.gauge t A) :=
    fun s t A hA => by
      rw [hg _ _ hA, hg _ _ (hgmem t A hA), hg _ _ hA]
      exact Ν.flow_time_add (hq hA) s t
  have hg0 : ∀ A ∈ F.lllAlgebra η, F.gauge 0 A = A := fun A hA => by
    rw [hg _ _ hA]
    exact Ν.flow_zero (hq hA)
  have hgcont : ∀ A ∈ F.lllAlgebra η, Continuous fun θ => F.gauge θ A := fun A hA => by
    simp only [hg _ _ hA]
    exact Ν.continuous_flow (hq hA)
  have happ := F.dynamics_apply hη hlam hφ mu
  have hrapid := fun A => F.isRapid_iff hη hlam hφ (A := A)
  -- the derivative of the gauge action
  have hgd : ∀ A, F.IsRapid η A → HasDerivAt (fun θ => F.gauge θ A) (Ν.der A) 0 := fun A hA => by
    obtain ⟨hA1, hA2⟩ := (hrapid A).mp hA
    obtain ⟨C, hC⟩ := hA2 4
    have h1 := (F.locBd_number hη hlam hφ hC).hasDerivAt_flow' 0
    rw [Ν.flow_zero (hq hA1)] at h1
    simp only [hg _ _ hA1]
    exact h1
  refine ⟨fun A => ?_, fun s t A => ?_, fun A => ?_, fun t A hA => ?_, ?_, fun A hA => ?_,
    fun A hA => (hgd A hA).differentiableAt, fun A hA => ?_⟩
  · refine Subtype.ext ?_
    rw [happ, mul_zero, neg_zero, hg0 _ A.2, Λ.flow_zero (hq A.2)]
  · refine Subtype.ext ?_
    have h1 : -(mu * (s + t)) = -(mu * s) + -(mu * t) := by ring
    have h2 := hgmem (-(mu * t)) A A.2
    rw [happ, happ, happ, h1, hgadd _ _ _ A.2, F.gauge_flow hη hlam hφ _ _ h2,
      ← Λ.flow_time_add (hq (hgmem _ _ h2))]
  · refine continuous_induced_rng.mpr ?_
    have h1 : (Subtype.val ∘ fun t => F.dynamics hη hlam hφ mu t A) =
        fun t => Λ.flow t (F.gauge (-(mu * t)) A) := funext fun t => happ t A
    rw [h1]
    exact Λ.continuous_flow_comp (fun t => hq (hgmem _ _ A.2))
      ((hgcont A A.2).comp (by fun_prop))
  · refine (hrapid _).mpr ⟨SetLike.coe_mem _, fun D => ?_⟩
    obtain ⟨C, hC⟩ := ((hrapid _).mp hA).2 (D + 1)
    obtain ⟨N, hN'⟩ := exists_nat_ge (max (max |t| |-(mu * t)|) 1)
    have hN1 : 1 ≤ N := by exact_mod_cast (le_max_right _ (1 : ℝ)).trans hN'
    have h1 := (F.locBd_number hη hlam hφ hC).flow (by omega) hN1
      (((le_max_right _ _).trans (le_max_left _ _)).trans hN')
    have h2 := (F.locBd_of_number hη hlam hφ h1).flow (by omega) hN1
      (((le_max_left _ _).trans (le_max_left _ _)).trans hN')
    rw [happ, hg _ _ A.2]
    refine ⟨_, h2.pos, h2.norm_le, fun r hr => (h2.far_le r hr).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ h2.pos.le
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (Nat.le_succ D))
  · refine Metric.dense_iff.mpr fun A ε hε => ?_
    obtain ⟨B, hB, hAB⟩ := F.exists_rapid_near hη A.2 hε
    refine ⟨⟨B, hB.1⟩, ?_, hB⟩
    rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, dist_eq_norm]
    exact hAB
  · obtain ⟨C, hC⟩ := ((hrapid _).mp hA).2 4
    have h1 := DensityFamily.integrable_comm_dens (F := (F.planeModel hη hlam hφ).family) hC
    simpa only [F.planeLattice_dens hη hlam hφ] using h1
  · obtain ⟨C, hC⟩ := ((hrapid _).mp hA).2 4
    have h1 : HasDerivAt (fun t : ℝ => F.gauge (-(mu * t)) (A : 𝔅)) (-mu • Ν.der A) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => -(mu * t)) (-mu) 0 := by
        simpa only [neg_mul, mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-mu)
      have h3 : HasDerivAt (fun θ => F.gauge θ (A : 𝔅)) (Ν.der A) (-(mu * 0)) := by
        rw [mul_zero, neg_zero]
        exact hgd A hA
      exact h3.scomp 0 h2
    have h2 : HasDerivAt (fun t => Λ.flow t (F.gauge (-(mu * 0)) (A : 𝔅))) (Λ.der A) 0 := by
      rw [mul_zero, neg_zero, hg0 _ A.2]
      have h3 := hC.hasDerivAt_flow' 0
      rwa [Λ.flow_zero (hq A.2)] at h3
    have h3 := Λ.hasDerivAt_flow_comp (g := fun t : ℝ => F.gauge (-(mu * t)) (A : 𝔅))
      (fun t => hq (hgmem _ _ A.2)) h1 h2
    have h4 : (fun t => (F.dynamics hη hlam hφ mu t A : 𝔅)) =
        fun t => Λ.flow t (F.gauge (-(mu * t)) (A : 𝔅)) := funext fun t => happ t A
    rw [h4]
    refine h3.congr_deriv ?_
    have h5 : Λ.der A = F.derivation η lam φ A := by
      have h6 := DensityFamily.der_eq_integral (F := (F.planeModel hη hlam hφ).family) hC
      simp only [F.planeLattice_dens hη hlam hφ] at h6
      exact h6
    rw [grandDerivation, numberDerivation, (hgd A hA).deriv, h5, smul_smul, neg_smul,
      ← sub_eq_add_neg]
    congr 1
    have h6 : (mu : ℂ) * Complex.I * -Complex.I = (mu : ℂ) := by
      linear_combination -(mu : ℂ) * Complex.I_mul_I
    rw [h6, Complex.coe_smul]

end SlotFermions

end LaughlinFQHE.Plane
