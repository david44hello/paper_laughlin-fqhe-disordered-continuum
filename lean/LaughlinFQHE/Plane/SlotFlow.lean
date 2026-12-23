/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FlowEquiv
public import LaughlinFQHE.Plane.CutoffExists
public import LaughlinFQHE.Plane.FieldHom
public import LaughlinFQHE.Plane.FlowPlane

/-!
# Limit flows on all observables of the slots, and compressions to `A_LLL`

The spectral flow of the disordered plane comes from a map `αs` of all observables of the slots. A limit flow whose
approximating unitaries lie in `A_LLL` commutes with the compression to `A_LLL`, and with the gauge action if the
unitaries are neutral.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- The quasi-local algebra of the slots is the closed algebra of all slots. -/
lemma roof_quasi : (F.roof hη).quasi = F.allSlots := by
  refine le_antisymm ?_ ?_
  · refine StarSubalgebra.topologicalClosure_minimal ?_ (StarSubalgebra.isClosed_topologicalClosure _)
    rintro A ⟨X, hA⟩
    refine StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_mono ?_) hA
    rintro B ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · refine StarSubalgebra.topologicalClosure_minimal ?_ (F.roof hη).quasi_closed
    refine StarAlgebra.adjoin_le ?_
    rintro B ⟨x, rfl⟩
    exact (F.roof hη).mem_quasi_of_mem_loc (X := {x}) (mode_mem (a := F.a) (Finset.mem_singleton_self x))

/-- The gauge action keeps the algebra of the slots, and neutral elements form a closed set. -/
lemma isNeutral_of_tendsto {f : ℕ → 𝔅} {A : 𝔅} (h : Tendsto f atTop (𝓝 A))
    (hf : ∀ᶠ q in atTop, F.IsNeutral (f q)) : F.IsNeutral A := fun θ => by
  refine tendsto_nhds_unique (((F.gaugeCLM θ).continuous.tendsto A).comp h) (h.congr' (hf.mono fun q hq => ?_))
  exact (hq θ).symm

section Abstract

variable {ι I : Type*} [DecidableEq ι] {Λ : LatticeSystem ι I 𝔅} {S V : TimeSystem Λ} {W : ℝ → ℝ}
  {w : ℕ → ℝ → 𝔅} {α : ℝ → 𝔅 → 𝔅} {s : ℝ}

/-- A limit flow of neutral unitaries keeps neutral observables. -/
lemma neutral_limitFlow (h : IsLimitFlow S V W w α) (hs : |s| ≤ 1)
    (hw : ∀ᶠ q in atTop, F.IsNeutral (w q s)) {A : 𝔅} (hA : A ∈ Λ.quasi) (hn : F.IsNeutral A) :
    F.IsNeutral (α s A) :=
  F.isNeutral_of_tendsto (h.tendsto s hs A hA) (hw.mono fun q hq θ => by
    rw [map_mul, map_mul, map_star, hq θ, hn θ])

/-- **A limit flow of unitaries in `A_LLL` commutes with the compression to `A_LLL`.** -/
theorem compression_limitFlow (h : IsLimitFlow S V W w α) (hs : |s| ≤ 1)
    (hw : ∀ q, w q s ∈ F.lllAlgebra η) (hlll : F.lllAlgebra η ≤ Λ.quasi)
    {β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η} (hβ : ∀ A : F.lllAlgebra η, (β A : 𝔅) = α s A) {A : 𝔅}
    (hA : A ∈ Λ.quasi) {O : F.lllAlgebra η} (hO : F.IsCompression η (StarAlgHom.id ℂ _) A O) :
    F.IsCompression η (StarAlgHom.id ℂ _) (α s A) (β O) := by
  intro X Y
  have hc : ∀ {f : ℕ → 𝔅} {L : 𝔅}, Tendsto f atTop (𝓝 L) →
      Tendsto (fun q => F.vac (star (X : 𝔅) * f q * Y)) atTop (𝓝 (F.vac (star (X : 𝔅) * L * Y))) :=
    fun hf => (F.vac.continuous.tendsto _).comp ((hf.const_mul _).mul_const _)
  have h1 := hc (h.tendsto s hs A hA)
  have h2 := hc (h.tendsto s hs O (hlll O.2))
  rw [← hβ O] at h2
  refine tendsto_nhds_unique h2 (h1.congr fun q => ?_)
  have h3 := hO (star ⟨w q s, hw q⟩ * X) (star ⟨w q s, hw q⟩ * Y)
  simp only [StarAlgHom.coe_id, id_eq, MulMemClass.coe_mul, StarMemClass.coe_star, star_mul,
    star_star] at h3 ⊢
  simp only [mul_assoc] at h3 ⊢
  exact h3.symm

end Abstract

/-- **The spectral flow on all observables of the slots.** Every automorphism of `A_LLL` that is the limit of the
flows of the spheres is the restriction of the map `αs lam`, which commutes with compressions and keeps neutral
observables. -/
theorem exists_slotFlow {Δ : ℝ} {Fil W : ℝ → ℝ} (hW : IsFilter Δ Fil W) {φ : ℂ → ℝ}
    (hφ : Sphere.IsDisorder φ) : ∃ (w : ℕ → ℝ → 𝔅) (αs : ℝ → 𝔅 → 𝔅),
      IsLimitFlow (F.planeCoeffs hη hφ).sys (F.planeCoeffs hη hφ).pot W w αs ∧
      (∀ q s, w q s ∈ F.lllAlgebra η) ∧ (∀ s, ∀ᶠ q in atTop, F.IsNeutral (w q s)) ∧
      (∀ s, |s| ≤ 1 → ∃ β : F.lllAlgebra η ≃⋆ₐ[ℂ] F.lllAlgebra η, ∀ A : F.lllAlgebra η,
        (β A : 𝔅) = αs s A) ∧
      ∀ lam, |lam| ≤ 1 → ∀ α, F.IsFlowLimit η W lam φ α → ∀ A : F.lllAlgebra η, (α A : 𝔅) = αs lam A := by
  have hm : HasMoments W := hW.moments
  choose ρ hρ hρm using fun q => F.exists_embedding hη q
  choose U hU hU' using fun q => exists_sphereFlow q (φ := φ) hW
  have happ := F.approximant hη hφ hρ
  set H : ℕ → ℝ → 𝔅 := fun q s => ρ q (Sphere.perturbed q s φ) with hH
  set P : ℕ → ℝ → 𝔅 := fun q _ => ρ q (Sphere.secondQuant q (Sphere.toeplitz q φ)) with hP
  have hfilt : ∀ q, Approximant.filt H P W q = fun s => ρ q (quasiGen q φ W s) := fun q =>
    funext fun s => (embedding_quasiGen (ρ q) φ hW s).symm
  have hflow := fun q => embedding_flow (ρ q) hW (hU q)
  have hG : ∀ q, Continuous (Approximant.filt H P W q) := fun q => by
    rw [hfilt]
    exact (hflow q).1
  have hGs : ∀ q s, IsSelfAdjoint (Approximant.filt H P W q s) := fun q s => by
    rw [hfilt]
    exact (hflow q).2.1 s
  set w : ℕ → ℝ → 𝔅 := fun q s => star (ρ q (U q s)) with hwdef
  have hw : ∀ q, IsPropagator (Approximant.filt H P W q) (w q) := fun q => by
    rw [hfilt]
    exact (hflow q).2.2
  have hwm : ∀ q s, w q s ∈ F.lllAlgebra η := fun q s => star_mem (hρm q _)
  have hlll : F.lllAlgebra η ≤ (F.roof hη).quasi := by
    rw [roof_quasi]
    exact F.lllAlgebra_le_allSlots hη
  obtain ⟨αs, h1, h2⟩ := happ.exists_limitFlow hm (F.planeCoeffs hη hφ).sys_isLip
    (F.planeCoeffs hη hφ).pot_isLip hG hGs hw
  refine ⟨w, αs, h1, hwm, fun s => (eventually_ge_atTop 1).mono fun q hq θ => ?_,
    fun s hs => h2 _ (isClosed_lllAlgebra F η) hlll s hs fun q => hwm q s, fun lam hlam α hα A => ?_⟩
  · exact F.gauge_propagator θ (hGs q) (hw q) (fun s => F.gauge_filt θ hm
      (happ.H_selfAdjoint q s) (F.gauge_perturbed hη θ hq (hρ q) hφ s) (by
        rw [hP]
        simp only
        rw [perturbed_one_sub_zero, map_sub, map_sub, F.gauge_perturbed hη θ hq (hρ q) hφ,
          F.gauge_perturbed hη θ hq (hρ q) hφ])) s
  · obtain ⟨U', ρ', hU'', hρ', hlim⟩ := hα.flow_limit
    have hflux : Tendsto Sphere.laughlinFlux atTop atTop :=
      tendsto_atTop_mono (fun N => by unfold Sphere.laughlinFlux; omega) (tendsto_sub_atTop_nat 1)
    have h3 := (h1.tendsto lam hlam A (hlll A.2)).comp hflux
    refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr (hlim A)) (h3.congr fun N => ?_)
    have e1 : U' N = U (Sphere.laughlinFlux N) := sphereFlow_unique hW (hU'' N) (hU _)
    have e2 : ρ' N = ρ (Sphere.laughlinFlux N) := F.embedding_unique (hρ' N) (hρ _)
    simp only [Function.comp_apply, hwdef, star_star, e1, e2]

end SlotFermions

end LaughlinFQHE.Plane
