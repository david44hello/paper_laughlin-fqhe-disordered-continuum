/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-! # An invariant dense subspace of the domain is a core (Nelson) -/

@[expose] public section

namespace LaughlinFQHE.Abstract

open Filter Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

/-- Each fixed-time action is a continuous real-linear operator. -/
private noncomputable def coreOrbitOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (time : ℝ) : E →L[ℝ] E :=
  ((τ time).restrictScalars ℝ).mkContinuous 1 (by
    intro value
    change ‖τ time value‖ ≤ 1 * ‖value‖
    rw [hiso time value, one_mul])

/-- Uniqueness of derivatives forces the generator to vanish at zero. -/
private lemma coreGenerator_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : ℝ → E →ₗ[ℂ] E) (D : Submodule ℂ E) (δ : E → E)
    (hδ : ∀ value ∈ D, HasDerivAt (fun time => τ time value) (δ value) 0) :
    δ 0 = 0 := by
  apply (hδ 0 D.zero_mem).unique
  simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : E)

/-- Uniqueness of derivatives makes the generator additive on its given domain. -/
private lemma coreGenerator_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : ℝ → E →ₗ[ℂ] E) (D : Submodule ℂ E) (δ : E → E)
    (hδ : ∀ value ∈ D, HasDerivAt (fun time => τ time value) (δ value) 0)
    (left right : E) (hleft : left ∈ D) (hright : right ∈ D) :
    δ (left + right) = δ left + δ right := by
  apply (hδ (left + right) (D.add_mem hleft hright)).unique
  convert (hδ left hleft).add (hδ right hright) using 1
  funext time
  exact (τ time).map_add left right

/-- Uniqueness of derivatives makes the generator real-homogeneous on its domain. -/
private lemma coreGenerator_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : ℝ → E →ₗ[ℂ] E) (D : Submodule ℂ E) (δ : E → E)
    (hδ : ∀ value ∈ D, HasDerivAt (fun time => τ time value) (δ value) 0)
    (scalar : ℝ) (value : E) (hvalue : value ∈ D) :
    δ (scalar • value) = scalar • δ value := by
  have hmember : scalar • value ∈ D :=
    (D.restrictScalars ℝ).smul_mem scalar hvalue
  apply (hδ (scalar • value) hmember).unique
  convert (hδ value hvalue).const_smul scalar using 1
  funext time
  exact ((τ time).restrictScalars ℝ).map_smul scalar value

/-- Differentiability at zero transports to every point of an orbit. -/
private lemma coreOrbit_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (hadd : ∀ first second value, τ (first + second) value = τ first (τ second value))
    {value tangent : E}
    (hvalue : HasDerivAt (fun time => τ time value) tangent 0) (time : ℝ) :
    HasDerivAt (fun shift => τ shift value) (τ time tangent) time := by
  have hbase :
      HasDerivAt (fun shift : ℝ => τ shift value) tangent (time - time) := by
    simpa only [sub_self] using hvalue
  have hshift :
      HasDerivAt (fun shift : ℝ => τ (shift - time) value) tangent time := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      hbase.scomp (h := fun shift : ℝ => shift - time) time
        ((hasDerivAt_id time).sub_const time)
  have hcomposed :
      HasDerivAt (fun shift : ℝ => τ time (τ (shift - time) value))
        (τ time tangent) time :=
    (coreOrbitOperator τ hiso time).hasFDerivAt.comp_hasDerivAt time hshift
  have hfunctions :
      (fun shift : ℝ => τ time (τ (shift - time) value)) =
        (fun shift : ℝ => τ shift value) := by
    funext shift
    rw [← hadd time (shift - time) value]
    rw [show time + (shift - time) = shift by ring]
  rw [hfunctions] at hcomposed
  exact hcomposed

/-- The generator commutes with the action on the invariant domain. -/
private lemma coreGenerator_commute
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (hadd : ∀ first second value, τ (first + second) value = τ first (τ second value))
    (D : Submodule ℂ E)
    (hinv : ∀ time, ∀ value ∈ D, τ time value ∈ D)
    (δ : E → E)
    (hδ : ∀ value ∈ D, HasDerivAt (fun time => τ time value) (δ value) 0)
    (time : ℝ) (value : E) (hvalue : value ∈ D) :
    δ (τ time value) = τ time (δ value) := by
  have htransport :
      HasDerivAt (fun shift : ℝ => τ time (τ shift value))
        (τ time (δ value)) 0 :=
    (coreOrbitOperator τ hiso time).hasFDerivAt.comp_hasDerivAt 0 (hδ value hvalue)
  have hfunctions :
      (fun shift : ℝ => τ time (τ shift value)) =
        (fun shift : ℝ => τ shift (τ time value)) := by
    funext shift
    rw [← hadd time shift value, ← hadd shift time value, add_comm time shift]
  rw [hfunctions] at htransport
  exact (hδ (τ time value) (hinv time value hvalue)).unique htransport

/-- The restricted generator graph is a real submodule of the product space. -/
private def coreGeneratorGraph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : ℝ → E →ₗ[ℂ] E) (D : Submodule ℂ E) (δ : E → E)
    (hδ : ∀ value ∈ D, HasDerivAt (fun time => τ time value) (δ value) 0) :
    Submodule ℝ (E × E) where
  carrier := {pair | pair.1 ∈ D ∧ δ pair.1 = pair.2}
  zero_mem' := ⟨D.zero_mem, coreGenerator_zero τ D δ hδ⟩
  add_mem' := by
    intro left right hleft hright
    refine ⟨D.add_mem hleft.1 hright.1, ?_⟩
    change δ (left.1 + right.1) = left.2 + right.2
    rw [coreGenerator_add τ D δ hδ left.1 right.1 hleft.1 hright.1,
      hleft.2, hright.2]
  smul_mem' := by
    intro scalar pair hpair
    refine ⟨(D.restrictScalars ℝ).smul_mem scalar hpair.1, ?_⟩
    change δ (scalar • pair.1) = scalar • pair.2
    rw [coreGenerator_smul τ D δ hδ scalar pair.1 hpair.1, hpair.2]

/-- Applying the action to both coordinates preserves the restricted generator graph. -/
private lemma coreGeneratorGraph_orbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (hadd : ∀ first second value, τ (first + second) value = τ first (τ second value))
    (D : Submodule ℂ E)
    (hinv : ∀ time, ∀ value ∈ D, τ time value ∈ D)
    (δ : E → E)
    (hδ : ∀ value ∈ D, HasDerivAt (fun time => τ time value) (δ value) 0)
    (time : ℝ) (pair : E × E)
    (hpair : pair ∈ coreGeneratorGraph τ D δ hδ) :
    (τ time pair.1, τ time pair.2) ∈ coreGeneratorGraph τ D δ hδ := by
  change pair.1 ∈ D ∧ δ pair.1 = pair.2 at hpair
  change τ time pair.1 ∈ D ∧ δ (τ time pair.1) = τ time pair.2
  refine ⟨hinv time pair.1 hpair.1, ?_⟩
  rw [coreGenerator_commute τ hiso hadd D hinv δ hδ time pair.1 hpair.1,
    hpair.2]

/-- Integrating the derivative of a domain orbit gives its endpoint difference. -/
private lemma coreOrbit_integral_generator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (h0 : ∀ value, τ 0 value = value)
    (hadd : ∀ first second value, τ (first + second) value = τ first (τ second value))
    (hcont : ∀ value, Continuous fun time => τ time value)
    (D : Submodule ℂ E) (δ : E → E)
    (hδ : ∀ value ∈ D, HasDerivAt (fun time => τ time value) (δ value) 0)
    (value : E) (hvalue : value ∈ D) (time : ℝ) :
    (∫ shift in (0 : ℝ)..time, τ shift (δ value)) = τ time value - value := by
  have hfundamental :
      (∫ shift in (0 : ℝ)..time, τ shift (δ value)) =
        τ time value - τ 0 value :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun shift _ => coreOrbit_hasDerivAt τ hiso hadd (hδ value hvalue) shift)
      ((hcont (δ value)).intervalIntegrable 0 time)
  simpa only [h0] using hfundamental

/-- Integrated orbits satisfy a uniform bound on their difference. -/
private lemma coreOrbitIntegral_norm_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (hcont : ∀ value, Continuous fun time => τ time value)
    (time : ℝ) (left right : E) :
    ‖(∫ shift in (0 : ℝ)..time, τ shift left) -
        (∫ shift in (0 : ℝ)..time, τ shift right)‖ ≤
      ‖left - right‖ * |time| := by
  rw [← intervalIntegral.integral_sub
    ((hcont left).intervalIntegrable 0 time)
    ((hcont right).intervalIntegrable 0 time)]
  have hbound :
      ‖∫ shift in (0 : ℝ)..time, τ shift left - τ shift right‖ ≤
        ‖left - right‖ * |time - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (by
      intro shift _
      calc
        ‖τ shift left - τ shift right‖ = ‖left - right‖ := by
          rw [← (τ shift).map_sub, hiso]
        _ ≤ ‖left - right‖ := le_rfl)
  simpa only [sub_zero] using hbound

/-- Integration of an orbit over a fixed interval depends continuously on its initial value. -/
private lemma coreOrbitIntegral_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (hcont : ∀ value, Continuous fun time => τ time value)
    (time : ℝ) :
    Continuous (fun value : E => ∫ shift in (0 : ℝ)..time, τ shift value) := by
  have hlipschitz :
      LipschitzWith (⟨|time|, abs_nonneg time⟩ : NNReal)
        (fun value : E => ∫ shift in (0 : ℝ)..time, τ shift value) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro left right
    change ‖(∫ shift in (0 : ℝ)..time, τ shift left) -
        (∫ shift in (0 : ℝ)..time, τ shift right)‖ ≤
      |time| * ‖left - right‖
    calc
      _ ≤ ‖left - right‖ * |time| :=
        coreOrbitIntegral_norm_sub_le τ hiso hcont time left right
      _ = |time| * ‖left - right‖ := mul_comm _ _
  exact hlipschitz.continuous

/-- The integrated orbit and endpoint difference form a continuous function of the initial value. -/
private lemma coreIntegratedPair_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (hcont : ∀ value, Continuous fun time => τ time value)
    (time : ℝ) :
    Continuous (fun value : E =>
      ((∫ shift in (0 : ℝ)..time, τ shift value), τ time value - value)) := by
  exact (coreOrbitIntegral_continuous τ hiso hcont time).prodMk
    ((coreOrbitOperator τ hiso time).continuous.sub continuous_id)

/-- Membership of integrated pairs in a closed submodule extends from a dense domain. -/
private lemma coreIntegratedPair_mem_of_dense
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (hcont : ∀ value, Continuous fun time => τ time value)
    (D : Submodule ℂ E) (hD : Dense (D : Set E))
    (closedGraph : Submodule ℝ (E × E))
    (hclosed : IsClosed (closedGraph : Set (E × E)))
    (time : ℝ)
    (hdomain : ∀ domainValue ∈ D,
      ((∫ shift in (0 : ℝ)..time, τ shift domainValue),
        τ time domainValue - domainValue) ∈ closedGraph)
    (value : E) :
    ((∫ shift in (0 : ℝ)..time, τ shift value),
      τ time value - value) ∈ closedGraph := by
  let curve : E → E × E := fun initial =>
    ((∫ shift in (0 : ℝ)..time, τ shift initial), τ time initial - initial)
  have hcurve : Continuous curve :=
    coreIntegratedPair_continuous τ hiso hcont time
  have hpreimage :
      IsClosed (curve ⁻¹' (closedGraph : Set (E × E))) :=
    hclosed.preimage hcurve
  have hsubset :
      (D : Set E) ⊆ curve ⁻¹' (closedGraph : Set (E × E)) := by
    intro domainValue hmember
    exact hdomain domainValue hmember
  exact closure_minimal hsubset hpreimage (hD value)

/-- At zero, the integrated pair has derivative equal to the original generator pair. -/
private lemma coreIntegratedPair_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (τ : ℝ → E →ₗ[ℂ] E)
    (h0 : ∀ value, τ 0 value = value)
    (hcont : ∀ value, Continuous fun time => τ time value)
    {value tangent : E}
    (hvalue : HasDerivAt (fun time => τ time value) tangent 0) :
    HasDerivAt
      (fun time : ℝ =>
        ((∫ shift in (0 : ℝ)..time, τ shift value), τ time value - value))
      (value, tangent) 0 := by
  have hintegral :
      HasDerivAt
        (fun time : ℝ => ∫ shift in (0 : ℝ)..time, τ shift value) value 0 := by
    simpa only [h0 value] using
      ((hcont value).integral_hasStrictDerivAt 0 0).hasDerivAt
  exact hintegral.prodMk (hvalue.sub_const value)

/-- Integration of a continuous pair is integration in each coordinate. -/
private lemma coreIntervalIntegral_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (left right : ℝ → E) (hleft : Continuous left) (hright : Continuous right)
    (time : ℝ) :
    (∫ shift in (0 : ℝ)..time, (left shift, right shift)) =
      ((∫ shift in (0 : ℝ)..time, left shift),
        (∫ shift in (0 : ℝ)..time, right shift)) := by
  have hleftInt : IntervalIntegrable left volume 0 time :=
    hleft.intervalIntegrable 0 time
  have hrightInt : IntervalIntegrable right volume 0 time :=
    hright.intervalIntegrable 0 time
  change
    (∫ shift in Set.Ioc (0 : ℝ) time, (left shift, right shift)) -
      (∫ shift in Set.Ioc time (0 : ℝ), (left shift, right shift)) = _
  rw [integral_pair hleftInt.1 hrightInt.1,
    integral_pair hleftInt.2 hrightInt.2]
  rfl

/-- Integrating a continuous curve in a closed real submodule stays in that submodule. -/
private lemma coreIntervalIntegral_mem_closedSubmodule
    {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    [CompleteSpace Space]
    (closedSpace : Submodule ℝ Space)
    (hclosed : IsClosed (closedSpace : Set Space))
    (curve : ℝ → Space) (hcurve : Continuous curve)
    (hmem : ∀ shift, curve shift ∈ closedSpace) (time : ℝ) :
    (∫ shift in (0 : ℝ)..time, curve shift) ∈ closedSpace := by
  letI : CompleteSpace closedSpace := hclosed.isComplete.completeSpace_coe
  let lifted : ℝ → closedSpace := fun shift => ⟨curve shift, hmem shift⟩
  have hlifted : Continuous lifted := hcurve.subtype_mk hmem
  have hintegrable : IntervalIntegrable lifted volume 0 time :=
    hlifted.intervalIntegrable 0 time
  have hmap (measure : Measure ℝ) (hint : Integrable lifted measure) :
      (∫ shift, curve shift ∂measure) ∈ closedSpace := by
    have heq := closedSpace.subtypeL.integral_comp_comm hint
    change (∫ shift, curve shift ∂measure) =
      ((∫ shift, lifted shift ∂measure : closedSpace) : Space) at heq
    rw [heq]
    exact (∫ shift, lifted shift ∂measure).property
  change
    (∫ shift in Set.Ioc (0 : ℝ) time, curve shift) -
      (∫ shift in Set.Ioc time (0 : ℝ), curve shift) ∈ closedSpace
  exact closedSpace.sub_mem
    (hmap _ hintegrable.1) (hmap _ hintegrable.2)

/-- A derivative of a curve in a closed real submodule belongs to that submodule. -/
private lemma coreDerivative_mem_closedSubmodule
    {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (closedSpace : Submodule ℝ Space)
    (hclosed : IsClosed (closedSpace : Set Space))
    (curve : ℝ → Space) (hmem : ∀ shift, curve shift ∈ closedSpace)
    {tangent : Space} (hderivative : HasDerivAt curve tangent 0) :
    tangent ∈ closedSpace := by
  have hslopes : ∀ shift : ℝ, slope curve 0 shift ∈ closedSpace := by
    intro shift
    change (shift - 0)⁻¹ • (curve shift - curve 0) ∈ closedSpace
    exact closedSpace.smul_mem _
      (closedSpace.sub_mem (hmem shift) (hmem 0))
  exact hclosed.mem_of_tendsto hderivative.tendsto_slope
    (Filter.Eventually.of_forall hslopes)

/-- Integrated domain orbits give integrated pairs in the restricted graph closure. -/
private lemma coreIntegratedPair_mem_graphClosure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (h0 : ∀ value, τ 0 value = value)
    (hadd : ∀ first second value, τ (first + second) value = τ first (τ second value))
    (hcont : ∀ value, Continuous fun time => τ time value)
    (D : Submodule ℂ E) (hinv : ∀ time, ∀ value ∈ D, τ time value ∈ D)
    (δ : E → E)
    (hδ : ∀ value ∈ D, HasDerivAt (fun time => τ time value) (δ value) 0)
    (time : ℝ) (value : E) (hvalue : value ∈ D) :
    ((∫ shift in (0 : ℝ)..time, τ shift value), τ time value - value) ∈
      closure (coreGeneratorGraph τ D δ hδ : Set (E × E)) := by
  let closedGraph : Submodule ℝ (E × E) :=
    (coreGeneratorGraph τ D δ hδ).topologicalClosure
  have hcurve :
      Continuous (fun shift : ℝ => (τ shift value, τ shift (δ value))) :=
    (hcont value).prodMk (hcont (δ value))
  have hmember (shift : ℝ) :
      (τ shift value, τ shift (δ value)) ∈ closedGraph := by
    apply (coreGeneratorGraph τ D δ hδ).le_topologicalClosure
    exact coreGeneratorGraph_orbit τ hiso hadd D hinv δ hδ shift
      (value, δ value) ⟨hvalue, rfl⟩
  have hintegrated :=
    coreIntervalIntegral_mem_closedSubmodule closedGraph
      (coreGeneratorGraph τ D δ hδ).isClosed_topologicalClosure
      (fun shift : ℝ => (τ shift value, τ shift (δ value)))
      hcurve hmember time
  rw [coreIntervalIntegral_pair (fun shift => τ shift value)
      (fun shift => τ shift (δ value)) (hcont value) (hcont (δ value)) time,
    coreOrbit_integral_generator τ hiso h0 hadd hcont D δ hδ value hvalue time]
    at hintegrated
  exact hintegrated

/-- The remaining analytic step places every generator pair in the graph closure. -/
private lemma coreGenerator_mem_closure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ time value, ‖τ time value‖ = ‖value‖)
    (h0 : ∀ value, τ 0 value = value)
    (hadd : ∀ first second value, τ (first + second) value = τ first (τ second value))
    (hcont : ∀ value, Continuous fun time => τ time value)
    (D : Submodule ℂ E) (hD : Dense (D : Set E))
    (hinv : ∀ time, ∀ value ∈ D, τ time value ∈ D)
    (δ : E → E)
    (hδ : ∀ value ∈ D, HasDerivAt (fun time => τ time value) (δ value) 0)
    {value tangent : E}
    (hvalue : HasDerivAt (fun time => τ time value) tangent 0) :
    (value, tangent) ∈ closure (coreGeneratorGraph τ D δ hδ : Set (E × E)) := by
  let closedGraph : Submodule ℝ (E × E) :=
    (coreGeneratorGraph τ D δ hδ).topologicalClosure
  have hclosed : IsClosed (closedGraph : Set (E × E)) :=
    (coreGeneratorGraph τ D δ hδ).isClosed_topologicalClosure
  have hmembers :
      ∀ time : ℝ,
        ((∫ shift in (0 : ℝ)..time, τ shift value),
          τ time value - value) ∈ closedGraph := by
    intro time
    exact coreIntegratedPair_mem_of_dense τ hiso hcont D hD closedGraph hclosed time
      (fun domainValue hmember =>
        coreIntegratedPair_mem_graphClosure τ hiso h0 hadd hcont D hinv δ hδ
          time domainValue hmember) value
  change (value, tangent) ∈ closedGraph
  exact coreDerivative_mem_closedSubmodule closedGraph hclosed
    (fun time : ℝ =>
      ((∫ shift in (0 : ℝ)..time, τ shift value), τ time value - value))
    hmembers (coreIntegratedPair_hasDerivAt τ h0 hcont hvalue)

/-- Let `τ` be a strongly continuous one-parameter group of linear isometries of a Banach space and
`D` a dense subspace, invariant under `τ`, on which `τ` is differentiable at `0` with derivative
`δ`. Then `D` is a core of the generator: whenever `t ↦ τ_t a` is differentiable at `0` with
derivative `b`, there are `d_n ∈ D` with `d_n → a` and `δ d_n → b`. -/
theorem invariant_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (τ : ℝ → E →ₗ[ℂ] E) (hiso : ∀ t a, ‖τ t a‖ = ‖a‖) (h0 : ∀ a, τ 0 a = a)
    (hadd : ∀ s t a, τ (s + t) a = τ s (τ t a)) (hcont : ∀ a, Continuous fun t => τ t a)
    (D : Submodule ℂ E) (hD : Dense (D : Set E)) (hinv : ∀ t, ∀ d ∈ D, τ t d ∈ D)
    (δ : E → E) (hδ : ∀ d ∈ D, HasDerivAt (fun t => τ t d) (δ d) 0) {a b : E}
    (hab : HasDerivAt (fun t => τ t a) b 0) :
    ∃ d : ℕ → E, (∀ n, d n ∈ D) ∧ Tendsto d atTop (𝓝 a) ∧ Tendsto (fun n => δ (d n)) atTop (𝓝 b) := by
  have hgraph :
      (a, b) ∈ closure (coreGeneratorGraph τ D δ hδ : Set (E × E)) :=
    coreGenerator_mem_closure τ hiso h0 hadd hcont D hD hinv δ hδ hab
  obtain ⟨sequence, hsequence, hlimit⟩ := mem_closure_iff_seq_limit.mp hgraph
  have hpoints :
      ∀ index, (sequence index).1 ∈ D ∧
        δ (sequence index).1 = (sequence index).2 := by
    intro index
    exact hsequence index
  refine ⟨fun index => (sequence index).1, fun index => (hpoints index).1,
    (continuous_fst.tendsto (a, b)).comp hlimit, ?_⟩
  have hfunctions :
      (fun index => δ (sequence index).1) = (fun index => (sequence index).2) := by
    funext index
    exact (hpoints index).2
  rw [hfunctions]
  exact (continuous_snd.tendsto (a, b)).comp hlimit

end LaughlinFQHE.Abstract
