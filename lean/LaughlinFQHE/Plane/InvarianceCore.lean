/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Plane.CleanLimit
public import LaughlinFQHE.Plane.SymmetryCurve

/-!
# From coherent fields to all of `H_LLL`, and the two symmetries on coherent fields

A one-particle isometry that leaves the products of coherent fields invariant in a state leaves all
monomials invariant. The limit state is invariant along the two curves of `SymmetryCurve`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology Matrix
open Filter MeasureTheory Abstract
/-! ## 1. Linear maps of functions -/

lemma isLLL_sub_sum {ψ : ℂ → ℂ} (hψ : IsLLL ψ) {χ : ℕ → ℂ → ℂ} (hχ : ∀ j, IsLLL (χ j))
    (s : Finset ℕ) (b : ℕ → ℂ) : IsLLL fun z => ψ z - ∑ j ∈ s, b j * χ j z := by
  induction s using Finset.induction_on with
  | empty => simpa using hψ
  | insert i s hi ih =>
    obtain ⟨⟨f, hf, hfψ⟩, hL⟩ := ih
    obtain ⟨⟨g, hg, hgs⟩, hL'⟩ := hχ i
    have e : (fun z => ψ z - ∑ j ∈ insert i s, b j * χ j z) =
        fun z => (ψ z - ∑ j ∈ s, b j * χ j z) - b i * χ i z := by
      ext z
      rw [Finset.sum_insert hi]
      ring
    rw [e]
    refine ⟨⟨fun z => f z - b i * g z, hf.sub (hg.const_mul _), fun z => ?_⟩,
      hL.sub (hL'.const_mul _)⟩
    have h1 := hfψ z
    beta_reduce at h1 ⊢
    rw [h1, hgs z]
    ring

lemma braket_sub_sum {ψ φ : ℂ → ℂ} (hψ : IsLLL ψ) (hφ : IsLLL φ) {χ : ℕ → ℂ → ℂ}
    (hχ : ∀ j, IsLLL (χ j)) (s : Finset ℕ) (b : ℕ → ℂ) :
    braket (fun z => ψ z - ∑ j ∈ s, b j * χ j z) φ =
      braket ψ φ - ∑ j ∈ s, conj (b j) * braket (χ j) φ := by
  have h1 : ∀ j ∈ s, Integrable fun z => conj (b j) * (conj (χ j z) * φ z) :=
    fun j _ => (integrable_conj_mul (hχ j).2 hφ.2).const_mul _
  unfold braket
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s h1, ← integral_sub (integrable_conj_mul hψ.2 hφ.2)
    (integrable_finsetSum s h1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [map_sub, map_sum, map_mul, sub_mul, Finset.sum_mul, mul_assoc]

/-- The conjugate coherent coefficients are `e^{-|w|²/4} (w/√2)^j / √(j!)`. -/
lemma conj_coherentCoeff (w : ℂ) (j : ℕ) : conj (coherentCoeff w j) =
    Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)) * expCoeff (w / (Real.sqrt 2 : ℂ)) j := by
  rw [coherentCoeff, expCoeff, map_mul, map_div₀, map_pow, map_div₀, Complex.conj_conj,
    Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, mul_comm]
  congr 2
  rw [map_neg, map_div₀, Complex.conj_ofReal, map_ofNat]

/-- A one-particle isometry of `H_LLL`, as an operation on functions. -/
structure IsLLLIsometry (V : (ℂ → ℂ) → ℂ → ℂ) : Prop where
  maps : ∀ ψ, IsLLL ψ → IsLLL (V ψ)
  norm : ∀ ψ, IsLLL ψ → braket (V ψ) (V ψ) = braket ψ ψ
  linear : ∀ (ψ : ℂ → ℂ) (s : Finset ℕ) (b : ℕ → ℂ) (χ : ℕ → ℂ → ℂ),
    V (fun z => ψ z - ∑ j ∈ s, b j * χ j z) = fun z => V ψ z - ∑ j ∈ s, b j * V (χ j) z

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
include hη

lemma field_sub_sum {ψ : ℂ → ℂ} (hψ : IsLLL ψ) {χ : ℕ → ℂ → ℂ} (hχ : ∀ j, IsLLL (χ j))
    (s : Finset ℕ) (b : ℕ → ℂ) : F.field η (fun z => ψ z - ∑ j ∈ s, b j * χ j z) =
      F.field η ψ - ∑ j ∈ s, conj (b j) • F.field η (χ j) := by
  have h1 := (F.summable_field hη hψ).hasSum
  have h2 := hasSum_sum (s := s) fun j _ =>
    (F.summable_field hη (hχ j)).hasSum.const_smul (conj (b j))
  refine HasSum.tsum_eq ((h1.sub h2).congr_fun fun x => ?_)
  rw [braket_sub_sum hψ (isLLL_atomFn hη x) hχ, sub_smul, Finset.sum_smul]
  simp only [mul_smul]

/-- The expansion of the transformed field in the transformed orbitals. -/
lemma hasSum_field_isometry {V : (ℂ → ℂ) → ℂ → ℂ} (hV : IsLLLIsometry V) {ψ : ℂ → ℂ}
    (hψ : IsLLL ψ) : HasSum (fun j : ℕ => conj (braket (fockBargmann j) ψ) •
      F.field η (V (fockBargmann j))) (F.field η (V ψ)) := by
  have h1 := F.hasSum_field_coeff hη hψ
  have h2 : ∀ s : Finset ℕ,
      ‖∑ j ∈ s, conj (braket (fockBargmann j) ψ) • F.field η (V (fockBargmann j)) -
        F.field η (V ψ)‖ =
      ‖∑ j ∈ s, conj (braket (fockBargmann j) ψ) • F.field η (fockBargmann j) - F.field η ψ‖ :=
    fun s => by
    have h3 := isLLL_sub_sum hψ isLLL_fockBargmann s fun j => braket (fockBargmann j) ψ
    have h4 := F.norm_field hη (hV.maps _ h3)
    rw [hV.norm _ h3, ← F.norm_field hη h3, hV.linear, F.field_sub_sum hη (hV.maps _ hψ)
      (fun j => hV.maps _ (isLLL_fockBargmann j)), F.field_sub_sum hη hψ isLLL_fockBargmann] at h4
    rw [norm_sub_rev, norm_sub_rev _ (F.field η ψ)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h4
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [h2]
  exact tendsto_iff_norm_sub_tendsto_zero.mp h1

/-- `c(k_w) = e^{-|w|²/4} ∑_j (w/√2)^j / √(j!) c(ϕ_j)`. -/
lemma field_coherentState (w : ℂ) : F.field η (coherentState w) =
    Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)) •
      expSum (F.orb η) (w / (Real.sqrt 2 : ℂ)) := by
  have h := F.hasSum_field_coeff hη (isLLL_coherentState w)
  simp only [coeff_coherentState, conj_coherentCoeff, mul_smul] at h
  exact h.unique ((summable_norm_expCoeff (F.norm_orb_le hη) _).of_norm.hasSum.const_smul _)

/-- Invariance on products of coherent fields gives invariance on all monomials. -/
theorem isInvariant_of_coherent {V : (ℂ → ℂ) → ℂ → ℂ} (hV : IsLLLIsometry V) {ω : 𝔅 →L[ℂ] ℂ}
    {S : Set (𝔅 × 𝔅)} (hS : ∀ p ∈ S, star p ∈ S)
    (h : ∀ l : List (𝔅 × 𝔅), (∀ p ∈ l, p ∈ S) →
      ω (l.map Prod.fst).prod = ω (l.map Prod.snd).prod)
    (hcoh : ∀ w, (F.field η (coherentState w), F.field η (V (coherentState w))) ∈
      (Submodule.span ℂ S).topologicalClosure) {fs gs : List (ℂ → ℂ)} (hf : ∀ f ∈ fs, IsLLL f)
    (hg : ∀ g ∈ gs, IsLLL g) :
    ω (F.monomial η (fs.map V) (gs.map V)) = ω (F.monomial η fs gs) := by
  set M := (Submodule.span ℂ S).topologicalClosure with hM
  have hMc : IsClosed (M : Set (𝔅 × 𝔅)) := Submodule.isClosed_topologicalClosure _
  set p : (ℂ → ℂ) → 𝔅 × 𝔅 := fun ψ => (F.field η ψ, F.field η (V ψ)) with hp
  have hsum : ∀ ψ, IsLLL ψ →
      HasSum (fun j => conj (braket (fockBargmann j) ψ) • p (fockBargmann j)) (p ψ) := fun ψ hψ =>
    (F.hasSum_field_coeff hη hψ).prodMk (F.hasSum_field_isometry hη hV hψ)
  -- the orbitals, as coefficients of the coherent series
  have horb : ∀ j, p (fockBargmann j) ∈ M := fun j => by
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h1 := coeff_mem_of_values (M := M) hMc
      (a := fun j => ((Real.sqrt (j.factorial : ℝ) : ℂ))⁻¹ • p (fockBargmann j))
      (F := fun z => Complex.exp ((Complex.normSq ((Real.sqrt 2 : ℂ) * z) : ℝ) / 4 : ℂ) •
        p (coherentState ((Real.sqrt 2 : ℂ) * z))) (fun z => by
        refine ((hsum _ (isLLL_coherentState _)).const_smul _).congr_fun fun j => ?_
        rw [coeff_coherentState, conj_coherentCoeff, mul_div_cancel_left₀ _ h2, smul_smul, smul_smul,
          ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, expCoeff,
          div_eq_mul_inv]) (fun z => M.smul_mem _ (hcoh _)) j
    have h3 := M.smul_mem (Real.sqrt (j.factorial : ℝ) : ℂ) h1
    rwa [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sqrt_factorial_pos j).ne'),
      one_smul] at h3
  have hall : ∀ ψ, IsLLL ψ → p ψ ∈ M := fun ψ hψ =>
    hMc.mem_of_tendsto (hsum ψ hψ) (Eventually.of_forall fun s =>
      sum_mem fun j _ => M.smul_mem _ (horb j))
  have h4 := prod_eq_of_closedSpan ω h
    (fs.map (fun f => star (p f)) ++ gs.map p) fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨f, hfs, rfl⟩ := List.mem_map.mp hr
        exact star_mem_closedSpan hS (hall f (hf f hfs))
      · obtain ⟨g, hgs, rfl⟩ := List.mem_map.mp hr
        exact hall g (hg g hgs)
  have e1 : F.monomial η fs gs =
      ((fs.map (fun f => star (p f)) ++ gs.map p).map Prod.fst).prod := by
    simp [monomial, hp, List.map_map, Function.comp_def]
  have e2 : F.monomial η (fs.map V) (gs.map V) =
      ((fs.map (fun f => star (p f)) ++ gs.map p).map Prod.snd).prod := by
    simp [monomial, hp, List.map_map, Function.comp_def]
  rw [e1, e2]
  exact h4.symm

end SlotFermions

end LaughlinFQHE.Plane
