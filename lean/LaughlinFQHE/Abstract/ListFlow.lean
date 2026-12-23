/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Products of operators under a one-parameter symmetry

A limit of functionals that vanish on the commutators with `D_N` is constant along the products of
curves that `D_N` generates in the limit. An identity between the values on two families of products
extends to the closed span of the factors.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open Filter Topology

/-! ## 1. The derivation of a product -/

section Ring

variable {𝔅 : Type*} [NormedRing 𝔅]

/-- The sum over all positions of the product of the `x_i` with one factor `x_i` replaced by `y_i`,
for a list of pairs `(x_i, y_i)`. -/
def prodDer : List (𝔅 × 𝔅) → 𝔅
  | [] => 0
  | p :: l => p.2 * (l.map Prod.fst).prod + p.1 * prodDer l

/-- A commutator acts on a product as a derivation. -/
lemma commutator_prod (D : 𝔅) (l : List 𝔅) :
    D * l.prod - l.prod * D = prodDer (l.map fun A => (A, D * A - A * D)) := by
  induction l with
  | nil => simp [prodDer]
  | cons A l ih =>
    rw [List.map_cons, prodDer, ← ih, List.prod_cons, List.map_map]
    simp only [Function.comp_def, List.map_id']
    noncomm_ring

/-- The product rule for a list of curves. -/
lemma hasDerivAt_prod [NormedAlgebra ℝ 𝔅] {ι : Type*} {x : ι → ℝ → 𝔅} {y : ι → 𝔅} {t : ℝ}
    (h : ∀ i, HasDerivAt (x i) (y i) t) (l : List ι) :
    HasDerivAt (fun s => (l.map fun i => x i s).prod) (prodDer (l.map fun i => (x i t, y i))) t := by
  induction l with
  | nil => simpa [prodDer] using hasDerivAt_const t (1 : 𝔅)
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, prodDer, List.map_map, Function.comp_def]
    exact (h i).mul ih

/-- Products of convergent factors converge. -/
lemma tendsto_prod {ι : Type*} {x : ℕ → ι → 𝔅} {x₀ : ι → 𝔅}
    (h : ∀ i, Tendsto (fun N => x N i) atTop (𝓝 (x₀ i))) (l : List ι) :
    Tendsto (fun N => (l.map (x N)).prod) atTop (𝓝 (l.map x₀).prod) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i).mul ih

/-- The derivations of convergent factors converge. -/
lemma tendsto_prodDer {ι : Type*} {x y : ℕ → ι → 𝔅} {x₀ y₀ : ι → 𝔅}
    (h : ∀ i, Tendsto (fun N => x N i) atTop (𝓝 (x₀ i)))
    (h' : ∀ i, Tendsto (fun N => y N i) atTop (𝓝 (y₀ i))) (l : List ι) :
    Tendsto (fun N => prodDer (l.map fun i => (x N i, y N i))) atTop
      (𝓝 (prodDer (l.map fun i => (x₀ i, y₀ i)))) := by
  induction l with
  | nil => simp [prodDer]
  | cons i l ih =>
    simp only [List.map_cons, prodDer, List.map_map, Function.comp_def]
    exact ((h' i).mul (tendsto_prod h l)).add ((h i).mul ih)

/-- The derivation of a list stays in a subring. -/
lemma prodDer_mem {S : Subring 𝔅} : ∀ l : List (𝔅 × 𝔅), (∀ p ∈ l, p.1 ∈ S ∧ p.2 ∈ S) →
    prodDer l ∈ S
  | [], _ => S.zero_mem
  | p :: l, h => by
    have h1 := h p List.mem_cons_self
    have h2 : ∀ r ∈ l, r.1 ∈ S ∧ r.2 ∈ S := fun r hr => h r (List.mem_cons_of_mem _ hr)
    refine S.add_mem (S.mul_mem h1.2 (S.list_prod_mem fun A hA => ?_))
      (S.mul_mem h1.1 (prodDer_mem l h2))
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
    exact (h2 r hr).1

end Ring

/-! ## 2. Limits of invariant functionals -/

section Star

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-- `A*` for `b = true`, `A` for `b = false`. -/
def starIf (b : Bool) (A : 𝔅) : 𝔅 := bif b then star A else A

@[simp] lemma starIf_true (A : 𝔅) : starIf true A = star A := rfl
@[simp] lemma starIf_false (A : 𝔅) : starIf false A = A := rfl

lemma continuous_starIf (b : Bool) : Continuous (starIf b : 𝔅 → 𝔅) := by
  cases b
  · exact continuous_id
  · exact continuous_star

lemma starIf_commutator {D : 𝔅} (hD : star D = -D) (b : Bool) (A : 𝔅) :
    D * starIf b A - starIf b A * D = starIf b (D * A - A * D) := by
  cases b
  · rfl
  · simp only [starIf_true, star_sub, star_mul, hD]
    noncomm_ring

/-- Functionals of norm at most one that converge pointwise converge along norm-convergent
observables. -/
lemma tendsto_functional {w : ℕ → 𝔅 →L[ℂ] ℂ} {n₀ : ℕ} (hw : ∀ N, n₀ ≤ N → ∀ A, ‖w N A‖ ≤ ‖A‖)
    {A : ℕ → 𝔅} {A₀ : 𝔅} {z : ℂ} (hA : Tendsto A atTop (𝓝 A₀))
    (h : Tendsto (fun N => w N A₀) atTop (𝓝 z)) : Tendsto (fun N => w N (A N)) atTop (𝓝 z) := by
  have h1 : Tendsto (fun N => w N (A N - A₀)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨n₀, fun N hN => hw N hN _⟩) ?_
    simpa using (hA.sub_const A₀).norm
  simpa using h1.add h

/-- Invariance in the limit: the functionals `w_N` vanish on commutators with the skew-adjoint
`D_N`, and `[D_N, x_N] → x'` along the curves `x`. Then the limit functional is constant along products
of the curves and their adjoints. -/
theorem prod_const_of_symmetry {ι : Type*} {w : ℕ → 𝔅 →L[ℂ] ℂ} {ω : 𝔅 →L[ℂ] ℂ} {n₀ : ℕ}
    (hw : ∀ N, n₀ ≤ N → ∀ A, ‖w N A‖ ≤ ‖A‖) {S : StarSubalgebra ℂ 𝔅}
    (hω : ∀ A ∈ S, Tendsto (fun N => w N A) atTop (𝓝 (ω A))) {D : ℕ → 𝔅} {R : ℕ → StarSubalgebra ℂ 𝔅}
    (hD : ∀ N, star (D N) = -D N)
    (hwD : ∀ N, n₀ ≤ N → ∀ A ∈ R N, w N (D N * A - A * D N) = 0) {x y : ι → ℝ → 𝔅}
    {xN : ℕ → ι → ℝ → 𝔅} (hx : ∀ i t, HasDerivAt (x i) (y i t) t) (hxS : ∀ i t, x i t ∈ S)
    (hyS : ∀ i t, y i t ∈ S) (hxR : ∀ N i t, xN N i t ∈ R N)
    (hxN : ∀ i t, Tendsto (fun N => xN N i t) atTop (𝓝 (x i t)))
    (hyN : ∀ i t, Tendsto (fun N => D N * xN N i t - xN N i t * D N) atTop (𝓝 (y i t)))
    (l : List (ι × Bool)) (s t : ℝ) :
    ω (l.map fun p => starIf p.2 (x p.1 s)).prod = ω (l.map fun p => starIf p.2 (x p.1 t)).prod := by
  have hstar : ∀ b (T : StarSubalgebra ℂ 𝔅) A, A ∈ T → starIf b A ∈ T := fun b T A hA => by
    cases b
    · exact hA
    · exact star_mem hA
  have hd : ∀ t, HasDerivAt (fun s => ω (l.map fun p => starIf p.2 (x p.1 s)).prod) 0 t := fun t => by
    have h1 := hasDerivAt_prod (x := fun (p : ι × Bool) s => starIf p.2 (x p.1 s))
      (y := fun p => starIf p.2 (y p.1 t)) (t := t) (fun p => by
        obtain ⟨i, b⟩ := p
        cases b
        · exact hx i t
        · exact (hx i t).star) l
    have h2 := (ω.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    set P := prodDer (l.map fun p : ι × Bool => (starIf p.2 (x p.1 t), starIf p.2 (y p.1 t))) with hP
    have hPS : P ∈ S := prodDer_mem (S := S.toSubring) _ fun p hp => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨hstar _ S _ (hxS _ _), hstar _ S _ (hyS _ _)⟩
    have hx1 : ∀ p : ι × Bool, Tendsto (fun N => starIf p.2 (xN N p.1 t)) atTop
        (𝓝 (starIf p.2 (x p.1 t))) := fun p =>
      ((continuous_starIf p.2).tendsto _).comp (hxN p.1 t)
    have hy1 : ∀ p : ι × Bool, Tendsto (fun N => starIf p.2 (D N * xN N p.1 t - xN N p.1 t * D N))
        atTop (𝓝 (starIf p.2 (y p.1 t))) := fun p =>
      ((continuous_starIf p.2).tendsto _).comp (hyN p.1 t)
    have h3 : Tendsto (fun N => prodDer (l.map fun p : ι × Bool => (starIf p.2 (xN N p.1 t),
        starIf p.2 (D N * xN N p.1 t - xN N p.1 t * D N)))) atTop (𝓝 P) :=
      tendsto_prodDer hx1 hy1 l
    have h4 := tendsto_functional hw h3 (hω P hPS)
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨n₀, fun N hN => ?_⟩))
    have h5 := commutator_prod (D N) (l.map fun p => starIf p.2 (xN N p.1 t))
    rw [List.map_map] at h5
    simp only [Function.comp_def, starIf_commutator (hD N)] at h5
    beta_reduce
    rw [← h5]
    refine (hwD N hN _ (list_prod_mem fun A hA => ?_)).symm
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hA
    exact hstar _ _ _ (hxR N _ _)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

/-! ## 3. Extension to the closed span -/

/-- An identity for products of factors in `S` holds for factors in the closed span of `S`. -/
theorem prod_eq_of_closedSpan (ω : 𝔅 →L[ℂ] ℂ) {S : Set (𝔅 × 𝔅)}
    (h : ∀ l : List (𝔅 × 𝔅), (∀ p ∈ l, p ∈ S) →
      ω (l.map Prod.fst).prod = ω (l.map Prod.snd).prod) (l : List (𝔅 × 𝔅))
    (hl : ∀ p ∈ l, p ∈ (Submodule.span ℂ S).topologicalClosure) :
    ω (l.map Prod.fst).prod = ω (l.map Prod.snd).prod := by
  suffices key : ∀ l : List (𝔅 × 𝔅), (∀ p ∈ l, p ∈ (Submodule.span ℂ S).topologicalClosure) →
      ∀ l' : List (𝔅 × 𝔅), (∀ p ∈ l', p ∈ S) →
        ω ((l' ++ l).map Prod.fst).prod = ω ((l' ++ l).map Prod.snd).prod by
    simpa using key l hl [] (by simp)
  intro l
  induction l with
  | nil => exact fun _ l' hl' => by simpa using h l' hl'
  | cons p l ih =>
    intro hl l' hl'
    have ih' := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
    let L : 𝔅 × 𝔅 →L[ℂ] ℂ :=
      (ω.comp (ContinuousLinearMap.mulLeftRight ℂ 𝔅 (l'.map Prod.fst).prod
        (l.map Prod.fst).prod)).comp (ContinuousLinearMap.fst ℂ 𝔅 𝔅) -
      (ω.comp (ContinuousLinearMap.mulLeftRight ℂ 𝔅 (l'.map Prod.snd).prod
        (l.map Prod.snd).prod)).comp (ContinuousLinearMap.snd ℂ 𝔅 𝔅)
    have hL : ∀ r, L r = ω ((l'.map Prod.fst).prod * r.1 * (l.map Prod.fst).prod) -
        ω ((l'.map Prod.snd).prod * r.2 * (l.map Prod.snd).prod) := fun r => rfl
    have hle : (Submodule.span ℂ S).topologicalClosure ≤ LinearMap.ker L.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun r hr => ?_)
        L.isClosed_ker
      have h1 := ih' (l' ++ [r]) fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · exact hl' u hu
        · rwa [List.mem_singleton.mp hu]
      refine LinearMap.mem_ker.mpr ((hL r).trans (sub_eq_zero.mpr ?_))
      simpa [mul_assoc] using h1
    have h2 := (hL p).symm.trans (LinearMap.mem_ker.mp (hle (hl p List.mem_cons_self)))
    simpa [mul_assoc] using sub_eq_zero.mp h2

/-- The closed span of a set that is stable under the involution is stable under it. -/
lemma star_mem_closedSpan {S : Set (𝔅 × 𝔅)} (hS : ∀ p ∈ S, star p ∈ S) {p : 𝔅 × 𝔅}
    (hp : p ∈ (Submodule.span ℂ S).topologicalClosure) :
    star p ∈ (Submodule.span ℂ S).topologicalClosure := by
  refine map_mem_closure continuous_star hp fun r hr => ?_
  induction hr using Submodule.span_induction with
  | mem r hr => exact Submodule.subset_span (hS r hr)
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add r u _ _ hr hu => rw [star_add]; exact Submodule.add_mem _ hr hu
  | smul c r _ hr => rw [star_smul]; exact Submodule.smul_mem _ _ hr

end Star

/-! ## 4. Coefficients of a power series -/

/-- If all values of an entire power series lie in a closed subspace, so do its coefficients. -/
theorem coeff_mem_of_values {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Submodule ℂ E} (hM : IsClosed (M : Set E)) {a : ℕ → E} {F : ℂ → E}
    (h : ∀ z, HasSum (fun n => z ^ n • a n) (F z)) (hF : ∀ z, F z ∈ M) (n : ℕ) : a n ∈ M := by
  haveI := hM
  have h1 : ∀ z : ℂ, HasSum (fun n => z ^ n • M.mkQL (a n)) 0 := fun z => by
    have h2 := (h z).mapL M.mkQL
    rw [show M.mkQL (F z) = 0 from (Submodule.Quotient.mk_eq_zero M).mpr (hF z)] at h2
    exact h2.congr_fun fun n => (map_smul M.mkQL _ _).symm
  let p : FormalMultilinearSeries ℂ ℂ (E ⧸ M) := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (M.mkQL (a n))
  obtain ⟨C, hC⟩ := (h1 1).summable.tendsto_atTop_zero.norm.bddAbove_range
  have h3 : HasFPowerSeriesOnBall (0 : ℂ → E ⧸ M) p 0 1 := by
    refine ⟨?_, one_pos, fun {y} _ => ?_⟩
    · have h5 : ((1 : NNReal) : ENNReal) ≤ p.radius := p.le_radius_of_bound C fun n => by
        have h4 := hC ⟨n, rfl⟩
        simp only [one_pow, one_smul] at h4
        simpa [p] using h4
      simpa using h5
    · refine (h1 y).congr_fun fun n => ?_
      simp [p]
  have h5 : p n = 0 := by rw [h3.hasFPowerSeriesAt.eq_zero]; rfl
  have h6 : M.mkQL (a n) = 0 := by
    have h7 := congrArg (fun r => r fun _ => (1 : ℂ)) h5
    simpa [p] using h7
  exact (Submodule.Quotient.mk_eq_zero M).mp h6

end LaughlinFQHE.Abstract
