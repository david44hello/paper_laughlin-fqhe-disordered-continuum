/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.ListFlow
public import LaughlinFQHE.Plane.CoherentSeries
public import LaughlinFQHE.Plane.FiniteSymmetry
public import LaughlinFQHE.Plane.Embedding
public import LaughlinFQHE.Plane.CoeffDecay

/-!
# Coherent fields under magnetic translations and rotations, as limits of the sphere

The field of an (unnormalized) coherent state is `∑_j v^j / √(j!) c(ϕ_j)`. Its commutator with the
second quantized generator of the sphere converges to the derivative of the translated (rotated)
coherent field.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open Filter

/-! ## 1. The weights of the sphere -/

/-- `√(1 - k/q)`. -/
noncomputable def weightUp (q k : ℕ) : ℝ := Real.sqrt (1 - (k : ℝ) / q)

/-- `√(1 - (k-1)/q)`. -/
noncomputable def weightDown (q k : ℕ) : ℝ := Real.sqrt (1 - ((k : ℝ) - 1) / q)

lemma abs_weightUp_le (q k : ℕ) : |weightUp q k| ≤ 2 := by
  rw [weightUp, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]
  have : (0 : ℝ) ≤ (k : ℝ) / q := by positivity
  linarith

lemma abs_weightDown_le (q k : ℕ) : |weightDown q k| ≤ 2 := by
  rw [weightDown, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]
  have h1 : (0 : ℝ) ≤ (k : ℝ) / q := by positivity
  have h2 : (1 : ℝ) / q ≤ 1 := by
    rcases q.eq_zero_or_pos with rfl | h
    · simp
    · rw [div_le_one (by exact_mod_cast h)]
      exact_mod_cast h
  rw [sub_div]
  linarith

lemma tendsto_weightUp (k : ℕ) : Tendsto (fun q => weightUp q k) atTop (𝓝 1) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_sub 1).sqrt
  simpa [weightUp] using h

lemma tendsto_weightDown (k : ℕ) : Tendsto (fun q => weightDown q k) atTop (𝓝 1) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) - 1)).const_sub 1).sqrt
  simpa [weightDown] using h


private lemma sqrt_sub_eq {q k : ℕ} (hq : 1 ≤ q) :
    Real.sqrt ((q : ℝ) - k) = Real.sqrt q * weightUp q k := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  rw [weightUp, ← Real.sqrt_mul h.le]
  congr 1
  field_simp

private lemma sqrt_step {q k : ℕ} (hq : 1 ≤ q) :
    (Real.sqrt (((k : ℝ) + 1) * ((q : ℝ) - k)) : ℂ) =
      (Real.sqrt q : ℂ) * (Real.sqrt ((k : ℝ) + 1) * weightUp q k) := by
  rw [Real.sqrt_mul (by positivity), sqrt_sub_eq hq]
  push_cast
  ring

/-- The raising coefficient on the coherent coefficients. -/
lemma up_expCoeff {q : ℕ} (hq : 1 ≤ q) (v : ℂ) (k : ℕ) :
    ((Real.sqrt (q : ℝ))⁻¹ : ℂ) * ((Real.sqrt (((k : ℝ) + 1) * ((q : ℝ) - k)) : ℂ) *
      expCoeff v (k + 1)) = v * (weightUp q k * expCoeff v k) := by
  have h1 : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hq)).ne'
  have h2 : (Real.sqrt ((k : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : (Real.sqrt (k.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_factorial_pos k).ne'
  rw [sqrt_step hq, expCoeff, expCoeff, sqrt_factorial_succ, Complex.ofReal_mul]
  field_simp
  ring

/-- The lowering coefficient on the coherent coefficients. -/
lemma down_expCoeff {q : ℕ} (hq : 1 ≤ q) (v : ℂ) (k : ℕ) :
    ((Real.sqrt (q : ℝ))⁻¹ : ℂ) * ((Real.sqrt ((k : ℝ) * ((q : ℝ) + 1 - k)) : ℂ) *
      expCoeff v (k - 1)) = weightDown q k * expSlope v k := by
  rcases k with _ | k
  · simp [expSlope]
  have h1 : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hq)).ne'
  have h2 : (Real.sqrt ((k : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : (Real.sqrt (k.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_factorial_pos k).ne'
  have h4 : (((k + 1 : ℕ) : ℝ)) * ((q : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) =
      ((k : ℝ) + 1) * ((q : ℝ) - k) := by push_cast; ring
  have h5 : weightDown q (k + 1) = weightUp q k := by
    rw [weightDown, weightUp]; push_cast; rw [add_sub_cancel_right]
  have h6 : (Real.sqrt ((k : ℝ) + 1) : ℂ) * Real.sqrt ((k : ℝ) + 1) = (k : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  rw [h4, sqrt_step hq, h5, expCoeff, expSlope, sqrt_factorial_succ, Complex.ofReal_mul,
    Nat.add_sub_cancel]
  push_cast
  rw [← h6]
  field_simp

/-! ## 2. Coherent fields -/

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) (η : ℝ → ℝ)

/-- The fields of the orbitals `ϕ_j`. -/
noncomputable def orb (j : ℕ) : 𝔅 := F.field η (fockBargmann j)

/-- The coherent field of the sphere. -/
noncomputable def finiteCoh (q : ℕ) (v : ℂ) : Sphere.FockOp q :=
  ∑ j : Sphere.Orbital q, expCoeff v j.val • Sphere.annihilate q j

variable {η} (hη : IsCutoff η)
include hη

lemma norm_orb_le (j : ℕ) : ‖F.orb η j‖ ≤ 1 := by
  have h := F.norm_field hη (isLLL_fockBargmann j)
  rw [braket_fockBargmann, ite_eq_left rfl, Complex.one_re] at h
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h.le

omit hη in
lemma orb_mem (j : ℕ) : F.orb η j ∈ F.lllAlgebra η := F.field_mem (isLLL_fockBargmann j)

lemma expSum_mem (v : ℂ) : expSum (F.orb η) v ∈ F.lllAlgebra η :=
  (F.isClosed_lllAlgebra η).mem_of_tendsto
    (summable_norm_expCoeff (F.norm_orb_le hη) v).of_norm.hasSum
    (Eventually.of_forall fun _ => sum_mem fun j _ => SMulMemClass.smul_mem _ (F.orb_mem j))

lemma expDer_mem (v : ℂ) : expDer (F.orb η) v ∈ F.lllAlgebra η :=
  (F.isClosed_lllAlgebra η).mem_of_tendsto
    (summable_norm_expSlope (F.norm_orb_le hη) v).of_norm.hasSum
    (Eventually.of_forall fun _ => sum_mem fun j _ => SMulMemClass.smul_mem _ (F.orb_mem j))

variable {ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
include hρ

omit hη in
lemma embed_sum (q : ℕ) (f : ℕ → ℂ) :
    ρ q (∑ j : Sphere.Orbital q, f j.val • Sphere.annihilate q j) =
      ∑ j : Fin (q + 1), f j.val • F.orb η j.val := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hρ q j]; rfl

/-- The coherent fields of the spheres converge. -/
lemma tendsto_finiteCoh (v : ℂ) :
    Tendsto (fun q => ρ q (finiteCoh q v)) atTop (𝓝 (expSum (F.orb η) v)) := by
  have h := tendsto_weighted (summable_norm_expCoeff (F.norm_orb_le hη) v) (θ := fun _ _ => 1)
    (fun _ _ => by norm_num) fun _ => tendsto_const_nhds
  refine h.congr fun q => ?_
  rw [finiteCoh, F.embed_sum hρ]
  simp

omit hη in
private lemma comm_trans {q : ℕ} (hq : 1 ≤ q) (β v : ℂ) :
    ρ q (Sphere.secondQuant q (Sphere.transMatrix q β)) * ρ q (finiteCoh q v) -
        ρ q (finiteCoh q v) * ρ q (Sphere.secondQuant q (Sphere.transMatrix q β)) =
      conj β • ∑ k : Fin (q + 1), (weightDown q k.val : ℂ) • (expSlope v k.val • F.orb η k.val) -
        (β * v) • ∑ k : Fin (q + 1), (weightUp q k.val : ℂ) • (expCoeff v k.val • F.orb η k.val) := by
  rw [← map_mul, ← map_mul, ← map_sub, finiteCoh, Sphere.secondQuant_comm_sum, map_neg]
  have h : ∀ k : Sphere.Orbital q,
      (∑ j : Sphere.Orbital q, expCoeff v j.val * Sphere.transMatrix q β j k) =
        (fun k : ℕ => β * v * (weightUp q k * expCoeff v k) -
          conj β * (weightDown q k * expSlope v k)) k.val := fun k => by
    rw [Sphere.sum_mul_transMatrix]
    have h1 := up_expCoeff hq v k.val
    have h2 := down_expCoeff hq v k.val
    beta_reduce
    linear_combination β * h1 - conj β * h2
  simp only [h]
  rw [F.embed_sum hρ q fun k : ℕ => β * v * (weightUp q k * expCoeff v k) -
          conj β * (weightDown q k * expSlope v k), Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  module

/-- The commutator with the generator of translations converges. -/
lemma tendsto_comm_trans (β v : ℂ) :
    Tendsto (fun q => ρ q (Sphere.secondQuant q (Sphere.transMatrix q β)) * ρ q (finiteCoh q v) -
        ρ q (finiteCoh q v) * ρ q (Sphere.secondQuant q (Sphere.transMatrix q β))) atTop
      (𝓝 (conj β • expDer (F.orb η) v - (β * v) • expSum (F.orb η) v)) := by
  have h1 := tendsto_weighted (summable_norm_expSlope (F.norm_orb_le hη) v) abs_weightDown_le
    tendsto_weightDown
  have h2 := tendsto_weighted (summable_norm_expCoeff (F.norm_orb_le hη) v) abs_weightUp_le
    tendsto_weightUp
  refine ((h1.const_smul (conj β)).sub (h2.const_smul (β * v))).congr'
    (eventually_atTop.mpr ⟨1, fun q hq => ?_⟩)
  exact (F.comm_trans hρ hq β v).symm

/-- The commutator with the generator of rotations converges. -/
lemma tendsto_comm_rot (θ : ℝ) (v : ℂ) :
    Tendsto (fun q => ρ q (Sphere.secondQuant q (Sphere.rotMatrix q θ)) * ρ q (finiteCoh q v) -
        ρ q (finiteCoh q v) * ρ q (Sphere.secondQuant q (Sphere.rotMatrix q θ))) atTop
      (𝓝 (((θ : ℂ) * Complex.I * v) • expDer (F.orb η) v)) := by
  have h1 := tendsto_weighted (summable_norm_expSlope (F.norm_orb_le hη) v) (θ := fun _ _ => 1)
    (fun _ _ => by norm_num) fun _ => tendsto_const_nhds
  refine (h1.const_smul ((θ : ℂ) * Complex.I * v)).congr fun q => ?_
  rw [← map_mul, ← map_mul, ← map_sub, finiteCoh, Sphere.secondQuant_comm_sum, map_neg]
  have h : ∀ k : Sphere.Orbital q,
      (∑ j : Sphere.Orbital q, expCoeff v j.val * Sphere.rotMatrix q θ j k) =
        (fun k : ℕ => -((θ : ℂ) * Complex.I) * (v * expSlope v k)) k.val := fun k => by
    beta_reduce
    rw [Sphere.sum_mul_rotMatrix, mul_expSlope]
  simp only [h]
  rw [F.embed_sum hρ q fun k : ℕ => -((θ : ℂ) * Complex.I) * (v * expSlope v k), Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_one]
  module

omit hρ

/-! ## 3. The two curves -/

omit hη in
/-- The translated coherent field `exp(-β v t - |β|² t²/2) ∑_j (v + t β̄)^j / √(j!) c(ϕ_j)`. -/
noncomputable def transCurve (η : ℝ → ℝ) (β v : ℂ) (t : ℝ) : 𝔅 :=
  Complex.exp (-(β * v * t) - β * conj β * (t : ℂ) ^ 2 / 2) • expSum (F.orb η) (v + t * conj β)

omit hη in
/-- The rotated coherent field. -/
noncomputable def rotCurve (η : ℝ → ℝ) (θ : ℝ) (v : ℂ) (t : ℝ) : 𝔅 :=
  expSum (F.orb η) (Complex.exp (θ * Complex.I * t) * v)

lemma hasDerivAt_transCurve (β v : ℂ) (t : ℝ) :
    HasDerivAt (F.transCurve η β v)
      (Complex.exp (-(β * v * t) - β * conj β * (t : ℂ) ^ 2 / 2) •
        (conj β • expDer (F.orb η) (v + t * conj β) -
          (β * (v + t * conj β)) • expSum (F.orb η) (v + t * conj β))) t := by
  have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h1 : HasDerivAt (fun s : ℝ => v + (s : ℂ) * conj β) (conj β) t := by
    simpa using (ht.mul_const (conj β)).const_add v
  have h2 := (hasDerivAt_expSum (F.norm_orb_le hη) (v + t * conj β)).scomp t h1
  have h3 : HasDerivAt (fun s : ℝ => -(β * v * (s : ℂ)) - β * conj β * (s : ℂ) ^ 2 / 2)
      (-(β * v) - β * conj β * t) t := by
    have h4 := (ht.const_mul (β * v)).neg.sub (((ht.pow 2).const_mul (β * conj β)).div_const 2)
    refine h4.congr_deriv ?_
    simp
    ring
  refine (h3.cexp.smul h2).congr_deriv ?_
  simp only [Function.comp_apply]
  module

lemma hasDerivAt_rotCurve (θ : ℝ) (v : ℂ) (t : ℝ) :
    HasDerivAt (F.rotCurve η θ v)
      (((θ : ℂ) * Complex.I * (Complex.exp (θ * Complex.I * t) * v)) •
        expDer (F.orb η) (Complex.exp (θ * Complex.I * t) * v)) t := by
  have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h1 := ((ht.const_mul ((θ : ℂ) * Complex.I)).cexp).mul_const v
  refine ((hasDerivAt_expSum (F.norm_orb_le hη) _).scomp t h1).congr_deriv ?_
  congr 1
  ring

end SlotFermions

end LaughlinFQHE.Plane
