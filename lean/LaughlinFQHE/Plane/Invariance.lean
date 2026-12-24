/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.CleanLimit
public import LaughlinFQHE.Plane.Embedding
public import LaughlinFQHE.Plane.InvarianceCore
public import LaughlinFQHE.LLLGeometry
public import LaughlinFQHE.Sphere.Symmetry

/-!
# Symmetries of the clean limit state

The rotation symmetry of the spheres gives the invariance of the limit state under rotations and
magnetic translations of the plane, and the one-particle density matrix `Π/3`.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped Topology Matrix ComplexConjugate
open Filter MeasureTheory Abstract SlotFermions

/-! ## 1. Translations and rotations are isometries of `H_LLL` -/

lemma isLLLIsometry_magTrans (a : ℂ) : IsLLLIsometry (magTrans a) where
  maps _ h := isLLL_magTrans h a
  norm _ h := braket_magTrans h h a
  linear ψ s b χ := by
    ext z
    simp only [magTrans, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private lemma measurePreserving_rotate (θ : ℝ) :
    MeasurePreserving (fun z : ℂ => Complex.exp (-(θ : ℂ) * Complex.I) * z) volume volume := by
  have h : Complex.exp (-(θ : ℂ) * Complex.I) = (Circle.exp (-θ) : ℂ) := by
    rw [Circle.coe_exp, Complex.ofReal_neg]
  rw [h]
  exact (rotation (Circle.exp (-θ))).measurePreserving

private lemma norm_rotate (θ : ℝ) (z : ℂ) : ‖Complex.exp (-(θ : ℂ) * Complex.I) * z‖ = ‖z‖ := by
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma isLLLIsometry_rotate (θ : ℝ) : IsLLLIsometry (rotate θ) where
  maps ψ h := by
    obtain ⟨⟨f, hf, hfψ⟩, hL⟩ := h
    refine ⟨⟨fun z => f (Complex.exp (-(θ : ℂ) * Complex.I) * z),
      hf.comp (differentiable_id.const_mul _), fun z => ?_⟩,
      hL.comp_measurePreserving (measurePreserving_rotate θ)⟩
    rw [rotate, hfψ, norm_rotate]
  norm ψ _ := by
    have h := (measurePreserving_rotate θ).integral_comp
      ((MeasurableEquiv.mulLeft₀ _ (Complex.exp_ne_zero (-(θ : ℂ) * Complex.I))).measurableEmbedding)
      fun z => conj (ψ z) * ψ z
    exact h
  linear _ _ _ _ := rfl

/-- A rotation moves the center of a coherent state. -/
lemma rotate_coherentState (θ : ℝ) (w : ℂ) :
    rotate θ (coherentState w) = coherentState (Complex.exp (θ * Complex.I) * w) := by
  ext z
  have h1 : Complex.normSq (Complex.exp (-(θ : ℂ) * Complex.I) * z) = Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq, norm_rotate, ← Complex.normSq_eq_norm_sq]
  have h2 : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) * w) = Complex.normSq w := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    ring
  have h3 : conj (Complex.exp ((θ : ℂ) * Complex.I) * w) =
      Complex.exp (-(θ : ℂ) * Complex.I) * conj w := by
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [rotate, coherentState, coherentState, bergmanKernel, bergmanKernel, h1, h2, h3]
  congr 4
  ring

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-! ## 2. The invariant vectors of the spheres -/

/-- The Laughlin vector of the sphere is killed by the two ladder operators, and it is an
eigenvector of the weight. -/
lemma ground_symmetry {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {N : ℕ} (hN : NStar ≤ N)
    {Ω : Sphere.FockVec (Sphere.laughlinFlux N)}
    (hΩ : Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω) :
    Sphere.secondQuant _ (Sphere.raiseMatrix (Sphere.laughlinFlux N)) *ᵥ Ω = 0 ∧
      (Sphere.secondQuant _ (Sphere.raiseMatrix (Sphere.laughlinFlux N)))ᴴ *ᵥ Ω = 0 ∧
      ∃ m : ℂ, Sphere.secondQuant _ (Sphere.weightMatrix (Sphere.laughlinFlux N)) *ᵥ Ω = m • Ω := by
  have h0 : Sphere.sectorEnergy (Sphere.hamiltonian (Sphere.laughlinFlux N)) N = 0 := by
    have h := Sphere.sectorEnergy_zero_disorder hS hN fun _ => 0
    simpa [Sphere.perturbed] using h
  obtain ⟨-, h2, h3, h4, -⟩ := hΩ
  rw [h0, Complex.ofReal_zero, zero_smul] at h3
  refine Sphere.raise_mulVec_eq_zero h2 h3 fun ψ hψ hE => h4 ψ hψ ?_
  rw [h0, hE, Complex.ofReal_zero, zero_smul]

lemma tendsto_laughlinFlux : Tendsto Sphere.laughlinFlux atTop atTop :=
  tendsto_atTop_mono (f := fun N => N - 1) (fun N => by rw [Sphere.laughlinFlux]; omega)
    (tendsto_sub_atTop_nat 1)

variable {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
  (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {ω₀ : F.lllAlgebra η →L[ℂ] ℂ}
  (hlim : ∀ Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N),
    (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
      (1 / 25) (Ω N)) →
    ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω₀ A)))
include hη hS hlim

/-- What the proofs below use of the spheres: ground states, embeddings, and an extension of the
limit state to all of `𝔅`. -/
lemma exists_setup : ∃ (Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N))
    (ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) (ω : 𝔅 →L[ℂ] ℂ),
    (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
      (1 / 25) (Ω N)) ∧ (∀ q, F.IsEmbedding η (ρ q)) ∧ (∀ A : F.lllAlgebra η, ω A = ω₀ A) ∧
    (∀ N, NStar ≤ N → ∀ A, ‖F.sphereCLM η (Ω N) A‖ ≤ ‖A‖) ∧
    ∀ A ∈ F.lllAlgebra η, Tendsto (fun N => F.sphereCLM η (Ω N) A) atTop (𝓝 (ω A)) := by
  have hex : ∀ N, ∃ Ω : Sphere.FockVec (Sphere.laughlinFlux N), NStar ≤ N →
      Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω := fun N => by
    by_cases h : NStar ≤ N
    · exact (exists_cleanGround hS h).imp fun _ hΩ _ => hΩ
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Ω hΩ using hex
  choose ρ hρ _ using fun q => F.exists_embedding hη q
  obtain ⟨ω, hω, -⟩ := exists_extension_norm_eq (𝕜 := ℂ)
    (Subalgebra.toSubmodule (F.lllAlgebra η).toSubalgebra) ω₀
  refine ⟨Ω, ρ, ω, hΩ, hρ, hω, fun N hN A => F.norm_sphereCLM_le hη (hΩ N hN).1 A, fun A hA => ?_⟩
  have h := hlim Ω hΩ ⟨A, hA⟩
  rw [← hω] at h
  exact h

/-! ## 3. The two symmetries -/

/-- A symmetry of the spheres that moves coherent fields along the curves `x` and generates in the
limit the isometry `V` is a symmetry of the limit state. -/
private lemma isInvariant_of_curve {V : (ℂ → ℂ) → ℂ → ℂ} (hV : IsLLLIsometry V)
    {T : (q : ℕ) → Sphere.FockOp q} (hT : ∀ q, (T q)ᴴ = -T q)
    (hTΩ : ∀ N, NStar ≤ N → ∀ Ω : Sphere.FockVec (Sphere.laughlinFlux N),
      Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N (1 / 25) Ω →
      ∃ c : ℂ, T (Sphere.laughlinFlux N) *ᵥ Ω = c • Ω)
    {x y : ℂ → ℝ → 𝔅} {g u : ℂ → ℝ → ℂ} (hx : ∀ v t, HasDerivAt (x v) (y v t) t)
    (hxg : ∀ v t, x v t = g v t • expSum (F.orb η) (u v t)) (hyS : ∀ v t, y v t ∈ F.lllAlgebra η)
    (hy : ∀ ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅, (∀ q, F.IsEmbedding η (ρ q)) → ∀ v t,
      Tendsto (fun q => g v t • (ρ q (T q) * ρ q (finiteCoh q (u v t)) -
        ρ q (finiteCoh q (u v t)) * ρ q (T q))) atTop (𝓝 (y v t)))
    (hcoh : ∀ w, ∃ (c : ℂ) (v : ℂ), F.field η (coherentState w) = c • x v 0 ∧
      F.field η (V (coherentState w)) = c • x v 1) : F.IsInvariant η ω₀ V := by
  obtain ⟨Ω, ρ, ω, hΩ, hρ, hω, hw, hlim'⟩ := F.exists_setup hη hS hlim
  have key := fun (l : List (ℂ × Bool)) (s t : ℝ) => prod_const_of_symmetry hw
    (S := F.lllAlgebra η) hlim' (D := fun N => ρ _ (T (Sphere.laughlinFlux N)))
    (R := fun N => (ρ (Sphere.laughlinFlux N)).range)
    (fun N => by rw [← map_star, Matrix.star_eq_conjTranspose, hT, map_neg])
    (fun N hN A hA => by
      obtain ⟨M, rfl⟩ := hA
      obtain ⟨c, hc⟩ := hTΩ N hN (Ω N) (hΩ N hN)
      have h1 := Sphere.expect_comm (hT _) hc (hΩ N hN).1 M
      rw [← F.sphereState_carHom hη (ρ _) (hρ _), map_sub, map_mul, map_mul] at h1
      exact h1) (x := x) (y := y)
    (xN := fun N v t => g v t • ρ _ (finiteCoh (Sphere.laughlinFlux N) (u v t))) hx
    (fun v t => by rw [hxg]; exact SMulMemClass.smul_mem _ (F.expSum_mem hη _)) hyS
    (fun N v t => ⟨g v t • finiteCoh (Sphere.laughlinFlux N) (u v t), map_smul (ρ _) _ _⟩)
    (fun v t => by
      rw [hxg]
      exact ((F.tendsto_finiteCoh hη hρ (u v t)).comp tendsto_laughlinFlux).const_smul _)
    (fun v t => ((hy ρ hρ v t).comp tendsto_laughlinFlux).congr fun N => by
      simp only [Function.comp_apply, mul_smul_comm, smul_mul_assoc, smul_sub]) l s t
  intro fs gs hf hg A B hA hB
  rw [← hω A, ← hω B, hA, hB]
  refine F.isInvariant_of_coherent hη hV
    (S := Set.range fun r : ℂ × Bool => (starIf r.2 (x r.1 0), starIf r.2 (x r.1 1))) ?_ ?_
    (fun w => ?_) hf hg
  · rintro _ ⟨⟨v, b⟩, rfl⟩
    refine ⟨(v, !b), ?_⟩
    cases b
    · rfl
    · exact (Prod.ext (star_star _) (star_star _)).symm
  · intro l hl
    have h1 : ∃ l' : List (ℂ × Bool),
        l'.map (fun r => (starIf r.2 (x r.1 0), starIf r.2 (x r.1 1))) = l := by
      have h2 : l ∈ Set.range (List.map fun r : ℂ × Bool =>
          (starIf r.2 (x r.1 0), starIf r.2 (x r.1 1))) := by
        rw [Set.range_list_map]
        exact hl
      exact h2
    obtain ⟨l', rfl⟩ := h1
    rw [List.map_map, List.map_map]
    exact key l' 0 1
  · obtain ⟨c, v, h1, h2⟩ := hcoh w
    have h3 : (x v 0, x v 1) ∈
        Set.range fun r : ℂ × Bool => (starIf r.2 (x r.1 0), starIf r.2 (x r.1 1)) :=
      ⟨(v, false), rfl⟩
    rw [h1, h2]
    exact Submodule.le_topologicalClosure _ (Submodule.smul_mem _ c (Submodule.subset_span h3))

/-- The clean limit state is invariant under rotations. -/
theorem cleanLimit_rotation (θ : ℝ) : F.IsInvariant η ω₀ (rotate θ) := by
  refine F.isInvariant_of_curve hη hS hlim (isLLLIsometry_rotate θ)
    (T := fun q => Sphere.secondQuant q (Sphere.rotMatrix q θ))
    (fun q => Sphere.rotMatrix_skew q θ) (fun N hN Ω hΩ => ?_)
    (x := F.rotCurve η θ) (g := fun _ _ => 1)
    (u := fun v t => Complex.exp (θ * Complex.I * t) * v) (F.hasDerivAt_rotCurve hη θ)
    (fun v t => (one_smul _ _).symm)
    (fun v t => SMulMemClass.smul_mem _ (F.expDer_mem hη _)) (fun ρ hρ v t => ?_) fun w => ?_
  · obtain ⟨-, -, m, hm⟩ := ground_symmetry hS hN hΩ
    exact ⟨_, Sphere.rotMatrix_mulVec hm θ⟩
  · simpa only [one_smul] using F.tendsto_comm_rot hη hρ θ (Complex.exp (θ * Complex.I * t) * v)
  · refine ⟨Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)), w / (Real.sqrt 2 : ℂ), ?_, ?_⟩
    · rw [rotCurve, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      exact F.field_coherentState hη w
    · have h : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) * w) = Complex.normSq w := by
        rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
        ring
      rw [rotate_coherentState, F.field_coherentState hη, rotCurve, h, Complex.ofReal_one, mul_one,
        mul_div_assoc]

omit hη hS hlim in
/-- The field is conjugate linear. -/
lemma field_const_mul (c : ℂ) (ψ : ℂ → ℂ) :
    F.field η (fun z => c * ψ z) = conj c • F.field η ψ := by
  have h : ∀ χ : ℂ → ℂ, braket (fun z => c * ψ z) χ = conj c * braket ψ χ := fun χ => by
    unfold braket
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [map_mul, mul_assoc])
  unfold field
  rw [← tsum_const_smul'']
  exact tsum_congr fun x => by rw [h, mul_smul]

omit hS hlim in
/-- The field of a translated coherent state, on the curve at time one. -/
private lemma field_magTrans_coherentState (a w : ℂ) :
    F.field η (magTrans a (coherentState w)) =
      Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)) •
        F.transCurve η (conj a / (Real.sqrt 2 : ℂ)) (w / (Real.sqrt 2 : ℂ)) 1 := by
  have h1 : magTrans a (coherentState w) =
      fun z => Complex.exp ((conj a * w - a * conj w) / 4) * coherentState (w + a) z := by
    ext z
    exact sec2_lll_geometry_and_v1_resolution.2.2.2.2.2.2.2.1 a w z
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h3 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h4 : w / (Real.sqrt 2 : ℂ) + ((1 : ℝ) : ℂ) * conj (conj a / (Real.sqrt 2 : ℂ)) =
      (w + a) / (Real.sqrt 2 : ℂ) := by
    rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal, Complex.ofReal_one]
    ring
  rw [h1, field_const_mul, F.field_coherentState hη, transCurve, h4, smul_smul, smul_smul,
    ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have h5 : conj a / (Real.sqrt 2 : ℂ) * (w / (Real.sqrt 2 : ℂ)) = conj a * w / 2 := by
    rw [div_mul_div_comm, h2]
  have h6 : conj a / (Real.sqrt 2 : ℂ) * conj (conj a / (Real.sqrt 2 : ℂ)) = conj a * a / 2 := by
    rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal, div_mul_div_comm, h2]
  rw [h5, h6, ← Complex.mul_conj, ← Complex.mul_conj]
  simp only [map_div₀, map_sub, map_mul, map_add, Complex.conj_conj, map_ofNat, Complex.ofReal_one]
  ring

/-- The clean limit state is invariant under magnetic translations. -/
theorem cleanLimit_translation (a : ℂ) : F.IsInvariant η ω₀ (magTrans a) := by
  set β : ℂ := conj a / (Real.sqrt 2 : ℂ) with hβ
  refine F.isInvariant_of_curve hη hS hlim (isLLLIsometry_magTrans a)
    (T := fun q => Sphere.secondQuant q (Sphere.transMatrix q β))
    (fun q => Sphere.transMatrix_skew q β) (fun N hN Ω hΩ => ?_)
    (x := F.transCurve η β)
    (g := fun v t => Complex.exp (-(β * v * t) - β * conj β * (t : ℂ) ^ 2 / 2))
    (u := fun v t => v + t * conj β) (F.hasDerivAt_transCurve hη β) (fun v t => rfl)
    (fun v t => SMulMemClass.smul_mem _ (sub_mem (SMulMemClass.smul_mem _ (F.expDer_mem hη _))
      (SMulMemClass.smul_mem _ (F.expSum_mem hη _)))) (fun ρ hρ v t => ?_) fun w => ?_
  · obtain ⟨h1, h2, -⟩ := ground_symmetry hS hN hΩ
    exact ⟨0, Sphere.transMatrix_mulVec h1 h2 β⟩
  · exact (F.tendsto_comm_trans hη hρ β (v + t * conj β)).const_smul _
  · refine ⟨Complex.exp (-((Complex.normSq w : ℝ) / 4 : ℂ)), w / (Real.sqrt 2 : ℂ), ?_,
      F.field_magTrans_coherentState hη a w⟩
    rw [F.field_coherentState hη, transCurve]
    simp

/-- The density matrix in the orbitals: `N/(q+1) = N/(3N-2) → 1/3`. -/
private lemma limit_hop {Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N)}
    {ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} {ω : 𝔅 →L[ℂ] ℂ}
    (hΩ : ∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
      (1 / 25) (Ω N)) (hρ : ∀ q, F.IsEmbedding η (ρ q))
    (hω : ∀ A ∈ F.lllAlgebra η, Tendsto (fun N => F.sphereCLM η (Ω N) A) atTop (𝓝 (ω A)))
    (i l : ℕ) : ω (star (F.orb η i) * F.orb η l) = if i = l then 1 / 3 else 0 := by
  have hmem : star (F.orb η i) * F.orb η l ∈ F.lllAlgebra η :=
    mul_mem (star_mem (F.orb_mem i)) (F.orb_mem l)
  refine tendsto_nhds_unique (hω _ hmem) ?_
  have h1 : Tendsto (fun N : ℕ => if i = l then (N : ℂ) / ((Sphere.laughlinFlux N : ℂ) + 1) else 0)
      atTop (𝓝 (if i = l then 1 / 3 else 0)) := by
    by_cases h : i = l
    · simp only [h, ite_true]
      have h2 : Tendsto (fun N : ℕ => ((1 / (3 - 2 / (N : ℝ)) : ℝ) : ℂ)) atTop (𝓝 (1 / 3)) := by
        have h3 := ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_sub 3).inv₀ (by norm_num)
        have h4 := (Complex.continuous_ofReal.tendsto _).comp h3
        simpa [Function.comp_def] using h4
      refine h2.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have h3 : (Sphere.laughlinFlux N : ℂ) + 1 = 3 * N - 2 := by
        rw [Sphere.laughlinFlux, Nat.cast_mul, Nat.cast_sub hN]
        push_cast
        ring
      have h4 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      beta_reduce
      rw [h3]
      push_cast
      rw [show (3 : ℂ) - 2 / N = (3 * N - 2) / N by field_simp, one_div_div]
    · simp only [h, ite_false]
      exact tendsto_const_nhds
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop NStar,
    tendsto_laughlinFlux.eventually_ge_atTop (max i l)] with N hN hq
  have hi : i < Sphere.laughlinFlux N + 1 := Nat.lt_succ_of_le ((le_max_left _ _).trans hq)
  have hl : l < Sphere.laughlinFlux N + 1 := Nat.lt_succ_of_le ((le_max_right _ _).trans hq)
  obtain ⟨h2, h3, m, h4⟩ := ground_symmetry hS hN (hΩ N hN)
  have h5 := Sphere.hop_expect (hΩ N hN).1 (hΩ N hN).2.1 h2 h3 h4 ⟨i, hi⟩ ⟨l, hl⟩
  rw [← F.sphereState_carHom hη (ρ _) (hρ _), map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    hρ _ ⟨i, hi⟩, hρ _ ⟨l, hl⟩] at h5
  simp only [Fin.mk.injEq] at h5
  exact h5.symm

/-- The one-particle density matrix of the clean limit state is `Π/3`. -/
theorem cleanLimit_densityMatrix {f g : ℂ → ℂ} (hf : IsLLL f) (hg : IsLLL g) (A : F.lllAlgebra η)
    (hA : (A : 𝔅) = star (F.field η f) * F.field η g) : ω₀ A = 1 / 3 * braket g f := by
  obtain ⟨Ω, ρ, ω, hΩ, hρ, hω, -, hlim'⟩ := F.exists_setup hη hS hlim
  have h1 := F.limit_hop hη hS hlim hΩ hρ hlim'
  have h2 : ∀ i, ω (star (F.orb η i) * F.field η g) =
      1 / 3 * conj (braket (fockBargmann i) g) := fun i => by
    have h3 := (F.hasSum_field_coeff hη hg).mapL
      (ω.comp (ContinuousLinearMap.mul ℂ 𝔅 (star (F.orb η i))))
    refine h3.unique ?_
    have h4 := hasSum_ite_eq i (1 / 3 * conj (braket (fockBargmann i) g))
    refine h4.congr_fun fun j => ?_
    change ω (star (F.orb η i) * (conj (braket (fockBargmann j) g) • F.orb η j)) = _
    rw [mul_smul_comm, map_smul, h1, smul_eq_mul]
    by_cases h : j = i
    · subst h
      simp only [ite_true]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, mul_zero]
  have h3 := (F.hasSum_field_coeff hη hf).star.mapL
    (ω.comp ((ContinuousLinearMap.mul ℂ 𝔅).flip (F.field η g)))
  rw [← hω A, hA]
  refine h3.unique (((hasSum_braket hg hf).mul_left (1 / 3)).congr_fun fun j => ?_)
  change ω (star (conj (braket (fockBargmann j) f) • F.orb η j) * F.field η g) = _
  rw [star_smul, Complex.star_def, Complex.conj_conj, smul_mul_assoc, map_smul, h2, smul_eq_mul]
  ring

end SlotFermions

end LaughlinFQHE.Plane
