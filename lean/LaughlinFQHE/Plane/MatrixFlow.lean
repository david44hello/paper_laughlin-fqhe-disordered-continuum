/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.FlowLimit
public import LaughlinFQHE.Plane.Embedding
public import LaughlinFQHE.Sphere.PinTransport

/-! # Flows of matrices and their images in the slot algebra -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators Matrix ComplexConjugate Topology
open MeasureTheory Filter Abstract Sphere

variable {q : ℕ}

/-- Every Fock operator is the sum of its entries times matrix units. -/
private lemma matrix_eq_sum_single (M : FockOp q) :
    M = ∑ S : Occ q, ∑ T : Occ q, M S T • Matrix.single S T (1 : ℂ) := by
  ext A B
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single A]
  · rw [Finset.sum_eq_single B]
    · simp
    · intro T _ hT; simp [hT, Ne.symm hT]
    · intro hB; exact absurd (Finset.mem_univ B) hB
  · intro S _ hS
    exact Finset.sum_eq_zero fun T _ => by simp [hS, Ne.symm hS]
  · intro hA; exact absurd (Finset.mem_univ A) hA

/-- `FockOp q` is finite-dimensional over `ℂ`. -/
private lemma finiteDimensional_fockOp : FiniteDimensional ℂ (FockOp q) := by
  let e : (Occ q → Occ q → ℂ) ≃ₗ[ℂ] FockOp q :=
    { toFun := fun f => f
      invFun := fun M => M
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

open scoped Matrix.Norms.L2Operator in
/-- A matrix family with continuous entries is continuous in the L2 operator norm. -/
private lemma continuous_l2Op_of_entries {K : ℝ → FockOp q}
    (hK : ∀ S T, Continuous fun s => K s S T) : Continuous K := by
  have hEq : K = fun s => ∑ S : Occ q, ∑ T : Occ q, K s S T • Matrix.single S T (1 : ℂ) := by
    funext s; exact matrix_eq_sum_single (K s)
  rw [hEq]
  exact continuous_finset_sum _ fun S _ => continuous_finset_sum _ fun T _ =>
    (hK S T).smul continuous_const

open scoped Matrix.Norms.L2Operator in
/-- Evaluating a matrix at a fixed entry is continuous in the L2 operator norm. -/
private def entryCLM (S T : Occ q) : FockOp q →L[ℂ] ℂ :=
  haveI : FiniteDimensional ℂ (FockOp q) := finiteDimensional_fockOp
  let f : FockOp q →ₗ[ℂ] ℂ :=
    { toFun := fun M => M S T
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  { toLinearMap := f, cont := f.continuous_of_finiteDimensional }

open scoped Matrix.Norms.L2Operator in
/-- Application of `entryCLM` evaluates the `(S, T)` matrix entry. -/
private lemma entryCLM_apply (S T : Occ q) (M : FockOp q) : entryCLM S T M = M S T := rfl

open scoped Matrix.Norms.L2Operator in
/-- Evaluating a matrix at a fixed entry is `ℝ`-linear and continuous in the L2 operator norm. -/
private def entryCLMReal (S T : Occ q) : FockOp q →L[ℝ] ℂ :=
  { toFun := fun M => M S T
    map_add' := fun _ _ => rfl
    map_smul' := fun r M => by
      simp only [RingHom.id_apply, ← Complex.coe_smul]
      simpa only [entryCLM_apply] using map_smul (entryCLM S T) (r : ℂ) M
    cont := (entryCLM S T).continuous }

open scoped Matrix.Norms.L2Operator in
/-- Application of `entryCLMReal` evaluates the `(S, T)` matrix entry. -/
private lemma entryCLMReal_apply (S T : Occ q) (M : FockOp q) :
    entryCLMReal S T M = M S T := rfl

open scoped Matrix.Norms.L2Operator in
/-- Existence of a unitary matrix flow via the C*-algebra propagator on `FockOp q`. -/
private lemma exists_matrixFlow_aux {K : ℝ → FockOp q}
    (hK : ∀ S T, Continuous fun s => K s S T) (hs : ∀ s, (K s).IsHermitian) :
    ∃ U : ℝ → FockOp q, IsMatrixFlow K U ∧ ∀ s, (U s)ᴴ * U s = 1 := by
  have hKc : Continuous K := continuous_l2Op_of_entries hK
  have hKsa : ∀ s, IsSelfAdjoint (K s) := fun s => hs s
  obtain ⟨W, hW0, hWunit, hWderiv, _⟩ := exists_propagator hKc hKsa
  have hProp : IsPropagator K W := ⟨hW0, hWunit, hWderiv⟩
  refine ⟨fun s => (W s)ᴴ, ⟨by simp [hW0], fun s S T => ?_⟩, fun s => ?_⟩
  · have hStar : HasDerivAt (fun r => (W r)ᴴ) (-(Complex.I • (K s * (W s)ᴴ))) s := by
      simpa only [Matrix.star_eq_conjTranspose] using hProp.hasDerivAt_star hKsa s
    have hEnt := (entryCLMReal S T).hasFDerivAt.comp_hasDerivAt s hStar
    simp only [Function.comp_def, entryCLMReal_apply] at hEnt
    simpa only [neg_smul] using hEnt
  · dsimp only
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact hProp.mul_star_self s

/-- A continuous family of self-adjoint matrices generates a unitary flow `U' = -i K U`. -/
theorem exists_matrixFlow {K : ℝ → FockOp q} (hK : ∀ S T, Continuous fun s => K s S T)
    (hs : ∀ s, (K s).IsHermitian) : ∃ U : ℝ → FockOp q, IsMatrixFlow K U ∧ ∀ s, (U s)ᴴ * U s = 1 :=
  exists_matrixFlow_aux hK hs

open scoped Matrix.Norms.L2Operator in
/-- The matrix Heisenberg evolution equals the C*-algebra evolution `evolve`. -/
private lemma heisenberg_eq_evolve (A M : FockOp q) (t : ℝ) :
    NormedSpace.exp (((t : ℂ) * Complex.I) • A) * M *
      NormedSpace.exp (-((t : ℂ) * Complex.I) • A) = evolve A t M := by
  simp only [evolve, expI, Complex.real_smul, ← Complex.coe_smul, smul_smul,
    Complex.ofReal_neg, mul_neg, neg_mul, neg_smul, mul_comm Complex.I (t : ℂ)]

open scoped Matrix.Norms.L2Operator in
/-- Entrywise bound for the Heisenberg evolution of `M` by a self-adjoint matrix `A`. -/
private lemma norm_heisenberg_entry_le {A M : FockOp q} (hA : A.IsHermitian) (t : ℝ)
    (S T : Occ q) :
    ‖(NormedSpace.exp (((t : ℂ) * Complex.I) • A) * M *
      NormedSpace.exp (-((t : ℂ) * Complex.I) • A)) S T‖ ≤ ‖entryCLM S T‖ * ‖M‖ := by
  rw [heisenberg_eq_evolve]
  calc ‖(evolve A t M) S T‖
      = ‖entryCLM S T (evolve A t M)‖ := by rw [entryCLM_apply]
    _ ≤ ‖entryCLM S T‖ * ‖evolve A t M‖ := (entryCLM S T).le_opNorm _
    _ = ‖entryCLM S T‖ * ‖M‖ := by rw [norm_evolve hA t M]

open scoped Matrix.Norms.L2Operator in
/-- Each entry of `j(t) e^{itA} M e^{-itA}` is integrable when `A` is self-adjoint and `j` is integrable. -/
private lemma integrable_heisenberg_entry {A M : FockOp q} (hA : A.IsHermitian) {j : ℝ → ℝ}
    (hj : Integrable j) (S T : Occ q) :
    Integrable fun t : ℝ => (j t : ℂ) *
      (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * M *
        NormedSpace.exp (-((t : ℂ) * Complex.I) • A)) S T := by
  letI : NormedAlgebra ℚ (FockOp q) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : Continuous fun t : ℝ => NormedSpace.exp (((t : ℂ) * Complex.I) • A) :=
    NormedSpace.exp_continuous.comp
      ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)
  have h2 : Continuous fun t : ℝ => NormedSpace.exp (-((t : ℂ) * Complex.I) • A) :=
    NormedSpace.exp_continuous.comp
      (((Complex.continuous_ofReal.mul continuous_const).neg).smul continuous_const)
  have hcont : Continuous fun t : ℝ =>
      (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * M *
        NormedSpace.exp (-((t : ℂ) * Complex.I) • A)) S T :=
    (entryCLM S T).continuous.comp ((h1.mul continuous_const).mul h2)
  refine (hj.norm.mul_const (‖entryCLM S T‖ * ‖M‖)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hj.aestronglyMeasurable).mul
      hcont.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  have hnorm : ‖(j t : ℂ)‖ = ‖j t‖ := by simp [Real.norm_eq_abs]
  rw [norm_mul, hnorm]
  exact mul_le_mul_of_nonneg_left (norm_heisenberg_entry_le hA t S T) (norm_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- For fixed `t`, each entry of `j(t) e^{itA(s)} M(s) e^{-itA(s)}` is continuous in `s`. -/
private lemma continuous_heisenberg_entry_param {A M : ℝ → FockOp q}
    (hAc : Continuous A) (hMc : Continuous M) (j : ℝ → ℝ) (t : ℝ) (S T : Occ q) :
    Continuous fun s => (j t : ℂ) *
      (NormedSpace.exp (((t : ℂ) * Complex.I) • A s) * M s *
        NormedSpace.exp (-((t : ℂ) * Complex.I) • A s)) S T := by
  letI : NormedAlgebra ℚ (FockOp q) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : Continuous fun s => NormedSpace.exp (((t : ℂ) * Complex.I) • A s) :=
    NormedSpace.exp_continuous.comp
      ((continuous_const : Continuous fun _ : ℝ => (t : ℂ) * Complex.I).smul hAc)
  have h2 : Continuous fun s => NormedSpace.exp (-((t : ℂ) * Complex.I) • A s) :=
    NormedSpace.exp_continuous.comp
      ((continuous_const : Continuous fun _ : ℝ => -((t : ℂ) * Complex.I)).smul hAc)
  exact (continuous_const : Continuous fun _ : ℝ => (j t : ℂ)).mul
    ((entryCLM S T).continuous.comp ((h1.mul hMc).mul h2))

open scoped Matrix.Norms.L2Operator in
/-- Continuity of the entries of `filterOp (A s) (M s) j` in `s` via dominated convergence. -/
private lemma continuous_filterOp_aux {A M : ℝ → FockOp q}
    (hA : ∀ S T, Continuous fun s => A s S T) (hM : ∀ S T, Continuous fun s => M s S T)
    (hs : ∀ s, (A s).IsHermitian) {j : ℝ → ℝ} (hj : Integrable j) (S T : Occ q) :
    Continuous fun s => filterOp (A s) (M s) j S T := by
  have hAc : Continuous A := continuous_l2Op_of_entries hA
  have hMc : Continuous M := continuous_l2Op_of_entries hM
  refine continuous_iff_continuousAt.mpr fun s₀ => ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).exists_bound_of_continuousOn
    hMc.continuousOn
  have hbound : ∀ᶠ s in 𝓝 s₀, ∀ᵐ t,
      ‖(j t : ℂ) * (NormedSpace.exp (((t : ℂ) * Complex.I) • A s) * M s *
        NormedSpace.exp (-((t : ℂ) * Complex.I) • A s)) S T‖ ≤
        ‖j t‖ * (‖entryCLM S T‖ * C) := by
    filter_upwards [Icc_mem_nhds (show s₀ - 1 < s₀ by linarith)
      (show s₀ < s₀ + 1 by linarith)] with s hs_mem
    refine Eventually.of_forall fun t => ?_
    have hnorm : ‖(j t : ℂ)‖ = ‖j t‖ := by simp [Real.norm_eq_abs]
    rw [norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_left
      ((norm_heisenberg_entry_le (hs s) t S T).trans
        (mul_le_mul_of_nonneg_left (hC s hs_mem) (norm_nonneg _)))
      (norm_nonneg _)
  exact continuousAt_of_dominated
    (bound := fun t => ‖j t‖ * (‖entryCLM S T‖ * C))
    (Eventually.of_forall fun s =>
      (integrable_heisenberg_entry (hs s) hj S T).aestronglyMeasurable)
    hbound
    (hj.norm.mul_const (‖entryCLM S T‖ * C))
    (Eventually.of_forall fun t => (continuous_heisenberg_entry_param hAc hMc j t S T).continuousAt)

/-- The entries of `∫ j(t) e^{itA(s)} M(s) e^{-itA(s)} dt` are continuous in `s`. -/
theorem continuous_filterOp {A M : ℝ → FockOp q} (hA : ∀ S T, Continuous fun s => A s S T)
    (hM : ∀ S T, Continuous fun s => M s S T) (hs : ∀ s, (A s).IsHermitian) {j : ℝ → ℝ}
    (hj : Integrable j) (S T : Occ q) : Continuous fun s => filterOp (A s) (M s) j S T :=
  continuous_filterOp_aux hA hM hs hj S T

open scoped Matrix.Norms.L2Operator in
/-- The Heisenberg evolution of a self-adjoint matrix by a self-adjoint generator is self-adjoint. -/
private lemma heisenberg_isHermitian {A M : FockOp q} (hA : A.IsHermitian) (hM : M.IsHermitian)
    (t : ℝ) :
    (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * M *
      NormedSpace.exp (-((t : ℂ) * Complex.I) • A)).IsHermitian := by
  change star _ = _
  rw [heisenberg_eq_evolve, ← evolve_star hA t M]
  exact congr_arg (evolve A t) hM

/-- `∫ j(t) e^{itA} M e^{-itA} dt` is self-adjoint if `A` and `M` are. -/
theorem filterOp_isHermitian {A M : FockOp q} (hA : A.IsHermitian) (hM : M.IsHermitian) (j : ℝ → ℝ) :
    (filterOp A M j).IsHermitian := by
  ext S T
  simp only [Matrix.conjTranspose_apply, filterOp, Complex.star_def]
  rw [← integral_conj]
  congr 1; funext t
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  have hH := congr_fun (congr_fun (heisenberg_isHermitian hA hM t) S) T
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using hH

variable {𝔅 : Type} [CStarAlgebra 𝔅] (ρ : FockOp q →⋆ₐ[ℂ] 𝔅)

/-- A *-homomorphism intertwines the matrix Heisenberg evolution with `evolve`. -/
private lemma map_heisenberg (A M : FockOp q) (t : ℝ) :
    ρ (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * M *
      NormedSpace.exp (-((t : ℂ) * Complex.I) • A)) = evolve (ρ A) t (ρ M) := by
  simp only [evolve, expI, map_mul, map_matrix_exp, map_smul, map_neg, Complex.real_smul,
    ← Complex.coe_smul, smul_smul, Complex.ofReal_neg, mul_neg, neg_mul, neg_smul,
    mul_comm Complex.I (t : ℂ)]

/-- The image of the filtered operator is the filtered image. -/
theorem embedding_filterOp {A M : FockOp q} (hA : A.IsHermitian) {j : ℝ → ℝ} (hj : Integrable j) :
    ρ (filterOp A M j) = ∫ t, j t • evolve (ρ A) t (ρ M) := by
  let G : ℝ → FockOp q := fun t => (j t : ℂ) •
    (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * M *
      NormedSpace.exp (-((t : ℂ) * Complex.I) • A))
  have hG : ∀ S T, Integrable (fun t => G t S T) := fun S T => by
    simpa only [G, Matrix.smul_apply, smul_eq_mul] using integrable_heisenberg_entry hA hj S T
  have hM : ∀ S T, filterOp A M j S T = ∫ t, G t S T := fun S T => by
    simp only [G, filterOp, Matrix.smul_apply, smul_eq_mul]
  rw [(map_integral ρ hG hM).2]
  congr 1; funext t
  dsimp only [G]
  rw [map_smul, Complex.coe_smul, map_heisenberg]

/-- Differentiating a complex scalar function times a constant element of a C*-algebra. -/
private lemma hasDerivAt_complex_smul_const {c : ℝ → ℂ} {c' : ℂ} {s : ℝ}
    (hc : HasDerivAt c c' s) (v : 𝔅) :
    HasDerivAt (fun r => c r • v) (c' • v) s := by
  let L : ℂ →L[ℝ] 𝔅 :=
    { toFun := fun z => z • v
      map_add' := fun x y => add_smul x y v
      map_smul' := fun r x => by
        rw [RingHom.id_apply, Complex.real_smul, ← Complex.coe_smul, smul_smul]
      cont := continuous_id.smul continuous_const }
  exact L.hasFDerivAt.comp_hasDerivAt s hc

/-- Derivative of a finite sum of real-differentiable functions. -/
private lemma hasDerivAt_finset_sum {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (t : Finset ι) {f : ι → ℝ → E}
    {f' : ι → E} {s : ℝ} (hf : ∀ i ∈ t, HasDerivAt (f i) (f' i) s) :
    HasDerivAt (fun r => ∑ i ∈ t, f i r) (∑ i ∈ t, f' i) s := by
  induction t using Finset.induction with
  | empty => simpa using hasDerivAt_const s (0 : E)
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Differentiating `star` of a differentiable curve in a C*-algebra. -/
private lemma hasDerivAt_star_curve {f : ℝ → 𝔅} {f' : 𝔅} {s : ℝ}
    (hf : HasDerivAt f f' s) : HasDerivAt (fun r => star (f r)) (star f') s := by
  let L : 𝔅 →L[ℝ] 𝔅 :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, ← Complex.coe_smul, star_smul,
          Complex.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  exact L.hasFDerivAt.comp_hasDerivAt s hf

/-- A solution of `W' = i W G`, `W(0) = 1` for continuous self-adjoint `G` is a propagator. -/
private lemma isPropagator_of_deriv {G W : ℝ → 𝔅} (hGc : Continuous G)
    (hGsa : ∀ s, IsSelfAdjoint (G s)) (hW0 : W 0 = 1)
    (hWd : ∀ s, HasDerivAt W (Complex.I • (W s * G s)) s) : IsPropagator G W := by
  obtain ⟨W₀, h0, hunit, hderiv, _⟩ := exists_propagator hGc hGsa
  have hProp : IsPropagator G W₀ := ⟨h0, hunit, hderiv⟩
  have hprod : ∀ s, HasDerivAt (fun r => W r * star (W₀ r)) 0 s := fun s => by
    have hmul := (hWd s).mul (hProp.hasDerivAt_star hGsa s)
    have hzero : Complex.I • (W s * G s) * star (W₀ s) +
        W s * -(Complex.I • (G s * star (W₀ s))) = 0 := by
      rw [smul_mul_assoc, mul_neg, mul_smul_comm, mul_assoc, add_neg_cancel]
    rwa [hzero] at hmul
  have heq : ∀ s, W s = W₀ s := fun s => by
    have hconst := is_const_of_deriv_eq_zero (fun r => (hprod r).differentiableAt)
      (fun r => (hprod r).deriv) s 0
    simp only [hW0, h0, star_one, mul_one] at hconst
    calc W s = W s * (star (W₀ s) * W₀ s) := by rw [hProp.star_mul_self s, mul_one]
      _ = (W s * star (W₀ s)) * W₀ s := by rw [mul_assoc]
      _ = W₀ s := by rw [hconst, one_mul]
  exact ⟨hW0, fun s => by rw [heq s]; exact hunit s, hWd⟩

/-- The image of a matrix flow is a propagator. -/
theorem embedding_matrixFlow {K U : ℝ → FockOp q} (hK : ∀ S T, Continuous fun s => K s S T)
    (hs : ∀ s, (K s).IsHermitian) (hU : IsMatrixFlow K U) :
    Continuous (fun s => ρ (K s)) ∧ (∀ s, IsSelfAdjoint (ρ (K s))) ∧
      IsPropagator (fun s => ρ (K s)) fun s => star (ρ (U s)) := by
  have hKc : Continuous fun s => ρ (K s) := by
    have hEq : (fun s => ρ (K s)) =
        fun s => ∑ S : Occ q, ∑ T : Occ q, K s S T • ρ (Matrix.single S T 1) := by
      funext s; exact map_eq_sum ρ (K s)
    rw [hEq]
    exact continuous_finset_sum _ fun S _ => continuous_finset_sum _ fun T _ =>
      (hK S T).smul continuous_const
  have hKsa : ∀ s, IsSelfAdjoint (ρ (K s)) := fun s => by
    change star (ρ (K s)) = ρ (K s)
    rw [← map_star, Matrix.star_eq_conjTranspose, hs s]
  have hWd : ∀ s, HasDerivAt (fun r => star (ρ (U r)))
      (Complex.I • (star (ρ (U s)) * ρ (K s))) s := fun s => by
    have hρU : HasDerivAt (fun r => ρ (U r)) (ρ (-Complex.I • (K s * U s))) s := by
      have hEq : (fun r => ρ (U r)) =
          fun r => ∑ S : Occ q, ∑ T : Occ q, U r S T • ρ (Matrix.single S T 1) := by
        funext r; exact map_eq_sum ρ (U r)
      rw [hEq, map_eq_sum ρ (-Complex.I • (K s * U s))]
      exact hasDerivAt_finset_sum Finset.univ fun S _ =>
        hasDerivAt_finset_sum Finset.univ fun T _ =>
          hasDerivAt_complex_smul_const (hU.deriv s S T) (ρ (Matrix.single S T 1))
    have hstar := hasDerivAt_star_curve hρU
    have hval : star (ρ (-Complex.I • (K s * U s))) =
        Complex.I • (star (ρ (U s)) * ρ (K s)) := by
      simp only [neg_smul, map_neg, map_smul, map_mul, star_neg, star_smul, star_mul,
        (hKsa s).star_eq, Complex.star_def, Complex.conj_I, neg_neg]
    rwa [hval] at hstar
  refine ⟨hKc, hKsa, isPropagator_of_deriv hKc hKsa ?_ hWd⟩
  rw [hU.zero, map_one, star_one]

end LaughlinFQHE.Plane
