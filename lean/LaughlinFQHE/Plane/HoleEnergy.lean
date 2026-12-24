/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.BulkGap
public import LaughlinFQHE.Plane.CleanLimitState
public import LaughlinFQHE.Plane.CoherentLimit
public import LaughlinFQHE.Plane.ExcitedLimit
public import LaughlinFQHE.Plane.GroundLimit
public import LaughlinFQHE.Plane.InvarianceCore
public import LaughlinFQHE.Plane.Main11
public import LaughlinFQHE.Plane.SignLocal
public import LaughlinFQHE.Plane.SphereApproximant

/-! # Limits of zero modes are ground states with zero energy density -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Matrix Topology
open MeasureTheory Filter Abstract

-- The quadratic form of `Mᴴ * M` equals the squared norm of `M *ᵥ Ω`.
private lemma qf_conjTranspose_mul_self {q : ℕ} (M : Sphere.FockOp q) (Ω : Sphere.FockVec q) :
    Sphere.qf (Mᴴ * M) Ω = Sphere.sqNorm (M *ᵥ Ω) := by
  have h : ∀ v : Sphere.FockVec q, star Ω ⬝ᵥ (Mᴴ *ᵥ v) = star (M *ᵥ Ω) ⬝ᵥ v := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    ring
  rw [Sphere.qf, Sphere.sqNorm, Sphere.signPart_mulVec_assoc, h]

-- The quadratic form distributes over finite sums of operators.
private lemma qf_sum {q : ℕ} (s : Finset ℕ) (M : ℕ → Sphere.FockOp q) (Ω : Sphere.FockVec q) :
    Sphere.qf (∑ r ∈ s, M r) Ω = ∑ r ∈ s, Sphere.qf (M r) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Sphere.qf]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Sphere.qf_add, ih]

-- Every `V₁` pair annihilator kills any zero mode of the clean sphere Hamiltonian.
private lemma pairAnnihilate_mulVec_eq_zero {q : ℕ} {Ω : Sphere.FockVec q}
    (hH : Sphere.hamiltonian q *ᵥ Ω = 0) {p : ℕ} (hp : p < 2 * q - 1) :
    Sphere.pairAnnihilate q p *ᵥ Ω = 0 := by
  have hsum : ∑ r ∈ Finset.range (2 * q - 1),
      Sphere.sqNorm (Sphere.pairAnnihilate q r *ᵥ Ω) = 0 := by
    have h0 : Sphere.qf (Sphere.hamiltonian q) Ω = 0 := by
      simp [Sphere.qf, hH]
    rw [Sphere.hamiltonian, qf_sum] at h0
    have hcongr : ∑ r ∈ Finset.range (2 * q - 1),
        Sphere.qf ((Sphere.pairAnnihilate q r)ᴴ * Sphere.pairAnnihilate q r) Ω =
        ∑ r ∈ Finset.range (2 * q - 1),
          Sphere.sqNorm (Sphere.pairAnnihilate q r *ᵥ Ω) :=
      Finset.sum_congr rfl fun r _ => qf_conjTranspose_mul_self (Sphere.pairAnnihilate q r) Ω
    linarith
  have hterm0 : Sphere.sqNorm (Sphere.pairAnnihilate q p *ᵥ Ω) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Sphere.sqNorm_nonneg _).mp
      hsum p (Finset.mem_range.mpr hp)
  by_contra hne
  exact (Sphere.sqNorm_pos hne).ne' hterm0

-- On the Lambert disk, the sphere pair operator annihilates every zero mode of the clean Hamiltonian.
private lemma sphere_pair_mulVec_eq_zero {q : ℕ} {Ω : Sphere.FockVec q} {z : ℂ}
    (hz : ‖z‖ ^ 2 < 2 * (q : ℝ)) (hH : Sphere.hamiltonian q *ᵥ Ω = 0) :
    (Sphere.fieldOp q (Sphere.excitedVec q z) * Sphere.fieldOp q (Sphere.coherentVec q z)) *ᵥ Ω =
      0 := by
  have hq0 : (0 : ℝ) < q := by
    by_contra h
    have h1 := sq_nonneg ‖z‖
    linarith [not_lt.mp h]
  have hq : 1 ≤ q := by exact_mod_cast hq0
  -- `‖L_w Ω‖²` is continuous, nonnegative and has the integral zero over the disk
  set L : ℂ → Sphere.FockOp q := fun w => Sphere.pairOp q w with hL
  have hf : ∀ u : ℂ → ℕ → ℂ, (∀ j, Continuous fun w => u w j) →
      Continuous fun w => Sphere.fieldOp q (u w) := fun u hu => by
    unfold Sphere.fieldOp
    exact continuous_finsetSum _ fun j _ => (Complex.continuous_conj.comp (hu j)).smul continuous_const
  have hLc : Continuous L := (hf _ (continuous_excitedVec' q)).matrix_mul (hf _ (continuous_coherentVec' q))
  set G : ℂ → ℝ := fun w => Sphere.sqNorm (L w *ᵥ Ω) with hG
  have hGc : Continuous G := by
    have h1 : Continuous fun w => L w *ᵥ Ω := hLc.matrix_mulVec continuous_const
    unfold G Sphere.sqNorm
    exact Complex.continuous_re.comp (h1.star.dotProduct h1)
  have hG0 : ∀ w, 0 ≤ G w := fun w => Sphere.sqNorm_nonneg _
  have hGeq : ∀ w, (G w : ℂ) = ∑ S, ∑ T, star (Ω S) * (((L w)ᴴ * L w) S T * Ω T) := fun w => by
    have h1 := qf_conjTranspose_mul_self (L w) Ω
    have h2 : (Sphere.qf ((L w)ᴴ * L w) Ω : ℂ) = star Ω ⬝ᵥ (((L w)ᴴ * L w) *ᵥ Ω) :=
      (Sphere.dot_mulVec_eq_qf (Matrix.isHermitian_conjTranspose_mul_self (L w)) Ω).symm
    change ((Sphere.sqNorm (L w *ᵥ Ω) : ℝ) : ℂ) = _
    rw [← h1, h2]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  set disk := Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))) with hdisk
  have hent : ∀ S T, IntegrableOn (fun w => ((L w)ᴴ * L w) S T) disk := fun S T => by
    have h1 : Continuous fun w => ((L w)ᴴ * L w) S T :=
      ((hLc.matrix_conjTranspose).matrix_mul hLc).matrix_elem S T
    exact (h1.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) (Real.sqrt (2 * (q : ℝ))))).mono_set
      Metric.ball_subset_closedBall
  have hint : ∫ w in disk, G w = 0 := by
    have h1 : ((∫ w in disk, G w : ℝ) : ℂ) = ∑ S, ∑ T, star (Ω S) * ((∫ w in disk, ((L w)ᴴ * L w) S T) * Ω T) := by
      rw [← integral_complex_ofReal]
      simp only [hGeq]
      rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun T _ => ((hent S T).mul_const _).const_mul _]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [integral_finsetSum _ fun T _ => ((hent S T).mul_const _).const_mul _]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [integral_const_mul, integral_mul_const]
    set c : ℂ := (((2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ)) : ℝ) : ℂ) with hc
    have hc0 : c ≠ 0 := by
      have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have h3 : 0 < (2 * (q : ℝ) - 1) / (2 * Real.pi * (q : ℝ)) := div_pos (by linarith) (by positivity)
      exact Complex.ofReal_ne_zero.mpr h3.ne'
    have h2 : c * ((∫ w in disk, G w : ℝ) : ℂ) = star Ω ⬝ᵥ (Sphere.hamiltonian q *ᵥ Ω) := by
      rw [h1, Finset.mul_sum]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
      rw [Sphere.hamiltonian_eq_integral hq S T]
      ring
    rw [hH, dotProduct_zero] at h2
    exact_mod_cast (mul_eq_zero.mp h2).resolve_left hc0
  have hae : G =ᵐ[volume.restrict disk] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hG0)
      ((hGc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) (Real.sqrt (2 * (q : ℝ))))).mono_set
        Metric.ball_subset_closedBall)).mp hint
  have hon : Set.EqOn G 0 disk :=
    Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hGc.continuousOn continuousOn_const
  have hz' : z ∈ disk := by
    rw [hdisk, mem_ball_zero_iff]
    exact Real.lt_sqrt_of_sq_lt hz
  have h1 : G z = 0 := hon hz'
  by_contra hne
  exact (Sphere.sqNorm_pos hne).ne' h1

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

section Aux

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ}

-- The sphere state of the zero Fock vector vanishes on every observable.
private lemma sphereState_zero {q : ℕ} (A : 𝔅) :
    F.sphereState η (0 : Sphere.FockVec q) A = 0 := by
  have hzero : ∀ S : Sphere.Occ q, (0 : Sphere.FockVec q) S = 0 := fun _ => rfl
  have hcreate : F.createVec η (0 : Sphere.FockVec q) = 0 := by
    simp [SlotFermions.createVec, hzero]
  rw [← F.sphereCLM_apply]
  simp [SlotFermions.sphereCLM, hcreate]

-- If an operator kills a Fock vector, the state vanishes on the embedded `M* * M`.
private lemma sphereState_star_mul_self_eq_zero (hη : IsCutoff η) {q : ℕ}
    {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ) {M : Sphere.FockOp q}
    {Ω : Sphere.FockVec q} (hM : M *ᵥ Ω = 0) :
    F.sphereState η Ω (star (ρ M) * ρ M) = 0 := by
  have h := F.sphereState_mulVec hη hρ M Ω 1
  rw [hM, F.sphereState_zero, mul_one] at h
  exact h.symm

-- Every sphere functional is positive on elements of the form `X* * X`.
private lemma sphereCLM_star_mul_self_nonneg {q : ℕ} (Ω : Sphere.FockVec q) (X : 𝔅) :
    0 ≤ (F.sphereCLM η Ω (star X * X)).re ∧ (F.sphereCLM η Ω (star X * X)).im = 0 := by
  have heq : F.sphereCLM η Ω (star X * X) =
      F.vac (star (X * F.createVec η Ω) * (X * F.createVec η Ω)) := by
    simp [SlotFermions.sphereCLM, star_mul, mul_assoc]
  rw [heq]
  exact F.vac_nonneg (X * F.createVec η Ω)

-- A normalized positive functional vanishes on `X * Y` whenever it vanishes on `Y* * Y`.
private lemma map_mul_eq_zero_of_star_mul_self_eq_zero {φ : 𝔅 →L[ℂ] ℂ}
    (h1 : φ 1 = 1) (hpos : ∀ Z : 𝔅, 0 ≤ (φ (star Z * Z)).re ∧ (φ (star Z * Z)).im = 0)
    (X Y : 𝔅) (hY : φ (star Y * Y) = 0) : φ (X * Y) = 0 := by
  by_contra hne
  set z : ℂ := φ (X * Y)
  have hz : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
  set t : ℝ := ((φ (X * star X)).re + 1) / (2 * Complex.normSq z)
  set c : ℂ := -((t : ℂ) * conj z)
  have hstep : 0 ≤ (φ (star (star X + c • Y) * (star X + c • Y))).re := (hpos _).1
  have hexpand : star (star X + c • Y) * (star X + c • Y) =
      X * star X + c • (X * Y) + conj c • star (X * Y) + (c * conj c) • (star Y * Y) := by
    simp only [star_add, star_star, star_smul, Complex.star_def, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, star_mul]
    abel
  have hval : φ (star (star X + c • Y) * (star X + c • Y)) =
      φ (X * star X) + c * z + conj c * conj z := by
    rw [hexpand, map_add, map_add, map_add, map_smul, map_smul, map_smul, hY, smul_zero, add_zero,
      map_star_of_nonneg h1 hpos (X * Y)]
    rfl
  have hconjz : conj z * z = (Complex.normSq z : ℂ) := by
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  have hcz : c * z = -((t * Complex.normSq z : ℝ) : ℂ) := by
    simp only [c, neg_mul, mul_assoc, hconjz]
    push_cast
    ring
  have hconj : conj c * conj z = -((t * Complex.normSq z : ℝ) : ℂ) := by
    rw [← map_mul, hcz]
    simp
  rw [hval, hcz, hconj] at hstep
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hstep
  have hne' : (2 : ℝ) * Complex.normSq z ≠ 0 := by positivity
  have hmul : 2 * t * Complex.normSq z = (φ (X * star X)).re + 1 := by
    calc 2 * t * Complex.normSq z
        = ((φ (X * star X)).re + 1) / (2 * Complex.normSq z) * (2 * Complex.normSq z) := by
          dsimp [t]; ring
      _ = (φ (X * star X)).re + 1 := div_mul_cancel₀ _ hne'
  linarith

-- Norm convergence of observables transfers the limit of normalized sphere states.
private lemma tendsto_sphereState_of_tendsto (hη : IsCutoff η) {q : ℕ → ℕ}
    {Ψ : (N : ℕ) → Sphere.FockVec (q N)} {NStar : ℕ}
    (hΨ : ∀ N, NStar ≤ N → star (Ψ N) ⬝ᵥ Ψ N = 1) {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hlim : ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ψ N) A) atTop (𝓝 (ω A)))
    {X : ℕ → 𝔅} {A : F.lllAlgebra η} (hX : Tendsto X atTop (𝓝 (A : 𝔅))) :
    Tendsto (fun N => F.sphereState η (Ψ N) (X N)) atTop (𝓝 (ω A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbd : ∀ᶠ N in atTop,
      ‖F.sphereState η (Ψ N) (X N) - ω A‖ ≤
        ‖X N - (A : 𝔅)‖ + ‖F.sphereState η (Ψ N) A - ω A‖ := by
    refine eventually_atTop.mpr ⟨NStar, fun N hN => ?_⟩
    have hsplit : F.sphereState η (Ψ N) (X N) - ω A =
        F.sphereCLM η (Ψ N) (X N - (A : 𝔅)) + (F.sphereState η (Ψ N) A - ω A) := by
      rw [map_sub, F.sphereCLM_apply, F.sphereCLM_apply]
      ring
    calc ‖F.sphereState η (Ψ N) (X N) - ω A‖
        = ‖F.sphereCLM η (Ψ N) (X N - (A : 𝔅)) + (F.sphereState η (Ψ N) A - ω A)‖ := by
          rw [hsplit]
      _ ≤ ‖F.sphereCLM η (Ψ N) (X N - (A : 𝔅))‖ + ‖F.sphereState η (Ψ N) A - ω A‖ :=
          norm_add_le _ _
      _ ≤ ‖X N - (A : 𝔅)‖ + ‖F.sphereState η (Ψ N) A - ω A‖ :=
          add_le_add (F.norm_sphereCLM_le hη (hΨ N hN) _) le_rfl
  have hsum : Tendsto (fun N => ‖X N - (A : 𝔅)‖ + ‖F.sphereState η (Ψ N) A - ω A‖)
      atTop (𝓝 (0 + 0)) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hX).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (hlim A))
  rw [add_zero] at hsum
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd hsum

-- If approximants have eventually zero expectation, the limit state vanishes on the limit.
private lemma eq_zero_of_tendsto_sphereState (hη : IsCutoff η) {q : ℕ → ℕ}
    {Ψ : (N : ℕ) → Sphere.FockVec (q N)} {NStar : ℕ}
    (hΨ : ∀ N, NStar ≤ N → star (Ψ N) ⬝ᵥ Ψ N = 1) {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hlim : ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ψ N) A) atTop (𝓝 (ω A)))
    {X : ℕ → 𝔅} {A : F.lllAlgebra η} (hX : Tendsto X atTop (𝓝 (A : 𝔅)))
    (hzero : ∀ᶠ N in atTop, F.sphereState η (Ψ N) (X N) = 0) : ω A = 0 := by
  have ht := F.tendsto_sphereState_of_tendsto hη hΨ hlim hX
  have h0' : Tendsto (fun N => F.sphereState η (Ψ N) (X N)) atTop (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)
  exact tendsto_nhds_unique ht h0'

-- If `-i` times the finite expectations is eventually real nonnegative, so is `-i * ω B`.
private lemma nonneg_of_tendsto_sphereState (hη : IsCutoff η) {q : ℕ → ℕ}
    {Ψ : (N : ℕ) → Sphere.FockVec (q N)} {NStar : ℕ}
    (hΨ : ∀ N, NStar ≤ N → star (Ψ N) ⬝ᵥ Ψ N = 1) {ω : F.lllAlgebra η →L[ℂ] ℂ}
    (hlim : ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ψ N) A) atTop (𝓝 (ω A)))
    {X : ℕ → 𝔅} {B : F.lllAlgebra η} (hX : Tendsto X atTop (𝓝 (B : 𝔅)))
    (hpos : ∀ᶠ N in atTop,
      0 ≤ (-Complex.I * F.sphereState η (Ψ N) (X N)).re ∧
      (-Complex.I * F.sphereState η (Ψ N) (X N)).im = 0) :
    0 ≤ (-Complex.I * ω B).re ∧ (-Complex.I * ω B).im = 0 := by
  have ht : Tendsto (fun N => -Complex.I * F.sphereState η (Ψ N) (X N))
      atTop (𝓝 (-Complex.I * ω B)) :=
    tendsto_const_nhds.mul (F.tendsto_sphereState_of_tendsto hη hΨ hlim hX)
  refine ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) (hpos.mono fun _ h => h.1), ?_⟩
  have him : Tendsto (fun N => (-Complex.I * F.sphereState η (Ψ N) (X N)).im)
      atTop (𝓝 (-Complex.I * ω B).im) := (Complex.continuous_im.tendsto _).comp ht
  have him0 : Tendsto (fun N => (-Complex.I * F.sphereState η (Ψ N) (X N)).im)
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (hpos.mono fun _ h => h.2.symm)
  exact tendsto_nhds_unique him him0

-- The commutator with the clean sphere Hamiltonian approaches the northern derivation in norm.
private lemma tendsto_sub_northDer (hη : IsCutoff η)
    {ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    {A : 𝔅} (hA : F.IsRapid η A) :
    Tendsto (fun q =>
      Complex.I • (ρ q (Sphere.perturbed q 0 (fun _ => 0)) * A -
        A * ρ q (Sphere.perturbed q 0 (fun _ => 0))) -
      ((F.northCoeffs hη isDisorder_zero q).sys.slice 0).der A) atTop (𝓝 0) := by
  obtain ⟨c, _, hclose⟩ := F.exists_generator_close hη 1
  obtain ⟨C, hloc⟩ := F.roof_locBd_of_isRapid hη hA 0 (2 * (1 + 1 + 1))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbd : ∀ᶠ q : ℕ in atTop,
      ‖Complex.I • (ρ q (Sphere.perturbed q 0 (fun _ => 0)) * A -
          A * ρ q (Sphere.perturbed q 0 (fun _ => 0))) -
        ((F.northCoeffs hη isDisorder_zero q).sys.slice 0).der A‖ ≤
      c * C * ((q : ℝ) ^ 1)⁻¹ := by
    refine eventually_atTop.mpr ⟨1, fun q hq1 => ?_⟩
    exact hclose isDisorder_zero q hq1 (ρ q) (hρ q) 0 (by norm_num) C A hloc
  have hnat : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun q : ℕ => ((q : ℝ) ^ 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_inv_atTop_zero.comp hnat).congr fun q => by simp [Function.comp_apply, pow_one]
  have hlim0 : Tendsto (fun q : ℕ => c * C * ((q : ℝ) ^ 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := c * C)).mul hinv
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd hlim0

-- At zero coupling and zero disorder, the perturbed sphere Hamiltonian is the clean Hamiltonian.
private lemma perturbed_zero_eq_hamiltonian (q : ℕ) :
    Sphere.perturbed q 0 (fun _ => 0) = Sphere.hamiltonian q := by
  simp [Sphere.perturbed]

-- Conjugating the embedded clean sphere Hamiltonian yields a positive expectation.
private lemma sphereState_star_mul_hamiltonian_mul_nonneg {q : ℕ}
    (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) (Ω : Sphere.FockVec q) (A : 𝔅) :
    0 ≤ (F.sphereState η Ω (star A * ρ (Sphere.hamiltonian q) * A)).re ∧
      (F.sphereState η Ω (star A * ρ (Sphere.hamiltonian q) * A)).im = 0 := by
  have hexpand : star A * ρ (Sphere.hamiltonian q) * A =
      ∑ p ∈ Finset.range (2 * q - 1),
        star (ρ (Sphere.pairAnnihilate q p) * A) * (ρ (Sphere.pairAnnihilate q p) * A) := by
    rw [Sphere.hamiltonian, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Matrix.star_eq_conjTranspose, map_mul, map_star, star_mul]
    simp only [mul_assoc]
  rw [← F.sphereCLM_apply, hexpand, map_sum]
  constructor
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg fun p _ => (F.sphereCLM_star_mul_self_nonneg Ω _).1
  · rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun p _ => (F.sphereCLM_star_mul_self_nonneg Ω _).2

-- The sphere functional of a normalized Fock vector sends `1` to `1`.
private lemma sphereCLM_one (hη : IsCutoff η) {q : ℕ} {Ω : Sphere.FockVec q}
    (hΩ : star Ω ⬝ᵥ Ω = 1) : F.sphereCLM η Ω 1 = 1 := by
  rw [F.sphereCLM_apply]
  exact (F.sphereState_isState hη Ω hΩ).1

-- There exists a family of embeddings for all flux values.
private lemma exists_embedding_family (hη : IsCutoff η) :
    ∃ ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅, ∀ q, F.IsEmbedding η (ρ q) :=
  ⟨fun q => (F.exists_embedding hη q).choose, fun q => (F.exists_embedding hη q).choose_spec.1⟩

-- Pairings of unit vectors that converge by coordinates to a unit vector converge to one.
private lemma tendsto_unit_pairing {u : ℕ → ℕ → ℂ} {a : ℕ → ℂ} (ha : HasSum (fun j => ‖a j‖ ^ 2) 1)
    (hu : ∀ᶠ q in atTop, ∑ j ∈ Finset.range (q + 1), ‖u q j‖ ^ 2 ≤ 1)
    (hl : ∀ j, Tendsto (fun q => u q j) atTop (𝓝 (a j))) :
    Tendsto (fun q => ∑ j ∈ Finset.range (q + 1), conj (u q j) * a j) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / 4) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨J, hJ⟩ := (ha.tendsto_sum_nat.eventually (lt_mem_nhds (show 1 - δ ^ 2 < 1 by
    have := sq_pos_of_pos hδ0
    linarith))).exists
  set s := ∑ j ∈ Finset.range J, ‖a j‖ ^ 2 with hs
  have hs1 : s ≤ 1 := sum_le_hasSum _ (fun j _ => sq_nonneg _) ha
  have hT : Tendsto (fun q => ∑ j ∈ Finset.range J, conj (u q j) * a j) atTop (𝓝 (s : ℂ)) := by
    have h1 : (s : ℂ) = ∑ j ∈ Finset.range J, conj (a j) * a j := by
      rw [hs, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    exact tendsto_finsetSum _ fun j _ => (((Complex.continuous_conj.tendsto _).comp (hl j)).mul_const _)
  obtain ⟨Q, hQ⟩ := (((Metric.tendsto_atTop.mp hT) δ hδ0).imp fun Q h => h)
  obtain ⟨Q', hQ'⟩ := eventually_atTop.mp hu
  refine ⟨max (max Q Q') J, fun q hq => ?_⟩
  have q1 : Q ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hq)
  have q2 : Q' ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hq)
  have q3 : J ≤ q + 1 := ((le_max_right _ _).trans hq).trans (Nat.le_succ q)
  have hsub : Finset.range J ⊆ Finset.range (q + 1) := Finset.range_subset_range.mpr q3
  have hsplit := Finset.sum_sdiff (f := fun j => conj (u q j) * a j) hsub
  set R := ∑ j ∈ Finset.range (q + 1) \ Finset.range J, conj (u q j) * a j with hR
  have hRb : ‖R‖ ≤ δ := by
    have h1 : ‖R‖ ≤ ∑ j ∈ Finset.range (q + 1) \ Finset.range J, ‖u q j‖ * ‖a j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, RCLike.norm_conj]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (q + 1) \ Finset.range J) (fun j => ‖u q j‖)
      fun j => ‖a j‖
    have h3 : ∑ j ∈ Finset.range (q + 1) \ Finset.range J, ‖u q j‖ ^ 2 ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _).trans (hQ' q q2)
    have h4 : ∑ j ∈ Finset.range (q + 1) \ Finset.range J, ‖a j‖ ^ 2 ≤ δ ^ 2 := by
      have h5 := Finset.sum_sdiff (f := fun j => ‖a j‖ ^ 2) hsub
      have h6 : ∑ j ∈ Finset.range (q + 1), ‖a j‖ ^ 2 ≤ 1 := sum_le_hasSum _ (fun j _ => sq_nonneg _) ha
      linarith
    have h5 : 0 ≤ ∑ j ∈ Finset.range (q + 1) \ Finset.range J, ‖u q j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h6 : 0 ≤ ∑ j ∈ Finset.range (q + 1) \ Finset.range J, ‖a j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine h1.trans (abs_le_of_sq_le_sq' ?_ hδ0.le).2
    refine h2.trans ?_
    nlinarith
  have h1 := hQ q q1
  rw [dist_eq_norm] at h1 ⊢
  rw [← hsplit]
  have e1 : R + ∑ j ∈ Finset.range J, conj (u q j) * a j - 1 =
      R + (∑ j ∈ Finset.range J, conj (u q j) * a j - s) + ((s - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e1]
  have h2 : ‖((s - 1 : ℝ) : ℂ)‖ ≤ δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith
  linarith [norm_add₃_le (a := R) (b := ∑ j ∈ Finset.range J, conj (u q j) * a j - s) (c := ((s - 1 : ℝ) : ℂ))]

-- Fields of unit vectors on the spheres that converge by coordinates converge in norm.
private lemma tendsto_sphereField_of (hη : IsCutoff η) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (h1 : braket ψ ψ = 1)
    {u : ℕ → ℕ → ℂ} (hu : ∀ᶠ q in atTop, ∑ j : Sphere.Orbital q, ‖u q j.val‖ ^ 2 = 1)
    (hl : ∀ j, Tendsto (fun q => u q j) atTop (𝓝 (braket (fockBargmann j) ψ))) :
    Tendsto (fun q => F.sphereField η q (u q)) atTop (𝓝 (F.field η ψ)) := by
  have hf := isLLL_fockBargmann
  set a : ℕ → ℂ := fun j => braket (fockBargmann j) ψ with ha
  have hu' : ∀ᶠ q in atTop, ∑ j ∈ Finset.range (q + 1), ‖u q j‖ ^ 2 = 1 := hu.mono fun q hq => by
    rw [← hq, Finset.sum_range]
  have hsq : HasSum (fun j => ‖a j‖ ^ 2) 1 := by
    have h2 := (hasSum_braket hψ hψ).mapL Complex.reCLM
    rw [h1] at h2
    have h3 : (fun j => ‖a j‖ ^ 2) =
        fun j => Complex.reCLM (conj (braket (fockBargmann j) ψ) * braket (fockBargmann j) ψ) := funext fun j => by
      change ‖a j‖ ^ 2 = (conj (a j) * a j).re
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h4 : Complex.reCLM 1 = 1 := Complex.one_re
    rw [h3]
    rwa [h4] at h2
  have hS := tendsto_unit_pairing hsq (hu'.mono fun q h => h.le) hl
  have hnorm : ∀ᶠ q in atTop, ‖F.sphereField η q (u q) - F.field η ψ‖ ^ 2 =
      2 - 2 * (∑ j ∈ Finset.range (q + 1), conj (u q j) * a j).re := hu'.mono fun q hq => by
    obtain ⟨ρ, hρ, -⟩ := F.exists_embedding hη q
    have e1 : F.sphereField η q (u q) = ∑ j ∈ Finset.range (q + 1), conj (u q j) • F.field η (fockBargmann j) := by
      rw [← F.embedding_fieldOp hη hρ, Sphere.fieldOp, map_sum, Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hρ j]
    set g : ℂ → ℂ := fun z => ψ z - ∑ j ∈ Finset.range (q + 1), u q j * fockBargmann j z with hg
    have hgL : IsLLL g := isLLL_sub_sum hψ hf _ _
    have e2 : F.field η g = F.field η ψ - F.sphereField η q (u q) := by
      rw [e1]
      exact F.field_sub_sum hη hψ hf _ _
    have e3 : ∀ j ∈ Finset.range (q + 1), braket g (fockBargmann j) = conj (a j) - conj (u q j) := fun j hj => by
      rw [hg, braket_sub_sum hψ (hf j) hf]
      simp only [braket_fockBargmann, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' _ j, if_pos hj, ha]
      simp only [conj_braket]
    have e4 : braket g g = 1 - ∑ j ∈ Finset.range (q + 1), conj (u q j) * a j -
        ∑ j ∈ Finset.range (q + 1), u q j * conj (a j) + ∑ j ∈ Finset.range (q + 1), u q j * conj (u q j) := by
      have h3 : braket g ψ = 1 - ∑ j ∈ Finset.range (q + 1), conj (u q j) * a j := by
        rw [hg, braket_sub_sum hψ hψ hf, h1]
      have h4 : braket g g = conj (braket ψ g - ∑ j ∈ Finset.range (q + 1), conj (u q j) * braket (fockBargmann j) g) := by
        rw [← conj_braket g g]
        congr 1
        exact braket_sub_sum hψ hgL hf _ _
      rw [h4, map_sub, conj_braket, h3, map_sum]
      have h5 : ∑ j ∈ Finset.range (q + 1), conj (conj (u q j) * braket (fockBargmann j) g) =
          ∑ j ∈ Finset.range (q + 1), u q j * conj (a j) - ∑ j ∈ Finset.range (q + 1), u q j * conj (u q j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [map_mul, Complex.conj_conj, conj_braket, e3 j hj, mul_sub]
      rw [h5]
      ring
    rw [norm_sub_rev, ← e2, F.norm_field hη hgL, e4]
    have h6 : (∑ j ∈ Finset.range (q + 1), u q j * conj (u q j)).re = 1 := by
      rw [← hq, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h7 : (∑ j ∈ Finset.range (q + 1), u q j * conj (a j)).re =
        (∑ j ∈ Finset.range (q + 1), conj (u q j) * a j).re := by
      rw [Complex.re_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.conj_re, map_mul, Complex.conj_conj]
    rw [Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.one_re, h6, h7]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun q => ‖F.sphereField η q (u q) - F.field η ψ‖ ^ 2) atTop (𝓝 0) := by
    have h3 := ((Complex.continuous_re.tendsto _).comp hS).const_mul 2 |>.const_sub 2
    rw [Complex.one_re, mul_one, sub_self] at h3
    exact h3.congr' (hnorm.mono fun q h => h.symm)
  have h3 := (Real.continuous_sqrt.tendsto _).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun q => Real.sqrt_sq (norm_nonneg _)

-- The embedded sphere pair field converges in norm to the plane pair field.
private lemma tendsto_spherePairField (hη : IsCutoff η) (z : ℂ) :
    Tendsto (fun q => F.sphereField η q (Sphere.excitedVec q z) *
      F.sphereField η q (Sphere.coherentVec q z)) atTop (𝓝 (F.pairField η z)) := by
  have hdisk : ∀ᶠ q : ℕ in atTop, 1 ≤ q ∧ z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (‖z‖ ^ 2)] with q h1 h2
    refine ⟨h1, ?_⟩
    rw [mem_ball_zero_iff]
    exact Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg ‖z‖])
  have h1 := F.tendsto_sphereField_of hη (isLLL_magTrans (isLLL_fockBargmann 1) z)
    (by rw [braket_magTrans (isLLL_fockBargmann 1) (isLLL_fockBargmann 1), braket_fockBargmann, if_pos rfl])
    (u := fun q => Sphere.excitedVec q z)
    (hdisk.mono fun q hq => (Sphere.coherentVec_excitedVec_orthonormal hq.1 hq.2).2)
    (fun j => by rw [coeff_magTrans]; exact tendsto_excitedVec z j)
  have h2 := F.tendsto_sphereField_of hη (isLLL_magTrans (isLLL_fockBargmann 0) z)
    (by rw [braket_magTrans (isLLL_fockBargmann 0) (isLLL_fockBargmann 0), braket_fockBargmann, if_pos rfl])
    (u := fun q => Sphere.coherentVec q z)
    (hdisk.mono fun q hq => (Sphere.coherentVec_excitedVec_orthonormal hq.1 hq.2).1)
    (fun j => by
      rw [← coherentState_eq_magTrans, coeff_coherentState]
      exact tendsto_coherentVec z j)
  exact h1.mul h2

-- Sphere approximants to the clean energy density vanish in every zero mode on the disk.
private lemma exists_density_approx (hη : IsCutoff η) (z : ℂ) :
    ∃ X : (q : ℕ) → 𝔅, Tendsto X atTop (𝓝 (F.density η 0 (fun _ => 0) z)) ∧
      ∀ (q : ℕ) (Ω : Sphere.FockVec q), ‖z‖ ^ 2 < 2 * (q : ℝ) →
        Sphere.hamiltonian q *ᵥ Ω = 0 → F.sphereState η Ω (X q) = 0 := by
  let L : ℕ → 𝔅 := fun q =>
    F.sphereField η q (Sphere.excitedVec q z) * F.sphereField η q (Sphere.coherentVec q z)
  refine ⟨fun q => ((1 / Real.pi : ℝ) : ℂ) • (star (L q) * L q), ?_, ?_⟩
  · have hdens : F.density η 0 (fun _ => 0) z =
        ((1 / Real.pi : ℝ) : ℂ) • (star (F.pairField η z) * F.pairField η z) := by
      simp [SlotFermions.density]
    rw [hdens]
    have hL := F.tendsto_spherePairField hη z
    exact (((continuous_star.tendsto _).comp hL).mul hL).const_smul _
  · intro q Ω hz hH
    obtain ⟨ρ, hρ, _⟩ := F.exists_embedding hη q
    let M : Sphere.FockOp q :=
      Sphere.fieldOp q (Sphere.excitedVec q z) * Sphere.fieldOp q (Sphere.coherentVec q z)
    have hρM : ρ M = L q := by
      dsimp only [M, L]
      rw [map_mul, F.embedding_fieldOp hη hρ, F.embedding_fieldOp hη hρ]
    have hM0 : M *ᵥ Ω = 0 := sphere_pair_mulVec_eq_zero hz hH
    have hstar0 : F.sphereState η Ω (star (L q) * L q) = 0 := by
      rw [← hρM]
      exact F.sphereState_star_mul_self_eq_zero hη hρ hM0
    rw [← F.sphereCLM_apply, map_smul, F.sphereCLM_apply, hstar0, smul_zero]

-- The clean plane derivation equals the derivation of the clean plane lattice system.
private lemma derivation_eq_planeLattice_der (hη : IsCutoff η) {A : 𝔅} (hA : F.IsRapid η A) :
    F.derivation η 0 (fun _ => 0) A =
      (F.planeLattice hη (by norm_num : |(0 : ℝ)| ≤ 1) isDisorder_zero).der A := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  obtain ⟨_, hloc⟩ := (F.isRapid_iff hη h0 isDisorder_zero).mp hA
  obtain ⟨C, hC⟩ := hloc 4
  have hder := (F.planeModel hη h0 isDisorder_zero).family.der_eq_integral hC
  have hdens :
      (fun z => (F.planeModel hη h0 isDisorder_zero).family.dens z * A -
        A * (F.planeModel hη h0 isDisorder_zero).family.dens z) =
      fun z => F.density η 0 (fun _ => 0) z * A - A * F.density η 0 (fun _ => 0) z := by
    funext z
    rw [F.planeLattice_dens hη h0 isDisorder_zero z]
  change (F.planeLattice hη h0 isDisorder_zero).der A = _ at hder
  rw [SlotFermions.derivation, hder, hdens]

-- The clean plane lattice derivation equals the zero-slice derivation of `planeCoeffs`.
private lemma planeLattice_der_eq_slice_der (hη : IsCutoff η) {A : 𝔅} (hA : F.IsRapid η A) :
    (F.planeLattice hη (by norm_num : |(0 : ℝ)| ≤ 1) isDisorder_zero).der A =
      ((F.planeCoeffs hη isDisorder_zero).sys.slice 0).der A := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  obtain ⟨C, hC⟩ := F.roof_locBd_of_isRapid hη hA 0 4
  have h1 : (F.planeLattice hη h0 isDisorder_zero).LocBd 0 4 C A := ⟨hC.pos, hC.norm_le, hC.far_le⟩
  have h2 := h1.hasDerivAt_flow' 0
  have h3 := (((F.planeCoeffs hη isDisorder_zero).sys.locBd_slice (s := 0)).mpr hC).hasDerivAt_flow' 0
  have hq : A ∈ (F.planeLattice hη h0 isDisorder_zero).quasi := F.lll_le_quasi hη h0 isDisorder_zero hA.1
  have hflow : ∀ t, (F.planeLattice hη h0 isDisorder_zero).flow t A =
      ((F.planeCoeffs hη isDisorder_zero).sys.slice 0).flow t A := fun t =>
    congrFun (F.flow_slice hη h0 isDisorder_zero t) A
  have h4 : ((F.planeCoeffs hη isDisorder_zero).sys.slice 0).flow 0 A = A := by
    rw [← hflow, LatticeSystem.flow_zero _ hq]
  rw [LatticeSystem.flow_zero _ hq] at h2
  rw [h4] at h3
  exact h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall hflow))

-- The clean derivation on a rapid observable agrees with the zero-slice lattice derivation.
private lemma derivation_eq_slice_der (hη : IsCutoff η) {A : 𝔅} (hA : F.IsRapid η A) :
    F.derivation η 0 (fun _ => 0) A = ((F.planeCoeffs hη isDisorder_zero).sys.slice 0).der A :=
  (F.derivation_eq_planeLattice_der hη hA).trans (F.planeLattice_der_eq_slice_der hη hA)

-- The derivations of the clean northern systems converge to that of the clean plane system.
private lemma tendsto_northDer (hη : IsCutoff η) {A : 𝔅} (hA : F.IsRapid η A) :
    Tendsto (fun q => ((F.northCoeffs hη isDisorder_zero q).sys.slice 0).der A)
      atTop (𝓝 (((F.planeCoeffs hη isDisorder_zero).sys.slice 0).der A)) := by
  obtain ⟨ρ, hρ⟩ := F.exists_embedding_family hη
  obtain ⟨C, hC⟩ := F.roof_locBd_of_isRapid hη hA 0 8
  exact (F.approximant hη isDisorder_zero hρ).conv_S.tendsto_der (Bq := fun _ => A)
    (Eventually.of_forall fun _ => hC) hC tendsto_const_nhds 0

-- The commutator with the embedded sphere Hamiltonian converges to the plane derivation.
private lemma tendsto_comm_hamiltonian (hη : IsCutoff η)
    {ρ : (q : ℕ) → Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : ∀ q, F.IsEmbedding η (ρ q))
    {A : 𝔅} (hA : F.IsRapid η A) :
    Tendsto (fun q => Complex.I • (ρ q (Sphere.hamiltonian q) * A - A * ρ q (Sphere.hamiltonian q)))
      atTop (𝓝 (F.derivation η 0 (fun _ => 0) A)) := by
  have hdiff := F.tendsto_sub_northDer hη hρ hA
  have hnorth := F.tendsto_northDer hη hA
  have hsum := hdiff.add hnorth
  rw [zero_add, ← F.derivation_eq_slice_der hη hA] at hsum
  refine hsum.congr fun q => ?_
  rw [perturbed_zero_eq_hamiltonian q, sub_add_cancel]

-- In a zero mode of the sphere Hamiltonian, `-i` times the commutator expectation is nonnegative.
private lemma sphereState_comm_nonneg_of_zeroMode (hη : IsCutoff η) {q : ℕ}
    {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ) {Ω : Sphere.FockVec q}
    (hΩ : star Ω ⬝ᵥ Ω = 1) (hH : Sphere.hamiltonian q *ᵥ Ω = 0) (A : 𝔅) :
    0 ≤ (-Complex.I * F.sphereState η Ω
      (star A * (Complex.I • (ρ (Sphere.hamiltonian q) * A - A * ρ (Sphere.hamiltonian q))))).re ∧
    (-Complex.I * F.sphereState η Ω
      (star A * (Complex.I • (ρ (Sphere.hamiltonian q) * A - A * ρ (Sphere.hamiltonian q))))).im =
      0 := by
  have h1 : F.sphereCLM η Ω 1 = 1 := F.sphereCLM_one hη hΩ
  have hpos : ∀ X : 𝔅, 0 ≤ (F.sphereCLM η Ω (star X * X)).re ∧
      (F.sphereCLM η Ω (star X * X)).im = 0 := F.sphereCLM_star_mul_self_nonneg Ω
  have hkill : F.sphereCLM η Ω (star (ρ (Sphere.hamiltonian q)) * ρ (Sphere.hamiltonian q)) = 0 := by
    rw [F.sphereCLM_apply]
    exact F.sphereState_star_mul_self_eq_zero hη hρ hH
  have hright : F.sphereCLM η Ω (star A * A * ρ (Sphere.hamiltonian q)) = 0 :=
    map_mul_eq_zero_of_star_mul_self_eq_zero h1 hpos (star A * A) (ρ (Sphere.hamiltonian q)) hkill
  have heq : -Complex.I * F.sphereState η Ω
      (star A * (Complex.I • (ρ (Sphere.hamiltonian q) * A - A * ρ (Sphere.hamiltonian q)))) =
      F.sphereState η Ω (star A * ρ (Sphere.hamiltonian q) * A) := by
    rw [← F.sphereCLM_apply, ← F.sphereCLM_apply, mul_smul_comm, map_smul, smul_eq_mul,
      ← mul_assoc]
    have hI : -Complex.I * Complex.I = 1 := by simp
    rw [hI, one_mul, mul_sub, ← mul_assoc, ← mul_assoc, map_sub, hright, sub_zero]
  rw [heq]
  exact F.sphereState_star_mul_hamiltonian_mul_nonneg ρ Ω A

end Aux

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
  {Ψ : (N : ℕ) → Sphere.FockVec (q N)} {NStar : ℕ} (hΨ : ∀ N, NStar ≤ N → star (Ψ N) ⬝ᵥ Ψ N = 1)
  (h0 : ∀ N, NStar ≤ N → Sphere.hamiltonian (q N) *ᵥ Ψ N = 0) {ω : F.lllAlgebra η →L[ℂ] ℂ}
  (hlim : ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ψ N) A) atTop (𝓝 (ω A)))
include hη hq hΨ h0 hlim

/-- The energy density has the value zero in a limit of zero modes. -/
theorem density_eq_zero_of_zeroMode (z : ℂ) {A : F.lllAlgebra η}
    (hA : (A : 𝔅) = F.density η 0 (fun _ => 0) z) : ω A = 0 := by
  obtain ⟨X, hX, hX0⟩ := F.exists_density_approx hη z
  have hX' : Tendsto (fun N => X (q N)) atTop (𝓝 (A : 𝔅)) := by
    rw [hA]
    exact hX.comp hq
  have hdisk : ∀ᶠ N in atTop, ‖z‖ ^ 2 < 2 * (q N : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp hq).eventually_gt_atTop (‖z‖ ^ 2 / 2)).mono fun _ h => by
      simp only [Function.comp_apply] at h
      linarith
  have hzero : ∀ᶠ N in atTop, F.sphereState η (Ψ N) (X (q N)) = 0 :=
    (hdisk.and (eventually_atTop.mpr ⟨NStar, h0⟩)).mono
      fun N ⟨hz, hH⟩ => hX0 (q N) (Ψ N) hz hH
  exact F.eq_zero_of_tendsto_sphereState hη hΨ hlim hX' hzero

/-- A limit of zero modes is a ground state of the clean dynamics. -/
theorem ground_of_zeroMode {A B : F.lllAlgebra η} (hA : F.IsRapid η A)
    (hB : (B : 𝔅) = star (A : 𝔅) * F.derivation η 0 (fun _ => 0) A) :
    0 ≤ (-Complex.I * ω B).re ∧ (-Complex.I * ω B).im = 0 := by
  obtain ⟨ρ, hρ⟩ := F.exists_embedding_family hη
  let X : ℕ → 𝔅 := fun N =>
    star (A : 𝔅) * (Complex.I •
      (ρ (q N) (Sphere.hamiltonian (q N)) * (A : 𝔅) -
        (A : 𝔅) * ρ (q N) (Sphere.hamiltonian (q N))))
  have hX : Tendsto X atTop (𝓝 (B : 𝔅)) := by
    rw [hB]
    exact tendsto_const_nhds.mul ((F.tendsto_comm_hamiltonian hη hρ hA).comp hq)
  have hpos : ∀ᶠ N in atTop,
      0 ≤ (-Complex.I * F.sphereState η (Ψ N) (X N)).re ∧
      (-Complex.I * F.sphereState η (Ψ N) (X N)).im = 0 := by
    refine eventually_atTop.mpr ⟨NStar, fun N hN => ?_⟩
    exact F.sphereState_comm_nonneg_of_zeroMode hη (hρ (q N)) (hΨ N hN) (h0 N hN) (A : 𝔅)
  exact F.nonneg_of_tendsto_sphereState hη hΨ hlim hX hpos

end SlotFermions

end LaughlinFQHE.Plane
