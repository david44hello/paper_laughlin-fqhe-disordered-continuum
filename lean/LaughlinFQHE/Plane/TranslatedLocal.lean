/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.PartialTrace
public import LaughlinFQHE.Plane.Compression
public import LaughlinFQHE.Plane.Conc
public import LaughlinFQHE.Plane.Bergman
public import LaughlinFQHE.Plane.Roof

/-! # Translated observables stay localized -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Abstract

variable {𝔅 : Type} [CStarAlgebra 𝔅]

/-- Doubling control on `1 + dist` transfers to inverse polynomial powers. -/
private lemma inv_pow_le_of_double (order : ℕ) {distA distB : ℝ}
    (hA : 0 ≤ distA) (hB : 0 ≤ distB) (hle : 1 + distA ≤ 2 * (1 + distB)) :
    ((1 + distB) ^ order)⁻¹ ≤ 2 ^ order * ((1 + distA) ^ order)⁻¹ := by
  have hposA : 0 < (1 + distA) ^ order := by positivity
  have hposB : 0 < (1 + distB) ^ order := by positivity
  have hneA : (1 + distA) ^ order ≠ 0 := hposA.ne'
  have hneB : (1 + distB) ^ order ≠ 0 := hposB.ne'
  have hpow : (1 + distA) ^ order ≤ 2 ^ order * (1 + distB) ^ order := by
    calc (1 + distA) ^ order
        ≤ (2 * (1 + distB)) ^ order := pow_le_pow_left₀ (by positivity) hle order
      _ = 2 ^ order * (1 + distB) ^ order := mul_pow _ _ _
  have hmul : (1 + distA) ^ order * ((1 + distB) ^ order)⁻¹ ≤ 2 ^ order := by
    calc (1 + distA) ^ order * ((1 + distB) ^ order)⁻¹
        ≤ (2 ^ order * (1 + distB) ^ order) * ((1 + distB) ^ order)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 2 ^ order := by field_simp
  calc ((1 + distB) ^ order)⁻¹
      = ((1 + distA) ^ order)⁻¹ * ((1 + distA) ^ order * ((1 + distB) ^ order)⁻¹) := by
        field_simp
    _ ≤ ((1 + distA) ^ order)⁻¹ * 2 ^ order := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 2 ^ order * ((1 + distA) ^ order)⁻¹ := mul_comm _ _

/-- Translating a concentrated function by at most unit distance preserves its decay order. -/
private lemma conc_shift_unit (order : ℕ) {constant : ℝ} {center shift : ℂ}
    {orig shifted : ℂ → ℂ} (hconst : 0 ≤ constant) (hshift : ‖shift‖ ≤ 1)
    (horig : Conc order constant center orig)
    (hnorm : ∀ point, ‖shifted point‖ = ‖orig (point + shift)‖) :
    Conc order (2 ^ order * constant) center shifted := by
  intro point
  rw [hnorm point]
  refine (horig (point + shift)).trans ?_
  have htri : 1 + ‖point - center‖ ≤ 2 * (1 + ‖point + shift - center‖) := by
    have hsub : point - center = (point + shift - center) - shift := by ring
    have hle : ‖point - center‖ ≤ ‖point + shift - center‖ + ‖shift‖ := by
      rw [hsub]; exact norm_sub_le _ _
    linarith [norm_nonneg (point + shift - center)]
  have hinv := inv_pow_le_of_double order (norm_nonneg _) (norm_nonneg _) htri
  calc constant * ((1 + ‖point + shift - center‖) ^ order)⁻¹
      ≤ constant * (2 ^ order * ((1 + ‖point - center‖) ^ order)⁻¹) :=
        mul_le_mul_of_nonneg_left hinv hconst
    _ = 2 ^ order * constant * ((1 + ‖point - center‖) ^ order)⁻¹ := by ring

/-- Outside twice the ball radius, decay from an interior point is controlled from the center. -/
private lemma inv_pow_le_of_far (order : ℕ) {center inner outer : ℂ} {radius : ℝ}
    (hinner : ‖inner - center‖ ≤ radius) (houter : 2 * radius ≤ ‖outer - center‖) :
    ((1 + ‖inner - outer‖) ^ order)⁻¹ ≤ 2 ^ order * ((1 + ‖outer - center‖) ^ order)⁻¹ := by
  have htri : 1 + ‖outer - center‖ ≤ 2 * (1 + ‖inner - outer‖) := by
    have hsub : outer - center = (inner - center) - (inner - outer) := by ring
    have hle : ‖outer - center‖ ≤ ‖inner - center‖ + ‖inner - outer‖ := by
      rw [hsub]; exact norm_sub_le _ _
    linarith [norm_nonneg (inner - outer)]
  exact inv_pow_le_of_double order (norm_nonneg _) (norm_nonneg _) htri

/-- Outside radius `cutoff ≥ 2 * radius`, five extra decay powers absorb `1 + radius` and leave quartic decay. -/
private lemma decay_split_far (order : ℕ) {radius cutoff dist : ℝ}
    (hradius : 0 ≤ radius) (hcutoff : 2 * radius ≤ cutoff) (hdist : cutoff ≤ dist) :
    (1 + radius) * ((1 + dist) ^ (order + 5))⁻¹ ≤
      ((1 + cutoff) ^ order)⁻¹ * ((1 + dist) ^ 4)⁻¹ := by
  have hcutoff0 : 0 ≤ cutoff := by linarith
  have hdist0 : 0 ≤ dist := by linarith
  have h1 : 1 + radius ≤ 1 + dist := by linarith
  have h2 : 1 + cutoff ≤ 1 + dist := by linarith
  have hposC : 0 < (1 + cutoff) ^ order := by positivity
  have hposD : 0 < 1 + dist := by positivity
  have hposDO : 0 < (1 + dist) ^ order := by positivity
  have hneC : (1 + cutoff) ^ order ≠ 0 := hposC.ne'
  have hneDO : (1 + dist) ^ order ≠ 0 := hposDO.ne'
  have hpow : (1 + cutoff) ^ order ≤ (1 + dist) ^ order :=
    pow_le_pow_left₀ (by positivity) h2 order
  have hsplit : (1 + dist) ^ (order + 5) = (1 + dist) * (1 + dist) ^ order * (1 + dist) ^ 4 := by
    ring
  rw [hsplit, mul_inv, mul_inv]
  have hratio1 : (1 + radius) * (1 + dist)⁻¹ ≤ 1 := by
    calc (1 + radius) * (1 + dist)⁻¹
        ≤ (1 + dist) * (1 + dist)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := mul_inv_cancel₀ hposD.ne'
  have hratio2 : ((1 + dist) ^ order)⁻¹ ≤ ((1 + cutoff) ^ order)⁻¹ := by
    calc ((1 + dist) ^ order)⁻¹
        = ((1 + cutoff) ^ order)⁻¹ * ((1 + cutoff) ^ order * ((1 + dist) ^ order)⁻¹) := by
          field_simp
      _ ≤ ((1 + cutoff) ^ order)⁻¹ * ((1 + dist) ^ order * ((1 + dist) ^ order)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ = ((1 + cutoff) ^ order)⁻¹ := by field_simp
  calc (1 + radius) * ((1 + dist)⁻¹ * ((1 + dist) ^ order)⁻¹ * ((1 + dist) ^ 4)⁻¹)
      = ((1 + radius) * (1 + dist)⁻¹) * ((1 + dist) ^ order)⁻¹ * ((1 + dist) ^ 4)⁻¹ := by ring
    _ ≤ 1 * ((1 + cutoff) ^ order)⁻¹ * ((1 + dist) ^ 4)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hratio1 hratio2 (by positivity) zero_le_one
    _ = ((1 + cutoff) ^ order)⁻¹ * ((1 + dist) ^ 4)⁻¹ := by ring

/-- Scalar multiplication by `2` is injective in a complex algebra. -/
private lemma eq_of_two_smul_eq {X Y : 𝔅} (h : (2 : ℂ) • X = (2 : ℂ) • Y) : X = Y := by
  have hinv : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  have h1 := congrArg ((2 : ℂ)⁻¹ • ·) h
  rw [smul_smul, smul_smul, hinv, one_smul, one_smul] at h1
  exact h1

/-- Every `*-automorphism` of `𝔅` is an isometry. -/
private lemma isometry_starAlgEquiv (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) : Isometry θ :=
  StarAlgEquiv.isometry θ

/-- The range of a `*-homomorphism` from a finite Fock matrix algebra as a `*-subalgebra`. -/
private def starRange {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) : StarSubalgebra ℂ 𝔅 where
  carrier := Set.range ρ
  mul_mem' := by rintro _ _ ⟨M, rfl⟩ ⟨N, rfl⟩; exact ⟨M * N, map_mul ρ M N⟩
  add_mem' := by rintro _ _ ⟨M, rfl⟩ ⟨N, rfl⟩; exact ⟨M + N, map_add ρ M N⟩
  algebraMap_mem' r := ⟨algebraMap ℂ _ r, AlgHomClass.commutes ρ r⟩
  star_mem' := by rintro _ ⟨M, rfl⟩; exact ⟨star M, map_star ρ M⟩

/-- The range of a `*-homomorphism` from a finite Fock matrix algebra is closed. -/
private lemma isClosed_starRange {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) :
    IsClosed (starRange ρ : Set 𝔅) := by
  let L : Sphere.FockOp q →ₗ[ℂ] 𝔅 := ρ.toAlgHom.toLinearMap
  have hset : (starRange ρ : Set 𝔅) = (LinearMap.range L : Set 𝔅) := by
    ext x; rfl
  rw [hset]
  exact Submodule.closed_of_finiteDimensional (LinearMap.range L)

/-- Every unital `*-homomorphism` from a finite Fock matrix algebra into a nontrivial C*-algebra is injective. -/
private lemma injective_fockHom [Nontrivial 𝔅] {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) :
    Function.Injective ρ := by
  rw [injective_iff_map_eq_zero]
  intro M hM
  by_contra hM0
  have hex : ∃ S₀ T₀ : Sphere.Occ q, M S₀ T₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hM0 (Matrix.ext hall)
  obtain ⟨S₀, T₀, hST⟩ := hex
  have hsingle : ∀ A B : Sphere.Occ q, ρ (Matrix.single A B (1 : ℂ)) = 0 := by
    intro A B
    have hmul : Matrix.single A S₀ (1 : ℂ) * M * Matrix.single T₀ B (1 : ℂ) =
        M S₀ T₀ • Matrix.single A B (1 : ℂ) := by
      ext i j
      by_cases hi : A = i
      · subst hi
        by_cases hj : B = j
        · subst hj
          simp [Matrix.mul_apply, Matrix.single_apply]
        · have hj' : j ≠ B := Ne.symm hj
          simp [Matrix.mul_apply, Matrix.single_apply, hj, hj']
      · have hi' : i ≠ A := Ne.symm hi
        simp [Matrix.mul_apply, Matrix.single_apply, hi, hi']
    have h0 : M S₀ T₀ • ρ (Matrix.single A B (1 : ℂ)) = 0 := by
      rw [← map_smul, ← hmul, map_mul, map_mul, hM, mul_zero, zero_mul]
    exact (smul_eq_zero.mp h0).resolve_left hST
  have h1 : (1 : 𝔅) = 0 := by
    rw [← map_one ρ, map_eq_sum ρ 1]
    simp [hsingle]
  exact one_ne_zero h1

/-- An injective `*-homomorphism` from a finite Fock matrix algebra is a `*-isomorphism` onto its range. -/
private noncomputable def equivStarRange {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (hinj : Function.Injective ρ) : Sphere.FockOp q ≃⋆ₐ[ℂ] starRange ρ :=
  let f : Sphere.FockOp q → starRange ρ := fun M => ⟨ρ M, ⟨M, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun M N h => hinj (congrArg Subtype.val h), fun ⟨_, M, hM⟩ => ⟨M, Subtype.ext hM⟩⟩
  { Equiv.ofBijective f hbij with
    map_mul' := fun M N => Subtype.ext (map_mul ρ M N)
    map_add' := fun M N => Subtype.ext (map_add ρ M N)
    map_smul' := fun r M => Subtype.ext (map_smul ρ r M)
    map_star' := fun M => Subtype.ext (map_star ρ M) }

/-- Predicate that `Q` and `Q*` commute with the `θ`-even part and anticommute with the `θ`-odd part. -/
private def EvenComm (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (Q M : 𝔅) : Prop :=
  Q * (M + θ M) = (M + θ M) * Q ∧ Q * (M - θ M) = -((M - θ M) * Q) ∧
  star Q * (M + θ M) = (M + θ M) * star Q ∧ star Q * (M - θ M) = -((M - θ M) * star Q)

/-- Even commutation and odd anticommutation with one operator are preserved by multiplication. -/
private lemma evenComm_mul_one {θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅} {Q M N : 𝔅}
    (hM1 : Q * (M + θ M) = (M + θ M) * Q) (hM2 : Q * (M - θ M) = -((M - θ M) * Q))
    (hN1 : Q * (N + θ N) = (N + θ N) * Q) (hN2 : Q * (N - θ N) = -((N - θ N) * Q)) :
    Q * (M * N + θ (M * N)) = (M * N + θ (M * N)) * Q ∧
    Q * (M * N - θ (M * N)) = -((M * N - θ (M * N)) * Q) := by
  have htwo (X : 𝔅) : (2 : ℂ) • X = X + X := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  have hE : (2 : ℂ) • (M * N + θ (M * N)) = (M + θ M) * (N + θ N) + (M - θ M) * (N - θ N) := by
    rw [htwo, map_mul]; noncomm_ring
  have hO : (2 : ℂ) • (M * N - θ (M * N)) = (M + θ M) * (N - θ N) + (M - θ M) * (N + θ N) := by
    rw [htwo, map_mul]; noncomm_ring
  have h1a : Q * ((M + θ M) * (N + θ N)) = ((M + θ M) * (N + θ N)) * Q := by
    rw [← mul_assoc, hM1, mul_assoc, hN1, ← mul_assoc]
  have h1b : Q * ((M - θ M) * (N - θ N)) = ((M - θ M) * (N - θ N)) * Q := by
    rw [← mul_assoc, hM2, neg_mul, mul_assoc, hN2, mul_neg, neg_neg, ← mul_assoc]
  have h1 : Q * ((2 : ℂ) • (M * N + θ (M * N))) = ((2 : ℂ) • (M * N + θ (M * N))) * Q := by
    rw [hE, mul_add, h1a, h1b, ← add_mul]
  have h2a : Q * ((M + θ M) * (N - θ N)) = -(((M + θ M) * (N - θ N)) * Q) := by
    rw [← mul_assoc, hM1, mul_assoc, hN2, mul_neg, ← mul_assoc]
  have h2b : Q * ((M - θ M) * (N + θ N)) = -(((M - θ M) * (N + θ N)) * Q) := by
    rw [← mul_assoc, hM2, neg_mul, mul_assoc, hN1, ← mul_assoc]
  have h2 : Q * ((2 : ℂ) • (M * N - θ (M * N))) = -(((2 : ℂ) • (M * N - θ (M * N))) * Q) := by
    rw [hO, mul_add, h2a, h2b, ← neg_add, ← add_mul]
  refine ⟨eq_of_two_smul_eq ?_, eq_of_two_smul_eq ?_⟩
  · rw [← mul_smul_comm, ← smul_mul_assoc]; exact h1
  · rw [← mul_smul_comm, smul_neg, ← smul_mul_assoc]; exact h2

/-- The even-commuting / odd-anticommuting predicate is preserved by the star operation. -/
private lemma evenComm_star {θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅} {Q M : 𝔅} (hM : EvenComm θ Q M) :
    EvenComm θ Q (star M) := by
  rcases hM with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg star h3
    simpa [star_mul, star_add, map_star] using this.symm
  · have := congrArg (fun x => -star x) h4
    simpa [star_mul, star_sub, star_neg, map_star] using this.symm
  · have := congrArg star h1
    simpa [star_mul, star_add, map_star] using this.symm
  · have := congrArg (fun x => -star x) h2
    simpa [star_mul, star_sub, star_neg, map_star] using this.symm

/-- Elements satisfying `EvenComm θ Q` form a `*-subalgebra` of `𝔅`. -/
private def evenCommSubalgebra (θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅) (Q : 𝔅) : StarSubalgebra ℂ 𝔅 where
  carrier := {M | EvenComm θ Q M}
  mul_mem' {M N} hM hN := by
    have h1 := evenComm_mul_one hM.1 hM.2.1 hN.1 hN.2.1
    have h2 := evenComm_mul_one hM.2.2.1 hM.2.2.2 hN.2.2.1 hN.2.2.2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  add_mem' {M N} hM hN := by
    rcases hM with ⟨h1, h2, h3, h4⟩
    rcases hN with ⟨g1, g2, g3, g4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [map_add]
    · calc Q * (M + N + (θ M + θ N)) = Q * (M + θ M) + Q * (N + θ N) := by noncomm_ring
        _ = (M + θ M) * Q + (N + θ N) * Q := by rw [h1, g1]
        _ = (M + N + (θ M + θ N)) * Q := by noncomm_ring
    · calc Q * (M + N - (θ M + θ N)) = Q * (M - θ M) + Q * (N - θ N) := by noncomm_ring
        _ = -((M - θ M) * Q) + -((N - θ N) * Q) := by rw [h2, g2]
        _ = -((M + N - (θ M + θ N)) * Q) := by noncomm_ring
    · calc star Q * (M + N + (θ M + θ N)) = star Q * (M + θ M) + star Q * (N + θ N) := by
            noncomm_ring
        _ = (M + θ M) * star Q + (N + θ N) * star Q := by rw [h3, g3]
        _ = (M + N + (θ M + θ N)) * star Q := by noncomm_ring
    · calc star Q * (M + N - (θ M + θ N)) = star Q * (M - θ M) + star Q * (N - θ N) := by
            noncomm_ring
        _ = -((M - θ M) * star Q) + -((N - θ N) * star Q) := by rw [h4, g4]
        _ = -((M + N - (θ M + θ N)) * star Q) := by noncomm_ring
  algebraMap_mem' c := by
    simp only [Set.mem_setOf_eq, EvenComm, AlgHomClass.commutes]
    refine ⟨?_, by simp, ?_, by simp⟩
    · rw [← map_add, Algebra.commutes]
    · rw [← map_add, Algebra.commutes]
  star_mem' {M} hM := evenComm_star hM

/-- The `*-subalgebra` of even-commuting / odd-anticommuting elements is closed. -/
private lemma isClosed_evenCommSubalgebra {θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅} (hθ : Continuous θ) (Q : 𝔅) :
    IsClosed (evenCommSubalgebra θ Q : Set 𝔅) := by
  have hE : Continuous fun M : 𝔅 => M + θ M := continuous_id.add hθ
  have hO : Continuous fun M : 𝔅 => M - θ M := continuous_id.sub hθ
  have h1 : IsClosed {M : 𝔅 | Q * (M + θ M) = (M + θ M) * Q} :=
    isClosed_eq (continuous_const.mul hE) (hE.mul continuous_const)
  have h2 : IsClosed {M : 𝔅 | Q * (M - θ M) = -((M - θ M) * Q)} :=
    isClosed_eq (continuous_const.mul hO) (hO.mul continuous_const).neg
  have h3 : IsClosed {M : 𝔅 | star Q * (M + θ M) = (M + θ M) * star Q} :=
    isClosed_eq (continuous_const.mul hE) (hE.mul continuous_const)
  have h4 : IsClosed {M : 𝔅 | star Q * (M - θ M) = -((M - θ M) * star Q)} :=
    isClosed_eq (continuous_const.mul hO) (hO.mul continuous_const).neg
  exact h1.inter (h2.inter (h3.inter h4))

/-- An operator anticommuting with every generator and its adjoint commutes with every even element. -/
private lemma commute_even_of_anticomm {ι : Type*} {b : ι → 𝔅} {S : Finset ι}
    {θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅} (hθ : Continuous θ) (hθ_gen : ∀ y ∈ S, θ (b y) = -b y) {Q A : 𝔅}
    (hQ : ∀ y ∈ S, Q * b y + b y * Q = 0)
    (hQs : ∀ y ∈ S, Q * star (b y) + star (b y) * Q = 0)
    (hA : A ∈ modeAlgebra b S) (hev : θ A = A) :
    Q * A = A * Q ∧ star Q * A = A * star Q := by
  have hsub : modeAlgebra b S ≤ evenCommSubalgebra θ Q := by
    refine StarSubalgebra.topologicalClosure_minimal ?_ (isClosed_evenCommSubalgebra hθ Q)
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨y, hy, rfl⟩
    have hq1 : Q * b y = -(b y * Q) := eq_neg_of_add_eq_zero_left (hQ y hy)
    have hq2 : star Q * b y = -(b y * star Q) := by
      have h := congrArg star (hQs y hy)
      simp only [star_add, star_mul, star_star, star_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    refine ⟨by simp [hθ_gen y hy], ?_, by simp [hθ_gen y hy], ?_⟩
    · rw [hθ_gen y hy, sub_neg_eq_add, mul_add, add_mul, hq1]; abel
    · rw [hθ_gen y hy, sub_neg_eq_add, mul_add, add_mul, hq2]; abel
  have hmem : EvenComm θ Q A := hsub hA
  have htwo (X : 𝔅) : (2 : ℂ) • X = X + X := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  have h1 : Q * ((2 : ℂ) • A) = ((2 : ℂ) • A) * Q := by
    rw [htwo]; simpa [hev] using hmem.1
  have h2 : star Q * ((2 : ℂ) • A) = ((2 : ℂ) • A) * star Q := by
    rw [htwo]; simpa [hev] using hmem.2.2.1
  refine ⟨eq_of_two_smul_eq ?_, eq_of_two_smul_eq ?_⟩
  · rw [← mul_smul_comm, ← smul_mul_assoc]; exact h1
  · rw [← mul_smul_comm, ← smul_mul_assoc]; exact h2

/-- Projecting an outside mode onto a finite CAR family bounds its commutators with even elements. -/
private lemma comm_bound_of_car_decomp {ι : Type*} [DecidableEq ι] {b : ι → 𝔅} {S : Finset ι}
    (hcar : IsCAR b) {θ : 𝔅 ≃⋆ₐ[ℂ] 𝔅} (hθ : Continuous θ)
    (hθ_gen : ∀ y ∈ S, θ (b y) = -b y) {mode A : 𝔅} {coeff : ι → ℂ}
    (hanti : ∀ y ∈ S, mode * b y + b y * mode = 0)
    (hcomm : ∀ y ∈ S, mode * star (b y) + star (b y) * mode = coeff y • (1 : 𝔅))
    (hA : A ∈ modeAlgebra b S) (hev : θ A = A) :
    ‖A * mode - mode * A‖ + ‖A * star mode - star mode * A‖ ≤
      4 * ‖A‖ * Real.sqrt (∑ y ∈ S, ‖coeff y‖ ^ 2) := by
  let proj : 𝔅 := ∑ y ∈ S, coeff y • b y
  let rem : 𝔅 := mode - proj
  have hrem_b : ∀ y ∈ S, rem * b y + b y * rem = 0 := by
    intro y hy
    have hp : proj * b y + b y * proj = 0 := by
      simp only [proj, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        smul_mul_assoc, mul_smul_comm, ← smul_add, hcar.anti, smul_zero, Finset.sum_const_zero]
    calc rem * b y + b y * rem
        = (mode * b y + b y * mode) - (proj * b y + b y * proj) := by dsimp [rem]; noncomm_ring
      _ = 0 := by rw [hanti y hy, hp, sub_zero]
  have hrem_bs : ∀ y ∈ S, rem * star (b y) + star (b y) * rem = 0 := by
    intro y hy
    have hp : proj * star (b y) + star (b y) * proj = coeff y • (1 : 𝔅) := by
      simp only [proj, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        smul_mul_assoc, mul_smul_comm, ← smul_add, hcar.car]
      simp [hy]
    calc rem * star (b y) + star (b y) * rem
        = (mode * star (b y) + star (b y) * mode) -
            (proj * star (b y) + star (b y) * proj) := by dsimp [rem]; noncomm_ring
      _ = 0 := by rw [hcomm y hy, hp, sub_self]
  have hQ := commute_even_of_anticomm hθ hθ_gen hrem_b hrem_bs hA hev
  have hnormP : ‖proj‖ ≤ Real.sqrt (∑ y ∈ S, ‖coeff y‖ ^ 2) := by
    rcases subsingleton_or_nontrivial 𝔅 with hsub | hnt
    · haveI := hsub; rw [Subsingleton.elim proj 0, norm_zero]; exact Real.sqrt_nonneg _
    · haveI := hnt; rw [← hcar.norm_finite S coeff, Real.sqrt_sq (norm_nonneg _)]
  have hc1 : ‖A * mode - mode * A‖ ≤ 2 * ‖A‖ * ‖proj‖ := by
    have heq : A * mode - mode * A = A * proj - proj * A := by
      have hmr : mode = proj + rem := by dsimp [rem]; abel
      rw [hmr, mul_add, add_mul, hQ.1]; abel
    rw [heq]
    calc ‖A * proj - proj * A‖ ≤ ‖A * proj‖ + ‖proj * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖proj‖ + ‖proj‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖A‖ * ‖proj‖ := by ring
  have hc2 : ‖A * star mode - star mode * A‖ ≤ 2 * ‖A‖ * ‖proj‖ := by
    have heq : A * star mode - star mode * A = A * star proj - star proj * A := by
      have hmr : star mode = star proj + star rem := by
        dsimp [rem]; rw [← star_add, add_sub_cancel]
      rw [hmr, mul_add, add_mul, hQ.2]; abel
    rw [heq]
    calc ‖A * star proj - star proj * A‖ ≤ ‖A * star proj‖ + ‖star proj * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖star proj‖ + ‖star proj‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖A‖ * ‖proj‖ := by rw [norm_star]; ring
  linarith [mul_le_mul_of_nonneg_left hnormP (show 0 ≤ 4 * ‖A‖ by positivity)]

/-- The adjoint of a phase times magnetic translation: `(V* ψ)(z) = conj u · (W_{-a} ψ)(z)`. -/
private noncomputable def invTrans (a u : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj u * magTrans (-a) ψ z

/-- Forward and backward magnetic translations by the same shift cancel pointwise. -/
private lemma magTrans_neg_cancel (a : ℂ) (ψ : ℂ → ℂ) (z : ℂ) :
    magTrans a (magTrans (-a) ψ) z = ψ z := by
  unfold magTrans
  rw [← mul_assoc, ← Complex.exp_add]
  have hzero : (z * conj a - conj z * a) / 4 +
      ((z - a) * conj (-a) - conj (z - a) * (-a)) / 4 = 0 := by
    simp only [map_neg, map_sub]; ring
  rw [hzero, Complex.exp_zero, one_mul, sub_neg_eq_add, sub_add_cancel]

/-- Composing `V` with `V*` gives the identity when `‖u‖ = 1`. -/
private lemma u_mul_magTrans_invTrans {a u : ℂ} (hu : ‖u‖ = 1) (ψ : ℂ → ℂ) (z : ℂ) :
    u * magTrans a (invTrans a u ψ) z = ψ z := by
  have huu : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hpull : magTrans a (invTrans a u ψ) z = conj u * magTrans a (magTrans (-a) ψ) z := by
    unfold invTrans magTrans; ring
  rw [hpull, ← mul_assoc, huu, one_mul, magTrans_neg_cancel]

/-- Pointwise modulus of `V* ψ` equals the shifted modulus of `ψ` when `‖u‖ = 1`. -/
private lemma norm_invTrans {a u : ℂ} (hu : ‖u‖ = 1) (ψ : ℂ → ℂ) (z : ℂ) :
    ‖invTrans a u ψ z‖ = ‖ψ (z + a)‖ := by
  unfold invTrans magTrans
  rw [norm_mul, norm_mul, RCLike.norm_conj, hu, one_mul, norm_magTrans_phase (-a) z,
    one_mul, sub_neg_eq_add]

/-- Scaling a lowest-Landau-level wavefunction keeps it in `H_LLL`. -/
private lemma IsLLL.const_mul {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (c : ℂ) :
    IsLLL (fun z => c * ψ z) := by
  rcases hψ with ⟨⟨f, hf, hEq⟩, hL2⟩
  refine ⟨⟨fun z => c * f z, hf.const_mul c, fun z => ?_⟩, hL2.const_mul c⟩
  dsimp only
  rw [hEq z]; ring

/-- Adding two lowest-Landau-level wavefunctions keeps them in `H_LLL`. -/
private lemma IsLLL.add {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) :
    IsLLL (fun z => ψ z + χ z) := by
  rcases hψ with ⟨⟨f, hf, hEqf⟩, hL2f⟩
  rcases hχ with ⟨⟨g, hg, hEqg⟩, hL2g⟩
  refine ⟨⟨fun z => f z + g z, hf.add hg, fun z => ?_⟩, hL2f.add hL2g⟩
  dsimp only
  rw [hEqf z, hEqg z]; ring

/-- Subtracting two lowest-Landau-level wavefunctions keeps them in `H_LLL`. -/
private lemma IsLLL.sub {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) :
    IsLLL (fun z => ψ z - χ z) := by
  rcases hψ with ⟨⟨f, hf, hEqf⟩, hL2f⟩
  rcases hχ with ⟨⟨g, hg, hEqg⟩, hL2g⟩
  refine ⟨⟨fun z => f z - g z, hf.sub hg, fun z => ?_⟩, hL2f.sub hL2g⟩
  dsimp only
  rw [hEqf z, hEqg z]; ring

/-- Each Fock-Bargmann basis function lies in `H_LLL`. -/
private lemma isLLL_fock (j : ℕ) : IsLLL (fockBargmann j) := by
  have h := isLLL_sum_fock ({j} : Finset ℕ) (fun _ => 1)
  simpa using h

/-- The inverse magnetic translation `V*` preserves `H_LLL`. -/
private lemma IsLLL.invTrans {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (a u : ℂ) :
    IsLLL (invTrans a u ψ) :=
  (hψ.magTrans (-a)).const_mul (conj u)

/-- Magnetic translation preserves the `L²` inner product bracket for arbitrary functions. -/
private lemma braket_magTrans_any (a : ℂ) (ψ χ : ℂ → ℂ) :
    braket (magTrans a ψ) (magTrans a χ) = braket ψ χ := by
  unfold braket magTrans
  have hphase (z : ℂ) :
      conj (Complex.exp ((z * conj a - conj z * a) / 4)) *
          Complex.exp ((z * conj a - conj z * a) / 4) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_magTrans_phase]
    norm_num
  have hfun : (fun z : ℂ =>
        conj (Complex.exp ((z * conj a - conj z * a) / 4) * ψ (z - a)) *
          (Complex.exp ((z * conj a - conj z * a) / 4) * χ (z - a))) =
      fun z : ℂ => conj (ψ (z - a)) * χ (z - a) := by
    funext z
    calc conj (Complex.exp ((z * conj a - conj z * a) / 4) * ψ (z - a)) *
            (Complex.exp ((z * conj a - conj z * a) / 4) * χ (z - a))
        = (conj (Complex.exp ((z * conj a - conj z * a) / 4)) *
            Complex.exp ((z * conj a - conj z * a) / 4)) * (conj (ψ (z - a)) * χ (z - a)) := by
          rw [map_mul]; ring
      _ = conj (ψ (z - a)) * χ (z - a) := by rw [hphase z, one_mul]
  rw [hfun]
  exact integral_sub_right_eq_self (fun z => conj (ψ z) * χ z) a

/-- Unit-modulus scaling times magnetic translation preserves the `L²` bracket. -/
private lemma braket_u_magTrans {a u : ℂ} (hu : ‖u‖ = 1) (ψ χ : ℂ → ℂ) :
    braket (fun z => u * magTrans a ψ z) (fun z => u * magTrans a χ z) = braket ψ χ := by
  have huu : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have heq : braket (fun z => u * magTrans a ψ z) (fun z => u * magTrans a χ z) =
      (conj u * u) * braket (magTrans a ψ) (magTrans a χ) := by
    unfold braket
    have h : (fun z => conj (u * magTrans a ψ z) * (u * magTrans a χ z)) =
        fun z => (conj u * u) * (conj (magTrans a ψ z) * magTrans a χ z) := by
      funext z; rw [map_mul]; ring
    rw [h, integral_const_mul]
  rw [heq, huu, one_mul, braket_magTrans_any]

/-- The inverse magnetic translation `V*` preserves the `L²` bracket when `‖u‖ = 1`. -/
private lemma braket_invTrans {a u : ℂ} (hu : ‖u‖ = 1) (ψ χ : ℂ → ℂ) :
    braket (invTrans a u ψ) (invTrans a u χ) = braket ψ χ := by
  have hu' : ‖conj u‖ = 1 := by rw [RCLike.norm_conj, hu]
  exact braket_u_magTrans hu' ψ χ

/-- The bracket is conjugate-linear in the first argument under scalar multiplication. -/
private lemma braket_const_mul_left (c : ℂ) (ψ χ : ℂ → ℂ) :
    braket (fun z => c * ψ z) χ = conj c * braket ψ χ := by
  unfold braket
  have h : (fun z => conj (c * ψ z) * χ z) = fun z => conj c * (conj (ψ z) * χ z) := by
    funext z; rw [map_mul, mul_assoc]
  rw [h, integral_const_mul]

/-- The bracket is additive in the first argument on square-integrable functions. -/
private lemma braket_add_left {ψ φ χ : ℂ → ℂ} (hψ : MemLp ψ 2 volume)
    (hφ : MemLp φ 2 volume) (hχ : MemLp χ 2 volume) :
    braket (fun z => ψ z + φ z) χ = braket ψ χ + braket φ χ := by
  unfold braket
  have h : (fun z => conj (ψ z + φ z) * χ z) =
      fun z => conj (ψ z) * χ z + conj (φ z) * χ z := by
    funext z; rw [map_add, add_mul]
  rw [h]
  exact integral_add (integrable_conj_mul hψ hχ) (integrable_conj_mul hφ hχ)

/-- The bracket is subtractive in the first argument on square-integrable functions. -/
private lemma braket_sub_left {ψ φ χ : ℂ → ℂ} (hψ : MemLp ψ 2 volume)
    (hφ : MemLp φ 2 volume) (hχ : MemLp χ 2 volume) :
    braket (fun z => ψ z - φ z) χ = braket ψ χ - braket φ χ := by
  unfold braket
  have h : (fun z => conj (ψ z - φ z) * χ z) =
      fun z => conj (ψ z) * χ z - conj (φ z) * χ z := by
    funext z; rw [map_sub, sub_mul]
  rw [h]
  exact integral_sub (integrable_conj_mul hψ hχ) (integrable_conj_mul hφ hχ)

namespace SlotFermions

section NoCutoff

variable (F : SlotFermions 𝔅)

/-- Every slot mode inside `B_r(x)` belongs to `slotAlgebra x r`. -/
private lemma mem_slotAlgebra {x : ℂ} {r : ℝ} {y : Slot} (hy : ‖y.center - x‖ ≤ r) :
    F.a y ∈ F.slotAlgebra x r :=
  StarAlgebra.subset_adjoin ℂ _ ⟨y, hy, rfl⟩

/-- `slotAlgebra x r` is generated as a `*-subalgebra` by the modes in `B_r(x)`. -/
private lemma slotAlgebra_le_of_generators {x : ℂ} {r : ℝ} {S : StarSubalgebra ℂ 𝔅}
    (hgen : ∀ y : Slot, ‖y.center - x‖ ≤ r → F.a y ∈ S) :
    F.slotAlgebra x r ≤ S := by
  refine StarAlgebra.adjoin_le ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hgen y hy

/-- The parity automorphism `F.gauge π` negates every slot mode. -/
private lemma gauge_pi_mode (y : Slot) : F.gauge Real.pi (F.a y) = -F.a y := by
  rw [F.gauge_apply, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- Gauge transformations preserve the local slot algebra `slotAlgebra x r`. -/
private lemma gauge_mem_slotAlgebra (θ : ℝ) {x : ℂ} {r : ℝ} {A : 𝔅}
    (hA : A ∈ F.slotAlgebra x r) : F.gauge θ A ∈ F.slotAlgebra x r := by
  let S : StarSubalgebra ℂ 𝔅 :=
    { carrier := {B | F.gauge θ B ∈ F.slotAlgebra x r}
      mul_mem' := fun {a b} h1 h2 => by
        simp only [Set.mem_setOf_eq] at h1 h2 ⊢
        rw [map_mul]; exact mul_mem h1 h2
      add_mem' := fun {a b} h1 h2 => by
        simp only [Set.mem_setOf_eq] at h1 h2 ⊢
        rw [map_add]; exact add_mem h1 h2
      algebraMap_mem' := fun c => by
        simp only [Set.mem_setOf_eq]
        rw [AlgHomClass.commutes]; exact algebraMap_mem _ c
      star_mem' := fun {a} h1 => by
        simp only [Set.mem_setOf_eq] at h1 ⊢
        rw [map_star]; exact star_mem h1 }
  have hle : F.slotAlgebra x r ≤ S :=
    F.slotAlgebra_le_of_generators fun y hy => by
      change F.gauge θ (F.a y) ∈ F.slotAlgebra x r
      rw [F.gauge_apply]
      exact (F.slotAlgebra x r).smul_mem (F.mem_slotAlgebra hy) _
  exact hle hA

/-- The remainder mode `R_y = a_y - c(z_y)` orthogonal to the lowest Landau level. -/
private noncomputable def rem (η : ℝ → ℝ) (y : Slot) : 𝔅 :=
  F.a y - F.field η (atomFn η y)

/-- The translated mode `b_y = c(V* z_y) + (a_y - c(z_y))`. -/
private noncomputable def transMode (η : ℝ → ℝ) (a u : ℂ) (y : Slot) : 𝔅 :=
  F.field η (invTrans a u (atomFn η y)) + F.rem η y

/-- Anticommutator coefficient `{a_w, b_y*} = transAntiCoeff(y, w) • 1`. -/
private noncomputable def transAntiCoeff (η : ℝ → ℝ) (a u : ℂ) (y w : Slot) : ℂ :=
  braket (atomFn η w) (invTrans a u (atomFn η y)) +
    (if w = y then (1 : ℂ) else 0) - braket (atomFn η w) (atomFn η y)

/-- A word in the remainder operators `R_y` and `R_y*`. -/
private noncomputable def remWord (η : ℝ → ℝ) : List (Slot × Bool) → 𝔅
  | [] => 1
  | (y, false) :: tail => F.rem η y * remWord η tail
  | (y, true) :: tail => star (F.rem η y) * remWord η tail

/-- The complex span of remainder words of length strictly below `n`. -/
private noncomputable def remWordSpan (η : ℝ → ℝ) (n : ℕ) : Submodule ℂ 𝔅 :=
  Submodule.span ℂ {W : 𝔅 | ∃ s : List (Slot × Bool), s.length < n ∧ W = F.remWord η s}

/-- Pairs `((σ L) * W, L * W)` spanning the graph of the translated-mode homomorphism. -/
private noncomputable def pairSpan (η : ℝ → ℝ) (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η) :
    Submodule ℂ (𝔅 × 𝔅) :=
  Submodule.span ℂ {p : 𝔅 × 𝔅 | ∃ (L : F.lllAlgebra η) (l : List (Slot × Bool)),
    p = ((σ L : 𝔅) * F.remWord η l, (L : 𝔅) * F.remWord η l)}

/-- Concatenating lists multiplies their remainder words. -/
private lemma remWord_append (η : ℝ → ℝ) (l₁ l₂ : List (Slot × Bool)) :
    F.remWord η (l₁ ++ l₂) = F.remWord η l₁ * F.remWord η l₂ := by
  induction l₁ with
  | nil => simp [remWord]
  | cons head tail ih =>
    rcases head with ⟨y, b⟩
    cases b <;> simp [remWord, ih, mul_assoc]

/-- The adjoint of a remainder word is the reversed, flag-flipped word. -/
private lemma star_remWord (η : ℝ → ℝ) (l : List (Slot × Bool)) :
    star (F.remWord η l) = F.remWord η (l.reverse.map fun p => (p.1, !p.2)) := by
  induction l with
  | nil => simp [remWord]
  | cons head tail ih =>
    rcases head with ⟨y, b⟩
    cases b <;> simp [remWord, remWord_append, ih, star_mul]

/-- Left multiplication by `R_z` or `R_z*` raises the word-length bound by one. -/
private lemma mul_mem_remWordSpan (η : ℝ → ℝ) (z : Slot) (b : Bool) (n : ℕ) {d : 𝔅}
    (hd : d ∈ F.remWordSpan η n) :
    (if b then star (F.rem η z) else F.rem η z) * d ∈ F.remWordSpan η (n + 1) := by
  let M : 𝔅 := if b then star (F.rem η z) else F.rem η z
  let T : Submodule ℂ 𝔅 :=
    { carrier := {x | M * x ∈ F.remWordSpan η (n + 1)}
      add_mem' := fun {a c} ha hc => by
        simp only [Set.mem_setOf_eq] at ha hc ⊢
        rw [mul_add]; exact (F.remWordSpan η (n + 1)).add_mem ha hc
      zero_mem' := by
        simp only [Set.mem_setOf_eq, mul_zero]
        exact (F.remWordSpan η (n + 1)).zero_mem
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq] at hx ⊢
        rw [mul_smul_comm]; exact (F.remWordSpan η (n + 1)).smul_mem c hx }
  have hle : F.remWordSpan η n ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    refine Submodule.subset_span ⟨(z, b) :: s, by simpa using Nat.succ_lt_succ hs, ?_⟩
    cases b <;> rfl
  exact hle hd

end NoCutoff

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
include hη

/-- Every field operator `c(ψ)` for `ψ ∈ H_LLL` belongs to `A_LLL`. -/
private lemma field_mem_lllAlgebra {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.field η ψ ∈ F.lllAlgebra η :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨ψ, hψ, rfl⟩)

/-- A closed `*-subalgebra` containing all field operators `c(ψ)` contains `A_LLL`. -/
private lemma lllAlgebra_le_of_isClosed {S : StarSubalgebra ℂ 𝔅} (hS : IsClosed (S : Set 𝔅))
    (hgen : ∀ ψ, IsLLL ψ → F.field η ψ ∈ S) :
    F.lllAlgebra η ≤ S := by
  refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hS
  rintro _ ⟨ψ, hψ, rfl⟩
  exact hgen ψ hψ

/-- Every element of `A_LLL` lies in the closure of the algebra generated by all `c(ψ)`. -/
private lemma lllAlgebra_mem_closure_fields {L : 𝔅} (hL : L ∈ F.lllAlgebra η) :
    L ∈ closure (StarAlgebra.adjoin ℂ {B : 𝔅 | ∃ ψ, IsLLL ψ ∧ B = F.field η ψ} : Set 𝔅) := by
  let S : StarSubalgebra ℂ 𝔅 :=
    (StarAlgebra.adjoin ℂ {B : 𝔅 | ∃ ψ, IsLLL ψ ∧ B = F.field η ψ}).topologicalClosure
  have hle : F.lllAlgebra η ≤ S :=
    F.lllAlgebra_le_of_isClosed hη (StarSubalgebra.isClosed_topologicalClosure _)
      fun ψ hψ => StarSubalgebra.le_topologicalClosure _
        (StarAlgebra.subset_adjoin ℂ _ ⟨ψ, hψ, rfl⟩)
  exact hle hL

/-- A slot mode anticommutes with every LLL field operator. -/
private lemma mode_field_anti (w : Slot) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.a w * F.field η ψ + F.field η ψ * F.a w = 0 := by
  haveI := F.nontrivial_alg
  let delta : Slot → ℂ := fun z => if z = w then 1 else 0
  have hsum_w : Summable fun z : Slot => ‖delta z‖ ^ 2 :=
    summable_of_ne_finset_zero (s := {w}) fun z hz => by
      have hne : z ≠ w := by simpa using hz
      simp [delta, hne]
  have haw : F.a w = ∑' z : Slot, delta z • F.a z := by
    rw [tsum_eq_single w]
    · simp [delta]
    · intro z hz; simp [delta, hz]
  rw [haw]
  exact F.isCAR.smear_anti hsum_w (summable_frame hη hψ)

/-- The anticommutator `{a_w, c(ψ)*}` equals `⟨z_w, ψ⟩ • 1`. -/
private lemma mode_field_car (w : Slot) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.a w * star (F.field η ψ) + star (F.field η ψ) * F.a w =
      braket (atomFn η w) ψ • (1 : 𝔅) := by
  haveI := F.nontrivial_alg
  let delta : Slot → ℂ := fun z => if z = w then 1 else 0
  have hsum_w : Summable fun z : Slot => ‖delta z‖ ^ 2 :=
    summable_of_ne_finset_zero (s := {w}) fun z hz => by
      have hne : z ≠ w := by simpa using hz
      simp [delta, hne]
  have haw : F.a w = ∑' z : Slot, delta z • F.a z := by
    rw [tsum_eq_single w]
    · simp [delta]
    · intro z hz; simp [delta, hz]
  rw [haw]
  unfold field
  rw [F.isCAR.smear_car hsum_w (summable_frame hη hψ)]
  have htsum : (∑' z : Slot, delta z * conj (braket ψ (atomFn η z))) = braket (atomFn η w) ψ := by
    rw [tsum_eq_single w]
    · simp [delta, conj_braket]
    · intro z hz; simp [delta, hz]
  rw [htsum]

/-- Each remainder mode `R_y` anticommutes with every LLL field operator `c(ψ)`. -/
private lemma rem_field_anti (y : Slot) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.rem η y * F.field η ψ + F.field η ψ * F.rem η y = 0 := by
  have h1 := F.mode_field_anti hη y hψ
  have h2 := F.field_anti hη (isLLL_atomFn hη y) hψ
  calc F.rem η y * F.field η ψ + F.field η ψ * F.rem η y
      = (F.a y * F.field η ψ + F.field η ψ * F.a y) -
          (F.field η (atomFn η y) * F.field η ψ + F.field η ψ * F.field η (atomFn η y)) := by
        dsimp [rem]; noncomm_ring
    _ = 0 := by rw [h1, h2, sub_self]

/-- Each remainder mode `R_y` anticommutes with every LLL creation operator `c(ψ)*`. -/
private lemma rem_field_car (y : Slot) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.rem η y * star (F.field η ψ) + star (F.field η ψ) * F.rem η y = 0 := by
  have h1 := F.mode_field_car hη y hψ
  have h2 := F.field_car hη (isLLL_atomFn hη y) hψ
  calc F.rem η y * star (F.field η ψ) + star (F.field η ψ) * F.rem η y
      = (F.a y * star (F.field η ψ) + star (F.field η ψ) * F.a y) -
          (F.field η (atomFn η y) * star (F.field η ψ) +
            star (F.field η ψ) * F.field η (atomFn η y)) := by
        dsimp [rem]; noncomm_ring
    _ = 0 := by rw [h1, h2, sub_self]

/-- Remainder modes anticommute with one another. -/
private lemma rem_anti (y y' : Slot) :
    F.rem η y * F.rem η y' + F.rem η y' * F.rem η y = 0 := by
  have h1 := F.isCAR.anti y y'
  have h2 := F.mode_field_anti hη y (isLLL_atomFn hη y')
  have h3 := F.mode_field_anti hη y' (isLLL_atomFn hη y)
  have h4 := F.field_anti hη (isLLL_atomFn hη y) (isLLL_atomFn hη y')
  calc F.rem η y * F.rem η y' + F.rem η y' * F.rem η y
      = (F.a y * F.a y' + F.a y' * F.a y) -
          (F.a y * F.field η (atomFn η y') + F.field η (atomFn η y') * F.a y) -
          (F.a y' * F.field η (atomFn η y) + F.field η (atomFn η y) * F.a y') +
          (F.field η (atomFn η y) * F.field η (atomFn η y') +
            F.field η (atomFn η y') * F.field η (atomFn η y)) := by
        dsimp [rem]; noncomm_ring
    _ = 0 := by rw [h1, h2, h3, h4]; abel

/-- The anticommutator `{R_y, R_{y'}*}` equals `(δ_{yy'} - ⟨z_y, z_{y'}⟩) • 1`. -/
private lemma rem_car (y y' : Slot) :
    F.rem η y * star (F.rem η y') + star (F.rem η y') * F.rem η y =
      ((if y = y' then (1 : ℂ) else 0) - braket (atomFn η y) (atomFn η y')) • (1 : 𝔅) := by
  have h1 : F.a y * star (F.a y') + star (F.a y') * F.a y =
      (if y = y' then (1 : ℂ) else 0) • (1 : 𝔅) := by
    rw [F.isCAR.car]; split_ifs <;> simp
  have h2 := F.mode_field_car hη y (isLLL_atomFn hη y')
  have h3 : F.field η (atomFn η y) * star (F.a y') + star (F.a y') * F.field η (atomFn η y) =
      braket (atomFn η y) (atomFn η y') • (1 : 𝔅) := by
    have hs := congrArg star (F.mode_field_car hη y' (isLLL_atomFn hη y))
    simp only [star_add, star_mul, star_star, star_smul, star_one] at hs
    simpa [RCLike.star_def, conj_braket] using hs
  have h4 := F.field_car hη (isLLL_atomFn hη y) (isLLL_atomFn hη y')
  calc F.rem η y * star (F.rem η y') + star (F.rem η y') * F.rem η y
      = (F.a y * star (F.a y') + star (F.a y') * F.a y) -
          (F.a y * star (F.field η (atomFn η y')) + star (F.field η (atomFn η y')) * F.a y) -
          (F.field η (atomFn η y) * star (F.a y') + star (F.a y') * F.field η (atomFn η y)) +
          (F.field η (atomFn η y) * star (F.field η (atomFn η y')) +
            star (F.field η (atomFn η y')) * F.field η (atomFn η y)) := by
        simp only [rem, star_sub]; noncomm_ring
    _ = (if y = y' then (1 : ℂ) else 0) • (1 : 𝔅) -
          braket (atomFn η y) (atomFn η y') • (1 : 𝔅) -
          braket (atomFn η y) (atomFn η y') • (1 : 𝔅) +
          braket (atomFn η y) (atomFn η y') • (1 : 𝔅) := by
        rw [h1, h2, h3, h4]
    _ = ((if y = y' then (1 : ℂ) else 0) - braket (atomFn η y) (atomFn η y')) • (1 : 𝔅) := by
        rw [sub_smul]; abel

/-- The translated modes `b_y = c(V* z_y) + (a_y - c(z_y))` satisfy the CAR. -/
private lemma isCAR_transMode {a u : ℂ} (hu : ‖u‖ = 1) :
    IsCAR (F.transMode η a u) where
  anti y y' := by
    have h1 := F.field_anti hη ((isLLL_atomFn hη y).invTrans a u)
      ((isLLL_atomFn hη y').invTrans a u)
    have h2 := F.rem_field_anti hη y ((isLLL_atomFn hη y').invTrans a u)
    have h3 := F.rem_field_anti hη y' ((isLLL_atomFn hη y).invTrans a u)
    have h4 := F.rem_anti hη y y'
    calc F.transMode η a u y * F.transMode η a u y' +
            F.transMode η a u y' * F.transMode η a u y
        = (F.field η (invTrans a u (atomFn η y)) * F.field η (invTrans a u (atomFn η y')) +
            F.field η (invTrans a u (atomFn η y')) * F.field η (invTrans a u (atomFn η y))) +
          (F.rem η y * F.field η (invTrans a u (atomFn η y')) +
            F.field η (invTrans a u (atomFn η y')) * F.rem η y) +
          (F.rem η y' * F.field η (invTrans a u (atomFn η y)) +
            F.field η (invTrans a u (atomFn η y)) * F.rem η y') +
          (F.rem η y * F.rem η y' + F.rem η y' * F.rem η y) := by
          dsimp [transMode]; noncomm_ring
      _ = 0 := by rw [h1, h2, h3, h4]; abel
  car y y' := by
    have h1 := F.field_car hη ((isLLL_atomFn hη y).invTrans a u)
      ((isLLL_atomFn hη y').invTrans a u)
    rw [braket_invTrans hu] at h1
    have h2 := F.rem_field_car hη y ((isLLL_atomFn hη y').invTrans a u)
    have h3 : F.field η (invTrans a u (atomFn η y)) * star (F.rem η y') +
        star (F.rem η y') * F.field η (invTrans a u (atomFn η y)) = 0 := by
      have hs := congrArg star (F.rem_field_car hη y' ((isLLL_atomFn hη y).invTrans a u))
      simpa [star_add, star_mul, star_star] using hs
    have h4 := F.rem_car hη y y'
    calc F.transMode η a u y * star (F.transMode η a u y') +
            star (F.transMode η a u y') * F.transMode η a u y
        = (F.field η (invTrans a u (atomFn η y)) *
              star (F.field η (invTrans a u (atomFn η y'))) +
            star (F.field η (invTrans a u (atomFn η y'))) *
              F.field η (invTrans a u (atomFn η y))) +
          (F.rem η y * star (F.field η (invTrans a u (atomFn η y'))) +
            star (F.field η (invTrans a u (atomFn η y'))) * F.rem η y) +
          (F.field η (invTrans a u (atomFn η y)) * star (F.rem η y') +
            star (F.rem η y') * F.field η (invTrans a u (atomFn η y))) +
          (F.rem η y * star (F.rem η y') + star (F.rem η y') * F.rem η y) := by
          simp only [transMode, star_add]; noncomm_ring
      _ = braket (atomFn η y) (atomFn η y') • (1 : 𝔅) + 0 + 0 +
            ((if y = y' then (1 : ℂ) else 0) - braket (atomFn η y) (atomFn η y')) • (1 : 𝔅) := by
          rw [h1, h2, h3, h4]
      _ = if y = y' then 1 else 0 := by
          rw [sub_smul, add_zero, add_zero, add_sub_cancel]; split_ifs <;> simp

/-- Every slot mode anticommutes with every translated mode. -/
private lemma mode_transMode_anti (a u : ℂ) (w y : Slot) :
    F.a w * F.transMode η a u y + F.transMode η a u y * F.a w = 0 := by
  have h1 := F.mode_field_anti hη w ((isLLL_atomFn hη y).invTrans a u)
  have h2 := F.isCAR.anti w y
  have h3 := F.mode_field_anti hη w (isLLL_atomFn hη y)
  calc F.a w * F.transMode η a u y + F.transMode η a u y * F.a w
      = (F.a w * F.field η (invTrans a u (atomFn η y)) +
          F.field η (invTrans a u (atomFn η y)) * F.a w) +
        (F.a w * F.a y + F.a y * F.a w) -
        (F.a w * F.field η (atomFn η y) + F.field η (atomFn η y) * F.a w) := by
        dsimp [transMode, rem]; noncomm_ring
    _ = 0 := by rw [h1, h2, h3]; abel

/-- The anticommutator `{a_w, b_y*}` equals `transAntiCoeff(y, w) • 1`. -/
private lemma mode_transMode_car (a u : ℂ) (w y : Slot) :
    F.a w * star (F.transMode η a u y) + star (F.transMode η a u y) * F.a w =
      transAntiCoeff η a u y w • (1 : 𝔅) := by
  have h1 := F.mode_field_car hη w ((isLLL_atomFn hη y).invTrans a u)
  have h2 : F.a w * star (F.a y) + star (F.a y) * F.a w =
      (if w = y then (1 : ℂ) else 0) • (1 : 𝔅) := by
    rw [F.isCAR.car]; split_ifs <;> simp
  have h3 := F.mode_field_car hη w (isLLL_atomFn hη y)
  calc F.a w * star (F.transMode η a u y) + star (F.transMode η a u y) * F.a w
      = (F.a w * star (F.field η (invTrans a u (atomFn η y))) +
          star (F.field η (invTrans a u (atomFn η y))) * F.a w) +
        (F.a w * star (F.a y) + star (F.a y) * F.a w) -
        (F.a w * star (F.field η (atomFn η y)) + star (F.field η (atomFn η y)) * F.a w) := by
        simp only [transMode, rem, star_add, star_sub]; noncomm_ring
    _ = braket (atomFn η w) (invTrans a u (atomFn η y)) • (1 : 𝔅) +
          (if w = y then (1 : ℂ) else 0) • (1 : 𝔅) -
          braket (atomFn η w) (atomFn η y) • (1 : 𝔅) := by
        rw [h1, h2, h3]
    _ = transAntiCoeff η a u y w • (1 : 𝔅) := by
        simp only [transAntiCoeff, add_smul, sub_smul]

/-- Every gauge transformation scales all slot modes and all LLL field operators by the same phase. -/
private lemma exists_gauge_phase (θ : ℝ) :
    ∃ c : ℂ, (∀ y : Slot, F.gauge θ (F.a y) = c • F.a y) ∧
      (∀ ψ : ℂ → ℂ, IsLLL ψ → F.gauge θ (F.field η ψ) = c • F.field η ψ) := by
  refine ⟨Complex.exp (-(θ : ℂ) * Complex.I), fun y => F.gauge_apply θ y, fun ψ hψ => ?_⟩
  have h1 := (F.summable_field hη hψ).hasSum.map (F.gauge θ)
    (isometry_starAlgEquiv (F.gauge θ)).continuous
  have h2 : HasSum (fun x : Slot => F.gauge θ (braket ψ (atomFn η x) • F.a x))
      (Complex.exp (-(θ : ℂ) * Complex.I) • F.field η ψ) := by
    refine ((F.summable_field hη hψ).hasSum.const_smul
      (Complex.exp (-(θ : ℂ) * Complex.I))).congr_fun fun x => ?_
    rw [map_smul, F.gauge_apply, smul_comm]
  exact h1.unique h2

/-- Every gauge transformation scales slot modes and translated modes by the same phase. -/
private lemma exists_gauge_transMode (a u : ℂ) (θ : ℝ) :
    ∃ c : ℂ, (∀ y : Slot, F.gauge θ (F.a y) = c • F.a y) ∧
      (∀ y : Slot, F.gauge θ (F.transMode η a u y) = c • F.transMode η a u y) := by
  obtain ⟨c, hca, hcf⟩ := F.exists_gauge_phase hη θ
  refine ⟨c, hca, fun y => ?_⟩
  simp only [transMode, rem, map_add, map_sub, hca y,
    hcf _ ((isLLL_atomFn hη y).invTrans a u), hcf _ (isLLL_atomFn hη y), smul_add, smul_sub]

/-- The parity automorphism `F.gauge π` negates every LLL field operator. -/
private lemma gauge_pi_field {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.gauge Real.pi (F.field η ψ) = -F.field η ψ := by
  have h1 := (F.summable_field hη hψ).hasSum.map (F.gauge Real.pi)
    (isometry_starAlgEquiv (F.gauge Real.pi)).continuous
  have h2 : HasSum (fun x : Slot => F.gauge Real.pi (braket ψ (atomFn η x) • F.a x))
      (-F.field η ψ) := by
    refine ((F.summable_field hη hψ).hasSum.neg).congr_fun fun x => ?_
    rw [map_smul, F.gauge_pi_mode, smul_neg]
  exact h1.unique h2

/-- The parity automorphism `F.gauge π` negates every translated mode. -/
private lemma gauge_pi_transMode (a u : ℂ) (y : Slot) :
    F.gauge Real.pi (F.transMode η a u y) = -F.transMode η a u y := by
  simp only [transMode, rem, map_add, map_sub, F.gauge_pi_mode,
    F.gauge_pi_field hη ((isLLL_atomFn hη y).invTrans a u),
    F.gauge_pi_field hη (isLLL_atomFn hη y)]
  abel

/-- Every LLL field operator `c(ψ)` lies in `allSlots`. -/
private lemma field_mem_allSlots {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.field η ψ ∈ F.allSlots := by
  have hsum : HasSum (fun x : Slot => braket ψ (atomFn η x) • F.a x) (F.field η ψ) :=
    (F.summable_field hη hψ).hasSum
  have hfin : ∀ s : Finset Slot,
      ∑ x ∈ s, braket ψ (atomFn η x) • F.a x ∈ F.allSlots := fun s =>
    sum_mem fun x _ => (F.allSlots).smul_mem
      (StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨x, rfl⟩)) _
  exact (StarSubalgebra.isClosed_topologicalClosure _).mem_of_tendsto hsum
    (Eventually.of_forall hfin)

/-- Every translated mode `b_y` lies in `allSlots`. -/
private lemma transMode_mem_allSlots (a u : ℂ) (y : Slot) :
    F.transMode η a u y ∈ F.allSlots := by
  refine add_mem (F.field_mem_allSlots hη ((isLLL_atomFn hη y).invTrans a u)) ?_
  refine sub_mem ?_ (F.field_mem_allSlots hη (isLLL_atomFn hη y))
  exact StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨y, rfl⟩)

/-- Off-diagonal anticommutator coefficients `{a_w, b_y*}` decay rapidly, uniformly in `‖a‖ ≤ 1, ‖u‖ = 1`. -/
private lemma transAntiCoeff_decay (order : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a u : ℂ), ‖a‖ ≤ 1 → ‖u‖ = 1 →
      ∀ y w : Slot, w ≠ y →
        ‖transAntiCoeff η a u y w‖ ≤ C * ((1 + ‖y.center - w.center‖) ^ order)⁻¹ := by
  obtain ⟨Catom, hCatom_pos, hCatom⟩ := conc_atomFn hη (order + 4)
  obtain ⟨Ccoeff, hCcoeff_pos, hCcoeff⟩ := conc_coeff hη order
  refine ⟨Ccoeff * (2 ^ (order + 4) * Catom) + Ccoeff * Catom, by positivity, ?_⟩
  intro a u ha hu y w hne
  have hshift : Conc (order + 4) (2 ^ (order + 4) * Catom) y.center
      (invTrans a u (atomFn η y)) :=
    conc_shift_unit (order + 4) hCatom_pos.le ha (hCatom y) (norm_invTrans hu _)
  have h1 : ‖braket (atomFn η w) (invTrans a u (atomFn η y))‖ ≤
      Ccoeff * (2 ^ (order + 4) * Catom) * ((1 + ‖y.center - w.center‖) ^ order)⁻¹ := by
    rw [← RCLike.norm_conj, conj_braket]
    exact hCcoeff y.center _ _ w (by positivity) hshift
  have h2 : ‖braket (atomFn η w) (atomFn η y)‖ ≤
      Ccoeff * Catom * ((1 + ‖y.center - w.center‖) ^ order)⁻¹ := by
    rw [← RCLike.norm_conj, conj_braket]
    exact hCcoeff y.center _ _ w hCatom_pos.le (hCatom y)
  have hval : transAntiCoeff η a u y w =
      braket (atomFn η w) (invTrans a u (atomFn η y)) - braket (atomFn η w) (atomFn η y) := by
    simp [transAntiCoeff, hne]
  rw [hval]
  calc ‖braket (atomFn η w) (invTrans a u (atomFn η y)) - braket (atomFn η w) (atomFn η y)‖
      ≤ ‖braket (atomFn η w) (invTrans a u (atomFn η y))‖ +
          ‖braket (atomFn η w) (atomFn η y)‖ := norm_sub_le _ _
    _ ≤ Ccoeff * (2 ^ (order + 4) * Catom) * ((1 + ‖y.center - w.center‖) ^ order)⁻¹ +
          Ccoeff * Catom * ((1 + ‖y.center - w.center‖) ^ order)⁻¹ := add_le_add h1 h2
    _ = (Ccoeff * (2 ^ (order + 4) * Catom) + Ccoeff * Catom) *
          ((1 + ‖y.center - w.center‖) ^ order)⁻¹ := by ring

/-- Field operators are additive on `H_LLL`. -/
private lemma field_add {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) :
    F.field η (fun z => ψ z + χ z) = F.field η ψ + F.field η χ := by
  refine HasSum.tsum_eq (((F.summable_field hη hψ).hasSum.add
    (F.summable_field hη hχ).hasSum).congr_fun fun x => ?_)
  rw [braket_add_left hψ.2 hχ.2 (isLLL_atomFn hη x).2, add_smul]

/-- Field operators are subtractive on `H_LLL`. -/
private lemma field_sub {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) :
    F.field η (fun z => ψ z - χ z) = F.field η ψ - F.field η χ := by
  refine HasSum.tsum_eq (((F.summable_field hη hψ).hasSum.sub
    (F.summable_field hη hχ).hasSum).congr_fun fun x => ?_)
  rw [braket_sub_left hψ.2 hχ.2 (isLLL_atomFn hη x).2, sub_smul]

/-- Field operators are conjugate-linear in scalar multiplication on `H_LLL`. -/
private lemma field_const_mul (c : ℂ) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.field η (fun z => c * ψ z) = conj c • F.field η ψ := by
  refine HasSum.tsum_eq (((F.summable_field hη hψ).hasSum.const_smul (conj c)).congr_fun fun x => ?_)
  rw [braket_const_mul_left, smul_smul]

/-- The field operator of a finite Fock-Bargmann combination is the conjugate-linear sum. -/
private lemma field_sum_range (c : ℕ → ℂ) (n : ℕ) :
    F.field η (fun z => ∑ j ∈ Finset.range n, c j * fockBargmann j z) =
      ∑ j ∈ Finset.range n, conj (c j) • F.field η (fockBargmann j) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    unfold field braket; simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    rw [F.field_add hη (isLLL_sum_fock _ _) ((isLLL_fock k).const_mul (c k)), ih,
      F.field_const_mul hη (c k) (isLLL_fock k)]

/-- The field operator of a finite translated Fock-Bargmann combination is the conjugate-linear sum. -/
private lemma field_sum_range_trans (a u : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    F.field η (fun z => u * magTrans a (fun w => ∑ j ∈ Finset.range n, c j * fockBargmann j w) z) =
      ∑ j ∈ Finset.range n, conj (c j) • F.field η (fun z => u * magTrans a (fockBargmann j) z) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    unfold field magTrans braket; simp
  | succ k ih =>
    have hsplit : (fun z => u * magTrans a (fun w =>
          ∑ j ∈ Finset.range (k + 1), c j * fockBargmann j w) z) =
        fun z => u * magTrans a (fun w => ∑ j ∈ Finset.range k, c j * fockBargmann j w) z +
          c k * (u * magTrans a (fockBargmann k) z) := by
      funext z; dsimp only [magTrans]; rw [Finset.sum_range_succ]; ring
    have hprev : IsLLL (fun z => u * magTrans a (fun w =>
        ∑ j ∈ Finset.range k, c j * fockBargmann j w) z) :=
      ((isLLL_sum_fock _ _).magTrans a).const_mul u
    have hterm : IsLLL (fun z => u * magTrans a (fockBargmann k) z) :=
      ((isLLL_fock k).magTrans a).const_mul u
    rw [hsplit, Finset.sum_range_succ, F.field_add hη hprev (hterm.const_mul (c k)), ih,
      F.field_const_mul hη (c k) hterm]

/-- Every `*-endomorphism` of `A_LLL` preserves the norm of a field operator `c(φ)`. -/
private lemma norm_fieldHom_field (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η)
    {φ : ℂ → ℂ} (hφ : IsLLL φ) :
    ‖(σ ⟨F.field η φ, F.field_mem_lllAlgebra hη hφ⟩ : 𝔅)‖ = ‖F.field η φ‖ := by
  haveI := F.nontrivial_alg
  let X : F.lllAlgebra η := ⟨F.field η φ, F.field_mem_lllAlgebra hη hφ⟩
  have hXX : X * X = 0 := by
    refine Subtype.ext ?_
    change F.field η φ * F.field η φ = 0
    have h := F.field_anti hη hφ hφ
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have hsq0 : (σ X : 𝔅) * (σ X : 𝔅) = 0 := by
    change ((σ X * σ X : F.lllAlgebra η) : 𝔅) = 0
    rw [← map_mul, hXX, map_zero]; rfl
  have hre : braket φ φ = ((braket φ φ).re : ℂ) :=
    Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp (conj_braket φ φ)])
  have hnonneg : 0 ≤ (braket φ φ).re := by
    rw [← F.norm_field hη hφ]; positivity
  have hXcar : X * star X + star X * X = ((braket φ φ).re : ℂ) • (1 : F.lllAlgebra η) := by
    refine Subtype.ext ?_
    change F.field η φ * star (F.field η φ) + star (F.field η φ) * F.field η φ =
      ((braket φ φ).re : ℂ) • (1 : 𝔅)
    rw [← hre]
    exact F.field_car hη hφ hφ
  have hcar : (σ X : 𝔅) * star (σ X : 𝔅) + star (σ X : 𝔅) * (σ X : 𝔅) =
      ((braket φ φ).re : ℂ) • (1 : 𝔅) := by
    have h := congrArg (fun Y : F.lllAlgebra η => (Y : 𝔅)) (congrArg σ hXcar)
    change ((σ (X * star X + star X * X) : F.lllAlgebra η) : 𝔅) =
      ((σ (((braket φ φ).re : ℂ) • (1 : F.lllAlgebra η)) : F.lllAlgebra η) : 𝔅) at h
    rw [map_add, map_mul, map_mul, map_star, map_smul, map_one] at h
    exact h
  have hsq : ‖(σ X : 𝔅)‖ ^ 2 = ‖F.field η φ‖ ^ 2 := by
    rw [F.norm_field hη hφ]
    exact (IsCAR.norm_sq_of_car hnonneg hsq0 hcar).resolve_right one_ne_zero
  nlinarith [norm_nonneg (σ X : 𝔅), norm_nonneg (F.field η φ)]

/-- A translation field endomorphism agrees with `c(u W_a ·)` on finite Fock-Bargmann sums. -/
private lemma fieldHom_apply_sum_range {a u : ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    (c : ℕ → ℂ) (n : ℕ) :
    (σ ⟨F.field η (fun z => ∑ j ∈ Finset.range n, c j * fockBargmann j z),
        F.field_mem_lllAlgebra hη (isLLL_sum_fock _ _)⟩ : 𝔅) =
      F.field η (fun z => u * magTrans a (fun w =>
        ∑ j ∈ Finset.range n, c j * fockBargmann j w) z) := by
  have hsub : (⟨F.field η (fun z => ∑ j ∈ Finset.range n, c j * fockBargmann j z),
      F.field_mem_lllAlgebra hη (isLLL_sum_fock _ _)⟩ : F.lllAlgebra η) =
      ∑ j ∈ Finset.range n,
        conj (c j) • ⟨F.field η (fockBargmann j), F.field_mem_lllAlgebra hη (isLLL_fock j)⟩ := by
    refine Subtype.ext ?_
    simpa [AddSubmonoidClass.coe_finset_sum] using F.field_sum_range hη c n
  rw [hsub, map_sum, AddSubmonoidClass.coe_finset_sum, F.field_sum_range_trans hη a u c n]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, SetLike.val_smul]
  exact congrArg (conj (c j) • ·) (hσ.map j _ rfl)

/-- A translation field endomorphism maps `c(ψ)` to `c(u W_a ψ)` for every `ψ ∈ H_LLL`. -/
private lemma fieldHom_apply_field {a u : ℂ} (hu : ‖u‖ = 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    (σ ⟨F.field η ψ, F.field_mem_lllAlgebra hη hψ⟩ : 𝔅) =
      F.field η (fun z => u * magTrans a ψ z) := by
  let c : ℕ → ℂ := fun j => braket (fockBargmann j) ψ
  let ψN : ℕ → ℂ → ℂ := fun n z => ∑ j ∈ Finset.range n, c j * fockBargmann j z
  let V : (ℂ → ℂ) → ℂ → ℂ := fun φ z => u * magTrans a φ z
  have hle (n : ℕ) : ‖(σ ⟨F.field η ψ, F.field_mem_lllAlgebra hη hψ⟩ : 𝔅) - F.field η (V ψ)‖ ≤
      2 * ‖F.field η (ψN n) - F.field η ψ‖ := by
    let pN : F.lllAlgebra η := ⟨F.field η (ψN n), F.field_mem_lllAlgebra hη (isLLL_sum_fock _ _)⟩
    let pψ : F.lllAlgebra η := ⟨F.field η ψ, F.field_mem_lllAlgebra hη hψ⟩
    have hdiff_mem : pψ - pN = ⟨F.field η (fun z => ψ z - ψN n z),
        F.field_mem_lllAlgebra hη (hψ.sub (isLLL_sum_fock _ _))⟩ :=
      Subtype.ext (F.field_sub hη hψ (isLLL_sum_fock _ _)).symm
    have h1 : ‖(σ pψ : 𝔅) - (σ pN : 𝔅)‖ = ‖F.field η (ψN n) - F.field η ψ‖ := by
      have hsub : (σ pψ : 𝔅) - (σ pN : 𝔅) = (σ (pψ - pN) : 𝔅) := by rw [map_sub]; rfl
      rw [hsub, hdiff_mem, F.norm_fieldHom_field hη σ (hψ.sub (isLLL_sum_fock _ _)),
        F.field_sub hη hψ (isLLL_sum_fock _ _), norm_sub_rev]
    have h2 : ‖F.field η (V (ψN n)) - F.field η (V ψ)‖ = ‖F.field η (ψN n) - F.field η ψ‖ := by
      have hVsub : (fun z => V (ψN n) z - V ψ z) = V (fun w => ψN n w - ψ w) := by
        funext z; dsimp only [V, magTrans]; ring
      rw [← F.field_sub hη (((isLLL_sum_fock _ _).magTrans a).const_mul u)
        ((hψ.magTrans a).const_mul u), hVsub]
      have hsq : ‖F.field η (V (fun w => ψN n w - ψ w))‖ ^ 2 =
          ‖F.field η (fun w => ψN n w - ψ w)‖ ^ 2 := by
        rw [F.norm_field hη ((((isLLL_sum_fock _ _).sub hψ).magTrans a).const_mul u),
          F.norm_field hη ((isLLL_sum_fock _ _).sub hψ), braket_u_magTrans hu]
      have heq : ‖F.field η (V (fun w => ψN n w - ψ w))‖ =
          ‖F.field η (fun w => ψN n w - ψ w)‖ := by
        nlinarith [norm_nonneg (F.field η (V (fun w => ψN n w - ψ w))),
          norm_nonneg (F.field η (fun w => ψN n w - ψ w))]
      rw [heq, F.field_sub hη (isLLL_sum_fock _ _) hψ]
    have hstep := F.fieldHom_apply_sum_range hη hσ c n
    calc ‖(σ pψ : 𝔅) - F.field η (V ψ)‖
        = ‖((σ pψ : 𝔅) - (σ pN : 𝔅)) + (F.field η (V (ψN n)) - F.field η (V ψ))‖ := by
          rw [← hstep, sub_add_sub_cancel]
      _ ≤ ‖(σ pψ : 𝔅) - (σ pN : 𝔅)‖ + ‖F.field η (V (ψN n)) - F.field η (V ψ)‖ :=
          norm_add_le _ _
      _ = 2 * ‖F.field η (ψN n) - F.field η ψ‖ := by rw [h1, h2]; ring
  have htend : Tendsto (fun n => 2 * ‖F.field η (ψN n) - F.field η ψ‖) atTop (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp (F.hasSum_field_coeff hη hψ).tendsto_sum_nat
    have hcongr : (fun n => 2 * ‖F.field η (ψN n) - F.field η ψ‖) =
        fun n => 2 * ‖(∑ j ∈ Finset.range n, conj (c j) • F.field η (fockBargmann j)) -
          F.field η ψ‖ := by
      funext n; rw [F.field_sum_range hη c n]
    rw [hcongr]
    simpa using h0.const_mul 2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hle)))

/-- The inverse translation field endomorphism is a right inverse on the algebraic span of fields. -/
private lemma fieldHom_right_inv_adjoin {a u : ℂ} (hu : ‖u‖ = 1)
    {σ σ' : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    (hσ' : F.IsFieldHom η (fun j z => conj u * magTrans (-a) (fockBargmann j) z) σ') :
    ∀ B ∈ StarAlgebra.adjoin ℂ {B : 𝔅 | ∃ ψ, IsLLL ψ ∧ B = F.field η ψ},
      ∃ h : B ∈ F.lllAlgebra η, (σ (σ' ⟨B, h⟩) : 𝔅) = B := by
  have hu' : ‖conj u‖ = 1 := by rw [RCLike.norm_conj, hu]
  let S : StarSubalgebra ℂ 𝔅 :=
    { carrier := {B | ∃ h : B ∈ F.lllAlgebra η, (σ (σ' ⟨B, h⟩) : 𝔅) = B}
      mul_mem' := fun {X Y} ⟨hX, eX⟩ ⟨hY, eY⟩ => ⟨mul_mem hX hY, by
        have hm : (⟨X * Y, mul_mem hX hY⟩ : F.lllAlgebra η) = ⟨X, hX⟩ * ⟨Y, hY⟩ := rfl
        rw [hm, map_mul, map_mul]
        change (σ (σ' ⟨X, hX⟩) : 𝔅) * (σ (σ' ⟨Y, hY⟩) : 𝔅) = X * Y
        rw [eX, eY]⟩
      add_mem' := fun {X Y} ⟨hX, eX⟩ ⟨hY, eY⟩ => ⟨add_mem hX hY, by
        have ha : (⟨X + Y, add_mem hX hY⟩ : F.lllAlgebra η) = ⟨X, hX⟩ + ⟨Y, hY⟩ := rfl
        rw [ha, map_add, map_add]
        change (σ (σ' ⟨X, hX⟩) : 𝔅) + (σ (σ' ⟨Y, hY⟩) : 𝔅) = X + Y
        rw [eX, eY]⟩
      algebraMap_mem' := fun c => ⟨algebraMap_mem _ c, by
        have hc : (⟨algebraMap ℂ 𝔅 c, algebraMap_mem _ c⟩ : F.lllAlgebra η) =
            algebraMap ℂ (F.lllAlgebra η) c := rfl
        rw [hc, AlgHomClass.commutes, AlgHomClass.commutes]; rfl⟩
      star_mem' := fun {X} ⟨hX, eX⟩ => ⟨star_mem hX, by
        have hs : (⟨star X, star_mem hX⟩ : F.lllAlgebra η) = star ⟨X, hX⟩ := rfl
        rw [hs, map_star, map_star]
        change star (σ (σ' ⟨X, hX⟩) : 𝔅) = star X
        rw [eX]⟩ }
  have hle : StarAlgebra.adjoin ℂ {B : 𝔅 | ∃ ψ, IsLLL ψ ∧ B = F.field η ψ} ≤ S := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨F.field_mem_lllAlgebra hη hψ, ?_⟩
    have h1 : σ' ⟨F.field η ψ, F.field_mem_lllAlgebra hη hψ⟩ =
        ⟨F.field η (invTrans a u ψ), F.field_mem_lllAlgebra hη (hψ.invTrans a u)⟩ :=
      Subtype.ext (F.fieldHom_apply_field hη hu' hσ' hψ)
    rw [h1, F.fieldHom_apply_field hη hu hσ (hψ.invTrans a u)]
    congr 1; funext z; exact u_mul_magTrans_invTrans hu ψ z
  exact fun B hB => hle hB

/-- Every translation field endomorphism of `A_LLL` is contractive. -/
private lemma norm_fieldHom_le {a u : ℂ} (hu : ‖u‖ = 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    (A : F.lllAlgebra η) :
    ‖σ A‖ ≤ ‖A‖ := by
  have hu' : ‖conj u‖ = 1 := by rw [RCLike.norm_conj, hu]
  have hg' : ∀ j, IsLLL (fun z => conj u * magTrans (-a) (fockBargmann j) z) :=
    fun j => (isLLL_fock j).invTrans a u
  have horth' : ∀ i j, braket (fun z => conj u * magTrans (-a) (fockBargmann i) z)
      (fun z => conj u * magTrans (-a) (fockBargmann j) z) = if i = j then 1 else 0 := by
    intro i j; rw [braket_u_magTrans hu', braket_fock_fock]
  obtain ⟨σ', hσ'⟩ := F.exists_fieldHom hη hg' horth'
  have hcomp := F.fieldHom_right_inv_adjoin hη hu hσ hσ'
  let G : Set 𝔅 := {B : 𝔅 | ∃ ψ, IsLLL ψ ∧ B = F.field η ψ}
  have hdense : ∀ X ∈ StarAlgebra.adjoin ℂ G, ∀ Y ∈ StarAlgebra.adjoin ℂ G,
      ‖F.vac (star X * (σ A : 𝔅) * Y)‖ ≤
        ‖A‖ * Real.sqrt (F.vac (star X * X)).re * Real.sqrt (F.vac (star Y * Y)).re := by
    intro X hX Y hY
    rcases hcomp X hX with ⟨hX', eX⟩
    rcases hcomp Y hY with ⟨hY', eY⟩
    let X' : F.lllAlgebra η := σ' ⟨X, hX'⟩
    let Y' : F.lllAlgebra η := σ' ⟨Y, hY'⟩
    have hvac_eq : F.vac (star X * (σ A : 𝔅) * Y) =
        F.vac (star (X' : 𝔅) * (A : 𝔅) * (Y' : 𝔅)) := by
      have h1 : star X * (σ A : 𝔅) * Y = (σ (star X' * A * Y') : 𝔅) := by
        rw [← eX, ← eY, map_mul, map_mul, map_star]; rfl
      rw [h1, IsFieldHom.vac_map F hη hσ]; rfl
    have hXX : F.vac (star (X' : 𝔅) * (X' : 𝔅)) = F.vac (star X * X) := by
      have h1 : star (X' : 𝔅) * (X' : 𝔅) = (σ' (star ⟨X, hX'⟩ * ⟨X, hX'⟩) : 𝔅) := by
        rw [map_mul, map_star]; rfl
      rw [h1, IsFieldHom.vac_map F hη hσ']; rfl
    have hYY : F.vac (star (Y' : 𝔅) * (Y' : 𝔅)) = F.vac (star Y * Y) := by
      have h1 : star (Y' : 𝔅) * (Y' : 𝔅) = (σ' (star ⟨Y, hY'⟩ * ⟨Y, hY'⟩) : 𝔅) := by
        rw [map_mul, map_star]; rfl
      rw [h1, IsFieldHom.vac_map F hη hσ']; rfl
    rw [hvac_eq, ← hXX, ← hYY]
    exact F.norm_vac_le (A : 𝔅) (X' : 𝔅) (Y' : 𝔅)
  have hY_all : ∀ X ∈ StarAlgebra.adjoin ℂ G, ∀ Y ∈ F.lllAlgebra η,
      ‖F.vac (star X * (σ A : 𝔅) * Y)‖ ≤
        ‖A‖ * Real.sqrt (F.vac (star X * X)).re * Real.sqrt (F.vac (star Y * Y)).re := by
    intro X hX Y hY
    have hcl : IsClosed {Z : 𝔅 | ‖F.vac (star X * (σ A : 𝔅) * Z)‖ ≤
        ‖A‖ * Real.sqrt (F.vac (star X * X)).re * Real.sqrt (F.vac (star Z * Z)).re} := by
      refine isClosed_le ?_ ?_
      · exact (F.vac.continuous.comp (continuous_const.mul continuous_id)).norm
      · exact continuous_const.mul (Real.continuous_sqrt.comp
          (Complex.continuous_re.comp (F.vac.continuous.comp
            (continuous_star.mul continuous_id))))
    exact (closure_minimal (fun Z hZ => hdense X hX Z hZ) hcl)
      (F.lllAlgebra_mem_closure_fields hη hY)
  have hXY_all : ∀ X Y : F.lllAlgebra η,
      ‖F.vac (star (X : 𝔅) * (σ A : 𝔅) * Y)‖ ≤
        ‖A‖ * Real.sqrt (F.vac (star (X : 𝔅) * X)).re *
          Real.sqrt (F.vac (star (Y : 𝔅) * Y)).re := by
    intro X Y
    have hcl : IsClosed {Z : 𝔅 | ‖F.vac (star Z * (σ A : 𝔅) * (Y : 𝔅))‖ ≤
        ‖A‖ * Real.sqrt (F.vac (star Z * Z)).re *
          Real.sqrt (F.vac (star (Y : 𝔅) * Y)).re} := by
      refine isClosed_le ?_ ?_
      · exact (F.vac.continuous.comp
          ((continuous_star.mul continuous_const).mul continuous_const)).norm
      · exact (continuous_const.mul (Real.continuous_sqrt.comp
          (Complex.continuous_re.comp (F.vac.continuous.comp
            (continuous_star.mul continuous_id))))).mul continuous_const
    exact (closure_minimal (fun Z hZ => hY_all Z hZ Y Y.2) hcl)
      (F.lllAlgebra_mem_closure_fields hη X.2)
  exact F.norm_le_of_vac hη (norm_nonneg A) hXY_all

/-- The parity automorphism `F.gauge π` preserves `A_LLL`. -/
private lemma gauge_pi_mem_lllAlgebra {A : 𝔅} (hA : A ∈ F.lllAlgebra η) :
    F.gauge Real.pi A ∈ F.lllAlgebra η := by
  let S : StarSubalgebra ℂ 𝔅 :=
    { carrier := {B | F.gauge Real.pi B ∈ F.lllAlgebra η}
      mul_mem' := fun {a b} h1 h2 => by
        simp only [Set.mem_setOf_eq] at h1 h2 ⊢
        rw [map_mul]; exact mul_mem h1 h2
      add_mem' := fun {a b} h1 h2 => by
        simp only [Set.mem_setOf_eq] at h1 h2 ⊢
        rw [map_add]; exact add_mem h1 h2
      algebraMap_mem' := fun r => by
        simp only [Set.mem_setOf_eq]
        rw [AlgHomClass.commutes]; exact algebraMap_mem _ r
      star_mem' := fun {a} h1 => by
        simp only [Set.mem_setOf_eq] at h1 ⊢
        rw [map_star]; exact star_mem h1 }
  have hclosed : IsClosed (S : Set 𝔅) :=
    (F.isClosed_lllAlgebra η).preimage (isometry_starAlgEquiv (F.gauge Real.pi)).continuous
  have hle : F.lllAlgebra η ≤ S :=
    F.lllAlgebra_le_of_isClosed hη hclosed fun ψ hψ => by
      change F.gauge Real.pi (F.field η ψ) ∈ F.lllAlgebra η
      rw [F.gauge_pi_field hη hψ]
      exact neg_mem (F.field_mem_lllAlgebra hη hψ)
  exact hle hA

/-- A translation field endomorphism commutes with `F.gauge π` on the algebraic span of fields. -/
private lemma fieldHom_comm_gauge_pi_adjoin {a u : ℂ} (hu : ‖u‖ = 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ) :
    ∀ B ∈ StarAlgebra.adjoin ℂ {B : 𝔅 | ∃ ψ, IsLLL ψ ∧ B = F.field η ψ},
      ∃ h : B ∈ F.lllAlgebra η,
        F.gauge Real.pi (σ ⟨B, h⟩ : 𝔅) =
          (σ ⟨F.gauge Real.pi B, F.gauge_pi_mem_lllAlgebra hη h⟩ : 𝔅) := by
  let S : StarSubalgebra ℂ 𝔅 :=
    { carrier := {B | ∃ h : B ∈ F.lllAlgebra η,
        F.gauge Real.pi (σ ⟨B, h⟩ : 𝔅) =
          (σ ⟨F.gauge Real.pi B, F.gauge_pi_mem_lllAlgebra hη h⟩ : 𝔅)}
      mul_mem' := fun {A B} ⟨hA, eA⟩ ⟨hB, eB⟩ => ⟨mul_mem hA hB, by
        have h1 : (⟨A * B, mul_mem hA hB⟩ : F.lllAlgebra η) = ⟨A, hA⟩ * ⟨B, hB⟩ := rfl
        have h2 : (⟨F.gauge Real.pi (A * B), F.gauge_pi_mem_lllAlgebra hη (mul_mem hA hB)⟩ :
            F.lllAlgebra η) =
            ⟨F.gauge Real.pi A, F.gauge_pi_mem_lllAlgebra hη hA⟩ *
              ⟨F.gauge Real.pi B, F.gauge_pi_mem_lllAlgebra hη hB⟩ := Subtype.ext (map_mul _ _ _)
        rw [h1, h2, map_mul, map_mul]
        change F.gauge Real.pi ((σ ⟨A, hA⟩ : 𝔅) * (σ ⟨B, hB⟩ : 𝔅)) =
          (σ ⟨F.gauge Real.pi A, F.gauge_pi_mem_lllAlgebra hη hA⟩ : 𝔅) *
            (σ ⟨F.gauge Real.pi B, F.gauge_pi_mem_lllAlgebra hη hB⟩ : 𝔅)
        rw [map_mul, eA, eB]⟩
      add_mem' := fun {A B} ⟨hA, eA⟩ ⟨hB, eB⟩ => ⟨add_mem hA hB, by
        have h1 : (⟨A + B, add_mem hA hB⟩ : F.lllAlgebra η) = ⟨A, hA⟩ + ⟨B, hB⟩ := rfl
        have h2 : (⟨F.gauge Real.pi (A + B), F.gauge_pi_mem_lllAlgebra hη (add_mem hA hB)⟩ :
            F.lllAlgebra η) =
            ⟨F.gauge Real.pi A, F.gauge_pi_mem_lllAlgebra hη hA⟩ +
              ⟨F.gauge Real.pi B, F.gauge_pi_mem_lllAlgebra hη hB⟩ := Subtype.ext (map_add _ _ _)
        rw [h1, h2, map_add, map_add]
        change F.gauge Real.pi ((σ ⟨A, hA⟩ : 𝔅) + (σ ⟨B, hB⟩ : 𝔅)) =
          (σ ⟨F.gauge Real.pi A, F.gauge_pi_mem_lllAlgebra hη hA⟩ : 𝔅) +
            (σ ⟨F.gauge Real.pi B, F.gauge_pi_mem_lllAlgebra hη hB⟩ : 𝔅)
        rw [map_add, eA, eB]⟩
      algebraMap_mem' := fun r => ⟨algebraMap_mem _ r, by
        have h1 : (⟨F.gauge Real.pi (algebraMap ℂ 𝔅 r),
            F.gauge_pi_mem_lllAlgebra hη (algebraMap_mem _ r)⟩ : F.lllAlgebra η) =
            algebraMap ℂ (F.lllAlgebra η) r := Subtype.ext (AlgHomClass.commutes _ r)
        have h2 : (⟨algebraMap ℂ 𝔅 r, algebraMap_mem _ r⟩ : F.lllAlgebra η) =
            algebraMap ℂ (F.lllAlgebra η) r := rfl
        rw [h1, h2, AlgHomClass.commutes]
        change F.gauge Real.pi (algebraMap ℂ 𝔅 r) = algebraMap ℂ 𝔅 r
        exact AlgHomClass.commutes _ r⟩
      star_mem' := fun {A} ⟨hA, eA⟩ => ⟨star_mem hA, by
        have h1 : (⟨star A, star_mem hA⟩ : F.lllAlgebra η) = star ⟨A, hA⟩ := rfl
        have h2 : (⟨F.gauge Real.pi (star A), F.gauge_pi_mem_lllAlgebra hη (star_mem hA)⟩ :
            F.lllAlgebra η) = star ⟨F.gauge Real.pi A, F.gauge_pi_mem_lllAlgebra hη hA⟩ :=
          Subtype.ext (map_star _ _)
        rw [h1, h2, map_star, map_star]
        change F.gauge Real.pi (star (σ ⟨A, hA⟩ : 𝔅)) =
          star (σ ⟨F.gauge Real.pi A, F.gauge_pi_mem_lllAlgebra hη hA⟩ : 𝔅)
        rw [map_star, eA]⟩ }
  have hle : StarAlgebra.adjoin ℂ {B : 𝔅 | ∃ ψ, IsLLL ψ ∧ B = F.field η ψ} ≤ S := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨F.field_mem_lllAlgebra hη hψ, ?_⟩
    have hneg : (⟨F.gauge Real.pi (F.field η ψ),
        F.gauge_pi_mem_lllAlgebra hη (F.field_mem_lllAlgebra hη hψ)⟩ : F.lllAlgebra η) =
        -⟨F.field η ψ, F.field_mem_lllAlgebra hη hψ⟩ := Subtype.ext (F.gauge_pi_field hη hψ)
    rw [hneg, map_neg]
    change F.gauge Real.pi (σ ⟨F.field η ψ, F.field_mem_lllAlgebra hη hψ⟩ : 𝔅) =
      -(σ ⟨F.field η ψ, F.field_mem_lllAlgebra hη hψ⟩ : 𝔅)
    rw [F.fieldHom_apply_field hη hu hσ hψ,
      F.gauge_pi_field hη ((hψ.magTrans a).const_mul u)]
  exact fun B hB => hle hB

/-- A translation field endomorphism commutes with the parity automorphism `F.gauge π`. -/
private lemma fieldHom_comm_gauge_pi {a u : ℂ} (hu : ‖u‖ = 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    (L : F.lllAlgebra η) :
    F.gauge Real.pi (σ L : 𝔅) =
      (σ ⟨F.gauge Real.pi (L : 𝔅), F.gauge_pi_mem_lllAlgebra hη L.2⟩ : 𝔅) := by
  have hgen := F.fieldHom_comm_gauge_pi_adjoin hη hu hσ
  have hzero : ‖F.gauge Real.pi (σ L : 𝔅) -
      (σ ⟨F.gauge Real.pi (L : 𝔅), F.gauge_pi_mem_lllAlgebra hη L.2⟩ : 𝔅)‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨B, hB, hdist⟩ := Metric.mem_closure_iff.mp
      (F.lllAlgebra_mem_closure_fields hη L.2) (ε / 2) (by linarith)
    rcases hgen B hB with ⟨hB_lll, hBeq⟩
    let B' : F.lllAlgebra η := ⟨B, hB_lll⟩
    have hdiff : F.gauge Real.pi (σ L : 𝔅) -
        (σ ⟨F.gauge Real.pi (L : 𝔅), F.gauge_pi_mem_lllAlgebra hη L.2⟩ : 𝔅) =
        F.gauge Real.pi (σ (L - B') : 𝔅) -
          (σ ⟨F.gauge Real.pi ((L : 𝔅) - B),
            F.gauge_pi_mem_lllAlgebra hη (sub_mem L.2 hB_lll)⟩ : 𝔅) := by
      have harg : (⟨F.gauge Real.pi ((L : 𝔅) - B),
          F.gauge_pi_mem_lllAlgebra hη (sub_mem L.2 hB_lll)⟩ : F.lllAlgebra η) =
          ⟨F.gauge Real.pi (L : 𝔅), F.gauge_pi_mem_lllAlgebra hη L.2⟩ -
            ⟨F.gauge Real.pi B, F.gauge_pi_mem_lllAlgebra hη hB_lll⟩ :=
        Subtype.ext (map_sub _ _ _)
      rw [harg, map_sub, map_sub]
      change F.gauge Real.pi (σ L : 𝔅) -
          (σ ⟨F.gauge Real.pi (L : 𝔅), F.gauge_pi_mem_lllAlgebra hη L.2⟩ : 𝔅) =
        F.gauge Real.pi ((σ L : 𝔅) - (σ B' : 𝔅)) -
          ((σ ⟨F.gauge Real.pi (L : 𝔅), F.gauge_pi_mem_lllAlgebra hη L.2⟩ : 𝔅) -
            (σ ⟨F.gauge Real.pi B, F.gauge_pi_mem_lllAlgebra hη hB_lll⟩ : 𝔅))
      rw [map_sub, hBeq]; abel
    have hiso (X : 𝔅) : ‖F.gauge Real.pi X‖ = ‖X‖ := by
      rw [← dist_zero_right, ← map_zero (F.gauge Real.pi),
        (isometry_starAlgEquiv (F.gauge Real.pi)).dist_eq, dist_zero_right]
    have h1 : ‖F.gauge Real.pi (σ (L - B') : 𝔅)‖ ≤ ‖(L : 𝔅) - B‖ := by
      rw [hiso]; exact F.norm_fieldHom_le hη hu hσ (L - B')
    have h2 : ‖(σ ⟨F.gauge Real.pi ((L : 𝔅) - B),
        F.gauge_pi_mem_lllAlgebra hη (sub_mem L.2 hB_lll)⟩ : 𝔅)‖ ≤ ‖(L : 𝔅) - B‖ := by
      refine (F.norm_fieldHom_le hη hu hσ _).trans ?_
      change ‖F.gauge Real.pi ((L : 𝔅) - B)‖ ≤ ‖(L : 𝔅) - B‖
      rw [hiso]
    rw [hdiff]
    have hdist' : ‖(L : 𝔅) - B‖ < ε / 2 := by simpa [dist_eq_norm] using hdist
    calc ‖F.gauge Real.pi (σ (L - B') : 𝔅) -
            (σ ⟨F.gauge Real.pi ((L : 𝔅) - B),
              F.gauge_pi_mem_lllAlgebra hη (sub_mem L.2 hB_lll)⟩ : 𝔅)‖
        ≤ ‖F.gauge Real.pi (σ (L - B') : 𝔅)‖ +
            ‖(σ ⟨F.gauge Real.pi ((L : 𝔅) - B),
              F.gauge_pi_mem_lllAlgebra hη (sub_mem L.2 hB_lll)⟩ : 𝔅)‖ := norm_sub_le _ _
      _ ≤ ‖(L : 𝔅) - B‖ + ‖(L : 𝔅) - B‖ := add_le_add h1 h2
      _ ≤ ε := by linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- The vacuum state vanishes on any product ending in an LLL field operator `c(ψ)`. -/
private lemma vac_mul_field (Z : 𝔅) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.vac (Z * F.field η ψ) = 0 :=
  F.vac_field hη hψ Z

/-- The vacuum state vanishes on any product ending in a remainder mode `R_y`. -/
private lemma vac_mul_rem (Z : 𝔅) (y : Slot) : F.vac (Z * F.rem η y) = 0 := by
  rw [rem, mul_sub, map_sub, F.vac_annihilate, F.vac_mul_field hη Z (isLLL_atomFn hη y), sub_self]

/-- The vacuum state vanishes on any product starting with `R_y*`. -/
private lemma vac_star_rem_mul (y : Slot) (Z : 𝔅) : F.vac (star (F.rem η y) * Z) = 0 := by
  have h0 : F.vac (star (F.rem η y) * F.rem η y) = 0 := F.vac_mul_rem hη _ y
  have hle := F.norm_vac_le (1 : 𝔅) (F.rem η y) Z
  rw [mul_one, h0] at hle
  simp only [Complex.zero_re, Real.sqrt_zero, mul_zero, zero_mul] at hle
  exact norm_le_zero_iff.mp hle

/-- Every element of `A_LLL` satisfies `EvenComm (F.gauge π) R_y`. -/
private lemma lllAlgebra_le_evenComm_rem (y : Slot) :
    F.lllAlgebra η ≤ evenCommSubalgebra (F.gauge Real.pi) (F.rem η y) := by
  refine F.lllAlgebra_le_of_isClosed hη
    (isClosed_evenCommSubalgebra (isometry_starAlgEquiv (F.gauge Real.pi)).continuous _) ?_
  intro ψ hψ
  have hθ : F.gauge Real.pi (F.field η ψ) = -F.field η ψ := F.gauge_pi_field hη hψ
  have h1 : F.rem η y * F.field η ψ = -(F.field η ψ * F.rem η y) :=
    eq_neg_of_add_eq_zero_left (F.rem_field_anti hη y hψ)
  have h2 : star (F.rem η y) * F.field η ψ = -(F.field η ψ * star (F.rem η y)) := by
    have h := congrArg star (F.rem_field_car hη y hψ)
    simp only [star_add, star_mul, star_star, star_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨by simp [hθ], ?_, by simp [hθ], ?_⟩
  · rw [hθ, sub_neg_eq_add, mul_add, add_mul, h1]; abel
  · rw [hθ, sub_neg_eq_add, mul_add, add_mul, h2]; abel

/-- The vacuum vanishes on `Z * R_y * V` whenever `V ∈ A_LLL`. -/
private lemma vac_mul_rem_mul_lll (Z : 𝔅) (y : Slot) {V : 𝔅} (hV : V ∈ F.lllAlgebra η) :
    F.vac (Z * F.rem η y * V) = 0 := by
  have hmem : EvenComm (F.gauge Real.pi) (F.rem η y) V :=
    F.lllAlgebra_le_evenComm_rem hη y hV
  have hsum : (2 : ℂ) • V = (V + F.gauge Real.pi V) + (V - F.gauge Real.pi V) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  have htwo : (2 : ℂ) • (Z * F.rem η y * V) =
      Z * ((V + F.gauge Real.pi V) * F.rem η y) - Z * ((V - F.gauge Real.pi V) * F.rem η y) := by
    calc (2 : ℂ) • (Z * F.rem η y * V)
        = Z * (F.rem η y * ((2 : ℂ) • V)) := by rw [← mul_smul_comm, mul_assoc]
      _ = Z * (F.rem η y * (V + F.gauge Real.pi V) + F.rem η y * (V - F.gauge Real.pi V)) := by
          rw [hsum, mul_add]
      _ = Z * ((V + F.gauge Real.pi V) * F.rem η y - (V - F.gauge Real.pi V) * F.rem η y) := by
          rw [hmem.1, hmem.2.1, ← sub_eq_add_neg]
      _ = Z * ((V + F.gauge Real.pi V) * F.rem η y) -
            Z * ((V - F.gauge Real.pi V) * F.rem η y) := by rw [mul_sub]
  have hvac : (2 : ℂ) * F.vac (Z * F.rem η y * V) = 0 := by
    rw [← smul_eq_mul, ← map_smul, htwo, map_sub, ← mul_assoc, ← mul_assoc,
      F.vac_mul_rem hη _ y, F.vac_mul_rem hη _ y, sub_self]
  exact (mul_eq_zero.mp hvac).resolve_left (by norm_num)

/-- The vacuum vanishes on `U * R_y* * Z` whenever `U ∈ A_LLL`. -/
private lemma vac_lll_mul_star_rem_mul {U : 𝔅} (hU : U ∈ F.lllAlgebra η) (y : Slot) (Z : 𝔅) :
    F.vac (U * star (F.rem η y) * Z) = 0 := by
  have hmem : EvenComm (F.gauge Real.pi) (F.rem η y) U :=
    F.lllAlgebra_le_evenComm_rem hη y hU
  have hsum : (2 : ℂ) • U = (U + F.gauge Real.pi U) + (U - F.gauge Real.pi U) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  have h2 : (U - F.gauge Real.pi U) * star (F.rem η y) =
      -(star (F.rem η y) * (U - F.gauge Real.pi U)) := by
    rw [hmem.2.2.2, neg_neg]
  have htwo : (2 : ℂ) • (U * star (F.rem η y) * Z) =
      star (F.rem η y) * ((U + F.gauge Real.pi U) * Z) -
        star (F.rem η y) * ((U - F.gauge Real.pi U) * Z) := by
    calc (2 : ℂ) • (U * star (F.rem η y) * Z)
        = (((2 : ℂ) • U) * star (F.rem η y)) * Z := by rw [← smul_mul_assoc, ← smul_mul_assoc]
      _ = ((U + F.gauge Real.pi U) * star (F.rem η y) +
            (U - F.gauge Real.pi U) * star (F.rem η y)) * Z := by rw [hsum, add_mul]
      _ = (star (F.rem η y) * (U + F.gauge Real.pi U) -
            star (F.rem η y) * (U - F.gauge Real.pi U)) * Z := by
          rw [← hmem.2.2.1, h2, ← sub_eq_add_neg]
      _ = star (F.rem η y) * ((U + F.gauge Real.pi U) * Z) -
            star (F.rem η y) * ((U - F.gauge Real.pi U) * Z) := by
          rw [sub_mul, mul_assoc, mul_assoc]
  have hvac : (2 : ℂ) * F.vac (U * star (F.rem η y) * Z) = 0 := by
    rw [← smul_eq_mul, ← map_smul, htwo, map_sub,
      F.vac_star_rem_mul hη y _, F.vac_star_rem_mul hη y _, sub_self]
  exact (mul_eq_zero.mp hvac).resolve_left (by norm_num)

/-- Moving `R_y` past a remainder word produces a sign plus strictly shorter words. -/
private lemma rem_mul_remWord_sub (y : Slot) (t : List (Slot × Bool)) :
    F.rem η y * F.remWord η t - ((-1 : ℂ) ^ t.length) • (F.remWord η t * F.rem η y) ∈
      F.remWordSpan η t.length := by
  induction t with
  | nil => simp [remWord]
  | cons head tail ih =>
    rcases head with ⟨z, b⟩
    let d : 𝔅 := F.rem η y * F.remWord η tail -
      ((-1 : ℂ) ^ tail.length) • (F.remWord η tail * F.rem η y)
    cases b
    · have hanti : F.rem η y * F.rem η z = -(F.rem η z * F.rem η y) :=
        eq_neg_of_add_eq_zero_left (F.rem_anti hη y z)
      have hstep : F.rem η y * F.remWord η ((z, false) :: tail) -
          ((-1 : ℂ) ^ ((z, false) :: tail).length) •
            (F.remWord η ((z, false) :: tail) * F.rem η y) = -(F.rem η z * d) := by
        simp only [remWord, List.length_cons, pow_succ, mul_neg_one, neg_smul, d]
        rw [← mul_assoc, hanti, neg_mul, mul_sub, mul_smul_comm]
        simp only [mul_assoc]; abel
      rw [hstep]
      exact Submodule.neg_mem _ (by simpa [d] using F.mul_mem_remWordSpan η z false tail.length ih)
    · let c : ℂ := (if y = z then (1 : ℂ) else 0) - braket (atomFn η y) (atomFn η z)
      have hcar : F.rem η y * star (F.rem η z) = c • (1 : 𝔅) - star (F.rem η z) * F.rem η y :=
        eq_sub_of_add_eq (F.rem_car hη y z)
      have hstep : F.rem η y * F.remWord η ((z, true) :: tail) -
          ((-1 : ℂ) ^ ((z, true) :: tail).length) •
            (F.remWord η ((z, true) :: tail) * F.rem η y) =
          c • F.remWord η tail - star (F.rem η z) * d := by
        simp only [remWord, List.length_cons, pow_succ, mul_neg_one, neg_smul, d]
        rw [← mul_assoc, hcar, sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm]
        simp only [mul_assoc]; abel
      rw [hstep]
      refine sub_mem ?_ ?_
      · exact Submodule.smul_mem _ c
          (Submodule.subset_span ⟨tail, Nat.lt_succ_self _, rfl⟩)
      · simpa [d] using F.mul_mem_remWordSpan η z true tail.length ih

/-- The vacuum state factorizes across `A_LLL` and any remainder word. -/
private lemma vac_factor_remWord (l : List (Slot × Bool)) {U V : 𝔅}
    (hU : U ∈ F.lllAlgebra η) (hV : V ∈ F.lllAlgebra η) :
    F.vac (U * F.remWord η l * V) = F.vac (U * V) * F.vac (F.remWord η l) := by
  let Good : Submodule ℂ 𝔅 :=
    { carrier := {W | ∀ U ∈ F.lllAlgebra η, ∀ V ∈ F.lllAlgebra η,
        F.vac (U * W * V) = F.vac (U * V) * F.vac W}
      add_mem' := fun ha hb U hU V hV => by
        rw [mul_add, add_mul, map_add, map_add, ha U hU V hV, hb U hU V hV, mul_add]
      zero_mem' := fun U _ V _ => by simp
      smul_mem' := fun c W hW U hU V hV => by
        rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hW U hU V hV,
          smul_eq_mul, smul_eq_mul]; ring }
  suffices hmain : ∀ n : ℕ, ∀ s : List (Slot × Bool), s.length ≤ n → F.remWord η s ∈ Good by
    exact hmain l.length l le_rfl U hU V hV
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    cases s with
    | nil =>
      intro U _ V _
      simp [remWord, F.vac_one]
    | cons head tail =>
      rcases head with ⟨y, b⟩
      cases b
      · have hspan : F.remWordSpan η tail.length ≤ Good := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨r, hr, rfl⟩
          exact ih tail.length (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hs) r hr.le
        have hd : F.rem η y * F.remWord η tail -
            ((-1 : ℂ) ^ tail.length) • (F.remWord η tail * F.rem η y) ∈ Good :=
          hspan (F.rem_mul_remWord_sub hη y tail)
        have hright : F.remWord η tail * F.rem η y ∈ Good := by
          intro U _ V hV
          rw [← mul_assoc, F.vac_mul_rem_mul_lll hη _ y hV, F.vac_mul_rem hη _ y, mul_zero]
        have hsum : F.remWord η ((y, false) :: tail) =
            (F.rem η y * F.remWord η tail -
              ((-1 : ℂ) ^ tail.length) • (F.remWord η tail * F.rem η y)) +
            ((-1 : ℂ) ^ tail.length) • (F.remWord η tail * F.rem η y) := by
          simp [remWord]
        rw [hsum]
        exact Submodule.add_mem _ hd (Submodule.smul_mem _ _ hright)
      · intro U hU V _
        simp only [remWord]
        rw [← mul_assoc U (star (F.rem η y)) _, mul_assoc (U * star (F.rem η y)),
          F.vac_lll_mul_star_rem_mul hη hU y _, F.vac_star_rem_mul hη y _, mul_zero]

/-- A remainder word commutes with the even part of `L ∈ A_LLL` and scales the odd part by `(-1)^|l|`. -/
private lemma remWord_comm_lll (l : List (Slot × Bool)) {L : 𝔅} (hL : L ∈ F.lllAlgebra η) :
    F.remWord η l * (L + F.gauge Real.pi L) = (L + F.gauge Real.pi L) * F.remWord η l ∧
    F.remWord η l * (L - F.gauge Real.pi L) =
      ((-1 : ℂ) ^ l.length) • ((L - F.gauge Real.pi L) * F.remWord η l) := by
  induction l with
  | nil => simp [remWord]
  | cons head tail ih =>
    rcases head with ⟨y, b⟩
    have hev := F.lllAlgebra_le_evenComm_rem hη y hL
    cases b
    · refine ⟨?_, ?_⟩
      · simp only [remWord]
        rw [mul_assoc, ih.1, ← mul_assoc, hev.1, mul_assoc]
      · simp only [remWord, List.length_cons, pow_succ]
        rw [mul_assoc, ih.2, mul_smul_comm, ← mul_assoc, hev.2.1, neg_mul, smul_neg, mul_assoc,
          mul_neg_one, neg_smul]
    · refine ⟨?_, ?_⟩
      · simp only [remWord]
        rw [mul_assoc, ih.1, ← mul_assoc, hev.2.2.1, mul_assoc]
      · simp only [remWord, List.length_cons, pow_succ]
        rw [mul_assoc, ih.2, mul_smul_comm, ← mul_assoc, hev.2.2.2, neg_mul, smul_neg, mul_assoc,
          mul_neg_one, neg_smul]

/-- The even part of an element of `A_LLL` under `F.gauge π`. -/
private noncomputable def lllEven (L : F.lllAlgebra η) : F.lllAlgebra η :=
  (2 : ℂ)⁻¹ • (L + ⟨F.gauge Real.pi (L : 𝔅), F.gauge_pi_mem_lllAlgebra hη L.2⟩)

/-- The odd part of an element of `A_LLL` under `F.gauge π`. -/
private noncomputable def lllOdd (L : F.lllAlgebra η) : F.lllAlgebra η :=
  (2 : ℂ)⁻¹ • (L - ⟨F.gauge Real.pi (L : 𝔅), F.gauge_pi_mem_lllAlgebra hη L.2⟩)

/-- A translation field endomorphism commutes with taking the even part in `A_LLL`. -/
private lemma fieldHom_lllEven {a u : ℂ} (hu : ‖u‖ = 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    (L : F.lllAlgebra η) :
    σ (F.lllEven hη L) = F.lllEven hη (σ L) := by
  refine Subtype.ext ?_
  change (σ ((2 : ℂ)⁻¹ • (L + ⟨F.gauge Real.pi (L : 𝔅), _⟩)) : 𝔅) = _
  rw [map_smul, map_add]
  change (2 : ℂ)⁻¹ • ((σ L : 𝔅) + (σ ⟨F.gauge Real.pi (L : 𝔅), _⟩ : 𝔅)) = _
  rw [← F.fieldHom_comm_gauge_pi hη hu hσ L]; rfl

/-- A translation field endomorphism commutes with taking the odd part in `A_LLL`. -/
private lemma fieldHom_lllOdd {a u : ℂ} (hu : ‖u‖ = 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    (L : F.lllAlgebra η) :
    σ (F.lllOdd hη L) = F.lllOdd hη (σ L) := by
  refine Subtype.ext ?_
  change (σ ((2 : ℂ)⁻¹ • (L - ⟨F.gauge Real.pi (L : 𝔅), _⟩)) : 𝔅) = _
  rw [map_smul, map_sub]
  change (2 : ℂ)⁻¹ • ((σ L : 𝔅) - (σ ⟨F.gauge Real.pi (L : 𝔅), _⟩ : 𝔅)) = _
  rw [← F.fieldHom_comm_gauge_pi hη hu hσ L]; rfl

/-- Moving a remainder word past `L ∈ A_LLL` splits `L` into its even and odd parts. -/
private lemma remWord_mul_lll (l : List (Slot × Bool)) (L : F.lllAlgebra η) :
    F.remWord η l * (L : 𝔅) =
      (F.lllEven hη L : 𝔅) * F.remWord η l +
        ((-1 : ℂ) ^ l.length) • ((F.lllOdd hη L : 𝔅) * F.remWord η l) := by
  have hcomm := F.remWord_comm_lll hη l L.2
  have hinv : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  have hsplit : (L : 𝔅) = (F.lllEven hη L : 𝔅) + (F.lllOdd hη L : 𝔅) := by
    have h2 : (2 : ℂ) • (L : 𝔅) = ((L : 𝔅) + F.gauge Real.pi (L : 𝔅)) +
        ((L : 𝔅) - F.gauge Real.pi (L : 𝔅)) := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    have h := congrArg ((2 : ℂ)⁻¹ • ·) h2
    rw [smul_smul, hinv, one_smul, smul_add] at h
    exact h
  calc F.remWord η l * (L : 𝔅)
      = F.remWord η l * (F.lllEven hη L : 𝔅) + F.remWord η l * (F.lllOdd hη L : 𝔅) := by
          rw [hsplit, mul_add]
    _ = (F.lllEven hη L : 𝔅) * F.remWord η l +
          ((-1 : ℂ) ^ l.length) • ((F.lllOdd hη L : 𝔅) * F.remWord η l) := by
          change F.remWord η l * ((2 : ℂ)⁻¹ • ((L : 𝔅) + F.gauge Real.pi (L : 𝔅))) +
              F.remWord η l * ((2 : ℂ)⁻¹ • ((L : 𝔅) - F.gauge Real.pi (L : 𝔅))) = _
          rw [mul_smul_comm, mul_smul_comm, hcomm.1, hcomm.2, smul_comm,
            ← smul_mul_assoc (2 : ℂ)⁻¹, ← smul_mul_assoc (2 : ℂ)⁻¹]
          rfl

/-- Componentwise product of two generators of `pairSpan` stays in `pairSpan`. -/
private lemma pairSpan_mul_gen {a u : ℂ} (hu : ‖u‖ = 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    (L₁ : F.lllAlgebra η) (l₁ : List (Slot × Bool))
    (L₂ : F.lllAlgebra η) (l₂ : List (Slot × Bool)) :
    (((σ L₁ : 𝔅) * F.remWord η l₁) * ((σ L₂ : 𝔅) * F.remWord η l₂),
      ((L₁ : 𝔅) * F.remWord η l₁) * ((L₂ : 𝔅) * F.remWord η l₂)) ∈ F.pairSpan η σ := by
  have hE := F.fieldHom_lllEven hη hu hσ L₂
  have hO := F.fieldHom_lllOdd hη hu hσ L₂
  have h1 : ((σ L₁ : 𝔅) * F.remWord η l₁) * ((σ L₂ : 𝔅) * F.remWord η l₂) =
      (σ (L₁ * F.lllEven hη L₂) : 𝔅) * F.remWord η (l₁ ++ l₂) +
        ((-1 : ℂ) ^ l₁.length) • ((σ (L₁ * F.lllOdd hη L₂) : 𝔅) * F.remWord η (l₁ ++ l₂)) := by
    rw [mul_assoc (σ L₁ : 𝔅), ← mul_assoc (F.remWord η l₁), F.remWord_mul_lll hη l₁ (σ L₂),
      ← hE, ← hO, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_mul, map_mul]
    simp only [MulMemClass.coe_mul, remWord_append, mul_assoc]
  have h2 : ((L₁ : 𝔅) * F.remWord η l₁) * ((L₂ : 𝔅) * F.remWord η l₂) =
      ((L₁ * F.lllEven hη L₂ : F.lllAlgebra η) : 𝔅) * F.remWord η (l₁ ++ l₂) +
        ((-1 : ℂ) ^ l₁.length) •
          (((L₁ * F.lllOdd hη L₂ : F.lllAlgebra η) : 𝔅) * F.remWord η (l₁ ++ l₂)) := by
    rw [mul_assoc (L₁ : 𝔅), ← mul_assoc (F.remWord η l₁), F.remWord_mul_lll hη l₁ L₂,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    simp only [MulMemClass.coe_mul, remWord_append, mul_assoc]
  have hpair : (((σ L₁ : 𝔅) * F.remWord η l₁) * ((σ L₂ : 𝔅) * F.remWord η l₂),
      ((L₁ : 𝔅) * F.remWord η l₁) * ((L₂ : 𝔅) * F.remWord η l₂)) =
      ((σ (L₁ * F.lllEven hη L₂) : 𝔅) * F.remWord η (l₁ ++ l₂),
        ((L₁ * F.lllEven hη L₂ : F.lllAlgebra η) : 𝔅) * F.remWord η (l₁ ++ l₂)) +
      ((-1 : ℂ) ^ l₁.length) •
        ((σ (L₁ * F.lllOdd hη L₂) : 𝔅) * F.remWord η (l₁ ++ l₂),
          ((L₁ * F.lllOdd hη L₂ : F.lllAlgebra η) : 𝔅) * F.remWord η (l₁ ++ l₂)) :=
    Prod.ext h1 h2
  rw [hpair]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨_, _, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))

/-- The pair span is closed under componentwise multiplication. -/
private lemma pairSpan_mul {a u : ℂ} (hu : ‖u‖ = 1) {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    {p₁ p₂ : 𝔅 × 𝔅} (h₁ : p₁ ∈ F.pairSpan η σ) (h₂ : p₂ ∈ F.pairSpan η σ) :
    (p₁.1 * p₂.1, p₁.2 * p₂.2) ∈ F.pairSpan η σ := by
  have hleft (L₁ : F.lllAlgebra η) (l₁ : List (Slot × Bool)) :
      (((σ L₁ : 𝔅) * F.remWord η l₁) * p₂.1, ((L₁ : 𝔅) * F.remWord η l₁) * p₂.2) ∈
        F.pairSpan η σ := by
    let T : Submodule ℂ (𝔅 × 𝔅) :=
      { carrier := {q | (((σ L₁ : 𝔅) * F.remWord η l₁) * q.1,
          ((L₁ : 𝔅) * F.remWord η l₁) * q.2) ∈ F.pairSpan η σ}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_setOf_eq] at hx hy ⊢
          have h : (((σ L₁ : 𝔅) * F.remWord η l₁) * (x + y).1,
              ((L₁ : 𝔅) * F.remWord η l₁) * (x + y).2) =
              (((σ L₁ : 𝔅) * F.remWord η l₁) * x.1, ((L₁ : 𝔅) * F.remWord η l₁) * x.2) +
              (((σ L₁ : 𝔅) * F.remWord η l₁) * y.1, ((L₁ : 𝔅) * F.remWord η l₁) * y.2) :=
            Prod.ext (mul_add _ _ _) (mul_add _ _ _)
          rw [h]; exact (F.pairSpan η σ).add_mem hx hy
        zero_mem' := by
          simp only [Set.mem_setOf_eq, Prod.fst_zero, Prod.snd_zero, mul_zero]
          change (0 : 𝔅 × 𝔅) ∈ F.pairSpan η σ
          exact (F.pairSpan η σ).zero_mem
        smul_mem' := fun c q hq => by
          simp only [Set.mem_setOf_eq] at hq ⊢
          have h : (((σ L₁ : 𝔅) * F.remWord η l₁) * (c • q).1,
              ((L₁ : 𝔅) * F.remWord η l₁) * (c • q).2) =
              c • (((σ L₁ : 𝔅) * F.remWord η l₁) * q.1, ((L₁ : 𝔅) * F.remWord η l₁) * q.2) :=
            Prod.ext (mul_smul_comm _ _ _) (mul_smul_comm _ _ _)
          rw [h]; exact (F.pairSpan η σ).smul_mem c hq }
    have hle : F.pairSpan η σ ≤ T := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨L₂, l₂, rfl⟩
      exact F.pairSpan_mul_gen hη hu hσ L₁ l₁ L₂ l₂
    exact hle h₂
  let T : Submodule ℂ (𝔅 × 𝔅) :=
    { carrier := {q | (q.1 * p₂.1, q.2 * p₂.2) ∈ F.pairSpan η σ}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        have h : ((x + y).1 * p₂.1, (x + y).2 * p₂.2) =
            (x.1 * p₂.1, x.2 * p₂.2) + (y.1 * p₂.1, y.2 * p₂.2) :=
          Prod.ext (add_mul _ _ _) (add_mul _ _ _)
        rw [h]; exact (F.pairSpan η σ).add_mem hx hy
      zero_mem' := by
        simp only [Set.mem_setOf_eq, Prod.fst_zero, Prod.snd_zero, zero_mul]
        change (0 : 𝔅 × 𝔅) ∈ F.pairSpan η σ
        exact (F.pairSpan η σ).zero_mem
      smul_mem' := fun c q hq => by
        simp only [Set.mem_setOf_eq] at hq ⊢
        have h : ((c • q).1 * p₂.1, (c • q).2 * p₂.2) = c • (q.1 * p₂.1, q.2 * p₂.2) :=
          Prod.ext (smul_mul_assoc _ _ _) (smul_mul_assoc _ _ _)
        rw [h]; exact (F.pairSpan η σ).smul_mem c hq }
  have hle : F.pairSpan η σ ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L₁, l₁, rfl⟩
    exact hleft L₁ l₁
  exact hle h₁

/-- The pair span is closed under componentwise adjoints. -/
private lemma pairSpan_star {a u : ℂ} (hu : ‖u‖ = 1) {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    {p : 𝔅 × 𝔅} (hp : p ∈ F.pairSpan η σ) : (star p.1, star p.2) ∈ F.pairSpan η σ := by
  let T : Submodule ℂ (𝔅 × 𝔅) :=
    { carrier := {q | (star q.1, star q.2) ∈ F.pairSpan η σ}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        have h : (star (x + y).1, star (x + y).2) =
            (star x.1, star x.2) + (star y.1, star y.2) :=
          Prod.ext (star_add _ _) (star_add _ _)
        rw [h]; exact (F.pairSpan η σ).add_mem hx hy
      zero_mem' := by
        simp only [Set.mem_setOf_eq, Prod.fst_zero, Prod.snd_zero, star_zero]
        change (0 : 𝔅 × 𝔅) ∈ F.pairSpan η σ
        exact (F.pairSpan η σ).zero_mem
      smul_mem' := fun c q hq => by
        simp only [Set.mem_setOf_eq] at hq ⊢
        have h : (star (c • q).1, star (c • q).2) = star c • (star q.1, star q.2) :=
          Prod.ext (star_smul _ _) (star_smul _ _)
        rw [h]; exact (F.pairSpan η σ).smul_mem (star c) hq }
  have hle : F.pairSpan η σ ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L, l, rfl⟩
    let l' : List (Slot × Bool) := l.reverse.map fun q => (q.1, !q.2)
    have hE := F.fieldHom_lllEven hη hu hσ (star L)
    have hO := F.fieldHom_lllOdd hη hu hσ (star L)
    have h1 : star ((σ L : 𝔅) * F.remWord η l) =
        (σ (F.lllEven hη (star L)) : 𝔅) * F.remWord η l' +
          ((-1 : ℂ) ^ l'.length) • ((σ (F.lllOdd hη (star L)) : 𝔅) * F.remWord η l') := by
      rw [star_mul, F.star_remWord η l]
      have hs : star (σ L : 𝔅) = (σ (star L) : 𝔅) := by rw [map_star]; rfl
      rw [hs, F.remWord_mul_lll hη l' (σ (star L)), ← hE, ← hO]
    have h2 : star ((L : 𝔅) * F.remWord η l) =
        (F.lllEven hη (star L) : 𝔅) * F.remWord η l' +
          ((-1 : ℂ) ^ l'.length) • ((F.lllOdd hη (star L) : 𝔅) * F.remWord η l') := by
      rw [star_mul, F.star_remWord η l]
      exact F.remWord_mul_lll hη l' (star L)
    have hpair : (star ((σ L : 𝔅) * F.remWord η l), star ((L : 𝔅) * F.remWord η l)) =
        ((σ (F.lllEven hη (star L)) : 𝔅) * F.remWord η l',
          (F.lllEven hη (star L) : 𝔅) * F.remWord η l') +
        ((-1 : ℂ) ^ l'.length) •
          ((σ (F.lllOdd hη (star L)) : 𝔅) * F.remWord η l',
            (F.lllOdd hη (star L) : 𝔅) * F.remWord η l') := Prod.ext h1 h2
    change (star ((σ L : 𝔅) * F.remWord η l), star ((L : 𝔅) * F.remWord η l)) ∈ F.pairSpan η σ
    rw [hpair]
    exact (F.pairSpan η σ).add_mem (Submodule.subset_span ⟨_, _, rfl⟩)
      ((F.pairSpan η σ).smul_mem _ (Submodule.subset_span ⟨_, _, rfl⟩))
  exact hle hp

/-- Every pair in `pairSpan` has the required vacuum compression identity. -/
private lemma vac_compression_of_pairSpan {a u : ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    {p : 𝔅 × 𝔅} (hp : p ∈ F.pairSpan η σ) (X Y : F.lllAlgebra η) :
    F.vac (star (X : 𝔅) * p.2 * Y) = F.vac (star (σ X : 𝔅) * p.1 * σ Y) := by
  let T : Submodule ℂ (𝔅 × 𝔅) :=
    { carrier := {q | ∀ X Y : F.lllAlgebra η,
        F.vac (star (X : 𝔅) * q.2 * Y) = F.vac (star (σ X : 𝔅) * q.1 * σ Y)}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        intro X Y
        simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add, hx X Y, hy X Y]
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        intro X Y; simp
      smul_mem' := fun c q hq => by
        simp only [Set.mem_setOf_eq] at hq ⊢
        intro X Y
        simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_mul_assoc, map_smul, hq X Y] }
  have hle : F.pairSpan η σ ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L, l, rfl⟩
    intro X Y
    have hmulL : star (X : 𝔅) * (L : 𝔅) = ((star X * L : F.lllAlgebra η) : 𝔅) := rfl
    have hmulσL : star (σ X : 𝔅) * (σ L : 𝔅) = ((σ (star X * L) : F.lllAlgebra η) : 𝔅) := by
      rw [map_mul, map_star]; rfl
    calc F.vac (star (X : 𝔅) * ((L : 𝔅) * F.remWord η l) * (Y : 𝔅))
        = F.vac (((star X * L : F.lllAlgebra η) : 𝔅) * F.remWord η l * (Y : 𝔅)) := by
            rw [← mul_assoc (star (X : 𝔅)) (L : 𝔅) (F.remWord η l), hmulL]
      _ = F.vac (((star X * L : F.lllAlgebra η) : 𝔅) * (Y : 𝔅)) * F.vac (F.remWord η l) :=
            F.vac_factor_remWord hη l (star X * L).2 Y.2
      _ = F.vac ((σ (star X * L * Y) : F.lllAlgebra η) : 𝔅) * F.vac (F.remWord η l) := by
            rw [show ((star X * L : F.lllAlgebra η) : 𝔅) * (Y : 𝔅) =
                ((star X * L * Y : F.lllAlgebra η) : 𝔅) from rfl,
              ← IsFieldHom.vac_map F hη hσ (star X * L * Y)]
      _ = F.vac (((σ (star X * L) : F.lllAlgebra η) : 𝔅) * (σ Y : 𝔅)) *
            F.vac (F.remWord η l) := by rw [map_mul]; rfl
      _ = F.vac (((σ (star X * L) : F.lllAlgebra η) : 𝔅) * F.remWord η l * (σ Y : 𝔅)) :=
            (F.vac_factor_remWord hη l (σ (star X * L)).2 (σ Y).2).symm
      _ = F.vac (star (σ X : 𝔅) * ((σ L : 𝔅) * F.remWord η l) * (σ Y : 𝔅)) := by
            rw [← hmulσL, mul_assoc (star (σ X : 𝔅)) (σ L : 𝔅) (F.remWord η l)]
  exact hle hp X Y

/-- Each generator pair `(a_y, b_y)` lies in `pairSpan`. -/
private lemma generator_mem_pairSpan {a u : ℂ} (hu : ‖u‖ = 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ) (y : Slot) :
    (F.a y, F.transMode η a u y) ∈ F.pairSpan η σ := by
  let Ly : F.lllAlgebra η :=
    ⟨F.field η (invTrans a u (atomFn η y)),
      F.field_mem_lllAlgebra hη ((isLLL_atomFn hη y).invTrans a u)⟩
  have hσLy : (σ Ly : 𝔅) = F.field η (atomFn η y) := by
    rw [F.fieldHom_apply_field hη hu hσ ((isLLL_atomFn hη y).invTrans a u)]
    congr 1; funext z; exact u_mul_magTrans_invTrans hu (atomFn η y) z
  have h1 : (F.field η (atomFn η y), F.field η (invTrans a u (atomFn η y))) ∈
      F.pairSpan η σ :=
    Submodule.subset_span ⟨Ly, [], by simp [remWord, hσLy, Ly]⟩
  have h2 : (F.rem η y, F.rem η y) ∈ F.pairSpan η σ :=
    Submodule.subset_span ⟨1, [(y, false)], by simp [remWord]⟩
  have hsum : (F.a y, F.transMode η a u y) =
      (F.field η (atomFn η y), F.field η (invTrans a u (atomFn η y))) +
        (F.rem η y, F.rem η y) :=
    Prod.ext (by dsimp [rem]; abel) rfl
  rw [hsum]
  exact Submodule.add_mem _ h1 h2

/-- Any `*-homomorphism` sending `a_y ↦ b_y` on `slotAlgebra x r` preserves the compression along `σ`. -/
private lemma vac_compression_of_transHom {a u : ℂ} (hu : ‖u‖ = 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ)
    {x : ℂ} {r : ℝ} {π : F.slotAlgebra x r →⋆ₐ[ℂ] 𝔅}
    (hmap : ∀ y (hy : ‖y.center - x‖ ≤ r), π ⟨F.a y, F.mem_slotAlgebra hy⟩ = F.transMode η a u y)
    {A : 𝔅} (hA : A ∈ F.slotAlgebra x r) (X Y : F.lllAlgebra η) :
    F.vac (star (X : 𝔅) * π ⟨A, hA⟩ * Y) = F.vac (star (σ X : 𝔅) * A * σ Y) := by
  let S : StarSubalgebra ℂ 𝔅 :=
    { carrier := {B | ∃ h : B ∈ F.slotAlgebra x r, (B, π ⟨B, h⟩) ∈ F.pairSpan η σ}
      mul_mem' := fun {A B} ⟨hA, pA⟩ ⟨hB, pB⟩ => ⟨mul_mem hA hB, by
        have hm : (⟨A * B, mul_mem hA hB⟩ : F.slotAlgebra x r) = ⟨A, hA⟩ * ⟨B, hB⟩ := rfl
        rw [hm, map_mul]; exact F.pairSpan_mul hη hu hσ pA pB⟩
      add_mem' := fun {A B} ⟨hA, pA⟩ ⟨hB, pB⟩ => ⟨add_mem hA hB, by
        have ha : (⟨A + B, add_mem hA hB⟩ : F.slotAlgebra x r) = ⟨A, hA⟩ + ⟨B, hB⟩ := rfl
        rw [ha, map_add]; exact Submodule.add_mem _ pA pB⟩
      algebraMap_mem' := fun c => ⟨algebraMap_mem _ c, by
        have hc : (⟨algebraMap ℂ 𝔅 c, algebraMap_mem _ c⟩ : F.slotAlgebra x r) =
            algebraMap ℂ (F.slotAlgebra x r) c := rfl
        rw [hc, AlgHomClass.commutes]
        have hpair : (algebraMap ℂ 𝔅 c, algebraMap ℂ 𝔅 c) = c • ((1 : 𝔅), (1 : 𝔅)) :=
          Prod.ext (Algebra.algebraMap_eq_smul_one c) (Algebra.algebraMap_eq_smul_one c)
        rw [hpair]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, [], by simp [remWord]⟩)⟩
      star_mem' := fun {A} ⟨hA, pA⟩ => ⟨star_mem hA, by
        have hs : (⟨star A, star_mem hA⟩ : F.slotAlgebra x r) = star ⟨A, hA⟩ := rfl
        rw [hs, map_star]; exact F.pairSpan_star hη hu hσ pA⟩ }
  have hle : F.slotAlgebra x r ≤ S :=
    F.slotAlgebra_le_of_generators fun y hy =>
      ⟨F.mem_slotAlgebra hy, by rw [hmap y hy]; exact F.generator_mem_pairSpan hη hu hσ y⟩
  rcases hle hA with ⟨_, hp⟩
  exact F.vac_compression_of_pairSpan hη hσ hp X Y

/-- Any `*-homomorphism` sending `a_y ↦ b_y` on `slotAlgebra x r` maps neutral elements to neutral elements. -/
private lemma neutral_transHom {a u : ℂ} {x : ℂ} {r : ℝ} {π : F.slotAlgebra x r →⋆ₐ[ℂ] 𝔅}
    (hmap : ∀ y (hy : ‖y.center - x‖ ≤ r), π ⟨F.a y, F.mem_slotAlgebra hy⟩ = F.transMode η a u y)
    {A : 𝔅} (hA : A ∈ F.slotAlgebra x r) (hneut : F.IsNeutral A) :
    F.IsNeutral (π ⟨A, hA⟩) := by
  intro θ
  obtain ⟨c, hca, hcb⟩ := F.exists_gauge_transMode hη a u θ
  let S : StarSubalgebra ℂ 𝔅 :=
    { carrier := {B | ∃ h : B ∈ F.slotAlgebra x r,
        F.gauge θ (π ⟨B, h⟩) = π ⟨F.gauge θ B, F.gauge_mem_slotAlgebra θ h⟩}
      mul_mem' := fun {A B} ⟨hA, eA⟩ ⟨hB, eB⟩ => ⟨mul_mem hA hB, by
        have h1 : (⟨A * B, mul_mem hA hB⟩ : F.slotAlgebra x r) = ⟨A, hA⟩ * ⟨B, hB⟩ := rfl
        have h2 : (⟨F.gauge θ (A * B), F.gauge_mem_slotAlgebra θ (mul_mem hA hB)⟩ :
            F.slotAlgebra x r) =
            ⟨F.gauge θ A, F.gauge_mem_slotAlgebra θ hA⟩ *
              ⟨F.gauge θ B, F.gauge_mem_slotAlgebra θ hB⟩ := Subtype.ext (map_mul _ _ _)
        rw [h1, h2, map_mul, map_mul, map_mul, eA, eB]⟩
      add_mem' := fun {A B} ⟨hA, eA⟩ ⟨hB, eB⟩ => ⟨add_mem hA hB, by
        have h1 : (⟨A + B, add_mem hA hB⟩ : F.slotAlgebra x r) = ⟨A, hA⟩ + ⟨B, hB⟩ := rfl
        have h2 : (⟨F.gauge θ (A + B), F.gauge_mem_slotAlgebra θ (add_mem hA hB)⟩ :
            F.slotAlgebra x r) =
            ⟨F.gauge θ A, F.gauge_mem_slotAlgebra θ hA⟩ +
              ⟨F.gauge θ B, F.gauge_mem_slotAlgebra θ hB⟩ := Subtype.ext (map_add _ _ _)
        rw [h1, h2, map_add, map_add, map_add, eA, eB]⟩
      algebraMap_mem' := fun r' => ⟨algebraMap_mem _ r', by
        have h1 : (⟨F.gauge θ (algebraMap ℂ 𝔅 r'),
            F.gauge_mem_slotAlgebra θ (algebraMap_mem _ r')⟩ : F.slotAlgebra x r) =
            algebraMap ℂ (F.slotAlgebra x r) r' := Subtype.ext (AlgHomClass.commutes _ r')
        have h2 : (⟨algebraMap ℂ 𝔅 r', algebraMap_mem _ r'⟩ : F.slotAlgebra x r) =
            algebraMap ℂ (F.slotAlgebra x r) r' := rfl
        rw [h1, h2, AlgHomClass.commutes, AlgHomClass.commutes]⟩
      star_mem' := fun {A} ⟨hA, eA⟩ => ⟨star_mem hA, by
        have h1 : (⟨star A, star_mem hA⟩ : F.slotAlgebra x r) = star ⟨A, hA⟩ := rfl
        have h2 : (⟨F.gauge θ (star A), F.gauge_mem_slotAlgebra θ (star_mem hA)⟩ :
            F.slotAlgebra x r) = star ⟨F.gauge θ A, F.gauge_mem_slotAlgebra θ hA⟩ :=
          Subtype.ext (map_star _ _)
        rw [h1, h2, map_star, map_star, map_star, eA]⟩ }
  have hle : F.slotAlgebra x r ≤ S :=
    F.slotAlgebra_le_of_generators fun y hy => by
      refine ⟨F.mem_slotAlgebra hy, ?_⟩
      have harg : (⟨F.gauge θ (F.a y), F.gauge_mem_slotAlgebra θ (F.mem_slotAlgebra hy)⟩ :
          F.slotAlgebra x r) = c • ⟨F.a y, F.mem_slotAlgebra hy⟩ := Subtype.ext (hca y)
      rw [hmap y hy, harg, map_smul, hmap y hy, hcb y]
  rcases hle hA with ⟨_, heq⟩
  rw [heq]
  congr 1
  exact Subtype.ext (hneut θ)

/-- The image of `slotAlgebra x r` under `a_y ↦ b_y` lies in `modeAlgebra b S` for any cover `S`. -/
private lemma mem_modeAlgebra_transHom {a u : ℂ} {x : ℂ} {r : ℝ}
    {π : F.slotAlgebra x r →⋆ₐ[ℂ] 𝔅}
    (hmap : ∀ y (hy : ‖y.center - x‖ ≤ r), π ⟨F.a y, F.mem_slotAlgebra hy⟩ = F.transMode η a u y)
    {S : Finset Slot} (hS : ∀ y : Slot, ‖y.center - x‖ ≤ r → y ∈ S)
    {A : 𝔅} (hA : A ∈ F.slotAlgebra x r) :
    π ⟨A, hA⟩ ∈ modeAlgebra (F.transMode η a u) S := by
  let T : StarSubalgebra ℂ 𝔅 :=
    { carrier := {B | ∃ h : B ∈ F.slotAlgebra x r,
        π ⟨B, h⟩ ∈ modeAlgebra (F.transMode η a u) S}
      mul_mem' := fun {A B} ⟨hA, mA⟩ ⟨hB, mB⟩ => ⟨mul_mem hA hB, by
        have hm : (⟨A * B, mul_mem hA hB⟩ : F.slotAlgebra x r) = ⟨A, hA⟩ * ⟨B, hB⟩ := rfl
        rw [hm, map_mul]; exact mul_mem mA mB⟩
      add_mem' := fun {A B} ⟨hA, mA⟩ ⟨hB, mB⟩ => ⟨add_mem hA hB, by
        have ha : (⟨A + B, add_mem hA hB⟩ : F.slotAlgebra x r) = ⟨A, hA⟩ + ⟨B, hB⟩ := rfl
        rw [ha, map_add]; exact add_mem mA mB⟩
      algebraMap_mem' := fun c => ⟨algebraMap_mem _ c, by
        have hc : (⟨algebraMap ℂ 𝔅 c, algebraMap_mem _ c⟩ : F.slotAlgebra x r) =
            algebraMap ℂ (F.slotAlgebra x r) c := rfl
        rw [hc, AlgHomClass.commutes]; exact algebraMap_mem _ c⟩
      star_mem' := fun {A} ⟨hA, mA⟩ => ⟨star_mem hA, by
        have hs : (⟨star A, star_mem hA⟩ : F.slotAlgebra x r) = star ⟨A, hA⟩ := rfl
        rw [hs, map_star]; exact star_mem mA⟩ }
  have hle : F.slotAlgebra x r ≤ T :=
    F.slotAlgebra_le_of_generators fun y hy =>
      ⟨F.mem_slotAlgebra hy, by rw [hmap y hy]; exact mode_mem (hS y hy)⟩
  exact (hle hA).2

/-- The image of `slotAlgebra x r` under `a_y ↦ b_y` lies in `allSlots`. -/
private lemma mem_allSlots_transHom {a u : ℂ} {x : ℂ} {r : ℝ}
    {π : F.slotAlgebra x r →⋆ₐ[ℂ] 𝔅}
    (hmap : ∀ y (hy : ‖y.center - x‖ ≤ r), π ⟨F.a y, F.mem_slotAlgebra hy⟩ = F.transMode η a u y)
    (B : F.slotAlgebra x r) :
    π B ∈ F.allSlots := by
  let T : StarSubalgebra ℂ 𝔅 :=
    { carrier := {A | ∃ h : A ∈ F.slotAlgebra x r, π ⟨A, h⟩ ∈ F.allSlots}
      mul_mem' := fun {A C} ⟨hA, mA⟩ ⟨hC, mC⟩ => ⟨mul_mem hA hC, by
        have hm : (⟨A * C, mul_mem hA hC⟩ : F.slotAlgebra x r) = ⟨A, hA⟩ * ⟨C, hC⟩ := rfl
        rw [hm, map_mul]; exact mul_mem mA mC⟩
      add_mem' := fun {A C} ⟨hA, mA⟩ ⟨hC, mC⟩ => ⟨add_mem hA hC, by
        have ha : (⟨A + C, add_mem hA hC⟩ : F.slotAlgebra x r) = ⟨A, hA⟩ + ⟨C, hC⟩ := rfl
        rw [ha, map_add]; exact add_mem mA mC⟩
      algebraMap_mem' := fun c => ⟨algebraMap_mem _ c, by
        have hc : (⟨algebraMap ℂ 𝔅 c, algebraMap_mem _ c⟩ : F.slotAlgebra x r) =
            algebraMap ℂ (F.slotAlgebra x r) c := rfl
        rw [hc, AlgHomClass.commutes]; exact algebraMap_mem _ c⟩
      star_mem' := fun {A} ⟨hA, mA⟩ => ⟨star_mem hA, by
        have hs : (⟨star A, star_mem hA⟩ : F.slotAlgebra x r) = star ⟨A, hA⟩ := rfl
        rw [hs, map_star]; exact star_mem mA⟩ }
  have hle : F.slotAlgebra x r ≤ T :=
    F.slotAlgebra_le_of_generators fun y hy =>
      ⟨F.mem_slotAlgebra hy, by rw [hmap y hy]; exact F.transMode_mem_allSlots hη a u y⟩
  exact (hle B.2).2

include F in
/-- Only finitely many slots lie in any closed disk `B_r(x)`. -/
private lemma exists_finset_ball (x : ℂ) (r : ℝ) :
    ∃ S : Finset Slot, ∀ y : Slot, y ∈ S ↔ ‖y.center - x‖ ≤ r :=
  ⟨(F.roof hη).sites x r, fun _ => by rw [LatticeSystem.mem_sites] <;> rfl⟩

/-- Commutator bound with a single outside mode `a_w` when `‖w.center - x‖ > R ≥ 2r`. -/
private lemma comm_bound_outer_slot (D : ℕ) {Cdec : ℝ} (hCdec : 0 < Cdec)
    {a u : ℂ} (hu : ‖u‖ = 1)
    (hdec : ∀ y w : Slot, w ≠ y →
      ‖transAntiCoeff η a u y w‖ ≤ Cdec * ((1 + ‖y.center - w.center‖) ^ (D + 5))⁻¹)
    {x : ℂ} {r R K : ℝ} {A' : 𝔅} {S : Finset Slot}
    (hr : 1 ≤ r) (hR2 : 2 * r ≤ R) (hneut : F.IsNeutral A') (hAK : ‖A'‖ ≤ K)
    (hS : ∀ y : Slot, y ∈ S ↔ ‖y.center - x‖ ≤ r)
    (hA'_mode : A' ∈ modeAlgebra (F.transMode η a u) S)
    {w : Slot} (hw : R < ‖w.center - x‖) :
    ‖A' * F.a w - F.a w * A'‖ + ‖A' * star (F.a w) - star (F.a w) * A'‖ ≤
      (4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5)) *
        K * ((1 + R) ^ D)⁻¹ * ((1 + ‖x - w.center‖) ^ 4)⁻¹ := by
  have hcard : (S.card : ℝ) ≤ (F.roofModel hη).density * (1 + r) ^ 2 :=
    (F.roofModel hη).card_le x r (by linarith) S fun y hy => (hS y).mp hy
  have hsqrt_card : Real.sqrt (S.card : ℝ) ≤
      Real.sqrt (F.roofModel hη).density * (1 + r) := by
    calc Real.sqrt (S.card : ℝ)
        ≤ Real.sqrt ((F.roofModel hη).density * (1 + r) ^ 2) := Real.sqrt_le_sqrt hcard
      _ = Real.sqrt (F.roofModel hη).density * Real.sqrt ((1 + r) ^ 2) :=
            Real.sqrt_mul (F.roofModel hη).density_nonneg _
      _ = Real.sqrt (F.roofModel hη).density * (1 + r) := by rw [Real.sqrt_sq (by linarith)]
  let M : ℝ := Cdec * 2 ^ (D + 5) * ((1 + ‖w.center - x‖) ^ (D + 5))⁻¹
  have hM_nonneg : 0 ≤ M := by positivity
  have hterm (y : Slot) (hy : y ∈ S) : ‖transAntiCoeff η a u y w‖ ^ 2 ≤ M ^ 2 := by
    have hyr : ‖y.center - x‖ ≤ r := (hS y).mp hy
    have hne : w ≠ y := fun h => by rw [h] at hw; linarith
    have h1 := hdec y w hne
    have h2 := inv_pow_le_of_far (D + 5) hyr (by linarith : 2 * r ≤ ‖w.center - x‖)
    have h3 : ‖transAntiCoeff η a u y w‖ ≤ M := by
      calc ‖transAntiCoeff η a u y w‖
          ≤ Cdec * ((1 + ‖y.center - w.center‖) ^ (D + 5))⁻¹ := h1
        _ ≤ Cdec * (2 ^ (D + 5) * ((1 + ‖w.center - x‖) ^ (D + 5))⁻¹) :=
              mul_le_mul_of_nonneg_left h2 hCdec.le
        _ = M := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hsqrt_sum : Real.sqrt (∑ y ∈ S, ‖transAntiCoeff η a u y w‖ ^ 2) ≤
      Real.sqrt (F.roofModel hη).density * (1 + r) * M := by
    have hsum : ∑ y ∈ S, ‖transAntiCoeff η a u y w‖ ^ 2 ≤ (S.card : ℝ) * M ^ 2 := by
      calc ∑ y ∈ S, ‖transAntiCoeff η a u y w‖ ^ 2
          ≤ ∑ _y ∈ S, M ^ 2 := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * M ^ 2 := by simp
    calc Real.sqrt (∑ y ∈ S, ‖transAntiCoeff η a u y w‖ ^ 2)
        ≤ Real.sqrt ((S.card : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (S.card : ℝ) * Real.sqrt (M ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = Real.sqrt (S.card : ℝ) * M := by rw [Real.sqrt_sq hM_nonneg]
      _ ≤ Real.sqrt (F.roofModel hη).density * (1 + r) * M :=
            mul_le_mul_of_nonneg_right hsqrt_card hM_nonneg
  have hcomm := comm_bound_of_car_decomp (F.isCAR_transMode hη hu)
    (isometry_starAlgEquiv (F.gauge Real.pi)).continuous
    (fun y _ => F.gauge_pi_transMode hη a u y)
    (fun y _ => F.mode_transMode_anti hη a u w y)
    (fun y _ => F.mode_transMode_car hη a u w y)
    hA'_mode (hneut Real.pi)
  have hsplit := decay_split_far D (by linarith : 0 ≤ r) hR2 hw.le
  have hK0 : 0 ≤ K := (norm_nonneg A').trans hAK
  calc ‖A' * F.a w - F.a w * A'‖ + ‖A' * star (F.a w) - star (F.a w) * A'‖
      ≤ 4 * ‖A'‖ * Real.sqrt (∑ y ∈ S, ‖transAntiCoeff η a u y w‖ ^ 2) := hcomm
    _ ≤ 4 * K * (Real.sqrt (F.roofModel hη).density * (1 + r) * M) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hAK (by norm_num)) hsqrt_sum
            (Real.sqrt_nonneg _) (by positivity)
    _ = (4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5)) * K *
          ((1 + r) * ((1 + ‖w.center - x‖) ^ (D + 5))⁻¹) := by dsimp [M]; ring
    _ ≤ (4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5)) * K *
          (((1 + R) ^ D)⁻¹ * ((1 + ‖w.center - x‖) ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = (4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5)) * K *
          ((1 + R) ^ D)⁻¹ * ((1 + ‖x - w.center‖) ^ 4)⁻¹ := by
          rw [norm_sub_rev w.center x]; ring

/-- Summing outside commutator bounds over any finite set disjoint from `B_R(x)`. -/
private lemma sum_comm_bound_outer (D : ℕ) {Cdec : ℝ} (hCdec : 0 < Cdec)
    {a u : ℂ} (hu : ‖u‖ = 1)
    (hdec : ∀ y w : Slot, w ≠ y →
      ‖transAntiCoeff η a u y w‖ ≤ Cdec * ((1 + ‖y.center - w.center‖) ^ (D + 5))⁻¹)
    {x : ℂ} {r R K : ℝ} {A' : 𝔅} {S X : Finset Slot}
    (hr : 1 ≤ r) (hR2 : 2 * r ≤ R) (hneut : F.IsNeutral A') (hAK : ‖A'‖ ≤ K)
    (hS : ∀ y : Slot, y ∈ S ↔ ‖y.center - x‖ ≤ r)
    (hA'_mode : A' ∈ modeAlgebra (F.transMode η a u) S)
    (hX : ∀ y : Slot, y ∈ X ↔ ‖y.center - x‖ ≤ R)
    (σ : Finset Slot) (hdisj : Disjoint σ X) :
    ∑ w ∈ σ, (‖A' * F.a w - F.a w * A'‖ + ‖A' * star (F.a w) - star (F.a w) * A'‖) ≤
      (4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5) * (F.roofModel hη).shell) *
        K * ((1 + R) ^ D)⁻¹ := by
  have hK0 : 0 ≤ K := (norm_nonneg A').trans hAK
  have hR0 : 0 ≤ R := by linarith
  have hterm : ∀ w ∈ σ,
      ‖A' * F.a w - F.a w * A'‖ + ‖A' * star (F.a w) - star (F.a w) * A'‖ ≤
        (4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5)) *
          K * ((1 + R) ^ D)⁻¹ * ((1 + ‖x - w.center‖) ^ 4)⁻¹ := by
    intro w hw
    have hnotX : w ∉ X := Finset.disjoint_left.mp hdisj hw
    have hgt : R < ‖w.center - x‖ := lt_of_not_ge (mt (hX w).mpr hnotX)
    exact F.comm_bound_outer_slot hη D hCdec hu hdec hr hR2 hneut hAK hS hA'_mode hgt
  calc ∑ w ∈ σ, (‖A' * F.a w - F.a w * A'‖ + ‖A' * star (F.a w) - star (F.a w) * A'‖)
      ≤ ∑ w ∈ σ, ((4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5)) *
          K * ((1 + R) ^ D)⁻¹ * ((1 + ‖x - w.center‖) ^ 4)⁻¹) := Finset.sum_le_sum hterm
    _ = (4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5)) * K * ((1 + R) ^ D)⁻¹ *
          ∑ w ∈ σ, ((1 + ‖x - w.center‖) ^ 4)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5)) * K * ((1 + R) ^ D)⁻¹ *
          (F.roofModel hη).shell :=
          mul_le_mul_of_nonneg_left ((F.roofModel hη).sum_shell_le x σ) (by positivity)
    _ = (4 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5) * (F.roofModel hη).shell) *
          K * ((1 + R) ^ D)⁻¹ := by ring

omit hη in
/-- When `R ≤ 2r`, zero approximates any observable of norm at most `K` with constant `3^D`. -/
private lemma near_bound_of_le_two_r (D : ℕ) {r R K : ℝ} (hr : 1 ≤ r) (hR : 0 ≤ R)
    (hcase : R ≤ 2 * r) (hK : 0 < K) :
    K ≤ 3 ^ D * (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹ := by
  have h3 : 1 + R ≤ 3 * (1 + r) := by linarith
  have hpow : (1 + R) ^ D ≤ 3 ^ D * (1 + r) ^ D := by
    calc (1 + R) ^ D ≤ (3 * (1 + r)) ^ D := pow_le_pow_left₀ (by linarith) h3 D
      _ = 3 ^ D * (1 + r) ^ D := mul_pow _ _ _
  have hpos : 0 < (1 + R) ^ D := by positivity
  have hone : 1 ≤ 3 ^ D * (1 + r) ^ D * ((1 + R) ^ D)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hpos.le)
    rwa [mul_inv_cancel₀ hpos.ne'] at hmul
  calc K = 1 * K := (one_mul K).symm
    _ ≤ (3 ^ D * (1 + r) ^ D * ((1 + R) ^ D)⁻¹) * K :=
          mul_le_mul_of_nonneg_right hone hK.le
    _ = 3 ^ D * (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹ := by ring

/-- Any neutral observable in the translated modes of `B_r(x)` is approximated inside `B_R(x)`. -/
private lemma exists_approx_translated (D : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (a u : ℂ), ‖a‖ ≤ 1 → ‖u‖ = 1 →
      ∀ (x : ℂ) (r K : ℝ) (A' : 𝔅), 1 ≤ r → F.IsNeutral A' → 0 < K → ‖A'‖ ≤ K →
        A' ∈ F.allSlots →
        (∀ S : Finset Slot, (∀ y : Slot, ‖y.center - x‖ ≤ r → y ∈ S) →
          A' ∈ modeAlgebra (F.transMode η a u) S) →
        ∀ (R : ℝ), 0 ≤ R → ∀ (X : Finset Slot),
          (∀ y : Slot, y ∈ X ↔ ‖y.center - x‖ ≤ R) →
          ∀ (ε : ℝ), 0 < ε →
            ∃ B ∈ modeAlgebra F.a X,
              ‖A' - B‖ ≤ C * (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹ + ε := by
  obtain ⟨Cdec, hCdec, hdec⟩ := transAntiCoeff_decay hη (D + 5)
  let Cfar : ℝ := 8 * Real.sqrt (F.roofModel hη).density * Cdec * 2 ^ (D + 5) *
    (F.roofModel hη).shell
  have hCfar : 0 ≤ Cfar := by
    have hs := (F.roofModel hη).shell_nonneg
    positivity
  refine ⟨3 ^ D + Cfar, by positivity, ?_⟩
  intro a u ha hu x r K A' hr hneut hK hAK hA'_all hA'_mode R hR X hX ε hε
  by_cases hcase : R ≤ 2 * r
  · refine ⟨0, zero_mem _, ?_⟩
    have hle1 := near_bound_of_le_two_r D hr hR hcase hK
    have hle2 : 3 ^ D * (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹ ≤
        (3 ^ D + Cfar) * (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCfar) (by positivity)) hK.le)
        (by positivity)
    rw [sub_zero]; linarith
  · have hR2 : 2 * r ≤ R := le_of_not_ge hcase
    obtain ⟨S, hS⟩ := F.exists_finset_ball hη x r
    have hA'S : A' ∈ modeAlgebra (F.transMode η a u) S := hA'_mode S fun y hy => (hS y).mpr hy
    have hcomm : ∀ σ : Finset Slot, Disjoint σ X →
        ∑ w ∈ σ, (‖A' * F.a w - F.a w * A'‖ + ‖A' * star (F.a w) - star (F.a w) * A'‖) ≤
          (Cfar / 2) * K * ((1 + R) ^ D)⁻¹ := fun σ hdisj => by
      refine (F.sum_comm_bound_outer hη D hCdec hu (hdec a u ha hu) hr hR2 hneut hAK hS
        hA'S hX σ hdisj).trans_eq ?_
      dsimp [Cfar]; ring
    have hA'_range : A' ∈ (StarAlgebra.adjoin ℂ (Set.range F.a)).topologicalClosure := by
      have hle : F.allSlots ≤ (StarAlgebra.adjoin ℂ (Set.range F.a)).topologicalClosure := by
        refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
          (StarSubalgebra.isClosed_topologicalClosure _)
        rintro _ ⟨y, rfl⟩
        exact StarSubalgebra.le_topologicalClosure _
          (StarAlgebra.subset_adjoin ℂ _ ⟨y, rfl⟩)
      exact hle hA'_all
    obtain ⟨B, hB_adj, _, hB_norm⟩ := exists_near_of_comm F.isCAR (F.gauge Real.pi)
      F.gauge_pi_mode hA'_range (hneut Real.pi) hcomm hε
    refine ⟨B, StarSubalgebra.le_topologicalClosure _ hB_adj, ?_⟩
    have hr_pow : (1 : ℝ) ≤ (1 + r) ^ D := one_le_pow₀ (by linarith)
    have hcfar_le : Cfar * K * ((1 + R) ^ D)⁻¹ ≤
        (3 ^ D + Cfar) * (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹ := by
      have h1 : Cfar ≤ (3 ^ D + Cfar) * (1 + r) ^ D := by
        calc Cfar = Cfar * 1 := (mul_one _).symm
          _ ≤ (3 ^ D + Cfar) * (1 + r) ^ D :=
                mul_le_mul (le_add_of_nonneg_left (by positivity)) hr_pow zero_le_one (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hK.le) (by positivity)
    calc ‖A' - B‖ ≤ 2 * ((Cfar / 2) * K * ((1 + R) ^ D)⁻¹) + ε := hB_norm
      _ = Cfar * K * ((1 + R) ^ D)⁻¹ + ε := by ring
      _ ≤ (3 ^ D + Cfar) * (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹ + ε := by linarith

/-- Existence of the isometric `*-homomorphism` mapping `a_y ↦ b_y` on `slotAlgebra x r`. -/
private lemma exists_transHom {a u : ℂ} (hu : ‖u‖ = 1) (x : ℂ) (r : ℝ) :
    ∃ π : F.slotAlgebra x r →⋆ₐ[ℂ] 𝔅,
      (∀ y (hy : ‖y.center - x‖ ≤ r), π ⟨F.a y, F.mem_slotAlgebra hy⟩ = F.transMode η a u y) ∧
      (∀ B : F.slotAlgebra x r, ‖π B‖ ≤ ‖(B : 𝔅)‖) ∧
      (∀ B : F.slotAlgebra x r, π B ∈ F.allSlots) := by
  haveI := F.nontrivial_alg
  obtain ⟨S, hS⟩ := F.exists_finset_ball hη x r
  by_cases hSempty : S = ∅
  · let π : F.slotAlgebra x r →⋆ₐ[ℂ] 𝔅 :=
      { toFun := Subtype.val
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl
        map_star' := fun _ => rfl }
    have hmap : ∀ y (hy : ‖y.center - x‖ ≤ r),
        π ⟨F.a y, F.mem_slotAlgebra hy⟩ = F.transMode η a u y := fun y hy =>
      absurd ((hS y).mpr hy) (by simp [hSempty])
    exact ⟨π, hmap, fun _ => le_rfl, F.mem_allSlots_transHom hη hmap⟩
  · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSempty)
    let q : ℕ := S.card - 1
    have hcard : S.card = q + 1 := (Nat.sub_add_cancel hpos).symm
    have hcard_eq : Fintype.card (Sphere.Orbital q) = Fintype.card {y // y ∈ S} := by
      rw [Fintype.card_coe, hcard]; exact Fintype.card_fin (q + 1)
    obtain ⟨e⟩ := Fintype.card_eq.mp hcard_eq
    have hiff (i j : Sphere.Orbital q) : (e i).1 = (e j).1 ↔ i = j :=
      ⟨fun h => e.injective (Subtype.ext h), fun h => by rw [h]⟩
    obtain ⟨ρ_a, hρ_a⟩ := Sphere.exists_carHom (fun j : Sphere.Orbital q => F.a (e j).1)
      (fun i j => F.anti (e i).1 (e j).1)
      (fun i j => by rw [F.car (e i).1 (e j).1, if_congr (hiff i j) rfl rfl])
    obtain ⟨ρ_b, hρ_b⟩ := Sphere.exists_carHom (fun j : Sphere.Orbital q => F.transMode η a u (e j).1)
      (fun i j => (F.isCAR_transMode hη hu).anti (e i).1 (e j).1)
      (fun i j => by rw [(F.isCAR_transMode hη hu).car (e i).1 (e j).1, if_congr (hiff i j) rfl rfl])
    have hinj_a : Function.Injective ρ_a := injective_fockHom ρ_a
    have hinj_b : Function.Injective ρ_b := injective_fockHom ρ_b
    haveI : IsClosed (starRange ρ_a : Set 𝔅) := isClosed_starRange ρ_a
    haveI : IsClosed (starRange ρ_b : Set 𝔅) := isClosed_starRange ρ_b
    let e_ab : starRange ρ_a ≃⋆ₐ[ℂ] starRange ρ_b :=
      (equivStarRange ρ_a hinj_a).symm.trans (equivStarRange ρ_b hinj_b)
    have hiso : Isometry e_ab := StarAlgEquiv.isometry e_ab
    have hsub : F.slotAlgebra x r ≤ starRange ρ_a :=
      F.slotAlgebra_le_of_generators fun y hy => by
        let j : Sphere.Orbital q := e.symm ⟨y, (hS y).mpr hy⟩
        have hej : (e j).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, (hS y).mpr hy⟩)
        exact ⟨Sphere.annihilate q j, by rw [hρ_a j, hej]⟩
    let π : F.slotAlgebra x r →⋆ₐ[ℂ] 𝔅 :=
      { toFun := fun B => (e_ab ⟨B.1, hsub B.2⟩ : 𝔅)
        map_one' := by change (e_ab 1 : 𝔅) = 1; rw [map_one]; rfl
        map_mul' := fun B₁ B₂ => by
          change (e_ab (⟨B₁.1, hsub B₁.2⟩ * ⟨B₂.1, hsub B₂.2⟩) : 𝔅) = _
          rw [map_mul]; rfl
        map_zero' := by change (e_ab 0 : 𝔅) = 0; rw [map_zero]; rfl
        map_add' := fun B₁ B₂ => by
          change (e_ab (⟨B₁.1, hsub B₁.2⟩ + ⟨B₂.1, hsub B₂.2⟩) : 𝔅) = _
          rw [map_add]; rfl
        commutes' := fun c => by
          change (e_ab (algebraMap ℂ (starRange ρ_a) c) : 𝔅) = algebraMap ℂ 𝔅 c
          rw [AlgHomClass.commutes]; rfl
        map_star' := fun B => by
          change (e_ab (star ⟨B.1, hsub B.2⟩) : 𝔅) = star (e_ab ⟨B.1, hsub B.2⟩ : 𝔅)
          rw [map_star]; rfl }
    have hmap : ∀ y (hy : ‖y.center - x‖ ≤ r),
        π ⟨F.a y, F.mem_slotAlgebra hy⟩ = F.transMode η a u y := by
      intro y hy
      let j : Sphere.Orbital q := e.symm ⟨y, (hS y).mpr hy⟩
      have hej : (e j).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, (hS y).mpr hy⟩)
      have hay : (⟨F.a y, hsub (F.mem_slotAlgebra hy)⟩ : starRange ρ_a) =
          equivStarRange ρ_a hinj_a (Sphere.annihilate q j) :=
        Subtype.ext (by change F.a y = ρ_a (Sphere.annihilate q j); rw [hρ_a j, hej])
      change (e_ab ⟨F.a y, hsub (F.mem_slotAlgebra hy)⟩ : 𝔅) = F.transMode η a u y
      rw [hay]
      change (equivStarRange ρ_b hinj_b ((equivStarRange ρ_a hinj_a).symm
        (equivStarRange ρ_a hinj_a (Sphere.annihilate q j))) : 𝔅) = F.transMode η a u y
      rw [StarAlgEquiv.symm_apply_apply]
      change ρ_b (Sphere.annihilate q j) = F.transMode η a u y
      rw [hρ_b j, hej]
    have hnorm : ∀ B : F.slotAlgebra x r, ‖π B‖ ≤ ‖(B : 𝔅)‖ := by
      intro B
      have heq : ‖e_ab ⟨B.1, hsub B.2⟩‖ = ‖(⟨B.1, hsub B.2⟩ : starRange ρ_a)‖ := by
        rw [← dist_zero_right, ← map_zero e_ab, hiso.dist_eq, dist_zero_right]
      exact heq.le
    exact ⟨π, hmap, hnorm, F.mem_allSlots_transHom hη hmap⟩

/-- A neutral observable in the translated modes of `B_r(x)` obeys the roof locality bound. -/
private lemma locBd_translated (D : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (a u : ℂ), ‖a‖ ≤ 1 → ‖u‖ = 1 →
      ∀ (x : ℂ) (r K : ℝ) (A' : 𝔅), 1 ≤ r → F.IsNeutral A' → 0 < K → ‖A'‖ ≤ K →
        A' ∈ F.allSlots →
        (∀ S : Finset Slot, (∀ y : Slot, ‖y.center - x‖ ≤ r → y ∈ S) →
          A' ∈ modeAlgebra (F.transMode η a u) S) →
        (F.roof hη).LocBd x D (C * (1 + r) ^ D * K) A' := by
  obtain ⟨C₀, hC₀_pos, happrox⟩ := F.exists_approx_translated hη D
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro a u ha hu x r K A' hr hneut hK hAK hA'_all hA'_mode
  have hC0 : 0 < C₀ + 1 := by linarith
  have hr0 : 0 < 1 + r := by linarith
  have hr1 : (1 : ℝ) ≤ (1 + r) ^ D := one_le_pow₀ (by linarith)
  have hC1 : (1 : ℝ) ≤ (C₀ + 1) * (1 + r) ^ D :=
    one_le_mul_of_one_le_of_one_le (by linarith) hr1
  have hnorm : ‖A'‖ ≤ (C₀ + 1) * (1 + r) ^ D * K := by
    calc ‖A'‖ ≤ K := hAK
      _ = 1 * K := (one_mul K).symm
      _ ≤ (C₀ + 1) * (1 + r) ^ D * K := mul_le_mul_of_nonneg_right hC1 hK.le
  refine ⟨by positivity, hnorm, fun R hR => ?_⟩
  have hR0 : 0 < 1 + R := by linarith
  let ε : ℝ := (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨B, hB_mem, hB_norm⟩ := happrox a u ha hu x r K A' hr hneut hK hAK hA'_all hA'_mode
    R hR ((F.roof hη).sites x R) (fun _ => by rw [LatticeSystem.mem_sites] <;> rfl) ε hε
  have hB_loc : B ∈ (F.roof hη).loc ((F.roof hη).sites x R) := hB_mem
  calc (F.roof hη).far x R A' ≤ ‖A' - B‖ := (F.roof hη).far_le_of_mem hB_loc
    _ ≤ C₀ * (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹ + ε := hB_norm
    _ = (C₀ + 1) * (1 + r) ^ D * K * ((1 + R) ^ D)⁻¹ := by dsimp [ε]; ring

/-- **Locality of translated observables.** Let `σ` be the endomorphism of a phase times a magnetic translation
by `|a| ≤ 1`. For every neutral slot observable `A` of the ball `B_r(x)` there is a neutral observable `A'` on
the slots with the same compression to `A_LLL` as `A` along `σ`, localized around `x` to every order `D`, with
the constant `C (1+r)^D ‖A‖`. -/
theorem exists_translated (D : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (a u : ℂ) (σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η), ‖a‖ ≤ 1 → ‖u‖ = 1 →
      F.IsFieldHom η (fun j z => u * magTrans a (fockBargmann j) z) σ →
      ∀ (x : ℂ) (r K : ℝ) (A : 𝔅), 1 ≤ r → A ∈ F.slotAlgebra x r → F.IsNeutral A → 0 < K → ‖A‖ ≤ K →
        ∃ A' ∈ F.allSlots, F.IsNeutral A' ∧ ‖A'‖ ≤ K ∧ (F.roof hη).LocBd x D (C * (1 + r) ^ D * K) A' ∧
          ∀ X Y : F.lllAlgebra η,
            F.vac (star (X : 𝔅) * A' * Y) = F.vac (star (σ X : 𝔅) * A * σ Y) := by
  obtain ⟨C, hC_pos, hloc⟩ := F.locBd_translated hη D
  refine ⟨C, hC_pos, fun a u σ ha hu hσ x r K A hr hA hneut hK hAK => ?_⟩
  obtain ⟨π, hmap, hnorm, hall⟩ := F.exists_transHom hη hu x r
  have hA'_neut : F.IsNeutral (π ⟨A, hA⟩) := F.neutral_transHom hη hmap hA hneut
  refine ⟨π ⟨A, hA⟩, hall ⟨A, hA⟩, hA'_neut, (hnorm ⟨A, hA⟩).trans hAK, ?_, ?_⟩
  · refine hloc a u ha hu x r K (π ⟨A, hA⟩) hr hA'_neut hK
      ((hnorm ⟨A, hA⟩).trans hAK) (hall ⟨A, hA⟩) fun S hS =>
        F.mem_modeAlgebra_transHom hη hmap hS hA
  · exact F.vac_compression_of_transHom hη hu hσ hmap hA

end SlotFermions

end LaughlinFQHE.Plane
