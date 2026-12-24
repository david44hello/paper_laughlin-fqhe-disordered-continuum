/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Compression
public import LaughlinFQHE.Plane.GroundLimit
public import LaughlinFQHE.Plane.MatrixFlow
public import LaughlinFQHE.Plane.Quasihole
public import LaughlinFQHE.Sphere.PinPole
public import LaughlinFQHE.Sphere.PinTransport

/-! # One more quasihole: the states of the spheres -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Matrix Topology
open MeasureTheory Filter Sphere

-- Applying `Fin.succEmb` is `Fin.succ`.
private lemma succEmb_eq {n : ℕ} (j : Fin n) : Fin.succEmb n j = j.succ := rfl

-- Shifting every orbital index by one embeds occupation sets of flux `q` into flux `q + 1`.
private def occShiftEmb (q : ℕ) : Occ q ↪ Occ (q + 1) :=
  ⟨fun S => S.map (Fin.succEmb (q + 1)), fun _ _ h => Finset.map_injective _ h⟩

-- Inserting a strictly minimal orbital prepends it to `Finset.sort (· ≤ ·)`.
private lemma finset_sort_insert {q : ℕ} {a : Orbital q} {s : Occ q}
    (ha : ∀ b ∈ s, a < b) : (insert a s).sort (· ≤ ·) = a :: s.sort (· ≤ ·) := by
  have hle : ∀ b ∈ s, a ≤ b := fun b hb => le_of_lt (ha b hb)
  have hmem : a ∉ s := fun h => lt_irrefl a (ha a h)
  first
  | exact Finset.sort_insert (· ≤ ·) hle hmem
  | exact Finset.sort_insert hle hmem
  | exact Finset.sort_insert (· ≤ ·) hmem hle
  | exact Finset.sort_insert hmem hle
  | (rw [← Finset.cons_eq_insert a s hmem]
     first
     | exact Finset.sort_cons (· ≤ ·) hle hmem
     | exact Finset.sort_cons hle hmem)

-- Sorting an occupation set commutes with shifting all orbitals by one.
private lemma sort_map_succEmb {q : ℕ} (S : Occ q) :
    (S.map (Fin.succEmb (q + 1))).sort (· ≤ ·) =
      (S.sort (· ≤ ·)).map (Fin.succEmb (q + 1)) := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S haS ih =>
    have hlt : ∀ b ∈ S.map (Fin.succEmb (q + 1)), Fin.succEmb (q + 1) a < b := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
      rw [succEmb_eq, succEmb_eq, Fin.succ_lt_succ_iff]
      exact haS j hj
    rw [Finset.map_insert, finset_sort_insert hlt, finset_sort_insert haS, List.map_cons, ih]

-- An occupation set omitting orbital `0` is the image of an occupation set at flux `q`.
private lemma exists_map_succEmb {q : ℕ} {S : Occ (q + 1)}
    (h0 : (0 : Orbital (q + 1)) ∉ S) : ∃ T : Occ q, S = T.map (Fin.succEmb (q + 1)) := by
  refine ⟨Finset.univ.filter (fun i : Orbital q => Fin.succEmb (q + 1) i ∈ S), ?_⟩
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
    refine ⟨j.pred hj0, ?_, ?_⟩
    · rw [succEmb_eq, Fin.succ_pred]; exact hj
    · rw [succEmb_eq, Fin.succ_pred]
  · rintro ⟨i, hi, rfl⟩
    exact hi

-- Evaluating `shiftVec` on a shifted occupation set recovers the original amplitude.
private lemma shiftVec_apply_map {q : ℕ} (χ : FockVec q) (T : Occ q) :
    shiftVec χ (T.map (Fin.succEmb (q + 1))) = χ T := by
  unfold shiftVec
  rw [Finset.sum_eq_single T]
  · simp
  · intro T' _ hne
    rw [if_neg]
    intro heq
    exact hne (Finset.map_injective (Fin.succEmb (q + 1)) heq).symm
  · intro hT
    exact absurd (Finset.mem_univ T) hT

-- `shiftVec` vanishes on every occupation set containing orbital `0`.
private lemma shiftVec_apply_zero_mem {q : ℕ} (χ : FockVec q) {S : Occ (q + 1)}
    (h0 : (0 : Orbital (q + 1)) ∈ S) : shiftVec χ S = 0 := by
  unfold shiftVec
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [if_neg]
  intro heq
  rw [heq, Finset.mem_map] at h0
  obtain ⟨i, _, hi⟩ := h0
  rw [succEmb_eq] at hi
  exact Fin.succ_ne_zero i hi

-- `shiftVec` commutes with scalar multiplication.
private lemma shiftVec_smul {q : ℕ} (c : ℂ) (χ : FockVec q) :
    shiftVec (c • χ) = c • shiftVec χ := by
  funext S
  by_cases h0 : (0 : Orbital (q + 1)) ∈ S
  · rw [shiftVec_apply_zero_mem (c • χ) h0, Pi.smul_apply, shiftVec_apply_zero_mem χ h0, smul_zero]
  · obtain ⟨T, rfl⟩ := exists_map_succEmb h0
    simp only [Pi.smul_apply, shiftVec_apply_map]

-- `shiftVec` preserves the squared norm of a Fock vector.
private lemma shiftVec_dotProduct {q : ℕ} (χ : FockVec q) :
    star (shiftVec χ) ⬝ᵥ shiftVec χ = star χ ⬝ᵥ χ := by
  simp only [dotProduct, Pi.star_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (occShiftEmb q)))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun T _ => ?_
    change star (shiftVec χ (T.map (Fin.succEmb (q + 1)))) *
        shiftVec χ (T.map (Fin.succEmb (q + 1))) = _
    rw [shiftVec_apply_map]
  · intro S _ hS
    have h0 : (0 : Orbital (q + 1)) ∈ S := by
      by_contra hnot
      obtain ⟨T, rfl⟩ := exists_map_succEmb hnot
      exact hS (Finset.mem_map.mpr ⟨T, Finset.mem_univ T, rfl⟩)
    rw [shiftVec_apply_zero_mem χ h0, star_zero, zero_mul]

-- The derivative of the complex conjugate of a function of a real variable.
private lemma hasDerivAt_star_complex {f : ℝ → ℂ} {f' : ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) : HasDerivAt (fun r => star (f r)) (star f') s := by
  simpa [Complex.star_def] using
    (hasDerivAt_const s (Complex.conjCLE : ℂ →L[ℝ] ℂ)).clm_apply hf

-- The derivative of a finite sum of complex-valued functions is the sum of their derivatives.
private lemma hasDerivAt_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℂ} {f' : ι → ℂ} {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℂ)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

-- The entrywise derivative of `U(r)ᴴ * U(r)` vanishes for a flow with self-adjoint generator.
private lemma hasDerivAt_matrixFlow_gram {q : ℕ} {K U : ℝ → FockOp q}
    (hK : ∀ s, (K s).IsHermitian) (hU : IsMatrixFlow K U) (S T : Occ q) (s : ℝ) :
    HasDerivAt (fun r => ((U r)ᴴ * U r) S T) 0 s := by
  have hsum : HasDerivAt
      (fun r => ∑ R : Occ q, star (U r R S) * U r R T)
      (∑ R : Occ q, (star ((-Complex.I • (K s * U s)) R S) * U s R T +
        star (U s R S) * (-Complex.I • (K s * U s)) R T)) s :=
    hasDerivAt_finset_sum Finset.univ fun R _ =>
      (hasDerivAt_star_complex (hU.deriv s R S)).mul (hU.deriv s R T)
  have heq : (fun r => ((U r)ᴴ * U r) S T) = fun r => ∑ R : Occ q, star (U r R S) * U r R T := by
    funext r
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : (∑ R : Occ q, star ((-Complex.I • (K s * U s)) R S) * U s R T) =
      Complex.I * ((U s)ᴴ * K s * U s) S T := by
    calc ∑ R : Occ q, star ((-Complex.I • (K s * U s)) R S) * U s R T
        = ∑ R : Occ q, Complex.I * ((K s * U s)ᴴ S R * U s R T) := by
            refine Finset.sum_congr rfl fun R _ => ?_
            simp only [Matrix.smul_apply, smul_eq_mul, star_mul', star_neg,
              Complex.star_def, Complex.conj_I, neg_neg, Matrix.conjTranspose_apply]
            ring
      _ = Complex.I * ∑ R : Occ q, (K s * U s)ᴴ S R * U s R T := by rw [← Finset.mul_sum]
      _ = Complex.I * ((U s)ᴴ * K s * U s) S T := by
            rw [← Matrix.mul_apply, Matrix.conjTranspose_mul, (hK s).eq]
  have h2 : (∑ R : Occ q, star (U s R S) * (-Complex.I • (K s * U s)) R T) =
      -(Complex.I * ((U s)ᴴ * K s * U s) S T) := by
    calc ∑ R : Occ q, star (U s R S) * (-Complex.I • (K s * U s)) R T
        = ∑ R : Occ q, (-Complex.I) * ((U s)ᴴ S R * (K s * U s) R T) := by
            refine Finset.sum_congr rfl fun R _ => ?_
            simp only [Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply]
            ring
      _ = (-Complex.I) * ∑ R : Occ q, (U s)ᴴ S R * (K s * U s) R T := by rw [← Finset.mul_sum]
      _ = -(Complex.I * ((U s)ᴴ * K s * U s) S T) := by
            rw [← Matrix.mul_apply, ← Matrix.mul_assoc, neg_mul]
  rw [heq]
  rwa [Finset.sum_add_distrib, h1, h2, add_neg_cancel] at hsum

-- A matrix flow with self-adjoint generator stays isometric: `U(s)ᴴ * U(s) = 1`.
private lemma matrixFlow_unitary {q : ℕ} {K U : ℝ → FockOp q}
    (hK : ∀ s, (K s).IsHermitian) (hU : IsMatrixFlow K U) (s : ℝ) :
    (U s)ᴴ * U s = 1 := by
  ext S T
  have hd : ∀ r, HasDerivAt (fun t => ((U t)ᴴ * U t) S T) 0 r :=
    hasDerivAt_matrixFlow_gram hK hU S T
  have hconst := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) s 0
  rw [hconst, hU.zero, Matrix.conjTranspose_one, one_mul]

-- `i [A, B]` is self-adjoint whenever `A` and `B` are self-adjoint.
private lemma isHermitian_I_comm {q : ℕ} {A B : FockOp q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I • (A * B - B * A)).IsHermitian := by
  change (Complex.I • (A * B - B * A))ᴴ = Complex.I • (A * B - B * A)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA.eq, hB.eq, Complex.star_def, Complex.conj_I, neg_smul,
    ← smul_neg, neg_sub]

-- The conjugate transpose is the adjoint for the Hermitian inner product on Fock vectors.
private lemma dotProduct_conjTranspose_mulVec {q : ℕ} (A : FockOp q) (u v : FockVec q) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
  calc star (A *ᵥ u) ⬝ᵥ v
      = ∑ R, (∑ S, star (A R S) * star (u S)) * v R := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul']
    _ = ∑ R, ∑ S, star (u S) * (Aᴴ S R * v R) := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => ?_
          simp only [Matrix.conjTranspose_apply]
          ring
    _ = ∑ S, ∑ R, star (u S) * (Aᴴ S R * v R) := Finset.sum_comm
    _ = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]

-- Matrix multiplication corresponds to composition of matrix-vector multiplications.
private lemma mulVec_mulVec_eq {q : ℕ} (A B : FockOp q) (v : FockVec q) :
    A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v := by
  ext S
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

-- An isometric matrix preserves the Hermitian inner product of a Fock vector with itself.
private lemma unitary_mulVec_dotProduct {q : ℕ} {U : FockOp q} (hU : Uᴴ * U = 1) (v : FockVec q) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  rw [dotProduct_conjTranspose_mulVec, mulVec_mulVec_eq, hU, Matrix.one_mulVec]

-- A unit Fock vector has at least one nonzero entry.
private lemma exists_nonzero_of_unit {q : ℕ} {Ψ : FockVec q} (hΨ : star Ψ ⬝ᵥ Ψ = 1) :
    ∃ S : Occ q, Ψ S ≠ 0 := by
  by_contra hall
  push_neg at hall
  have hzero : star Ψ ⬝ᵥ Ψ = 0 := by
    simp [dotProduct, hall]
  rw [hzero] at hΨ
  exact zero_ne_one hΨ

-- The flux `holeFlux N k` is at least `1` from `2 ≤ qPin ≤ holeFlux N k + 1`.
private lemma one_le_holeFlux {qPin : ℕ} {gammaPin : ℝ}
    (hP : PinningInput qPin gammaPin) {N k : ℕ} (hq : qPin ≤ holeFlux N k + 1) :
    1 ≤ holeFlux N k := by
  have h2 : 2 ≤ qPin := hP.two_le_qPin
  omega

-- The pinning gap constant `gammaPin` is strictly positive.
private lemma gammaPin_pos {qPin : ℕ} {gammaPin : ℝ}
    (hP : PinningInput qPin gammaPin) : 0 < gammaPin :=
  hP.gammaPin_pos

-- A real diagonal matrix is self-adjoint.
private lemma diagonal_real_isHermitian {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal fun i => (d i : ℂ)).IsHermitian := by
  change (Matrix.diagonal fun i => (d i : ℂ))ᴴ = Matrix.diagonal fun i => (d i : ℂ)
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp [Complex.star_def, Complex.conj_ofReal]
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

-- Second quantization of a self-adjoint one-body matrix is self-adjoint.
private lemma secondQuant_isHermitian {q : ℕ} {A : Matrix (Orbital q) (Orbital q) ℂ}
    (hA : A.IsHermitian) : (secondQuant q A).IsHermitian := by
  change (secondQuant q A)ᴴ = secondQuant q A
  unfold secondQuant
  simp_rw [← Matrix.star_eq_conjTranspose]
  try simp_rw [smul_mul_assoc]
  try simp_rw [mul_smul_comm]
  simp_rw [star_sum, star_smul, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : star (A j i) = A i j := by
    have h := congrFun (congrFun hA.eq i) j
    rwa [Matrix.conjTranspose_apply] at h
  rw [hij]

-- The diagonal logarithmic weight matrix `logWeight q` is self-adjoint.
private lemma logWeight_isHermitian (q : ℕ) : (logWeight q).IsHermitian := by
  unfold logWeight
  exact secondQuant_isHermitian (diagonal_real_isHermitian fun j : Orbital q =>
    1 / 2 * Real.log (1 + (j.val : ℝ)))

-- Characterization of `InWeight M ψ` by the total angular momentum on the support of `ψ`.
private lemma inWeight_iff_support {q M : ℕ} {ψ : FockVec q} :
    InWeight M ψ ↔ ∀ S : Occ q, ψ S ≠ 0 → ∑ j ∈ S, j.val = M := by
  constructor
  · intro h S hS
    by_contra hne
    exact hS (h S hne)
  · intro h S hne
    by_contra hS
    exact hne (h S hS)

-- The pinning-path generator `pathGen q j s` is self-adjoint for `q ≥ 1`.
private lemma pathGen_isHermitian {q : ℕ} (hq : 1 ≤ q) (j : ℝ → ℝ) (s : ℝ) :
    (pathGen q j s).IsHermitian := by
  have hH : (pathHam q s).IsHermitian := (pathHam_symmetry hq s).1
  have hV : (pathPot q s).IsHermitian := by
    rw [pathPot_eq hq s]
    exact isHermitian_I_comm hH (logWeight_isHermitian q)
  exact filterOp_isHermitian hH hV j

-- A quasihole vector has a unique total angular momentum `M` matching `IsTopWeight N`.
private lemma exists_inWeight_of_quasihole {q N : ℕ} {Ψ : FockVec q}
    (hunit : star Ψ ⬝ᵥ Ψ = 1) (htop : IsTopWeight N Ψ) :
    ∃ M : ℕ, InWeight M Ψ ∧ ∀ ψ : FockVec q, InWeight M ψ → IsTopWeight N ψ := by
  obtain ⟨S₀, hS₀⟩ := exists_nonzero_of_unit hunit
  refine ⟨∑ j ∈ S₀, j.val, ?_, ?_⟩
  · rw [inWeight_iff_support]
    intro S hS
    have h1 := htop S hS
    have h2 := htop S₀ hS₀
    omega
  · intro ψ hψ S hS
    have hS' := (inWeight_iff_support.mp hψ) S hS
    rw [hS']
    exact htop S₀ hS₀

variable {𝔅 : Type} [CStarAlgebra 𝔅]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
include hη

-- The sum of two compressions is a compression of the sum.
omit hη in
private lemma isCompression_add {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {A B : 𝔅} {O P : F.lllAlgebra η}
    (hA : F.IsCompression η σ A O) (hB : F.IsCompression η σ B P) :
    F.IsCompression η σ (A + B) (O + P) := by
  intro X Y
  have h1 : star (X : 𝔅) * ((O + P : F.lllAlgebra η) : 𝔅) * (Y : 𝔅) =
      star (X : 𝔅) * (O : 𝔅) * (Y : 𝔅) + star (X : 𝔅) * (P : 𝔅) * (Y : 𝔅) := by
    change star (X : 𝔅) * ((O : 𝔅) + (P : 𝔅)) * (Y : 𝔅) = _
    rw [mul_add, add_mul]
  have h2 : star (σ X : 𝔅) * (A + B) * (σ Y : 𝔅) =
      star (σ X : 𝔅) * A * (σ Y : 𝔅) + star (σ X : 𝔅) * B * (σ Y : 𝔅) := by
    rw [mul_add, add_mul]
  rw [h1, h2, map_add, map_add, hA X Y, hB X Y]

-- A scalar multiple of a compression is a compression of the scalar multiple.
omit hη in
private lemma isCompression_smul {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (c : ℂ) {A : 𝔅} {O : F.lllAlgebra η} (hA : F.IsCompression η σ A O) :
    F.IsCompression η σ (c • A) (c • O) := by
  intro X Y
  have h1 : star (X : 𝔅) * ((c • O : F.lllAlgebra η) : 𝔅) * (Y : 𝔅) =
      c • (star (X : 𝔅) * (O : 𝔅) * (Y : 𝔅)) := by
    change star (X : 𝔅) * (c • (O : 𝔅)) * (Y : 𝔅) = _
    rw [mul_smul_comm, smul_mul_assoc]
  have h2 : star (σ X : 𝔅) * (c • A) * (σ Y : 𝔅) =
      c • (star (σ X : 𝔅) * A * (σ Y : 𝔅)) := by
    rw [mul_smul_comm, smul_mul_assoc]
  rw [h1, h2, map_smul, map_smul, hA X Y]

/-- The compression along an endomorphism as a contraction from the slot algebra to `A_LLL`. -/
theorem exists_compressionCLM {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η g σ) : ∃ E : F.allSlots →L[ℂ] F.lllAlgebra η,
      (∀ A : F.allSlots, F.IsCompression η σ A (E A)) ∧ ∀ A, ‖E A‖ ≤ ‖A‖ := by
  choose f hf using fun A : F.allSlots => F.exists_compression hη hσ A.2
  let L : F.allSlots →ₗ[ℂ] F.lllAlgebra η :=
    { toFun := f
      map_add' := fun A B =>
        IsCompression.unique F hη (hf (A + B)) (isCompression_add F (hf A) (hf B))
      map_smul' := fun c A =>
        IsCompression.unique F hη (hf (c • A)) (isCompression_smul F c (hf A)) }
  refine ⟨L.mkContinuous 1 fun A => ?_, hf, fun A => ?_⟩
  · rw [one_mul]
    exact IsCompression.norm_le F hη hσ (hf A)
  · exact IsCompression.norm_le F hη hσ (hf A)

-- Each orbital field operator `c(ϕ_j)` belongs to `A_LLL`.
private lemma field_fockBargmann_mem_lll (j : ℕ) :
    F.field η (fockBargmann j) ∈ F.lllAlgebra η := by
  choose ρ h using fun q => F.exists_embedding hη q
  have hmem : F.field η (fockBargmann j) ∈ F.orbitalAlgebra η := by
    unfold orbitalAlgebra
    first
    | exact StarAlgebra.subset_adjoin ℂ _ ⟨j, rfl⟩
    | exact StarAlgebra.subset_adjoin (R := ℂ) ⟨j, rfl⟩
    | exact StarAlgebra.subset_adjoin (R := ℂ) _ ⟨j, rfl⟩
  obtain ⟨q₀, hq₀⟩ := F.exists_embed (fun q => (h q).1) hmem
  obtain ⟨M, hM⟩ := hq₀ q₀ le_rfl
  rw [← hM]
  exact (h q₀).2 M

-- The product of a list of elements of `A_LLL` belongs to `A_LLL`.
omit hη in
private lemma list_prod_mem_lll (l : List 𝔅) (hl : ∀ x ∈ l, x ∈ F.lllAlgebra η) :
    l.prod ∈ F.lllAlgebra η := by
  induction l with
  | nil => exact one_mem (F.lllAlgebra η)
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_mem (hl a (List.mem_cons.mpr (Or.inl rfl)))
      (ih fun x hx => hl x (List.mem_cons.mpr (Or.inr hx)))

-- The creation operator of an occupation set belongs to `A_LLL`.
private lemma createSet_mem_lll {q : ℕ} (S : Occ q) :
    F.createSet η S ∈ F.lllAlgebra η := by
  unfold createSet
  refine list_prod_mem_lll F _ fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact star_mem (field_fockBargmann_mem_lll F hη i.val)

-- The shift endomorphism maps each orbital creation operator `c*(ϕ_j)` to `c*(ϕ_{j+1})`.
private lemma fieldHom_star_fockBargmann {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) (j : ℕ) :
    (σ ⟨star (F.field η (fockBargmann j)),
        star_mem (field_fockBargmann_mem_lll F hη j)⟩ : 𝔅) =
      star (F.field η (fockBargmann (j + 1))) := by
  let A : F.lllAlgebra η := ⟨F.field η (fockBargmann j), field_fockBargmann_mem_lll F hη j⟩
  have hmap : (σ A : 𝔅) = F.field η (fockBargmann (j + 1)) := hσ.map j A rfl
  have hstar : (⟨star (F.field η (fockBargmann j)),
      star_mem (field_fockBargmann_mem_lll F hη j)⟩ : F.lllAlgebra η) = star A :=
    Subtype.ext rfl
  rw [hstar, map_star]
  change star (σ A : 𝔅) = _
  rw [hmap]

-- A `*-homomorphism` of `A_LLL` intertwines products of mapped lists.
omit hη in
private lemma list_map_prod_hom {α : Type*} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {f₁ f₂ : α → 𝔅} (hf₁ : ∀ a, f₁ a ∈ F.lllAlgebra η)
    (hmap : ∀ a, f₂ a = (σ ⟨f₁ a, hf₁ a⟩ : 𝔅)) (l : List α) :
    (l.map f₂).prod =
      (σ ⟨(l.map f₁).prod,
        list_prod_mem_lll F _ fun x hx => by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
          exact hf₁ a⟩ : 𝔅) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    have h1 : ∀ h, (⟨(1 : 𝔅), h⟩ : F.lllAlgebra η) = 1 := fun _ => Subtype.ext rfl
    rw [h1, map_one]
    rfl
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have ht : (t.map f₁).prod ∈ F.lllAlgebra η :=
      list_prod_mem_lll F _ fun x hx => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
        exact hf₁ b
    have hmul : ∀ h, (⟨f₁ a * (t.map f₁).prod, h⟩ : F.lllAlgebra η) =
        ⟨f₁ a, hf₁ a⟩ * ⟨(t.map f₁).prod, ht⟩ := fun _ => Subtype.ext rfl
    rw [hmul, map_mul]
    change f₂ a * (t.map f₂).prod = (σ ⟨f₁ a, hf₁ a⟩ : 𝔅) * (σ ⟨(t.map f₁).prod, ht⟩ : 𝔅)
    rw [hmap a, ih]

-- The shift endomorphism maps the creator of `S` to the creator of `S` shifted by one orbital.
private lemma createSet_map_succEmb {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {q : ℕ} (S : Occ q) :
    F.createSet η (S.map (Fin.succEmb (q + 1))) =
      (σ ⟨F.createSet η S, createSet_mem_lll F hη S⟩ : 𝔅) := by
  have hsort : ((S.map (Fin.succEmb (q + 1))).sort (· ≤ ·)).map
      (fun i => star (F.field η (fockBargmann i.val))) =
      (S.sort (· ≤ ·)).map (fun i => star (F.field η (fockBargmann (i.val + 1)))) := by
    rw [sort_map_succEmb, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, succEmb_eq, Fin.val_succ]
  have hmain := list_map_prod_hom F (σ := σ)
    (f₁ := fun i : Orbital q => star (F.field η (fockBargmann i.val)))
    (f₂ := fun i : Orbital q => star (F.field η (fockBargmann (i.val + 1))))
    (fun i => star_mem (field_fockBargmann_mem_lll F hη i.val))
    (fun i => (fieldHom_star_fockBargmann F hη hσ i.val).symm)
    (S.sort (· ≤ ·))
  change (((S.map (Fin.succEmb (q + 1))).sort (· ≤ ·)).map
    (fun i => star (F.field η (fockBargmann i.val)))).prod = _
  rw [hsort]
  exact hmain

-- The creation operator of a Fock vector belongs to `A_LLL`.
private lemma createVec_mem_lll {q : ℕ} (χ : FockVec q) :
    F.createVec η χ ∈ F.lllAlgebra η := by
  unfold createVec
  exact sum_mem fun S _ => SMulMemClass.smul_mem (χ S) (createSet_mem_lll F hη S)

-- The shift endomorphism maps the creator of `χ` to the creator of `shiftVec χ`.
private lemma createVec_shiftVec_eq {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {q : ℕ} (χ : FockVec q) :
    F.createVec η (shiftVec χ) = (σ ⟨F.createVec η χ, createVec_mem_lll F hη χ⟩ : 𝔅) := by
  have hsum : F.createVec η (shiftVec χ) =
      ∑ S : Occ q, χ S • F.createSet η (S.map (Fin.succEmb (q + 1))) := by
    unfold createVec
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (occShiftEmb q)))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun S _ => ?_
      change shiftVec χ (S.map (Fin.succEmb (q + 1))) •
          F.createSet η (S.map (Fin.succEmb (q + 1))) = _
      rw [shiftVec_apply_map]
    · intro S _ hS
      have h0 : (0 : Orbital (q + 1)) ∈ S := by
        by_contra hnot
        obtain ⟨T, rfl⟩ := exists_map_succEmb hnot
        exact hS (Finset.mem_map.mpr ⟨T, Finset.mem_univ T, rfl⟩)
      rw [shiftVec_apply_zero_mem χ h0, zero_smul]
  have hvec : (⟨F.createVec η χ, createVec_mem_lll F hη χ⟩ : F.lllAlgebra η) =
      ∑ S : Occ q, χ S • (⟨F.createSet η S, createSet_mem_lll F hη S⟩ : F.lllAlgebra η) := by
    apply Subtype.ext
    change F.createVec η χ = (F.lllAlgebra η).subtype (∑ S : Occ q, _)
    rw [map_sum]
    unfold createVec
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul]
    rfl
  rw [hsum, hvec, map_sum]
  change _ = (F.lllAlgebra η).subtype (∑ S : Occ q, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, map_smul]
  exact congrArg (χ S • ·) (createSet_map_succEmb F hη hσ S)

/-- The state of a shifted vector is the state of the vector on the compression along the shift. -/
theorem sphereState_shiftVec {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ) {q : ℕ} (χ : FockVec q) {A : 𝔅}
    {O : F.lllAlgebra η} (hO : F.IsCompression η σ A O) :
    F.sphereState η (shiftVec χ) A = F.sphereState η χ O := by
  rw [← F.sphereCLM_apply, ← F.sphereCLM_apply]
  simp only [sphereCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply]
  let X : F.lllAlgebra η := ⟨F.createVec η χ, createVec_mem_lll F hη χ⟩
  have hX : F.createVec η (shiftVec χ) = (σ X : 𝔅) := createVec_shiftVec_eq F hη hσ χ
  rw [hX]
  exact (hO X X).symm

/-- **One more quasihole.** The state of the vector `Ψ'` with `k + 1` quasiholes on an observable `A` is the state
of the vector `Ψ` with `k` quasiholes on `U(1)* O U(1)`, `O` the compression of `A` along the shift and `U` the flow
of the pinning path. -/
theorem sphereState_succ {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : StabilityInput lamStar NStar mu0 Cnum C1) {qPin : ℕ} {gammaPin : ℝ}
    (hP : PinningInput qPin gammaPin) {N : ℕ} (hN : NStar ≤ N) {k : ℕ} (hq : qPin ≤ holeFlux N k + 1)
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η (fun j => fockBargmann (j + 1)) σ)
    {j : ℝ → ℝ} (hj : Integrable j) (htrans : ∀ E : ℝ, gammaPin / 5 ≤ |E| →
      ∫ t : ℝ, (j t : ℂ) * Complex.exp (Complex.I * (E * t : ℝ)) = ((1 / |E| : ℝ) : ℂ))
    {U : ℝ → FockOp (holeFlux N k)} (hU : IsMatrixFlow (pathGen (holeFlux N k) j) U)
    {ρ : FockOp (holeFlux N k) →⋆ₐ[ℂ] 𝔅} (hρ : F.IsEmbedding η ρ)
    {Ψ : FockVec (holeFlux N k)} {Ψ' : FockVec (holeFlux N (k + 1))} (h : IsQuasihole N k Ψ)
    (h' : IsQuasihole N (k + 1) Ψ') {A : 𝔅} {O : F.lllAlgebra η} (hO : F.IsCompression η σ A O) :
    F.sphereState η Ψ' A = F.sphereState η Ψ (star (ρ (U 1)) * O * ρ (U 1)) := by
  have hq1 : 1 ≤ holeFlux N k := one_le_holeFlux hP hq
  obtain ⟨h0, htop, _, huniq⟩ := quasihole_zeroMode hS hN k h
  obtain ⟨M, hM, hMtop⟩ := exists_inWeight_of_quasihole h.1 htop
  have hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ψ : FockVec (holeFlux N k),
      (∀ χ : FockVec (holeFlux N k), pathHam (holeFlux N k) s *ᵥ χ = 0 → star χ ⬝ᵥ ψ = 0) →
        gammaPin / 5 * (star ψ ⬝ᵥ ψ).re ≤
          (star ψ ⬝ᵥ (pathHam (holeFlux N k) s *ᵥ ψ)).re :=
    fun s hs ψ hψ => pathHam_gap hP hq1 hq hs ψ hψ
  obtain ⟨c, hcpos, hc⟩ := pathFlow_transports hq1 (div_pos (gammaPin_pos hP) (by norm_num))
    hgap hj htrans h.1 h.2.1 hM h0 (fun ψ hψN hψM hψ0 => huniq ψ hψN (hMtop ψ hψM) hψ0)
    hU ⟨zero_le_one, le_rfl⟩
  obtain ⟨c', _, hc'⟩ := quasihole_succ hS hN k h h'
  have hpin : pinDiag (holeFlux N k) 1 *ᵥ Ψ = ((c : ℂ)⁻¹) • (U 1 *ᵥ Ψ) := by
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
    rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hrel : Ψ' = (c' * (c : ℂ)⁻¹) • shiftVec (U 1 *ᵥ Ψ) := by
    rw [hc', hpin, shiftVec_smul, smul_smul]
  have hunitU : star (U 1 *ᵥ Ψ) ⬝ᵥ (U 1 *ᵥ Ψ) = 1 := by
    rw [unitary_mulVec_dotProduct (matrixFlow_unitary (pathGen_isHermitian hq1 j) hU 1), h.1]
  have hunitS : star (shiftVec (U 1 *ᵥ Ψ)) ⬝ᵥ shiftVec (U 1 *ᵥ Ψ) = 1 := by
    rw [shiftVec_dotProduct, hunitU]
  calc F.sphereState η Ψ' A
      = F.sphereCLM η Ψ' A := (F.sphereCLM_apply Ψ' A).symm
    _ = F.sphereCLM η (shiftVec (U 1 *ᵥ Ψ)) A := F.sphereCLM_phase hunitS h'.1 hrel A
    _ = F.sphereState η (shiftVec (U 1 *ᵥ Ψ)) A := F.sphereCLM_apply _ A
    _ = F.sphereState η (U 1 *ᵥ Ψ) O := F.sphereState_shiftVec hη hσ (U 1 *ᵥ Ψ) hO
    _ = F.sphereState η Ψ (star (ρ (U 1)) * O * ρ (U 1)) :=
        F.sphereState_mulVec hη hρ (U 1) Ψ O

end SlotFermions

end LaughlinFQHE.Plane
