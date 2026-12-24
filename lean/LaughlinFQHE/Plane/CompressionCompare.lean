/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Compression
public import LaughlinFQHE.Abstract.ModeRotation

/-! # Two compressions of an observable of finitely many slots -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology Matrix
open MeasureTheory Filter

variable {𝔅 : Type} [CStarAlgebra 𝔅]

/-! ## 1. Normal ordering and CAR homomorphisms on `FockOp q` -/

-- Inserting an element above `j` does not change the occupation sign at `j`.
private lemma occSign_insert_of_lt {ι : Type*} [LinearOrder ι] {j a : ι} {S : Finset ι}
    (hja : j < a) : occSign j (insert a S) = occSign j S := by
  simp only [occSign, Finset.filter_insert, not_lt.mpr hja.le, ↓reduceIte]

-- Entry `(S, T)` of `c_j c_k*` on the Fock space of the sphere.
private lemma annihilate_mul_conjTranspose_apply {q : ℕ} (j k : Sphere.Orbital q)
    (S T : Sphere.Occ q) :
    (Sphere.annihilate q j * (Sphere.annihilate q k)ᴴ) S T =
      if k ∉ T ∧ j ∈ insert k T ∧ S = (insert k T).erase j then
        occSign j (insert k T) * occSign k T
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (insert k T)]
  · simp only [annihilate_apply, annihilate_conjTranspose_apply]
    by_cases hk : k ∉ T <;> by_cases hj : j ∈ insert k T <;>
      by_cases hS : S = (insert k T).erase j <;> simp [hk, hj, hS]
  · intro R _ hR
    simp only [annihilate_conjTranspose_apply, hR, and_false, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

-- Entry `(S, T)` of `c_k* c_j` on the Fock space of the sphere.
private lemma conjTranspose_mul_annihilate_apply {q : ℕ} (j k : Sphere.Orbital q)
    (S T : Sphere.Occ q) :
    ((Sphere.annihilate q k)ᴴ * Sphere.annihilate q j) S T =
      if j ∈ T ∧ k ∉ T.erase j ∧ S = insert k (T.erase j) then
        occSign k (T.erase j) * occSign j T
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (T.erase j)]
  · simp only [annihilate_apply, annihilate_conjTranspose_apply]
    by_cases hj : j ∈ T <;> by_cases hk : k ∉ T.erase j <;>
      by_cases hS : S = insert k (T.erase j) <;> simp [hj, hk, hS]
  · intro R _ hR
    simp only [annihilate_apply, hR, and_false, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

-- The canonical anticommutation relation `{c_j, c_k*} = δ_{jk}` for the spherical modes.
private lemma annihilate_car_aux {q : ℕ} (j k : Sphere.Orbital q) :
    Sphere.annihilate q j * (Sphere.annihilate q k)ᴴ +
      (Sphere.annihilate q k)ᴴ * Sphere.annihilate q j = if j = k then 1 else 0 := by
  ext S T
  rw [Matrix.add_apply, annihilate_mul_conjTranspose_apply, conjTranspose_mul_annihilate_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Matrix.one_apply]
    by_cases hj : j ∈ T
    · have hs : occSign j (T.erase j) = occSign j T := by
        simpa [Finset.insert_erase hj] using (occSign_insert_self j (T.erase j)).symm
      by_cases hST : S = T <;> simp [hj, Finset.insert_erase hj, hs, occSign_mul_self, hST]
    · by_cases hST : S = T <;>
        simp [hj, Finset.erase_insert hj, occSign_insert_self, occSign_mul_self, hST]
  · simp only [hjk, ↓reduceIte, Matrix.zero_apply]
    by_cases hk : k ∈ T
    · simp [hk, Finset.mem_erase.mpr ⟨Ne.symm hjk, hk⟩]
    · by_cases hj : j ∈ T
      · have hji : j ∈ insert k T := Finset.mem_insert_of_mem hj
        have hke : k ∉ T.erase j := fun h => hk (Finset.mem_of_mem_erase h)
        have heq : (insert k T).erase j = insert k (T.erase j) := by
          ext x; by_cases hx : x = j <;> simp [hx, hjk]
        by_cases hS : S = insert k (T.erase j)
        · simp only [hk, hji, hke, heq, hS, not_false_eq_true, hj, and_self, ↓reduceIte]
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hA := occSign_insert_of_lt (S := T) hlt
            have hB : occSign k T = -occSign k (T.erase j) := by
              simpa [Finset.insert_erase hj] using occSign_insert (S := T.erase j) hlt (by simp)
            rw [hA, hB]; ring
          · have hA := occSign_insert (S := T) hgt hk
            have hB : occSign k T = occSign k (T.erase j) := by
              simpa [Finset.insert_erase hj] using occSign_insert_of_lt (S := T.erase j) hgt
            rw [hA, hB]; ring
        · simp [hk, hke, heq, hS]
      · simp [hj, show j ∉ insert k T by simp [hjk, hj]]

-- Product of creation operators on the sphere along a list of orbitals.
private def cword (q : ℕ) (L : List (Sphere.Orbital q)) : Sphere.FockOp q :=
  (L.map fun k => (Sphere.annihilate q k)ᴴ).prod

-- Product of annihilation operators on the sphere along a list of orbitals.
private def aword (q : ℕ) (L : List (Sphere.Orbital q)) : Sphere.FockOp q :=
  (L.map fun k => Sphere.annihilate q k).prod

-- Span of normal-ordered words `c*(L₁) c(L₂)` in `FockOp q`.
private def normalSpan (q : ℕ) : Submodule ℂ (Sphere.FockOp q) :=
  Submodule.span ℂ {M : Sphere.FockOp q | ∃ L₁ L₂, M = cword q L₁ * aword q L₂}

-- Prepending an orbital to a creation word multiplies on the left by its adjoint mode.
private lemma cword_cons (q : ℕ) (k : Sphere.Orbital q) (L : List (Sphere.Orbital q)) :
    cword q (k :: L) = (Sphere.annihilate q k)ᴴ * cword q L := by
  simp [cword]

-- Prepending an orbital to an annihilation word multiplies on the left by its mode.
private lemma aword_cons (q : ℕ) (k : Sphere.Orbital q) (L : List (Sphere.Orbital q)) :
    aword q (k :: L) = Sphere.annihilate q k * aword q L := by
  simp [aword]

-- Left multiplication by a creation operator preserves the span of normal-ordered words.
private lemma cre_mul_mem_normalSpan {q : ℕ} (j : Sphere.Orbital q) {N : Sphere.FockOp q}
    (hN : N ∈ normalSpan q) : (Sphere.annihilate q j)ᴴ * N ∈ normalSpan q := by
  have hle : normalSpan q ≤
      (normalSpan q).comap (LinearMap.mulLeft ℂ (Sphere.annihilate q j)ᴴ) := by
    rw [normalSpan, Submodule.span_le]
    rintro _ ⟨L₁, L₂, rfl⟩
    change (Sphere.annihilate q j)ᴴ * (cword q L₁ * aword q L₂) ∈ normalSpan q
    rw [← mul_assoc, ← cword_cons]
    exact Submodule.subset_span ⟨j :: L₁, L₂, rfl⟩
  exact hle hN

-- Left multiplication of a normal-ordered word by an annihilation operator lies in `normalSpan`.
private lemma ann_mul_word_mem_normalSpan {q : ℕ} (j : Sphere.Orbital q)
    (L₁ L₂ : List (Sphere.Orbital q)) :
    Sphere.annihilate q j * (cword q L₁ * aword q L₂) ∈ normalSpan q := by
  induction L₁ with
  | nil =>
    have h1 : Sphere.annihilate q j * (cword q [] * aword q L₂) = cword q [] * aword q (j :: L₂) := by
      simp [cword, aword]
    rw [h1]
    exact Submodule.subset_span ⟨[], j :: L₂, rfl⟩
  | cons k L ih =>
    have hcar : Sphere.annihilate q j * (Sphere.annihilate q k)ᴴ =
        (if j = k then 1 else 0) - (Sphere.annihilate q k)ᴴ * Sphere.annihilate q j :=
      eq_sub_of_add_eq (annihilate_car_aux j k)
    have hrew : Sphere.annihilate q j * (cword q (k :: L) * aword q L₂) =
        (if j = k then (1 : Sphere.FockOp q) else 0) * (cword q L * aword q L₂) -
          (Sphere.annihilate q k)ᴴ * (Sphere.annihilate q j * (cword q L * aword q L₂)) := by
      rw [cword_cons, mul_assoc (Sphere.annihilate q k)ᴴ, ← mul_assoc (Sphere.annihilate q j),
        hcar, sub_mul, mul_assoc]
    rw [hrew]
    apply Submodule.sub_mem
    · split_ifs
      · rw [one_mul]; exact Submodule.subset_span ⟨L, L₂, rfl⟩
      · rw [zero_mul]; exact Submodule.zero_mem _
    · exact cre_mul_mem_normalSpan k ih

-- Left multiplication by an annihilation operator preserves the span of normal-ordered words.
private lemma ann_mul_mem_normalSpan {q : ℕ} (j : Sphere.Orbital q) {N : Sphere.FockOp q}
    (hN : N ∈ normalSpan q) : Sphere.annihilate q j * N ∈ normalSpan q := by
  have hle : normalSpan q ≤
      (normalSpan q).comap (LinearMap.mulLeft ℂ (Sphere.annihilate q j)) := by
    rw [normalSpan, Submodule.span_le]
    rintro _ ⟨L₁, L₂, rfl⟩
    exact ann_mul_word_mem_normalSpan j L₁ L₂
  exact hle hN

-- Every Fock matrix is a linear combination of normal-ordered words `c*(L₁) c(L₂)`.
private lemma mem_normalSpan {q : ℕ} (M : Sphere.FockOp q) : M ∈ normalSpan q := by
  have hmul : ∀ X : Sphere.FockOp q, ∀ N ∈ normalSpan q, X * N ∈ normalSpan q := by
    intro X
    refine fockOp_induction (P := fun X => ∀ N ∈ normalSpan q, X * N ∈ normalSpan q)
      ?_ ?_ ?_ ?_ ?_ ?_ X
    · intro N hN; rwa [one_mul]
    · intro A B hA hB N hN; rw [add_mul]; exact Submodule.add_mem _ (hA N hN) (hB N hN)
    · intro z A hA N hN; rw [smul_mul_assoc]; exact Submodule.smul_mem _ z (hA N hN)
    · intro A B hA hB N hN; rw [mul_assoc]; exact hA (B * N) (hB N hN)
    · intro j N hN; exact ann_mul_mem_normalSpan j hN
    · intro j N hN; exact cre_mul_mem_normalSpan j hN
  have h1 : (1 : Sphere.FockOp q) ∈ normalSpan q :=
    Submodule.subset_span ⟨[], [], by simp [cword, aword]⟩
  simpa using hmul M 1 h1

/-! ## 2. Auxiliary orthogonal vectors and C*-algebra bounds -/

-- Extend a finite vector `u : Fin n → ℂ` to `ℕ → ℂ` by zero.
private def padVec (n : ℕ) (u : Fin n → ℂ) (j : ℕ) : ℂ :=
  if h : j < n then u ⟨j, h⟩ else 0

-- The `tsum` of a zero-padded finite vector against a sequence equals the finite sum.
private lemma tsum_padVec_smul {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (n : ℕ) (u : Fin n → ℂ) (f : ℕ → E) :
    ∑' j : ℕ, padVec n u j • f j = ∑ j : Fin n, u j • f j.val := by
  rw [tsum_eq_sum (s := Finset.range n) (fun j hj => by
    have hge : ¬ j < n := by simpa [Finset.mem_range] using hj
    simp [padVec, hge])]
  rw [← Fin.sum_univ_eq_sum_range (fun j => padVec n u j • f j) n]
  exact Finset.sum_congr rfl fun j _ => by simp [padVec, j.isLt]

-- The squared norms of a zero-padded finite vector are summable.
private lemma summable_padVec_sq (n : ℕ) (u : Fin n → ℂ) :
    Summable fun j : ℕ => ‖padVec n u j‖ ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.range n) fun j hj => by
    have hge : ¬ j < n := by simpa [Finset.mem_range] using hj
    simp [padVec, hge]

-- The `tsum` of `padVec n u j * conj (v j)` equals the finite inner product.
private lemma tsum_padVec_mul_conj (n : ℕ) (u : Fin n → ℂ) (v : ℕ → ℂ) :
    ∑' j : ℕ, padVec n u j * conj (v j) = ∑ j : Fin n, u j * conj (v j.val) := by
  rw [tsum_eq_sum (s := Finset.range n) (fun j hj => by
    have hge : ¬ j < n := by simpa [Finset.mem_range] using hj
    simp [padVec, hge])]
  rw [← Fin.sum_univ_eq_sum_range (fun j => padVec n u j * conj (v j)) n]
  exact Finset.sum_congr rfl fun j _ => by simp [padVec, j.isLt]

-- Given `2m` vectors in `ℂ^{3m}`, there exist `m` orthonormal vectors orthogonal to all of them.
private lemma exists_orthonormal_orth (m : ℕ) (v : Fin (2 * m) → Fin (3 * m) → ℂ) :
    ∃ u : Fin m → Fin (3 * m) → ℂ,
      (∀ k l, ∑ j, u k j * conj (u l j) = if k = l then 1 else 0) ∧
      (∀ k r, ∑ j, u k j * conj (v r j) = 0) := by
  let T : EuclideanSpace ℂ (Fin (3 * m)) →ₗ[ℂ] (Fin (2 * m) → ℂ) :=
    { toFun := fun x r => ∑ j, x j * conj (v r j)
      map_add' := fun x y => by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext r; simp [mul_assoc, Finset.mul_sum] }
  have hE : Module.finrank ℂ (EuclideanSpace ℂ (Fin (3 * m))) = 3 * m := by simp
  have hC : Module.finrank ℂ (Fin (2 * m) → ℂ) = 2 * m := by simp
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (Fin (2 * m) → ℂ) :=
    Submodule.finrank_le (LinearMap.range T)
  have hker : m ≤ Module.finrank ℂ (LinearMap.ker T) := by omega
  let b := stdOrthonormalBasis ℂ (LinearMap.ker T)
  let e : Fin m → LinearMap.ker T := fun k => b (Fin.castLE hker k)
  let u : Fin m → Fin (3 * m) → ℂ := fun k j => (e k : EuclideanSpace ℂ (Fin (3 * m))) j
  refine ⟨u, ?_, ?_⟩
  · intro k l
    have hi := (orthonormal_iff_ite.mp b.orthonormal) (Fin.castLE hker l) (Fin.castLE hker k)
    have hinner : inner ℂ (b (Fin.castLE hker l)) (b (Fin.castLE hker k)) =
        ∑ j, u k j * conj (u l j) := by
      change inner ℂ (e l : EuclideanSpace ℂ (Fin (3 * m)))
        (e k : EuclideanSpace ℂ (Fin (3 * m))) = _
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [u, RCLike.inner_apply, mul_comm]
    rw [hinner] at hi
    rw [hi]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hne : Fin.castLE hker l ≠ Fin.castLE hker k :=
        fun h => hkl (Fin.ext (congrArg Fin.val h).symm)
      simp [hkl, hne]
  · intro k r
    exact congrFun ((e k).2 : T (e k : EuclideanSpace ℂ (Fin (3 * m))) = 0) r

-- Every unital *-homomorphism from `FockOp q` into a nontrivial C*-algebra is injective.
private lemma fockOp_hom_inj [Nontrivial 𝔅] {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) :
    Function.Injective ρ := by
  rw [injective_iff_map_eq_zero]
  intro M hM
  ext S T
  have hterm : ∀ R a b : Sphere.Occ q,
      (Matrix.single R S (1 : ℂ) * M * Matrix.single T R (1 : ℂ)) a b =
        if a = R ∧ b = R then M S T else 0 := by
    intro R a b
    rw [Matrix.mul_apply, Finset.sum_eq_single T]
    · rw [Matrix.mul_apply, Finset.sum_eq_single S]
      · by_cases ha : a = R <;> by_cases hb : b = R
        · subst ha; subst hb; simp [Matrix.single_apply]
        · subst ha; simp [Matrix.single_apply, hb, Ne.symm hb]
        · subst hb; simp [Matrix.single_apply, ha, Ne.symm ha]
        · simp [Matrix.single_apply, ha, hb, Ne.symm ha, Ne.symm hb]
      · intro d _ hd; simp [Matrix.single_apply, Ne.symm hd]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : ∑ R : Sphere.Occ q,
      Matrix.single R S (1 : ℂ) * M * Matrix.single T R (1 : ℂ) = M S T • (1 : Sphere.FockOp q) := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [hterm]
      by_cases hab : a = b
      · subst hab; simp [Matrix.one_apply]
      · simp [Matrix.one_apply, hab, Ne.symm hab]
    · intro R _ hR; rw [hterm]; simp [hR, Ne.symm hR]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0 : M S T • (1 : 𝔅) = 0 := by
    have h1 := congrArg ρ hsum
    simp only [map_sum, map_mul, map_smul, map_one, hM, mul_zero, zero_mul,
      Finset.sum_const_zero] at h1
    exact h1.symm
  exact norm_eq_zero.mp (by simpa [norm_smul, norm_one] using congrArg norm h0)

-- Right inverse of a unital *-homomorphism from `FockOp q` on its range.
private noncomputable def carHomInv [Nontrivial 𝔅] {q : ℕ}
    (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (x : (⊤ : StarSubalgebra ℂ (Sphere.FockOp q)).map ρ) : Sphere.FockOp q :=
  Classical.choose (let ⟨N, _, hN⟩ := x.2; ⟨N, hN⟩)

-- Applying `ρ` to `carHomInv ρ x` recovers `x`.
private lemma carHom_inv_spec [Nontrivial 𝔅] {q : ℕ} (ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (x : (⊤ : StarSubalgebra ℂ (Sphere.FockOp q)).map ρ) : ρ (carHomInv ρ x) = (x : 𝔅) :=
  Classical.choose_spec (let ⟨N, _, hN⟩ := x.2; ⟨N, hN⟩)

-- Any two *-homomorphisms from `FockOp q` into a nontrivial C*-algebra induce a *-isomorphism of ranges.
private noncomputable def carHomRangeEquiv [Nontrivial 𝔅] {q : ℕ}
    (ρ ρ₁ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅) :
    ((⊤ : StarSubalgebra ℂ (Sphere.FockOp q)).map ρ) ≃⋆ₐ[ℂ]
      ((⊤ : StarSubalgebra ℂ (Sphere.FockOp q)).map ρ₁) where
  toFun x := ⟨ρ₁ (carHomInv ρ x), ⟨carHomInv ρ x, trivial, rfl⟩⟩
  invFun y := ⟨ρ (carHomInv ρ₁ y), ⟨carHomInv ρ₁ y, trivial, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    have h : carHomInv ρ₁ ⟨ρ₁ (carHomInv ρ x), ⟨carHomInv ρ x, trivial, rfl⟩⟩ = carHomInv ρ x :=
      fockOp_hom_inj ρ₁ (carHom_inv_spec ρ₁ _)
    change ρ (carHomInv ρ₁ ⟨ρ₁ (carHomInv ρ x), ⟨carHomInv ρ x, trivial, rfl⟩⟩) = (x : 𝔅)
    rw [h, carHom_inv_spec]
  right_inv y := Subtype.ext <| by
    have h : carHomInv ρ ⟨ρ (carHomInv ρ₁ y), ⟨carHomInv ρ₁ y, trivial, rfl⟩⟩ = carHomInv ρ₁ y :=
      fockOp_hom_inj ρ (carHom_inv_spec ρ _)
    change ρ₁ (carHomInv ρ ⟨ρ (carHomInv ρ₁ y), ⟨carHomInv ρ₁ y, trivial, rfl⟩⟩) = (y : 𝔅)
    rw [h, carHom_inv_spec]
  map_mul' x y := Subtype.ext <| by
    have h : carHomInv ρ (x * y) = carHomInv ρ x * carHomInv ρ y :=
      fockOp_hom_inj ρ (by rw [carHom_inv_spec, map_mul, carHom_inv_spec, carHom_inv_spec]; rfl)
    change ρ₁ (carHomInv ρ (x * y)) = ρ₁ (carHomInv ρ x) * ρ₁ (carHomInv ρ y)
    rw [h, map_mul]
  map_add' x y := Subtype.ext <| by
    have h : carHomInv ρ (x + y) = carHomInv ρ x + carHomInv ρ y :=
      fockOp_hom_inj ρ (by rw [carHom_inv_spec, map_add, carHom_inv_spec, carHom_inv_spec]; rfl)
    change ρ₁ (carHomInv ρ (x + y)) = ρ₁ (carHomInv ρ x) + ρ₁ (carHomInv ρ y)
    rw [h, map_add]
  map_star' x := Subtype.ext <| by
    have h : carHomInv ρ (star x) = star (carHomInv ρ x) :=
      fockOp_hom_inj ρ (by rw [carHom_inv_spec, map_star, carHom_inv_spec]; rfl)
    change ρ₁ (carHomInv ρ (star x)) = star (ρ₁ (carHomInv ρ x))
    rw [h, map_star]
  map_smul' c x := Subtype.ext <| by
    have h : carHomInv ρ (c • x) = c • carHomInv ρ x :=
      fockOp_hom_inj ρ (by rw [carHom_inv_spec, map_smul, carHom_inv_spec]; rfl)
    change ρ₁ (carHomInv ρ (c • x)) = c • ρ₁ (carHomInv ρ x)
    rw [h, map_smul]

-- Any two *-homomorphisms from `FockOp q` into a nontrivial C*-algebra satisfy `‖ρ₁ M‖ ≤ ‖ρ M‖`.
private lemma norm_carHom_le [Nontrivial 𝔅] {q : ℕ} (ρ ρ₁ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅)
    (M : Sphere.FockOp q) : ‖ρ₁ M‖ ≤ ‖ρ M‖ := by
  let S := (⊤ : StarSubalgebra ℂ (Sphere.FockOp q)).map ρ
  let S₁ := (⊤ : StarSubalgebra ℂ (Sphere.FockOp q)).map ρ₁
  haveI : IsClosed (S : Set 𝔅) := isClosed_map ρ ⊤
  haveI : IsClosed (S₁ : Set 𝔅) := isClosed_map ρ₁ ⊤
  let e := carHomRangeEquiv ρ ρ₁
  let xM : S := ⟨ρ M, ⟨M, trivial, rfl⟩⟩
  have hinvM : carHomInv ρ xM = M := fockOp_hom_inj ρ (carHom_inv_spec ρ xM)
  have hdist := (StarAlgEquiv.isometry e).dist_eq xM 0
  have heq : ‖e xM‖ = ‖xM‖ := by simpa [dist_eq_norm, map_zero] using hdist
  change ‖ρ₁ (carHomInv ρ xM)‖ = ‖ρ M‖ at heq
  rw [hinvM] at heq
  exact heq.le

-- Two *-homomorphisms from `FockOp q` whose generators are conjugate by `w` are conjugate by `w`.
private lemma carHom_conj_eq {q : ℕ} {ρ₁ ρ₂ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} {w : 𝔅}
    (hw : w ∈ unitary 𝔅)
    (hgen : ∀ k : Sphere.Orbital q,
      w * ρ₁ (Sphere.annihilate q k) * star w = ρ₂ (Sphere.annihilate q k))
    (M : Sphere.FockOp q) : ρ₂ M = w * ρ₁ M * star w := by
  have hmul1 : star w * w = 1 := hw.1
  have hmul2 : w * star w = 1 := hw.2
  refine fockOp_induction (P := fun M => ρ₂ M = w * ρ₁ M * star w) ?_ ?_ ?_ ?_ ?_ ?_ M
  · simp [hmul2]
  · intro A B hA hB; simp [map_add, hA, hB, mul_add, add_mul]
  · intro z A hA; simp [map_smul, hA]
  · intro A B hA hB
    rw [map_mul, map_mul, hA, hB]
    calc w * ρ₁ A * star w * (w * ρ₁ B * star w)
        = w * ρ₁ A * (star w * w) * ρ₁ B * star w := by simp only [mul_assoc]
      _ = w * (ρ₁ A * ρ₁ B) * star w := by simp only [hmul1, mul_one, mul_assoc]
  · intro k; exact (hgen k).symm
  · intro k
    change ρ₂ (star (Sphere.annihilate q k)) = w * ρ₁ (star (Sphere.annihilate q k)) * star w
    rw [map_star, map_star, ← hgen k, star_mul, star_mul, star_star, ← mul_assoc]

-- Conjugating by a unitary `w` moves an element by at most `2 ‖w - 1‖ ‖X‖`.
private lemma norm_sub_conj_le {w X : 𝔅} (hw : w ∈ unitary 𝔅) :
    ‖X - w * X * star w‖ ≤ 2 * ‖w - 1‖ * ‖X‖ := by
  have hw1 : ‖w‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial 𝔅 with hsub | hnt
    · rw [Subsingleton.elim w 0, norm_zero]; norm_num
    · have hsq : ‖w‖ * ‖w‖ = 1 := by
        rw [← CStarRing.norm_star_mul_self, hw.1, norm_one]
      nlinarith [norm_nonneg w]
  have hdecomp : X - w * X * star w = (1 - w) * X + w * X * (1 - star w) := by noncomm_ring
  rw [hdecomp]
  have h1 : ‖(1 - w) * X‖ ≤ ‖w - 1‖ * ‖X‖ := by
    rw [norm_sub_rev w 1]; exact norm_mul_le (1 - w) X
  have hs : ‖1 - star w‖ = ‖w - 1‖ := by
    calc ‖1 - star w‖ = ‖star (1 - w)‖ := by rw [star_sub, star_one]
      _ = ‖1 - w‖ := norm_star _
      _ = ‖w - 1‖ := norm_sub_rev _ _
  have h2 : ‖w * X * (1 - star w)‖ ≤ ‖w - 1‖ * ‖X‖ := by
    calc ‖w * X * (1 - star w)‖
        ≤ ‖w * X‖ * ‖1 - star w‖ := norm_mul_le _ _
      _ ≤ (‖w‖ * ‖X‖) * ‖1 - star w‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le w X) (norm_nonneg _)
      _ ≤ (1 * ‖X‖) * ‖1 - star w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hw1 (norm_nonneg X)) (norm_nonneg _)
      _ = ‖w - 1‖ * ‖X‖ := by rw [one_mul, hs, mul_comm]
  linarith [norm_add_le ((1 - w) * X) (w * X * (1 - star w))]

-- Difference of two square-summable sequences is square-summable.
private lemma summable_norm_sub_sq {u v : ℕ → ℂ}
    (hu : Summable fun j => ‖u j‖ ^ 2) (hv : Summable fun j => ‖v j‖ ^ 2) :
    Summable fun j => ‖u j - v j‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
    ((hu.mul_left 2).add (hv.mul_left 2))
  have h1 : ‖u j - v j‖ ≤ ‖u j‖ + ‖v j‖ := norm_sub_le (u j) (v j)
  have h2 : ‖u j - v j‖ ^ 2 ≤ (‖u j‖ + ‖v j‖) ^ 2 := by nlinarith [norm_nonneg (u j - v j)]
  nlinarith [sq_nonneg (‖u j‖ - ‖v j‖)]

-- For a square-summable complex sequence, `∑'_j u_j conj(u_j)` equals the real sum of squared norms.
private lemma tsum_mul_conj_eq_ofReal {u : ℕ → ℂ} (hu : Summable fun j => ‖u j‖ ^ 2) :
    (∑' j, u j * conj (u j)) = ((∑' j, ‖u j‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : HasSum (fun j => ((‖u j‖ ^ 2 : ℝ) : ℂ)) ((∑' j, ‖u j‖ ^ 2 : ℝ) : ℂ) :=
    hu.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
  exact HasSum.tsum_eq (h1.congr_fun fun j => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])

-- Anticommutator of two sums when the cross anticommutators vanish.
private lemma anticomm_add_eq {C₁ C₂ R₁ R₂ : 𝔅}
    (h1 : C₁ * R₂ + R₂ * C₁ = 0) (h2 : R₁ * C₂ + C₂ * R₁ = 0) :
    (C₁ + R₁) * (C₂ + R₂) + (C₂ + R₂) * (C₁ + R₁) =
      (C₁ * C₂ + C₂ * C₁) + (R₁ * R₂ + R₂ * R₁) := by
  have h : (C₁ + R₁) * (C₂ + R₂) + (C₂ + R₂) * (C₁ + R₁) =
      (C₁ * C₂ + C₂ * C₁) + (C₁ * R₂ + R₂ * C₁) +
        (R₁ * C₂ + C₂ * R₁) + (R₁ * R₂ + R₂ * R₁) := by noncomm_ring
  rw [h, h1, h2, add_zero, add_zero]

-- Taking adjoints turns `{R, C*} = 0` into `{C, R*} = 0`.
private lemma anticomm_star_of_anticomm {R C : 𝔅} (h : R * star C + star C * R = 0) :
    C * star R + star R * C = 0 := by
  have hs := congrArg star h
  simpa [star_add, star_mul, star_star] using hs

/-! ## 3. LLL inner product helpers -/

-- The pointwise product `conj ψ * χ` of two `L²` functions is integrable.
private lemma integrable_conj_mul_aux {ψ χ : ℂ → ℂ} (hψ : MemLp ψ 2 volume)
    (hχ : MemLp χ 2 volume) : Integrable (fun z => conj (ψ z) * χ z) := by
  have hconj : MemLp (fun z => conj (ψ z)) 2 volume :=
    hψ.mono (continuous_star.comp_aestronglyMeasurable hψ.aestronglyMeasurable)
      (Eventually.of_forall fun z => by simp)
  exact hconj.integrable_mul hχ

-- Swapping the arguments of `braket` conjugates the value.
private lemma braket_conj (ψ χ : ℂ → ℂ) : conj (braket ψ χ) = braket χ ψ := by
  unfold braket
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [mul_comm]

-- Subtracting a finite linear combination of LLL functions from an LLL function stays in `H_LLL`.
private lemma isLLL_sub_sum {ψ : ℂ → ℂ} {g : ℕ → ℂ → ℂ} (hψ : IsLLL ψ) (hg : ∀ j, IsLLL (g j))
    (s : Finset ℕ) (b : ℕ → ℂ) :
    IsLLL fun z => ψ z - ∑ j ∈ s, b j * g j z := by
  choose f hf hfg using fun j => (hg j).1
  obtain ⟨⟨f₀, hf₀, hf₀ψ⟩, hL₀⟩ := hψ
  have hdiff : Differentiable ℂ fun z => ∑ j ∈ s, b j * f j z := by
    induction s using Finset.induction_on with
    | empty => simpa using differentiable_const (0 : ℂ)
    | insert a t ha ih =>
      have heq : (fun z => ∑ j ∈ insert a t, b j * f j z) =
          fun z => b a * f a z + ∑ j ∈ t, b j * f j z := by
        ext z; exact Finset.sum_insert ha
      rw [heq]; exact ((hf a).const_mul (b a)).add ih
  have hmem : MemLp (fun z => ∑ j ∈ s, b j * g j z) 2 volume := by
    clear hdiff
    induction s using Finset.induction_on with
    | empty => simpa using (memLp_zero : MemLp (0 : ℂ → ℂ) 2 volume)
    | insert a t ha ih =>
      have heq : (fun z => ∑ j ∈ insert a t, b j * g j z) =
          fun z => b a * g a z + ∑ j ∈ t, b j * g j z := by
        ext z; exact Finset.sum_insert ha
      rw [heq]; exact ((hg a).2.const_mul (b a)).add ih
  refine ⟨⟨fun z => f₀ z - ∑ j ∈ s, b j * f j z, hf₀.sub hdiff, fun z => ?_⟩, hL₀.sub hmem⟩
  dsimp only
  rw [sub_mul, Finset.sum_mul, ← hf₀ψ z]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, ← hfg j z]

-- Conjugate-linearity of `braket` in the first argument for a function minus a finite sum.
private lemma braket_sub_sum_left {ψ χ : ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (hψ : IsLLL ψ) (hχ : IsLLL χ) (hg : ∀ j, IsLLL (g j)) (s : Finset ℕ) (b : ℕ → ℂ) :
    braket (fun z => ψ z - ∑ j ∈ s, b j * g j z) χ =
      braket ψ χ - ∑ j ∈ s, conj (b j) * braket (g j) χ := by
  have h1 : ∀ j ∈ s, Integrable fun z => conj (b j) * (conj (g j z) * χ z) :=
    fun j _ => (integrable_conj_mul_aux (hg j).2 hχ.2).const_mul _
  unfold braket
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s h1, ← integral_sub (integrable_conj_mul_aux hψ.2 hχ.2)
    (integrable_finsetSum s h1)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_sub, map_sum, map_mul, sub_mul, Finset.sum_mul, mul_assoc]

-- Linearity of `braket` in the second argument for a function minus a finite sum.
private lemma braket_sub_sum_right {ψ χ : ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (hψ : IsLLL ψ) (hχ : IsLLL χ) (hg : ∀ j, IsLLL (g j)) (s : Finset ℕ) (b : ℕ → ℂ) :
    braket χ (fun z => ψ z - ∑ j ∈ s, b j * g j z) =
      braket χ ψ - ∑ j ∈ s, b j * braket χ (g j) := by
  have h := congrArg (starRingEnd ℂ) (braket_sub_sum_left hψ hχ hg s b)
  simpa only [map_sub, map_sum, map_mul, starRingEnd_self_apply, braket_conj] using h

-- Squared norm of `ψ` minus its orthogonal projection onto `{g_j : j ∈ s}`.
private lemma braket_sub_sum_self {ψ : ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (hψ : IsLLL ψ) (hg : ∀ j, IsLLL (g j))
    (horth : ∀ i j, braket (g i) (g j) = if i = j then 1 else 0) (s : Finset ℕ) :
    (braket (fun z => ψ z - ∑ j ∈ s, braket (g j) ψ * g j z)
      (fun z => ψ z - ∑ j ∈ s, braket (g j) ψ * g j z)).re =
      (braket ψ ψ).re - ∑ j ∈ s, ‖braket (g j) ψ‖ ^ 2 := by
  let b : ℕ → ℂ := fun j => braket (g j) ψ
  have hre : (∑ j ∈ s, b j * conj (b j)).re = ∑ j ∈ s, ‖b j‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, Complex.add_re, ih,
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  let r : ℂ → ℂ := fun z => ψ z - ∑ j ∈ s, b j * g j z
  have hr : IsLLL r := isLLL_sub_sum hψ hg s b
  have hperp : ∀ j ∈ s, braket (g j) r = 0 := by
    intro j hj
    rw [braket_sub_sum_right hψ (hg j) hg s b]
    have hs : ∑ k ∈ s, b k * braket (g j) (g k) = b j := by
      rw [Finset.sum_eq_single j]
      · rw [horth j j, if_pos rfl, mul_one]
      · intro k _ hkj; rw [horth j k, if_neg (Ne.symm hkj), mul_zero]
      · intro h; exact absurd hj h
    rw [hs, sub_self]
  have hrr : braket r r = braket ψ ψ - ∑ j ∈ s, b j * conj (b j) := by
    rw [braket_sub_sum_left hψ hr hg s b,
      Finset.sum_eq_zero (fun j hj => by rw [hperp j hj, mul_zero]), sub_zero,
      braket_sub_sum_right hψ hψ hg s b]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← braket_conj]
  rw [hrr, Complex.sub_re, hre]

namespace SlotFermions

variable (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)
include hη

/-! ## 4. Orbital modes, residues, and field endomorphism expansion -/

omit hη in
-- The vacuum state is hermitian.
private lemma vac_star_aux (A : 𝔅) : F.vac (star A) = conj (F.vac A) :=
  map_star_of_nonneg F.vac_one F.vac_nonneg A

-- The Fock-Bargmann field modes `c(ϕ_j)` satisfy the canonical anticommutation relations.
private lemma isCAR_orbital_aux : Abstract.IsCAR (fun j : ℕ => F.field η (fockBargmann j)) := by
  refine ⟨fun i j => F.field_anti hη (isLLL_fockBargmann i) (isLLL_fockBargmann j), fun i j => ?_⟩
  rcases F.exists_embedding hη (max i j) with ⟨ρ, hρ, _⟩
  let i' : Sphere.Orbital (max i j) := ⟨i, by omega⟩
  let j' : Sphere.Orbital (max i j) := ⟨j, by omega⟩
  have h := congrArg ρ (annihilate_car_aux i' j')
  rw [map_add, map_mul, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hρ i', hρ j'] at h
  change F.field η (fockBargmann i) * star (F.field η (fockBargmann j)) +
    star (F.field η (fockBargmann j)) * F.field η (fockBargmann i) =
    ρ (if i' = j' then 1 else 0) at h
  rw [h]
  by_cases hij : i = j
  · have h' : i' = j' := Fin.ext hij
    simp [hij, h']
  · have h' : i' ≠ j' := fun he => hij (congrArg Fin.val he)
    simp [hij, h']

omit hη in
-- The coefficient `conj ⟨g_j, z_y⟩` of `C_i(y)` in the orbital basis.
private noncomputable def compCoeff (η : ℝ → ℝ) (g : ℕ → ℂ → ℂ) (y : Slot) (j : ℕ) : ℂ :=
  conj (braket (g j) (atomFn η y))

omit hη in
-- The compressed mode `C_i(y) = ∑'_j conj⟨g_j, z_y⟩ c(ϕ_j)`.
private noncomputable def compMode (η : ℝ → ℝ) (g : ℕ → ℂ → ℂ) (y : Slot) : 𝔅 :=
  ∑' j : ℕ, compCoeff η g y j • F.field η (fockBargmann j)

omit hη in
-- The residue mode `R_y = a_y - c(z_y)`.
private noncomputable def residue (η : ℝ → ℝ) (y : Slot) : 𝔅 :=
  F.a y - F.field η (atomFn η y)

omit hη in
-- The rotated mode `b_i(y) = C_i(y) + R_y`.
private noncomputable def rotMode (η : ℝ → ℝ) (g : ℕ → ℂ → ℂ) (y : Slot) : 𝔅 :=
  F.compMode η g y + F.residue η y

-- The slot mode `a_y` anticommutes with `c(ψ)` and has `{a_y, c(ψ)*} = ⟨z_y, ψ⟩ 1`.
private lemma slot_anticomm_field (y : Slot) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.a y * F.field η ψ + F.field η ψ * F.a y = 0 ∧
      F.a y * star (F.field η ψ) + star (F.field η ψ) * F.a y =
        braket (atomFn η y) ψ • (1 : 𝔅) := by
  have hf := (F.summable_field hη hψ).hasSum
  constructor
  · have h := (hf.mul_left (F.a y)).add (hf.mul_right (F.a y))
    exact h.unique (hasSum_zero.congr_fun fun x => by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, F.anti y x, smul_zero])
  · have hstar : HasSum (fun x : Slot => star (braket ψ (atomFn η x) • F.a x))
        (star (F.field η ψ)) := hf.map (starAddEquiv (R := 𝔅)) continuous_star
    have h := (hstar.mul_left (F.a y)).add (hstar.mul_right (F.a y))
    have hite : HasSum (fun x : Slot => if x = y then braket (atomFn η y) ψ • (1 : 𝔅) else 0)
        (braket (atomFn η y) ψ • (1 : 𝔅)) := hasSum_ite_eq y _
    refine h.unique (hite.congr_fun fun x => ?_)
    rw [star_smul, mul_smul_comm, smul_mul_assoc, ← smul_add, F.car y x,
      ← starRingEnd_apply, braket_conj]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx]

-- The residue `R_y = a_y - c(z_y)` anticommutes with `c(ψ)` and `c(ψ)*` for every `ψ ∈ H_LLL`.
private lemma residue_anticomm_field (y : Slot) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    F.residue η y * F.field η ψ + F.field η ψ * F.residue η y = 0 ∧
      F.residue η y * star (F.field η ψ) + star (F.field η ψ) * F.residue η y = 0 := by
  have ha := F.slot_anticomm_field hη y hψ
  have hz := isLLL_atomFn hη y
  constructor
  · have h1 : F.residue η y * F.field η ψ + F.field η ψ * F.residue η y =
        (F.a y * F.field η ψ + F.field η ψ * F.a y) -
          (F.field η (atomFn η y) * F.field η ψ + F.field η ψ * F.field η (atomFn η y)) := by
      simp only [residue]; noncomm_ring
    rw [h1, ha.1, F.field_anti hη hz hψ, sub_self]
  · have h2 : F.residue η y * star (F.field η ψ) + star (F.field η ψ) * F.residue η y =
        (F.a y * star (F.field η ψ) + star (F.field η ψ) * F.a y) -
          (F.field η (atomFn η y) * star (F.field η ψ) +
            star (F.field η ψ) * F.field η (atomFn η y)) := by
      simp only [residue]; noncomm_ring
    rw [h2, ha.2, F.field_car hη hz hψ, sub_self]

-- The residue `R_y = a_y - c(z_y)` annihilates the vacuum on the right.
private lemma vac_mul_residue (y : Slot) (Z : 𝔅) : F.vac (Z * F.residue η y) = 0 := by
  rw [residue, mul_sub, map_sub, F.vac_annihilate, F.vac_field hη (isLLL_atomFn hη y), sub_self]

-- For a field endomorphism `σ` with system `g`, the modes `c(g_j)` satisfy CAR and `g` is orthonormal.
private lemma fieldHom_isCAR_and_orth [Nontrivial 𝔅] {g : ℕ → ℂ → ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η g σ) :
    Abstract.IsCAR (fun j : ℕ => F.field η (g j)) ∧
      ∀ i j, braket (g i) (g j) = if i = j then 1 else 0 := by
  have horb := F.isCAR_orbital_aux hη
  have hcar : ∀ i j, F.field η (g i) * star (F.field η (g j)) +
      star (F.field η (g j)) * F.field η (g i) = if i = j then 1 else 0 := by
    intro i j
    let ci : F.lllAlgebra η := ⟨F.field η (fockBargmann i), F.field_mem (isLLL_fockBargmann i)⟩
    let cj : F.lllAlgebra η := ⟨F.field η (fockBargmann j), F.field_mem (isLLL_fockBargmann j)⟩
    have hsub : ci * star cj + star cj * ci = if i = j then 1 else 0 :=
      Subtype.ext (by
        have h := horb.car i j
        split_ifs at h ⊢ <;> simpa [ci, cj] using h)
    have hmap := congrArg (fun X : F.lllAlgebra η => (σ X : 𝔅)) hsub
    split_ifs at hmap ⊢ <;> simpa [map_star, hσ.map i ci rfl, hσ.map j cj rfl] using hmap
  refine ⟨⟨fun i j => F.field_anti hη (hσ.lll i) (hσ.lll j), hcar⟩, fun i j => ?_⟩
  have heq : (braket (g i) (g j) - if i = j then (1 : ℂ) else 0) • (1 : 𝔅) = 0 := by
    rw [sub_smul, ← F.field_car hη (hσ.lll i) (hσ.lll j), hcar i j]
    split_ifs <;> simp
  exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right one_ne_zero)

-- The field of `ψ` minus a finite combination of `g_j` equals `c(ψ)` minus the conjugate combination.
private lemma field_sub_sum {ψ : ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (hψ : IsLLL ψ) (hg : ∀ j, IsLLL (g j)) (s : Finset ℕ) (b : ℕ → ℂ) :
    F.field η (fun z => ψ z - ∑ j ∈ s, b j * g j z) =
      F.field η ψ - ∑ j ∈ s, conj (b j) • F.field η (g j) := by
  have h1 := (F.summable_field hη hψ).hasSum
  have h2 := hasSum_sum (s := s) fun j _ =>
    (F.summable_field hη (hg j)).hasSum.const_smul (conj (b j))
  refine HasSum.tsum_eq ((h1.sub h2).congr_fun fun x => ?_)
  rw [braket_sub_sum_left hψ (isLLL_atomFn hη x) hg s b, sub_smul, Finset.sum_smul]
  simp only [mul_smul]

-- Under the Parseval hypothesis for `z_y` in `g`, `c(z_y) = ∑'_j conj⟨g_j, z_y⟩ c(g_j)`.
private lemma hasSum_field_hom [Nontrivial 𝔅] {g : ℕ → ℂ → ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η g σ) {y : Slot}
    (hy : HasSum (fun j => ‖braket (g j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re) :
    HasSum (fun j => compCoeff η g y j • F.field η (g j)) (F.field η (atomFn η y)) := by
  have horth := (F.fieldHom_isCAR_and_orth hη hσ).2
  have hz := isLLL_atomFn hη y
  have hnorm : ∀ s : Finset ℕ,
      ‖(∑ j ∈ s, compCoeff η g y j • F.field η (g j)) - F.field η (atomFn η y)‖ =
        Real.sqrt ((braket (atomFn η y) (atomFn η y)).re -
          ∑ j ∈ s, ‖braket (g j) (atomFn η y)‖ ^ 2) := by
    intro s
    have hsq : ‖(∑ j ∈ s, compCoeff η g y j • F.field η (g j)) - F.field η (atomFn η y)‖ ^ 2 =
        (braket (atomFn η y) (atomFn η y)).re - ∑ j ∈ s, ‖braket (g j) (atomFn η y)‖ ^ 2 := by
      rw [norm_sub_rev]
      simp only [compCoeff]
      rw [← F.field_sub_sum hη hz hσ.lll s (fun j => braket (g j) (atomFn η y)),
        F.norm_field hη (isLLL_sub_sum hz hσ.lll s _),
        braket_sub_sum_self hz hσ.lll horth s]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsub := (tendsto_const_nhds :
      Tendsto (fun _ : Finset ℕ => (braket (atomFn η y) (atomFn η y)).re) _ (𝓝 _)).sub hy
  rw [sub_self] at hsub
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsub
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun s => (hnorm s).symm)

omit hη in
-- The squared norms of `compCoeff η g y` are summable under the Parseval hypothesis.
private lemma summable_compCoeff_sq {g : ℕ → ℂ → ℂ} {y : Slot}
    (hy : HasSum (fun j => ‖braket (g j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re) :
    Summable fun j => ‖compCoeff η g y j‖ ^ 2 := by
  have heq : (fun j => ‖compCoeff η g y j‖ ^ 2) = (fun j => ‖braket (g j) (atomFn η y)‖ ^ 2) := by
    ext j; simp [compCoeff]
  rw [heq]
  exact hy.summable

-- The compressed mode `C_i(y)` belongs to `A_LLL`.
private lemma compMode_mem_lll [Nontrivial 𝔅] {g : ℕ → ℂ → ℂ} {y : Slot}
    (hy : HasSum (fun j => ‖braket (g j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re) :
    F.compMode η g y ∈ F.lllAlgebra η := by
  have hs := (F.isCAR_orbital_aux hη).summable_smear (summable_compCoeff_sq hy)
  refine (F.isClosed_lllAlgebra η).mem_of_tendsto hs.hasSum (Eventually.of_forall fun s => ?_)
  exact sum_mem fun j _ =>
    (F.lllAlgebra η).smul_mem (F.field_mem (isLLL_fockBargmann j)) (compCoeff η g y j)

-- Subtracting the partial sum over `s` from `compMode` leaves the tail smeared mode.
private lemma tail_smear_eq [Nontrivial 𝔅] {g : ℕ → ℂ → ℂ} {y : Slot}
    (hy : HasSum (fun j => ‖braket (g j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re) (s : Finset ℕ) :
    F.compMode η g y - ∑ j ∈ s, compCoeff η g y j • F.field η (fockBargmann j) =
      ∑' j, (if j ∈ s then (0 : ℂ) else compCoeff η g y j) • F.field η (fockBargmann j) := by
  have horb := F.isCAR_orbital_aux hη
  have hu : Summable fun j => ‖if j ∈ s then (0 : ℂ) else compCoeff η g y j‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _)
      (fun j => by by_cases hj : j ∈ s <;> simp [hj]) (summable_compCoeff_sq hy)
  have hfin : Summable fun j =>
      (if j ∈ s then compCoeff η g y j else 0) • F.field η (fockBargmann j) :=
    summable_of_ne_finset_zero (s := s) fun j hj => by simp [hj]
  have hts : ∑ j ∈ s, compCoeff η g y j • F.field η (fockBargmann j) =
      ∑' j, (if j ∈ s then compCoeff η g y j else 0) • F.field η (fockBargmann j) := by
    rw [tsum_eq_sum (s := s) fun j hj => by simp [hj]]
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  have hsum : (∑' j, (if j ∈ s then (0 : ℂ) else compCoeff η g y j) • F.field η (fockBargmann j)) +
      ∑ j ∈ s, compCoeff η g y j • F.field η (fockBargmann j) = F.compMode η g y := by
    rw [hts, ← (horb.summable_smear hu).tsum_add hfin]
    exact tsum_congr fun j => by by_cases hj : j ∈ s <;> simp [hj]
  rw [← hsum, add_sub_cancel_right]

-- Applying `σ` to the tail of `compMode` preserves its norm via the CAR norm identity.
private lemma norm_map_tail_eq [Nontrivial 𝔅] {g : ℕ → ℂ → ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η g σ) {y : Slot}
    (hy : HasSum (fun j => ‖braket (g j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re) (s : Finset ℕ) :
    ‖(σ ⟨F.compMode η g y, F.compMode_mem_lll hη hy⟩ : 𝔅) -
        ∑ j ∈ s, compCoeff η g y j • F.field η (g j)‖ =
      ‖F.compMode η g y - ∑ j ∈ s, compCoeff η g y j • F.field η (fockBargmann j)‖ := by
  have horb := F.isCAR_orbital_aux hη
  let u : ℕ → ℂ := fun j => if j ∈ s then 0 else compCoeff η g y j
  have hu : Summable fun j => ‖u j‖ ^ 2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun j => by by_cases hj : j ∈ s <;> simp [u, hj]) (summable_compCoeff_sq hy)
  let cOrb : ℕ → F.lllAlgebra η := fun j =>
    ⟨F.field η (fockBargmann j), F.field_mem (isLLL_fockBargmann j)⟩
  let D : F.lllAlgebra η :=
    ⟨F.compMode η g y, F.compMode_mem_lll hη hy⟩ - ∑ j ∈ s, compCoeff η g y j • cOrb j
  have hD0 : (D : 𝔅) = F.compMode η g y - ∑ j ∈ s, compCoeff η g y j • F.field η (fockBargmann j) := by
    simp [D, cOrb]
  have hD_val : (D : 𝔅) = ∑' j, u j • F.field η (fockBargmann j) := hD0.trans (F.tail_smear_eq hη hy s)
  have hD_sq : D * D = 0 := Subtype.ext <| by
    have h2 : (2 : ℂ) • ((D : 𝔅) * (D : 𝔅)) = 0 := by rw [two_smul, hD_val]; exact horb.smear_anti hu hu
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hD_car : D * star D + star D * D = ((∑' j, ‖u j‖ ^ 2 : ℝ) : ℂ) • (1 : F.lllAlgebra η) :=
    Subtype.ext <| by
      have h : (D : 𝔅) * star (D : 𝔅) + star (D : 𝔅) * (D : 𝔅) =
          ((∑' j, ‖u j‖ ^ 2 : ℝ) : ℂ) • (1 : 𝔅) := by
        rw [hD_val, horb.smear_car hu hu, tsum_mul_conj_eq_ofReal hu]
      simpa using h
  have hσD_val : (σ D : 𝔅) = (σ ⟨F.compMode η g y, F.compMode_mem_lll hη hy⟩ : 𝔅) -
      ∑ j ∈ s, compCoeff η g y j • F.field η (g j) := by
    have hsum : (σ (∑ j ∈ s, compCoeff η g y j • cOrb j) : 𝔅) =
        ∑ j ∈ s, compCoeff η g y j • F.field η (g j) := by
      simp only [map_sum, map_smul, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hσ.map j (cOrb j) rfl]
    rw [← hsum]; simp [D]
  have hσD_car : (σ D : 𝔅) * star (σ D : 𝔅) + star (σ D : 𝔅) * (σ D : 𝔅) =
      ((∑' j, ‖u j‖ ^ 2 : ℝ) : ℂ) • (1 : 𝔅) := by
    have h := congrArg (fun X : F.lllAlgebra η => (σ X : 𝔅)) hD_car
    rw [map_add, map_mul, map_mul, map_star, map_smul σ, map_one] at h
    simpa using h
  have hn1 : ‖(σ D : 𝔅)‖ ^ 2 = ∑' j, ‖u j‖ ^ 2 :=
    (Abstract.IsCAR.norm_sq_of_car (tsum_nonneg fun _ => sq_nonneg _)
      (by simpa using congrArg (fun X : F.lllAlgebra η => (σ X : 𝔅)) hD_sq) hσD_car).resolve_right
      one_ne_zero
  have hn2 : ‖(D : 𝔅)‖ ^ 2 = ∑' j, ‖u j‖ ^ 2 := by rw [hD_val]; exact horb.norm_smear hu
  rw [← hσD_val, ← hD0, ← Real.sqrt_sq (norm_nonneg (σ D : 𝔅)),
    ← Real.sqrt_sq (norm_nonneg (D : 𝔅)), hn1, hn2]

-- Applying `σ` to the compressed mode `C_i(y)` recovers `c(z_y)`.
private lemma fieldHom_compMode [Nontrivial 𝔅] {g : ℕ → ℂ → ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η g σ) {y : Slot}
    (hy : HasSum (fun j => ‖braket (g j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re) :
    (σ ⟨F.compMode η g y, F.compMode_mem_lll hη hy⟩ : 𝔅) = F.field η (atomFn η y) := by
  have hs := (F.isCAR_orbital_aux hη).summable_smear (summable_compCoeff_sq hy)
  have ht0 := tendsto_iff_norm_sub_tendsto_zero.mp hs.hasSum
  have heq : ∀ s : Finset ℕ,
      ‖(∑ j ∈ s, compCoeff η g y j • F.field η (g j)) -
          (σ ⟨F.compMode η g y, F.compMode_mem_lll hη hy⟩ : 𝔅)‖ =
        ‖(∑ j ∈ s, compCoeff η g y j • F.field η (fockBargmann j)) - F.compMode η g y‖ :=
    fun s => by rw [norm_sub_rev, F.norm_map_tail_eq hη hσ hy s, norm_sub_rev]
  have hsum : HasSum (fun j => compCoeff η g y j • F.field η (g j))
      (σ ⟨F.compMode η g y, F.compMode_mem_lll hη hy⟩ : 𝔅) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (ht0.congr fun s => (heq s).symm)
  exact hsum.unique (F.hasSum_field_hom hη hσ hy)

-- The residue `R_y` anticommutes with any norm-convergent linear combination of `c(ϕ_j)` and its adjoint.
private lemma residue_anticomm_smear (y : Slot) {u : ℕ → ℂ}
    (hu : Summable fun j : ℕ => u j • F.field η (fockBargmann j)) :
    (F.residue η y * (∑' j, u j • F.field η (fockBargmann j)) +
      (∑' j, u j • F.field η (fockBargmann j)) * F.residue η y = 0) ∧
    (F.residue η y * star (∑' j, u j • F.field η (fockBargmann j)) +
      star (∑' j, u j • F.field η (fockBargmann j)) * F.residue η y = 0) := by
  constructor
  · have h := (hu.hasSum.mul_left (F.residue η y)).add (hu.hasSum.mul_right (F.residue η y))
    exact h.unique (hasSum_zero.congr_fun fun j => by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add,
        (F.residue_anticomm_field hη y (isLLL_fockBargmann j)).1, smul_zero])
  · have hs : HasSum (fun j => star (u j • F.field η (fockBargmann j)))
        (star (∑' j, u j • F.field η (fockBargmann j))) :=
      hu.hasSum.map (starAddEquiv (R := 𝔅)) continuous_star
    have h := (hs.mul_left (F.residue η y)).add (hs.mul_right (F.residue η y))
    exact h.unique (hasSum_zero.congr_fun fun j => by
      rw [star_smul, mul_smul_comm, smul_mul_assoc, ← smul_add,
        (F.residue_anticomm_field hη y (isLLL_fockBargmann j)).2, smul_zero])

-- The submonoid of words in `c(ϕ_j)` and `c(ϕ_j)*` is closed under `star`.
private lemma star_mem_orbitalWords {x : 𝔅}
    (hx : x ∈ Submonoid.closure
      ({A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} ∪
        star {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)})) :
    star x ∈ Submonoid.closure
      ({A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} ∪
        star {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)}) := by
  let G : Set 𝔅 := {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)}
  let W : Submonoid 𝔅 := Submonoid.closure (G ∪ star G)
  let Wstar : Submonoid 𝔅 :=
    { carrier := {a | star a ∈ W}
      one_mem' := by change star (1 : 𝔅) ∈ W; rw [star_one]; exact W.one_mem
      mul_mem' := fun {a b} ha hb => by
        change star (a * b) ∈ W; rw [star_mul]; exact W.mul_mem hb ha }
  have hle : W ≤ Wstar := Submonoid.closure_le.mpr fun a ha => by
    rcases ha with ha | ha
    · exact Submonoid.subset_closure (Or.inr (Set.mem_star.mpr (by rwa [star_star])))
    · exact Submonoid.subset_closure (Or.inl (Set.mem_star.mp ha))
  exact hle hx

-- The orbital polynomials lie in the span of products of `c(ϕ_j)` and `c(ϕ_j)*`.
private lemma orbitalAlgebra_le_span_words :
    (F.orbitalAlgebra η : Set 𝔅) ⊆
      Submodule.span ℂ (Submonoid.closure
        ({A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} ∪
          star {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)}) : Set 𝔅) := by
  let G : Set 𝔅 := {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)}
  let W : Submonoid 𝔅 := Submonoid.closure (G ∪ star G)
  let S : Submodule ℂ 𝔅 := Submodule.span ℂ (W : Set 𝔅)
  let Sstar : Submodule ℂ 𝔅 :=
    { carrier := {x | star x ∈ S}
      add_mem' := fun {x y} hx hy => by
        change star (x + y) ∈ S; rw [star_add]; exact S.add_mem hx hy
      zero_mem' := by change star (0 : 𝔅) ∈ S; rw [star_zero]; exact S.zero_mem
      smul_mem' := fun c {x} hx => by
        change star (c • x) ∈ S; rw [star_smul]; exact S.smul_mem (star c) hx }
  have hstarS : S ≤ Sstar :=
    Submodule.span_le.mpr fun x hx => Submodule.subset_span (F.star_mem_orbitalWords hη hx)
  let Smul : Submodule ℂ 𝔅 :=
    { carrier := {a | ∀ y ∈ S, a * y ∈ S}
      add_mem' := fun {a b} ha hb y hy => by
        change (a + b) * y ∈ S; rw [add_mul]; exact S.add_mem (ha y hy) (hb y hy)
      zero_mem' := fun y _ => by change (0 : 𝔅) * y ∈ S; rw [zero_mul]; exact S.zero_mem
      smul_mem' := fun c {a} ha y hy => by
        change (c • a) * y ∈ S; rw [smul_mul_assoc]; exact S.smul_mem c (ha y hy) }
  have hmulS : S ≤ Smul := Submodule.span_le.mpr fun a ha => by
    have hle : S ≤ S.comap (LinearMap.mulLeft ℂ a) :=
      Submodule.span_le.mpr fun b hb => Submodule.subset_span (W.mul_mem ha hb)
    exact fun y hy => hle hy
  let A_span : StarSubalgebra ℂ 𝔅 :=
    { carrier := S
      mul_mem' := fun {a b} ha hb => hmulS ha b hb
      add_mem' := fun {a b} ha hb => S.add_mem ha hb
      algebraMap_mem' := fun c => by
        change algebraMap ℂ 𝔅 c ∈ S
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem c (Submodule.subset_span W.one_mem)
      star_mem' := fun {a} ha => hstarS ha }
  have hadj : F.orbitalAlgebra η ≤ A_span :=
    StarAlgebra.adjoin_le fun y hy => Submodule.subset_span (Submonoid.subset_closure (Or.inl hy))
  exact fun x hx => hadj hx

-- Moving `R_y` past a word in `c(ϕ_j)` and `c(ϕ_j)*` multiplies by a scalar `±1`.
private lemma residue_comm_word (y : Slot) {x : 𝔅}
    (hx : x ∈ Submonoid.closure
      ({A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} ∪
        star {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)})) :
    ∃ s : ℂ, F.residue η y * x = s • (x * F.residue η y) := by
  let R := F.residue η y
  let Mcomm : Submonoid 𝔅 :=
    { carrier := {x | ∃ s : ℂ, R * x = s • (x * R)}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro a b ⟨s₁, h1⟩ ⟨s₂, h2⟩
        refine ⟨s₁ * s₂, ?_⟩
        calc R * (a * b) = (R * a) * b := (mul_assoc _ _ _).symm
          _ = (s₁ • (a * R)) * b := by rw [h1]
          _ = s₁ • (a * (R * b)) := by simp only [smul_mul_assoc, mul_assoc]
          _ = s₁ • (a * (s₂ • (b * R))) := by rw [h2]
          _ = (s₁ * s₂) • (a * b * R) := by simp only [mul_smul_comm, smul_smul, mul_assoc] }
  have hle : Submonoid.closure
      ({A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} ∪
        star {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)}) ≤ Mcomm :=
    Submonoid.closure_le.mpr fun a ha => by
      refine ⟨-1, ?_⟩
      rw [neg_one_smul]
      rcases ha with ⟨j, rfl⟩ | ha
      · exact eq_neg_of_add_eq_zero_left (F.residue_anticomm_field hη y (isLLL_fockBargmann j)).1
      · rcases Set.mem_star.mp ha with ⟨j, hj⟩
        have ha' : a = star (F.field η (fockBargmann j)) := by rw [← star_star a, hj]
        rw [ha']
        exact eq_neg_of_add_eq_zero_left (F.residue_anticomm_field hη y (isLLL_fockBargmann j)).2
  exact hle hx

-- The residue `R_y` kills the vacuum even when followed by any element of `A_LLL`.
private lemma vac_mul_residue_mul_lll (y : Slot) (Z : 𝔅) (X : F.lllAlgebra η) :
    F.vac (Z * F.residue η y * (X : 𝔅)) = 0 := by
  let R := F.residue η y
  let W : Submonoid 𝔅 := Submonoid.closure
    ({A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)} ∪
      star {A : 𝔅 | ∃ j : ℕ, A = F.field η (fockBargmann j)})
  let Ksub : Submodule ℂ 𝔅 :=
    { carrier := {x | F.vac (Z * R * x) = 0}
      add_mem' := fun {a b} ha hb => by
        change F.vac (Z * R * (a + b)) = 0; rw [mul_add, map_add, ha, hb, add_zero]
      zero_mem' := by change F.vac (Z * R * 0) = 0; simp
      smul_mem' := fun c {a} ha => by
        change F.vac (Z * R * (c • a)) = 0; rw [mul_smul_comm, map_smul, ha, smul_zero] }
  have hkill_span : Submodule.span ℂ (W : Set 𝔅) ≤ Ksub :=
    Submodule.span_le.mpr fun x hx => by
      rcases F.residue_comm_word hη y hx with ⟨s, hs⟩
      change F.vac (Z * R * x) = 0
      rw [mul_assoc, hs, mul_smul_comm, map_smul, ← mul_assoc,
        F.vac_mul_residue hη y (Z * x), smul_zero]
  have hcl : IsClosed {U : F.lllAlgebra η | F.vac (Z * R * (U : 𝔅)) = 0} :=
    isClosed_eq (F.vac.continuous.comp (continuous_const.mul continuous_subtype_val)) continuous_const
  have hsub : {U : F.lllAlgebra η | (U : 𝔅) ∈ F.orbitalAlgebra η} ⊆
      {U : F.lllAlgebra η | F.vac (Z * R * (U : 𝔅)) = 0} :=
    fun U hU => hkill_span (F.orbitalAlgebra_le_span_words hη hU)
  have huniv : Set.univ ⊆ {U : F.lllAlgebra η | F.vac (Z * R * (U : 𝔅)) = 0} := by
    rw [← (F.dense_orbitalAlgebra hη).closure_eq]
    exact closure_minimal hsub hcl
  exact huniv (Set.mem_univ X)

/-! ## 5. Vacuum matrix elements of normal-ordered words -/

omit hη in
-- Product of `C k` along a list of orbitals.
private def cProd {q : ℕ} (C : Sphere.Orbital q → F.lllAlgebra η) :
    List (Sphere.Orbital q) → F.lllAlgebra η
  | [] => 1
  | k :: L => C k * cProd C L

omit hη in
-- Reversed product of `C k` along a list of orbitals.
private def cRevProd {q : ℕ} (C : Sphere.Orbital q → F.lllAlgebra η) :
    List (Sphere.Orbital q) → F.lllAlgebra η
  | [] => 1
  | k :: L => cRevProd C L * C k

omit hη in
-- Moving an annihilation word `aword q L` into `σ Y` inside the vacuum functional.
private lemma vac_aword {q : ℕ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} {C : Sphere.Orbital q → F.lllAlgebra η}
    (hmove : ∀ k (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * ρ (Sphere.annihilate q k) * (σ Y : 𝔅)) = F.vac (Z * (σ (C k * Y) : 𝔅)))
    (L : List (Sphere.Orbital q)) :
    ∀ (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * ρ (aword q L) * (σ Y : 𝔅)) = F.vac (Z * (σ (F.cProd C L * Y) : 𝔅)) := by
  induction L with
  | nil => intro Z Y; simp [aword, cProd]
  | cons k L ih =>
    intro Z Y
    rw [aword_cons, map_mul ρ, ← mul_assoc Z, ih (Z * ρ (Sphere.annihilate q k)) Y,
      hmove k Z (F.cProd C L * Y), cProd, mul_assoc (C k)]

omit hη in
-- Moving a single creation operator `c_k*` onto `star (σ X)` inside the vacuum functional.
private lemma vac_cre_left {q : ℕ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} {C : Sphere.Orbital q → F.lllAlgebra η}
    (hmove : ∀ k (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * ρ (Sphere.annihilate q k) * (σ Y : 𝔅)) = F.vac (Z * (σ (C k * Y) : 𝔅)))
    (k : Sphere.Orbital q) (X : F.lllAlgebra η) (Z : 𝔅) :
    F.vac (star (σ X : 𝔅) * ρ (Sphere.annihilate q k)ᴴ * Z) =
      F.vac (star (σ (C k * X) : 𝔅) * Z) := by
  have h := congrArg (starRingEnd ℂ) (hmove k (star Z) X)
  rw [← F.vac_star_aux, ← F.vac_star_aux] at h
  have hL : star (star Z * ρ (Sphere.annihilate q k) * (σ X : 𝔅)) =
      star (σ X : 𝔅) * ρ (Sphere.annihilate q k)ᴴ * Z := by
    change star (star Z * ρ (Sphere.annihilate q k) * (σ X : 𝔅)) =
      star (σ X : 𝔅) * ρ (star (Sphere.annihilate q k)) * Z
    rw [map_star, star_mul, star_mul, star_star, ← mul_assoc]
  have hR : star (star Z * (σ (C k * X) : 𝔅)) = star (σ (C k * X) : 𝔅) * Z := by
    rw [star_mul, star_star]
  rwa [hL, hR] at h

omit hη in
-- Moving a creation word `cword q L` onto `star (σ X)` inside the vacuum functional.
private lemma vac_cword {q : ℕ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} {C : Sphere.Orbital q → F.lllAlgebra η}
    (hmove : ∀ k (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * ρ (Sphere.annihilate q k) * (σ Y : 𝔅)) = F.vac (Z * (σ (C k * Y) : 𝔅)))
    (L : List (Sphere.Orbital q)) :
    ∀ (X : F.lllAlgebra η) (Z : 𝔅),
      F.vac (star (σ X : 𝔅) * ρ (cword q L) * Z) =
        F.vac (star (σ (F.cRevProd C L * X) : 𝔅) * Z) := by
  induction L with
  | nil => intro X Z; simp [cword, cRevProd]
  | cons k L ih =>
    intro X Z
    rw [cword_cons, map_mul ρ, ← mul_assoc (star (σ X : 𝔅)) (ρ (Sphere.annihilate q k)ᴴ),
      mul_assoc (star (σ X : 𝔅) * ρ (Sphere.annihilate q k)ᴴ),
      F.vac_cre_left hmove k X (ρ (cword q L) * Z), ← mul_assoc, ih (C k * X) Z,
      cRevProd, mul_assoc (F.cRevProd C L)]

omit hη in
-- Vacuum matrix elements of a normal-ordered word match between `ρ_b` and `ρ_a` intertwined with `σ`.
private lemma vac_fockOp_word_eq {q : ℕ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ_vac : ∀ W : F.lllAlgebra η, F.vac (σ W : 𝔅) = F.vac (W : 𝔅))
    {ρa ρb : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} {C : Sphere.Orbital q → F.lllAlgebra η}
    (ha : ∀ k (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * ρa (Sphere.annihilate q k) * (σ Y : 𝔅)) = F.vac (Z * (σ (C k * Y) : 𝔅)))
    (hb : ∀ k (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * ρb (Sphere.annihilate q k) * (Y : 𝔅)) =
        F.vac (Z * ((C k * Y : F.lllAlgebra η) : 𝔅)))
    (L₁ L₂ : List (Sphere.Orbital q)) (X Y : F.lllAlgebra η) :
    F.vac (star (X : 𝔅) * ρb (cword q L₁ * aword q L₂) * (Y : 𝔅)) =
      F.vac (star (σ X : 𝔅) * ρa (cword q L₁ * aword q L₂) * (σ Y : 𝔅)) := by
  have hb' : ∀ k (Z : 𝔅) (W : F.lllAlgebra η),
      F.vac (Z * ρb (Sphere.annihilate q k) * ((StarAlgHom.id ℂ (F.lllAlgebra η)) W : 𝔅)) =
        F.vac (Z * ((StarAlgHom.id ℂ (F.lllAlgebra η)) (C k * W) : 𝔅)) := hb
  have hL : F.vac (star (X : 𝔅) * ρb (cword q L₁ * aword q L₂) * (Y : 𝔅)) =
      F.vac (star ((F.cRevProd C L₁ * X : F.lllAlgebra η) : 𝔅) *
        ((F.cProd C L₂ * Y : F.lllAlgebra η) : 𝔅)) := by
    have h1 : F.vac (star (X : 𝔅) * ρb (cword q L₁) * ρb (aword q L₂) * (Y : 𝔅)) =
        F.vac (star (X : 𝔅) * ρb (cword q L₁) * ((F.cProd C L₂ * Y : F.lllAlgebra η) : 𝔅)) :=
      F.vac_aword hb' L₂ (star (X : 𝔅) * ρb (cword q L₁)) Y
    have h2 : F.vac (star (X : 𝔅) * ρb (cword q L₁) *
          ((F.cProd C L₂ * Y : F.lllAlgebra η) : 𝔅)) =
        F.vac (star ((F.cRevProd C L₁ * X : F.lllAlgebra η) : 𝔅) *
          ((F.cProd C L₂ * Y : F.lllAlgebra η) : 𝔅)) :=
      F.vac_cword hb' L₁ X ((F.cProd C L₂ * Y : F.lllAlgebra η) : 𝔅)
    rw [map_mul ρb, ← mul_assoc (star (X : 𝔅)), h1, h2]
  have hR : F.vac (star (σ X : 𝔅) * ρa (cword q L₁ * aword q L₂) * (σ Y : 𝔅)) =
      F.vac (star ((F.cRevProd C L₁ * X : F.lllAlgebra η) : 𝔅) *
        ((F.cProd C L₂ * Y : F.lllAlgebra η) : 𝔅)) := by
    rw [map_mul ρa, ← mul_assoc (star (σ X : 𝔅)),
      F.vac_aword ha L₂ (star (σ X : 𝔅) * ρa (cword q L₁)) Y,
      F.vac_cword ha L₁ X (σ (F.cProd C L₂ * Y) : 𝔅)]
    have hm : star (σ (F.cRevProd C L₁ * X) : 𝔅) * (σ (F.cProd C L₂ * Y) : 𝔅) =
        (σ (star (F.cRevProd C L₁ * X) * (F.cProd C L₂ * Y)) : 𝔅) := by
      simp [map_mul, map_star]
    rw [hm, hσ_vac]; simp
  rw [hL, hR]

omit hη in
-- Vacuum matrix elements of `ρ_b(M)` match those of `ρ_a(M)` intertwined with `σ`.
private lemma vac_fockOp_eq {q : ℕ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (hσ_vac : ∀ W : F.lllAlgebra η, F.vac (σ W : 𝔅) = F.vac (W : 𝔅))
    {ρa ρb : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅} {C : Sphere.Orbital q → F.lllAlgebra η}
    (ha : ∀ k (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * ρa (Sphere.annihilate q k) * (σ Y : 𝔅)) = F.vac (Z * (σ (C k * Y) : 𝔅)))
    (hb : ∀ k (Z : 𝔅) (Y : F.lllAlgebra η),
      F.vac (Z * ρb (Sphere.annihilate q k) * (Y : 𝔅)) =
        F.vac (Z * ((C k * Y : F.lllAlgebra η) : 𝔅)))
    (M : Sphere.FockOp q) (X Y : F.lllAlgebra η) :
    F.vac (star (X : 𝔅) * ρb M * (Y : 𝔅)) = F.vac (star (σ X : 𝔅) * ρa M * (σ Y : 𝔅)) := by
  let EqSub : Submodule ℂ (Sphere.FockOp q) :=
    { carrier := {N | F.vac (star (X : 𝔅) * ρb N * (Y : 𝔅)) =
        F.vac (star (σ X : 𝔅) * ρa N * (σ Y : 𝔅))}
      add_mem' := fun {A B} hA hB => by
        change F.vac (star (X : 𝔅) * ρb A * (Y : 𝔅)) =
          F.vac (star (σ X : 𝔅) * ρa A * (σ Y : 𝔅)) at hA
        change F.vac (star (X : 𝔅) * ρb B * (Y : 𝔅)) =
          F.vac (star (σ X : 𝔅) * ρa B * (σ Y : 𝔅)) at hB
        change F.vac (star (X : 𝔅) * ρb (A + B) * (Y : 𝔅)) =
          F.vac (star (σ X : 𝔅) * ρa (A + B) * (σ Y : 𝔅))
        simp only [map_add, mul_add, add_mul, hA, hB]
      zero_mem' := by
        change F.vac (star (X : 𝔅) * ρb 0 * (Y : 𝔅)) =
          F.vac (star (σ X : 𝔅) * ρa 0 * (σ Y : 𝔅))
        simp
      smul_mem' := fun c {A} hA => by
        change F.vac (star (X : 𝔅) * ρb A * (Y : 𝔅)) =
          F.vac (star (σ X : 𝔅) * ρa A * (σ Y : 𝔅)) at hA
        change F.vac (star (X : 𝔅) * ρb (c • A) * (Y : 𝔅)) =
          F.vac (star (σ X : 𝔅) * ρa (c • A) * (σ Y : 𝔅))
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, hA] }
  have hle : normalSpan q ≤ EqSub := by
    rw [normalSpan, Submodule.span_le]
    rintro _ ⟨L₁, L₂, rfl⟩
    exact F.vac_fockOp_word_eq hσ_vac ha hb L₁ L₂ X Y
  exact hle (mem_normalSpan M)

/-! ## 6. Joint CAR for auxiliary modes and rotated modes, and norm of `b₁(y) - b₂(y)` -/

-- The rotated modes `b_i(y_k)` anticommute pairwise.
private lemma rotMode_anti [Nontrivial 𝔅] {q : ℕ} {g : ℕ → ℂ → ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (_hσ : F.IsFieldHom η g σ)
    {y : Fin (q + 1) → Slot}
    (hyB : ∀ k, HasSum (fun j => ‖braket (g j) (atomFn η (y k))‖ ^ 2)
      (braket (atomFn η (y k)) (atomFn η (y k))).re) (k l : Fin (q + 1)) :
    F.rotMode η g (y k) * F.rotMode η g (y l) + F.rotMode η g (y l) * F.rotMode η g (y k) = 0 := by
  have horb := F.isCAR_orbital_aux hη
  have hCk := summable_compCoeff_sq (hyB k)
  have hCl := summable_compCoeff_sq (hyB l)
  have h1 := anticomm_add_eq
    ((add_comm _ _).trans (F.residue_anticomm_smear hη (y l) (horb.summable_smear hCk)).1)
    (F.residue_anticomm_smear hη (y k) (horb.summable_smear hCl)).1
  have h2 := anticomm_add_eq
    ((add_comm _ _).trans (F.residue_anticomm_field hη (y l) (isLLL_atomFn hη (y k))).1)
    (F.residue_anticomm_field hη (y k) (isLLL_atomFn hη (y l))).1
  have ha : F.field η (atomFn η (y k)) + F.residue η (y k) = F.a (y k) := by unfold residue; abel
  have hal : F.field η (atomFn η (y l)) + F.residue η (y l) = F.a (y l) := by unfold residue; abel
  simp only [ha, hal, F.anti] at h2
  have hcc : F.field η (atomFn η (y k)) * F.field η (atomFn η (y l)) +
      F.field η (atomFn η (y l)) * F.field η (atomFn η (y k)) = 0 :=
    F.field_anti hη (isLLL_atomFn hη (y k)) (isLLL_atomFn hη (y l))
  simp only [rotMode, compMode]
  rw [h1, horb.smear_anti hCk hCl, zero_add]
  rw [hcc, zero_add] at h2
  exact h2.symm

-- The rotated modes `b_i(y_k)` satisfy `{b_i(y_k), b_i(y_l)*} = δ_{kl}`.
private lemma rotMode_car [Nontrivial 𝔅] {q : ℕ} {g : ℕ → ℂ → ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η g σ)
    {y : Fin (q + 1) → Slot} (hy_inj : Function.Injective y)
    (hyB : ∀ k, HasSum (fun j => ‖braket (g j) (atomFn η (y k))‖ ^ 2)
      (braket (atomFn η (y k)) (atomFn η (y k))).re) (k l : Fin (q + 1)) :
    F.rotMode η g (y k) * star (F.rotMode η g (y l)) +
      star (F.rotMode η g (y l)) * F.rotMode η g (y k) = if k = l then 1 else 0 := by
  have horb := F.isCAR_orbital_aux hη
  have hgCAR := (F.fieldHom_isCAR_and_orth hη hσ).1
  have hCk := summable_compCoeff_sq (hyB k)
  have hCl := summable_compCoeff_sq (hyB l)
  have h1 := anticomm_add_eq
    (anticomm_star_of_anticomm (F.residue_anticomm_smear hη (y l) (horb.summable_smear hCk)).2)
    (F.residue_anticomm_smear hη (y k) (horb.summable_smear hCl)).2
  have h2 := anticomm_add_eq
    (anticomm_star_of_anticomm (F.residue_anticomm_field hη (y l) (isLLL_atomFn hη (y k))).2)
    (F.residue_anticomm_field hη (y k) (isLLL_atomFn hη (y l))).2
  have ha : F.field η (atomFn η (y k)) + F.residue η (y k) = F.a (y k) := by unfold residue; abel
  have hal : star (F.field η (atomFn η (y l))) + star (F.residue η (y l)) = star (F.a (y l)) := by
    rw [← star_add]; congr 1; unfold residue; abel
  simp only [ha, hal, F.car] at h2
  have hcc : F.field η (atomFn η (y k)) * star (F.field η (atomFn η (y l))) +
      star (F.field η (atomFn η (y l))) * F.field η (atomFn η (y k)) =
        (∑' j, compCoeff η g (y k) j * conj (compCoeff η g (y l) j)) • (1 : 𝔅) := by
    have hfk := (F.hasSum_field_hom hη hσ (hyB k)).tsum_eq
    have hfl := (F.hasSum_field_hom hη hσ (hyB l)).tsum_eq
    simpa only [hfk, hfl] using hgCAR.smear_car hCk hCl
  have hkl : (if y k = y l then (1 : 𝔅) else 0) = if k = l then 1 else 0 := by
    simp [hy_inj.eq_iff]
  simp only [rotMode, compMode, star_add]
  rw [h1, horb.smear_car hCk hCl, ← hcc, ← h2, hkl]

-- The rotated modes `b_i(y_k)` satisfy the canonical anticommutation relations.
private lemma isCAR_rotMode [Nontrivial 𝔅] {q : ℕ} {g : ℕ → ℂ → ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η g σ)
    {y : Fin (q + 1) → Slot} (hy_inj : Function.Injective y)
    (hyB : ∀ k, HasSum (fun j => ‖braket (g j) (atomFn η (y k))‖ ^ 2)
      (braket (atomFn η (y k)) (atomFn η (y k))).re) :
    Abstract.IsCAR (fun k => F.rotMode η g (y k)) :=
  ⟨F.rotMode_anti hη hσ hyB, F.rotMode_car hη hσ hy_inj hyB⟩

-- Cross anticommutators between an auxiliary mode and a rotated mode vanish.
private lemma aux_rot_cross [Nontrivial 𝔅] {q : ℕ} {g : ℕ → ℂ → ℂ} {y : Slot}
    (hyB : HasSum (fun j => ‖braket (g j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re)
    {u : Fin (3 * (q + 1)) → ℂ} (hu_perp : ∑ j, u j * conj (compCoeff η g y j.val) = 0) :
    let a' : 𝔅 := ∑ j : Fin (3 * (q + 1)), u j • F.field η (fockBargmann j.val)
    a' * F.rotMode η g y + F.rotMode η g y * a' = 0 ∧
      a' * star (F.rotMode η g y) + star (F.rotMode η g y) * a' = 0 := by
  have horb := F.isCAR_orbital_aux hη
  let a' : 𝔅 := ∑ j : Fin (3 * (q + 1)), u j • F.field η (fockBargmann j.val)
  have ha' : a' = ∑' j : ℕ, padVec (3 * (q + 1)) u j • F.field η (fockBargmann j) :=
    (tsum_padVec_smul (3 * (q + 1)) u (fun j => F.field η (fockBargmann j))).symm
  constructor
  · have h1 : a' * F.compMode η g y + F.compMode η g y * a' = 0 := by
      rw [ha']; exact horb.smear_anti (summable_padVec_sq _ _) (summable_compCoeff_sq hyB)
    have h2 : a' * F.residue η y + F.residue η y * a' = 0 := by
      rw [ha', add_comm]
      exact (F.residue_anticomm_smear hη y (horb.summable_smear (summable_padVec_sq _ _))).1
    calc a' * (F.compMode η g y + F.residue η y) + (F.compMode η g y + F.residue η y) * a'
        = (a' * F.compMode η g y + F.compMode η g y * a') +
          (a' * F.residue η y + F.residue η y * a') := by noncomm_ring
      _ = 0 := by rw [h1, h2, add_zero]
  · have h1 : a' * star (F.compMode η g y) + star (F.compMode η g y) * a' = 0 := by
      rw [ha', compMode, horb.smear_car (summable_padVec_sq _ _) (summable_compCoeff_sq hyB),
        tsum_padVec_mul_conj, hu_perp, zero_smul]
    have h2 : a' * star (F.residue η y) + star (F.residue η y) * a' = 0 := by
      rw [ha']
      exact anticomm_star_of_anticomm
        (F.residue_anticomm_smear hη y (horb.summable_smear (summable_padVec_sq _ _))).2
    calc a' * star (F.compMode η g y + F.residue η y) +
          star (F.compMode η g y + F.residue η y) * a'
        = (a' * star (F.compMode η g y) + star (F.compMode η g y) * a') +
          (a' * star (F.residue η y) + star (F.residue η y) * a') := by
            rw [star_add]; noncomm_ring
      _ = 0 := by rw [h1, h2, add_zero]

-- Auxiliary modes built from orthonormal vectors orthogonal to `compCoeff` jointly satisfy CAR with `b_i`.
private lemma isCAR_aux_and_rot [Nontrivial 𝔅] {q : ℕ} {g : ℕ → ℂ → ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η g σ)
    {y : Fin (q + 1) → Slot} (hy_inj : Function.Injective y)
    (hyB : ∀ k, HasSum (fun j => ‖braket (g j) (atomFn η (y k))‖ ^ 2)
      (braket (atomFn η (y k)) (atomFn η (y k))).re)
    {u : Fin (q + 1) → Fin (3 * (q + 1)) → ℂ}
    (hu_orth : ∀ k l, ∑ j, u k j * conj (u l j) = if k = l then 1 else 0)
    (hu_perp : ∀ k l, ∑ j, u k j * conj (compCoeff η g (y l) j.val) = 0) :
    Abstract.IsCAR (Sum.elim
      (fun k => ∑ j : Fin (3 * (q + 1)), u k j • F.field η (fockBargmann j.val))
      (fun k => F.rotMode η g (y k))) := by
  have horb := F.isCAR_orbital_aux hη
  have hrot := F.isCAR_rotMode hη hσ hy_inj hyB
  have ha'_eq : ∀ k, (∑ j : Fin (3 * (q + 1)), u k j • F.field η (fockBargmann j.val)) =
      ∑' j : ℕ, padVec (3 * (q + 1)) (u k) j • F.field η (fockBargmann j) :=
    fun k => (tsum_padVec_smul (3 * (q + 1)) (u k) (fun j => F.field η (fockBargmann j))).symm
  constructor
  · rintro (k | k) (l | l)
    · simp only [Sum.elim_inl, ha'_eq]
      exact horb.smear_anti (summable_padVec_sq _ _) (summable_padVec_sq _ _)
    · exact (F.aux_rot_cross hη (hyB l) (hu_perp k l)).1
    · rw [Sum.elim_inr, Sum.elim_inl, add_comm]
      exact (F.aux_rot_cross hη (hyB k) (hu_perp l k)).1
    · exact hrot.anti k l
  · rintro (k | k) (l | l)
    · simp only [Sum.elim_inl, ha'_eq]
      rw [horb.smear_car (summable_padVec_sq _ _) (summable_padVec_sq _ _),
        tsum_padVec_mul_conj]
      have hpad : ∑ j : Fin (3 * (q + 1)), u k j * conj (padVec (3 * (q + 1)) (u l) j.val) =
          ∑ j : Fin (3 * (q + 1)), u k j * conj (u l j) :=
        Finset.sum_congr rfl fun j _ => by simp [padVec, j.isLt]
      rw [hpad, hu_orth k l]
      by_cases hkl : k = l <;> simp [hkl]
    · simpa using (F.aux_rot_cross hη (hyB l) (hu_perp k l)).2
    · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact anticomm_star_of_anticomm (F.aux_rot_cross hη (hyB k) (hu_perp l k)).2
    · simpa using hrot.car k l

-- The norm of `b₁(y) - b₂(y)` equals the `ℓ²`-norm of the difference of coefficients.
private lemma norm_rotMode_sub [Nontrivial 𝔅] {g₁ g₂ : ℕ → ℂ → ℂ} {y : Slot}
    (h1 : HasSum (fun j => ‖braket (g₁ j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re)
    (h2 : HasSum (fun j => ‖braket (g₂ j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re) :
    ‖F.rotMode η g₁ y - F.rotMode η g₂ y‖ =
      Real.sqrt (∑' j, ‖braket (g₁ j) (atomFn η y) - braket (g₂ j) (atomFn η y)‖ ^ 2) := by
  have horb := F.isCAR_orbital_aux hη
  have hs1 := summable_compCoeff_sq h1
  have hs2 := summable_compCoeff_sq h2
  have hdiff : F.rotMode η g₁ y - F.rotMode η g₂ y =
      ∑' j, (compCoeff η g₁ y j - compCoeff η g₂ y j) • F.field η (fockBargmann j) := by
    simp only [rotMode, add_sub_add_right_eq_sub, compMode]
    rw [← (horb.summable_smear hs1).tsum_sub (horb.summable_smear hs2)]
    exact tsum_congr fun j => (sub_smul _ _ _).symm
  have hsq := horb.norm_smear (summable_norm_sub_sq hs1 hs2)
  rw [← hdiff] at hsq
  have hconj : ∀ z : ℂ, ‖conj z‖ = ‖z‖ := fun z => by simp
  have heq : (∑' j, ‖compCoeff η g₁ y j - compCoeff η g₂ y j‖ ^ 2) =
      ∑' j, ‖braket (g₁ j) (atomFn η y) - braket (g₂ j) (atomFn η y)‖ ^ 2 :=
    tsum_congr fun j => by unfold compCoeff; rw [← map_sub, hconj]
  rw [← heq, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-! ## 7. Main theorem: comparison of two compressions -/

-- An observable in the *-algebra of `B` lies in the range of any CAR homomorphism for `B`.
private lemma exists_fockOp_of_mem_adjoin {q : ℕ} {B : Finset Slot}
    (e : Sphere.Orbital q ≃ {s : Slot // s ∈ B}) {ρ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : ∀ k, ρ (Sphere.annihilate q k) = F.a (e k).1)
    {A : 𝔅} (hA : A ∈ StarAlgebra.adjoin ℂ {a : 𝔅 | ∃ s ∈ B, a = F.a s}) :
    ∃ M : Sphere.FockOp q, ρ M = A := by
  have hle : StarAlgebra.adjoin ℂ {a : 𝔅 | ∃ s ∈ B, a = F.a s} ≤
      (⊤ : StarSubalgebra ℂ (Sphere.FockOp q)).map ρ := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨Sphere.annihilate q (e.symm ⟨s, hs⟩), trivial, ?_⟩
    change ρ (Sphere.annihilate q (e.symm ⟨s, hs⟩)) = F.a s
    rw [hρ]; simp
  rcases hle hA with ⟨M, _, rfl⟩
  exact ⟨M, rfl⟩

-- The comparison bound when the finite slot set `B` is empty (`A` is a scalar multiple of `1`).
private lemma compression_sub_le_empty {g₁ g₂ : ℕ → ℂ → ℂ}
    {σ₁ σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (h₁ : F.IsFieldHom η g₁ σ₁) (h₂ : F.IsFieldHom η g₂ σ₂)
    {A : 𝔅} (hA : A ∈ StarAlgebra.adjoin ℂ {a : 𝔅 | ∃ y ∈ (∅ : Finset Slot), a = F.a y})
    {O₁ O₂ : F.lllAlgebra η}
    (hO₁ : F.IsCompression η σ₁ A O₁) (hO₂ : F.IsCompression η σ₂ A O₂) :
    ‖O₁ - O₂‖ ≤ 2 * Real.pi * (∑ y ∈ (∅ : Finset Slot), Real.sqrt (∑' j,
      ‖braket (g₁ j) (atomFn η y) - braket (g₂ j) (atomFn η y)‖ ^ 2)) * ‖A‖ := by
  let Sscalar : StarSubalgebra ℂ 𝔅 :=
    { carrier := {X | ∃ c : ℂ, X = c • (1 : 𝔅)}
      mul_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c * d, by rw [smul_mul_smul_comm, mul_one]⟩
      add_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c + d, by rw [add_smul]⟩
      algebraMap_mem' := fun c => ⟨c, Algebra.algebraMap_eq_smul_one c⟩
      star_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨conj c, by rw [star_smul, star_one]; rfl⟩ }
  have hle : StarAlgebra.adjoin ℂ {a : 𝔅 | ∃ y ∈ (∅ : Finset Slot), a = F.a y} ≤ Sscalar :=
    StarAlgebra.adjoin_le (by simp)
  rcases hle hA with ⟨c, rfl⟩
  have hsc : ∀ {g : ℕ → ℂ → ℂ} {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η},
      F.IsFieldHom η g σ → ∀ X Y : F.lllAlgebra η,
        F.vac (star (σ X : 𝔅) * (c • (1 : 𝔅)) * (σ Y : 𝔅)) =
          c * F.vac (star (X : 𝔅) * (Y : 𝔅)) := by
    intro g σ hσ X Y
    have hm : star (σ X : 𝔅) * (c • (1 : 𝔅)) * (σ Y : 𝔅) =
        c • ((σ (star X * Y) : F.lllAlgebra η) : 𝔅) := by
      simp [map_mul, map_star, mul_smul_comm, smul_mul_assoc]
    rw [hm, map_smul, IsFieldHom.vac_map F hη hσ (star X * Y), smul_eq_mul]; simp
  have hnorm0 : ‖O₁ - O₂‖ ≤ 0 := F.norm_le_of_vac hη le_rfl fun X Y => by
    have hsub : star (X : 𝔅) * ((O₁ - O₂ : F.lllAlgebra η) : 𝔅) * (Y : 𝔅) =
        star (X : 𝔅) * (O₁ : 𝔅) * (Y : 𝔅) - star (X : 𝔅) * (O₂ : 𝔅) * (Y : 𝔅) := by
      change star (X : 𝔅) * ((O₁ : 𝔅) - (O₂ : 𝔅)) * (Y : 𝔅) = _; noncomm_ring
    rw [hsub, map_sub, hO₁ X Y, hO₂ X Y, hsc h₁, hsc h₂, sub_self, norm_zero]
    positivity
  simpa using hnorm0

-- Moving a slot mode `a_y` or rotated mode `b_i(y)` into `A_LLL` inside the vacuum state.
private lemma vac_move_modes [Nontrivial 𝔅] {g : ℕ → ℂ → ℂ}
    {σ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η} (hσ : F.IsFieldHom η g σ) {y : Slot}
    (hy : HasSum (fun j => ‖braket (g j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re) (Z : 𝔅) (Y : F.lllAlgebra η) :
    F.vac (Z * F.a y * (σ Y : 𝔅)) =
        F.vac (Z * (σ (⟨F.compMode η g y, F.compMode_mem_lll hη hy⟩ * Y) : 𝔅)) ∧
      F.vac (Z * F.rotMode η g y * (Y : 𝔅)) =
        F.vac (Z * ((⟨F.compMode η g y, F.compMode_mem_lll hη hy⟩ * Y : F.lllAlgebra η) : 𝔅)) := by
  let C : F.lllAlgebra η := ⟨F.compMode η g y, F.compMode_mem_lll hη hy⟩
  constructor
  · have hsplit : Z * F.a y * (σ Y : 𝔅) =
        Z * (σ (C * Y) : 𝔅) + Z * F.residue η y * (σ Y : 𝔅) := by
      have ha : F.a y = (σ C : 𝔅) + F.residue η y := by
        rw [F.fieldHom_compMode hη hσ hy]; unfold residue; abel
      rw [ha, map_mul σ]; change Z * ((σ C : 𝔅) + F.residue η y) * (σ Y : 𝔅) =
        Z * ((σ C : 𝔅) * (σ Y : 𝔅)) + Z * F.residue η y * (σ Y : 𝔅)
      noncomm_ring
    rw [hsplit, map_add, F.vac_mul_residue_mul_lll hη y Z (σ Y), add_zero]
  · have hsplit : Z * F.rotMode η g y * (Y : 𝔅) =
        Z * ((C * Y : F.lllAlgebra η) : 𝔅) + Z * F.residue η y * (Y : 𝔅) := by
      change Z * ((C : 𝔅) + F.residue η y) * (Y : 𝔅) =
        Z * ((C : 𝔅) * (Y : 𝔅)) + Z * F.residue η y * (Y : 𝔅)
      noncomm_ring
    rw [hsplit, map_add, F.vac_mul_residue_mul_lll hη y Z Y, add_zero]

-- There is a unitary `w` rotating `b₁(y_k)` to `b₂(y_k)` with `‖w - 1‖ ≤ π ∑ ‖b₁(y_k) - b₂(y_k)‖`.
private lemma exists_rot_unitary [Nontrivial 𝔅] {q : ℕ} {g₁ g₂ : ℕ → ℂ → ℂ}
    {σ₁ σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (h₁ : F.IsFieldHom η g₁ σ₁) (h₂ : F.IsFieldHom η g₂ σ₂)
    {y : Fin (q + 1) → Slot} (hy_inj : Function.Injective y)
    (hy₁ : ∀ k, HasSum (fun j => ‖braket (g₁ j) (atomFn η (y k))‖ ^ 2)
      (braket (atomFn η (y k)) (atomFn η (y k))).re)
    (hy₂ : ∀ k, HasSum (fun j => ‖braket (g₂ j) (atomFn η (y k))‖ ^ 2)
      (braket (atomFn η (y k)) (atomFn η (y k))).re) :
    ∃ w ∈ unitary 𝔅,
      (∀ k, w * F.rotMode η g₁ (y k) * star w = F.rotMode η g₂ (y k)) ∧
      ‖w - 1‖ ≤ Real.pi * ∑ k, ‖F.rotMode η g₁ (y k) - F.rotMode η g₂ (y k)‖ := by
  let v : Fin (2 * (q + 1)) → Fin (3 * (q + 1)) → ℂ := fun r j =>
    if h : r.val < q + 1 then compCoeff η g₁ (y ⟨r.val, h⟩) j.val
    else compCoeff η g₂ (y ⟨r.val - (q + 1), by omega⟩) j.val
  have hv₁ : ∀ (l : Fin (q + 1)) (j : Fin (3 * (q + 1))),
      v ⟨l.val, by omega⟩ j = compCoeff η g₁ (y l) j.val := fun l j => by
    simp only [v, dif_pos l.isLt]
  have hv₂ : ∀ (l : Fin (q + 1)) (j : Fin (3 * (q + 1))),
      v ⟨l.val + (q + 1), by omega⟩ j = compCoeff η g₂ (y l) j.val := fun l j => by
    have hge : ¬ (l.val + (q + 1) < q + 1) := by omega
    have hfin : (⟨l.val + (q + 1) - (q + 1), by omega⟩ : Fin (q + 1)) = l := Fin.ext (by simp)
    simp only [v, dif_neg hge, hfin]
  rcases exists_orthonormal_orth (q + 1) v with ⟨u, hu_orth, hu_perp⟩
  have hcar₁ := F.isCAR_aux_and_rot hη h₁ hy_inj hy₁ hu_orth fun k l => by
    simpa only [hv₁] using hu_perp k ⟨l.val, by omega⟩
  have hcar₂ := F.isCAR_aux_and_rot hη h₂ hy_inj hy₂ hu_orth fun k l => by
    simpa only [hv₂] using hu_perp k ⟨l.val + (q + 1), by omega⟩
  exact Abstract.exists_mode_rotation _ _ _ hcar₁ hcar₂

-- The norm of `O₁ - O₂` is bounded by `‖ρ₁ M - ρ₂ M‖`.
private lemma norm_compression_diff_le [Nontrivial 𝔅] {q : ℕ} {g₁ g₂ : ℕ → ℂ → ℂ}
    {σ₁ σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (h₁ : F.IsFieldHom η g₁ σ₁) (h₂ : F.IsFieldHom η g₂ σ₂)
    {y : Sphere.Orbital q → Slot}
    (hy₁ : ∀ k, HasSum (fun j => ‖braket (g₁ j) (atomFn η (y k))‖ ^ 2)
      (braket (atomFn η (y k)) (atomFn η (y k))).re)
    (hy₂ : ∀ k, HasSum (fun j => ‖braket (g₂ j) (atomFn η (y k))‖ ^ 2)
      (braket (atomFn η (y k)) (atomFn η (y k))).re)
    {ρ ρ₁ ρ₂ : Sphere.FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : ∀ k, ρ (Sphere.annihilate q k) = F.a (y k))
    (hρ₁ : ∀ k, ρ₁ (Sphere.annihilate q k) = F.rotMode η g₁ (y k))
    (hρ₂ : ∀ k, ρ₂ (Sphere.annihilate q k) = F.rotMode η g₂ (y k))
    {M : Sphere.FockOp q} {O₁ O₂ : F.lllAlgebra η}
    (hO₁ : F.IsCompression η σ₁ (ρ M) O₁) (hO₂ : F.IsCompression η σ₂ (ρ M) O₂) :
    ‖O₁ - O₂‖ ≤ ‖ρ₁ M - ρ₂ M‖ := by
  refine F.norm_le_of_vac hη (norm_nonneg _) fun X Y => ?_
  have h1 := F.vac_fockOp_eq (IsFieldHom.vac_map F hη h₁)
    (C := fun k => ⟨F.compMode η g₁ (y k), F.compMode_mem_lll hη (hy₁ k)⟩)
    (fun k Z W => by rw [hρ]; exact (F.vac_move_modes hη h₁ (hy₁ k) Z W).1)
    (fun k Z W => by rw [hρ₁]; exact (F.vac_move_modes hη h₁ (hy₁ k) Z W).2) M X Y
  have h2 := F.vac_fockOp_eq (IsFieldHom.vac_map F hη h₂)
    (C := fun k => ⟨F.compMode η g₂ (y k), F.compMode_mem_lll hη (hy₂ k)⟩)
    (fun k Z W => by rw [hρ]; exact (F.vac_move_modes hη h₂ (hy₂ k) Z W).1)
    (fun k Z W => by rw [hρ₂]; exact (F.vac_move_modes hη h₂ (hy₂ k) Z W).2) M X Y
  have hsub1 : star (X : 𝔅) * ((O₁ - O₂ : F.lllAlgebra η) : 𝔅) * (Y : 𝔅) =
      star (X : 𝔅) * (O₁ : 𝔅) * (Y : 𝔅) - star (X : 𝔅) * (O₂ : 𝔅) * (Y : 𝔅) := by
    change star (X : 𝔅) * ((O₁ : 𝔅) - (O₂ : 𝔅)) * (Y : 𝔅) = _; noncomm_ring
  have hsub2 : star (X : 𝔅) * (ρ₁ M - ρ₂ M) * (Y : 𝔅) =
      star (X : 𝔅) * ρ₁ M * (Y : 𝔅) - star (X : 𝔅) * ρ₂ M * (Y : 𝔅) := by noncomm_ring
  rw [hsub1, map_sub, hO₁ X Y, hO₂ X Y, ← h1, ← h2, ← map_sub, ← hsub2]
  exact F.norm_vac_le (ρ₁ M - ρ₂ M) (X : 𝔅) (Y : 𝔅)

-- Sum of rotated-mode differences over `Orbital q` equals the sum of `ℓ²`-norms over `B`.
private lemma sum_rotMode_sub_eq [Nontrivial 𝔅] {q : ℕ} {g₁ g₂ : ℕ → ℂ → ℂ} {B : Finset Slot}
    (e : Sphere.Orbital q ≃ {s : Slot // s ∈ B})
    (hB₁ : ∀ y ∈ B, HasSum (fun j => ‖braket (g₁ j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re)
    (hB₂ : ∀ y ∈ B, HasSum (fun j => ‖braket (g₂ j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re) :
    ∑ k : Sphere.Orbital q, ‖F.rotMode η g₁ (e k).1 - F.rotMode η g₂ (e k).1‖ =
      ∑ s ∈ B, Real.sqrt (∑' j, ‖braket (g₁ j) (atomFn η s) - braket (g₂ j) (atomFn η s)‖ ^ 2) :=
  Finset.sum_bij (fun k _ => (e k).1) (fun k _ => (e k).2)
    (fun _ _ _ _ h => e.injective (Subtype.ext h))
    (fun s hs => ⟨e.symm ⟨s, hs⟩, Finset.mem_univ _, by simp⟩)
    fun k _ => F.norm_rotMode_sub hη (hB₁ (e k).1 (e k).2) (hB₂ (e k).1 (e k).2)

-- The comparison bound for nonempty `B` in a nontrivial C*-algebra.
private lemma compression_sub_le_nonempty [Nontrivial 𝔅] {g₁ g₂ : ℕ → ℂ → ℂ}
    {σ₁ σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (h₁ : F.IsFieldHom η g₁ σ₁) (h₂ : F.IsFieldHom η g₂ σ₂) {B : Finset Slot} (hBne : B.Nonempty)
    (hB₁ : ∀ y ∈ B, HasSum (fun j => ‖braket (g₁ j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re)
    (hB₂ : ∀ y ∈ B, HasSum (fun j => ‖braket (g₂ j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re)
    {A : 𝔅} (hA : A ∈ StarAlgebra.adjoin ℂ {a : 𝔅 | ∃ y ∈ B, a = F.a y}) {O₁ O₂ : F.lllAlgebra η}
    (hO₁ : F.IsCompression η σ₁ A O₁) (hO₂ : F.IsCompression η σ₂ A O₂) :
    ‖O₁ - O₂‖ ≤ 2 * Real.pi * (∑ y ∈ B, Real.sqrt (∑' j,
      ‖braket (g₁ j) (atomFn η y) - braket (g₂ j) (atomFn η y)‖ ^ 2)) * ‖A‖ := by
  let q := B.card - 1
  have hq : q + 1 = B.card := Nat.sub_add_cancel hBne.card_pos
  let e : Sphere.Orbital q ≃ {s : Slot // s ∈ B} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hq])).symm
  let y : Sphere.Orbital q → Slot := fun k => (e k).1
  have hy_inj : Function.Injective y := fun _ _ h => e.injective (Subtype.ext h)
  have hy₁ := fun k => hB₁ (y k) (e k).2
  have hy₂ := fun k => hB₂ (y k) (e k).2
  rcases F.exists_rot_unitary hη h₁ h₂ hy_inj hy₁ hy₂ with ⟨w, hw_mem, hw_conj, hw_norm⟩
  rcases Sphere.exists_carHom (fun k => F.a (y k)) (fun k l => F.anti (y k) (y l))
    (fun k l => by rw [F.car]; simp [hy_inj.eq_iff]) with ⟨ρ, hρ⟩
  have hb₁ := F.isCAR_rotMode hη h₁ hy_inj hy₁
  have hb₂ := F.isCAR_rotMode hη h₂ hy_inj hy₂
  rcases Sphere.exists_carHom _ hb₁.anti hb₁.car with ⟨ρ₁, hρ₁⟩
  rcases Sphere.exists_carHom _ hb₂.anti hb₂.car with ⟨ρ₂, hρ₂⟩
  rcases F.exists_fockOp_of_mem_adjoin hη e hρ hA with ⟨M, hM⟩
  have hconj : ρ₂ M = w * ρ₁ M * star w :=
    carHom_conj_eq hw_mem (fun k => by rw [hρ₁, hρ₂]; exact hw_conj k) M
  have hO_le : ‖O₁ - O₂‖ ≤ ‖ρ₁ M - ρ₂ M‖ :=
    F.norm_compression_diff_le hη h₁ h₂ hy₁ hy₂ hρ hρ₁ hρ₂ (hM.symm ▸ hO₁) (hM.symm ▸ hO₂)
  have hnn : 0 ≤ 2 * (Real.pi * ∑ k : Sphere.Orbital q,
      ‖F.rotMode η g₁ (y k) - F.rotMode η g₂ (y k)‖) :=
    mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  calc ‖O₁ - O₂‖
      ≤ ‖ρ₁ M - ρ₂ M‖ := hO_le
    _ = ‖ρ₁ M - w * ρ₁ M * star w‖ := by rw [hconj]
    _ ≤ 2 * ‖w - 1‖ * ‖ρ₁ M‖ := norm_sub_conj_le hw_mem
    _ ≤ 2 * (Real.pi * ∑ k : Sphere.Orbital q,
          ‖F.rotMode η g₁ (y k) - F.rotMode η g₂ (y k)‖) * ‖ρ M‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw_norm (by norm_num : (0 : ℝ) ≤ 2))
          (norm_carHom_le ρ ρ₁ M) (norm_nonneg _) hnn
    _ = 2 * Real.pi * (∑ s ∈ B, Real.sqrt (∑' j,
          ‖braket (g₁ j) (atomFn η s) - braket (g₂ j) (atomFn η s)‖ ^ 2)) * ‖A‖ := by
        rw [hM]; simp only [y]; rw [F.sum_rotMode_sub_eq hη e hB₁ hB₂]; ring

/-- **Comparison of two compressions** of an observable `A` of the slots in the finite set `B`. If the atoms of `B`
lie in the ranges of both isometries, the difference is bounded by the sum of the one-particle differences
`‖V₁* z_y - V₂* z_y‖`. -/
theorem compression_sub_le {g₁ g₂ : ℕ → ℂ → ℂ} {σ₁ σ₂ : F.lllAlgebra η →⋆ₐ[ℂ] F.lllAlgebra η}
    (h₁ : F.IsFieldHom η g₁ σ₁) (h₂ : F.IsFieldHom η g₂ σ₂) {B : Finset Slot}
    (hB₁ : ∀ y ∈ B, HasSum (fun j => ‖braket (g₁ j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re)
    (hB₂ : ∀ y ∈ B, HasSum (fun j => ‖braket (g₂ j) (atomFn η y)‖ ^ 2)
      (braket (atomFn η y) (atomFn η y)).re)
    {A : 𝔅} (hA : A ∈ StarAlgebra.adjoin ℂ {a : 𝔅 | ∃ y ∈ B, a = F.a y}) {O₁ O₂ : F.lllAlgebra η}
    (hO₁ : F.IsCompression η σ₁ A O₁) (hO₂ : F.IsCompression η σ₂ A O₂) :
    ‖O₁ - O₂‖ ≤ 2 * Real.pi * (∑ y ∈ B, Real.sqrt (∑' j,
      ‖braket (g₁ j) (atomFn η y) - braket (g₂ j) (atomFn η y)‖ ^ 2)) * ‖A‖ := by
  rcases subsingleton_or_nontrivial 𝔅 with hsub | hnt
  · have hEq : O₁ = O₂ := Subtype.ext (Subsingleton.elim _ _)
    rw [hEq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)) (norm_nonneg _)
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact F.compression_sub_le_empty hη h₁ h₂ hA hO₁ hO₂
    · exact F.compression_sub_le_nonempty hη h₁ h₂ hBne hB₁ hB₂ hA hO₁ hO₂

end SlotFermions

end LaughlinFQHE.Plane
