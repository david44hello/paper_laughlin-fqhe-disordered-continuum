/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.DensityFamily
public import LaughlinFQHE.Abstract.Slices

/-!
# Filtered generators as sums of local terms

For a family `K_n(s)` of lattice systems, terms `V_n(s)` and a real time kernel `W` with moments of
every order, the filtered generator `D(s) = ∑_n ∫ W(t) τ_t^{(s)}(V_n(s)) dt` is a sum of local terms. The
piece `(n, r)` is the difference of the integrals for the dynamics of the terms inside the disks of
radius `r` and `r - 1` around a site of `V_n`. The pieces decay faster than every power of `r`, so they
form a `TimeSystem` again.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology
open Filter MeasureTheory

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-! ## 1. Integrals against a time kernel -/

/-- The kernel `W` has moments of every order. -/
def HasMoments (W : ℝ → ℝ) : Prop := ∀ n : ℕ, Integrable fun t => |t| ^ n * W t

/-- `∫ |W(t)| (1 + |t|)^k dt`. -/
noncomputable def wMoment (W : ℝ → ℝ) (k : ℕ) : ℝ := ∫ t, |W t| * (1 + |t|) ^ k

lemma wMoment_nonneg (W : ℝ → ℝ) (k : ℕ) : 0 ≤ wMoment W k :=
  integral_nonneg fun t => by positivity

namespace HasMoments

variable {W : ℝ → ℝ}

lemma integrable (h : HasMoments W) : Integrable W := by
  simpa only [pow_zero, one_mul] using h 0

lemma integrable_abs_mul (h : HasMoments W) (k : ℕ) : Integrable fun t => |W t| * (1 + |t|) ^ k := by
  have h1 : ∀ k n : ℕ, Integrable fun t => |t| ^ n * |W t| * (1 + |t|) ^ k := by
    intro k
    induction k with
    | zero =>
      intro n
      have h2 := (h n).abs
      simpa only [abs_mul, abs_pow, abs_abs, pow_zero, mul_one] using h2
    | succ k ih =>
      intro n
      refine ((ih n).add (ih (n + 1))).congr (Eventually.of_forall fun t => ?_)
      simp only [Pi.add_apply]
      ring
  simpa only [pow_zero, one_mul] using h1 k 0

/-- The kernel times a bounded continuous function is integrable. -/
lemma integrable_smul (h : HasMoments W) {f : ℝ → 𝔅} (hf : Continuous f) {c : ℝ}
    (hc : ∀ t, ‖f t‖ ≤ c) : Integrable fun t => W t • f t := by
  refine (h.integrable.norm.mul_const c).mono'
    (h.integrable.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hc t) (norm_nonneg _)

/-- The integral of the kernel against a function of polynomial growth. -/
lemma norm_integral_smul_le (h : HasMoments W) {f : ℝ → 𝔅} {c : ℝ} {k : ℕ}
    (hf : ∀ t, ‖f t‖ ≤ c * (1 + |t|) ^ k) : ‖∫ t, W t • f t‖ ≤ c * wMoment W k := by
  rw [wMoment, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h.integrable_abs_mul k).const_mul c)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hf t) (abs_nonneg _)).trans (le_of_eq (by ring))

end HasMoments

/-- An integral of elements of a closed subspace lies in the subspace. -/
lemma integral_mem_submodule {P : Submodule ℝ 𝔅} (hP : IsClosed (P : Set 𝔅)) {f : ℝ → 𝔅}
    (h : ∀ t, f t ∈ P) : ∫ t, f t ∈ P := by
  haveI : CompleteSpace P := hP.completeSpace_coe
  have h1 := P.subtypeₗᵢ.integral_comp_comm (μ := volume) fun t => (⟨f t, h t⟩ : P)
  have h2 : ∫ t, f t = ((∫ t, (⟨f t, h t⟩ : P) : P) : 𝔅) := h1
  rw [h2]
  exact Subtype.property _

/-- The elements that commute with `A`, as a real subspace. -/
def commutantOf (A : 𝔅) : Submodule ℝ 𝔅 where
  carrier := {B | B * A = A * B}
  add_mem' hB hC := by
    simp only [Set.mem_setOf_eq] at hB hC ⊢
    rw [add_mul, mul_add, hB, hC]
  zero_mem' := by simp only [Set.mem_setOf_eq, zero_mul, mul_zero]
  smul_mem' c B hB := by
    simp only [Set.mem_setOf_eq] at hB ⊢
    rw [smul_mul_assoc, mul_smul_comm, hB]

lemma isClosed_commutantOf (A : 𝔅) : IsClosed (commutantOf A : Set 𝔅) :=
  isClosed_eq (by fun_prop) (by fun_prop)

/-! ## 2. Base points and localization of single terms -/

variable {ι I : Type*} [DecidableEq ι]

namespace LatticeSystem

variable (Λ : LatticeSystem ι I 𝔅)

/-- A chosen site of the term `n`. -/
noncomputable def anchor (n : I) : ι := (Λ.supp_nonempty n).choose

lemma anchor_mem (n : I) : Λ.anchor n ∈ Λ.supp n := (Λ.supp_nonempty n).choose_spec

/-- The position of the chosen site. -/
noncomputable def base (n : I) : ℂ := Λ.pos (Λ.anchor n)

lemma dist_base_le {n : I} {x : ι} (hx : x ∈ Λ.supp n) : ‖Λ.pos x - Λ.base n‖ ≤ Λ.diam n :=
  Λ.dist_le n x hx _ (Λ.anchor_mem n)

variable {Λ} in
/-- An observable on the support of a term is localized around the base point to every order. -/
lemma locBd_of_mem_supp {n : I} {B : 𝔅} (hB : B ∈ Λ.loc (Λ.supp n)) {b : ℝ} (hb : 0 < b)
    (h : ‖B‖ ≤ b) (D : ℕ) : Λ.LocBd (Λ.base n) D (b * (1 + Λ.diam n) ^ D) B := by
  have hd := Λ.diam_nonneg n
  refine ⟨by positivity, h.trans (le_mul_of_one_le_right hb.le (one_le_pow₀ (by linarith))),
    fun r hr => ?_⟩
  by_cases hrd : Λ.diam n ≤ r
  · have h0 : B ∈ Λ.loc (Λ.sites (Λ.base n) r) := Λ.loc_mono _ _ (fun x hx =>
      mem_sites.mpr ((Λ.dist_base_le hx).trans hrd)) hB
    have h1 := Λ.far_le_of_mem (A := B) h0
    rw [sub_self, norm_zero] at h1
    exact h1.trans (by positivity)
  · have h1 := Λ.far_le_of_mem (p := Λ.base n) (r := r) (A := B) (zero_mem _)
    rw [sub_zero] at h1
    refine (h1.trans h).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hb.le ?_
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) D

/-- The sum over all terms, weighted by the distance of the base point. -/
lemma sum_base_le [Nonempty I] (E : ℕ) (q : ℂ) (J : Finset I) :
    ∑ n ∈ J, ‖Λ.term n‖ * (Λ.supp n).card * (1 + Λ.diam n) ^ E * ((1 + ‖q - Λ.base n‖) ^ 4)⁻¹ ≤
      Λ.moment E * Λ.latticeConst := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := J.image Λ.anchor)
    (g := Λ.anchor) fun n hn => Finset.mem_image_of_mem _ hn]
  have h1 : ∀ x ∈ J.image Λ.anchor, ∑ n ∈ J with Λ.anchor n = x,
      ‖Λ.term n‖ * (Λ.supp n).card * (1 + Λ.diam n) ^ E * ((1 + ‖q - Λ.base n‖) ^ 4)⁻¹ ≤
      Λ.moment E * ((1 + ‖q - Λ.pos x‖) ^ 4)⁻¹ := by
    intro x _
    have h2 : ∑ n ∈ J with Λ.anchor n = x,
        ‖Λ.term n‖ * (Λ.supp n).card * (1 + Λ.diam n) ^ E * ((1 + ‖q - Λ.base n‖) ^ 4)⁻¹ =
        (∑ n ∈ J with Λ.anchor n = x, ‖Λ.term n‖ * (Λ.supp n).card * (1 + Λ.diam n) ^ E) *
          ((1 + ‖q - Λ.pos x‖) ^ 4)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [base, (Finset.mem_filter.mp hn).2]
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_) (Λ.moment_le E x J)
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hn1, hn2 ▸ Λ.anchor_mem n⟩
    · have := Λ.diam_nonneg n
      positivity
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Λ.sum_inv_four_le q _) (Λ.moment_nonneg' E)

end LatticeSystem

/-! ## 3. The pieces -/

namespace TimeSystem

variable {Λ : LatticeSystem ι I 𝔅} (S V : TimeSystem Λ) (W : ℝ → ℝ)

/-- The dynamics of the terms inside the disk of radius `r` around the base point of `n`. -/
noncomputable def diskFlow (n : I) (r s t : ℝ) (A : 𝔅) : 𝔅 :=
  ((S.restrict fun m => Λ.supp m ⊆ Λ.sites (Λ.base n) r).slice s).flow t A

/-- `∫ W(t) τ_t(V_n) dt` for the dynamics inside the disk of radius `j - 1`, zero for `j = 0`. -/
noncomputable def part (n : I) : ℕ → ℝ → 𝔅
  | 0, _ => 0
  | j + 1, s => ∫ t, W t • S.diskFlow n j s t (V.term n s)

/-- `∫ W(t) τ_t(V_n) dt` for the full dynamics. -/
noncomputable def full (n : I) (s : ℝ) : 𝔅 := ∫ t, W t • (S.slice s).flow t (V.term n s)

/-- The piece `(n, r)` of the filtered generator. -/
noncomputable def piece (e : I × ℕ) (s : ℝ) : 𝔅 := S.part V W e.1 (e.2 + 1) s - S.part V W e.1 e.2 s

/-- The sites of the piece `(n, r)`. -/
noncomputable def zone (Λ : LatticeSystem ι I 𝔅) (e : I × ℕ) : Finset ι :=
  Λ.supp e.1 ∪ Λ.sites (Λ.base e.1) e.2

lemma sum_piece (n : I) (R : ℕ) (s : ℝ) :
    ∑ r ∈ Finset.range R, S.piece V W (n, r) s = S.part V W n R s := by
  have h1 := Finset.sum_range_sub (fun j => S.part V W n j s) R
  simp only [piece]
  rw [h1, part, sub_zero]

lemma term_mem_quasi (n : I) (s : ℝ) : S.term n s ∈ Λ.quasi :=
  Λ.mem_quasi_of_mem_loc (S.term_mem n s)

variable [Nonempty I]

lemma flow_eq_zero {s t : ℝ} {A : 𝔅} (hA : A = 0) : (S.slice s).flow t A = 0 := by
  have h1 := (S.slice s).norm_flow (A := A) (hA ▸ zero_mem _) t
  rw [hA, norm_zero] at h1
  rw [hA]
  exact norm_eq_zero.mp h1

lemma norm_diskFlow (n : I) (r s t : ℝ) {A : 𝔅} (hA : A ∈ Λ.quasi) :
    ‖S.diskFlow n r s t A‖ = ‖A‖ :=
  ((S.restrict fun m => Λ.supp m ⊆ Λ.sites (Λ.base n) r).slice s).norm_flow hA t

lemma continuous_diskFlow (n : I) (r s : ℝ) {A : 𝔅} (hA : A ∈ Λ.quasi) :
    Continuous fun t => S.diskFlow n r s t A :=
  ((S.restrict fun m => Λ.supp m ⊆ Λ.sites (Λ.base n) r).slice s).continuous_flow hA

variable {W}

lemma integrable_diskFlow (hW : HasMoments W) (n : I) (r s : ℝ) :
    Integrable fun t => W t • S.diskFlow n r s t (V.term n s) :=
  hW.integrable_smul (S.continuous_diskFlow n r s (V.term_mem_quasi n s))
    fun t => (S.norm_diskFlow n r s t (V.term_mem_quasi n s)).le

lemma integrable_full (hW : HasMoments W) (n : I) (s : ℝ) :
    Integrable fun t => W t • (S.slice s).flow t (V.term n s) :=
  hW.integrable_smul ((S.slice s).continuous_flow (V.term_mem_quasi n s))
    fun t => ((S.slice s).norm_flow (V.term_mem_quasi n s) t).le

/-! ## 4. Decay of the pieces -/

/-- The size `‖K_n‖ (1 + diam n)^E` of a term. -/
noncomputable def size (Λ : LatticeSystem ι I 𝔅) (E : ℕ) (n : I) : ℝ :=
  ‖Λ.term n‖ * (1 + Λ.diam n) ^ E

omit [Nonempty I] in
lemma size_nonneg (E : ℕ) (n : I) : 0 ≤ size Λ E n := by
  have := Λ.diam_nonneg n
  unfold size
  positivity

omit [Nonempty I] in
lemma norm_term_le_size (E : ℕ) (n : I) (s : ℝ) : ‖V.term n s‖ ≤ size Λ E n := by
  have := Λ.diam_nonneg n
  exact (V.norm_le n s).trans
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith)))

/-- The constant of the truncation at a radius, before the time integral. -/
noncomputable def cutTail (Λ : LatticeSystem ι I 𝔅) (k : ℕ) : ℝ :=
  4 * 2 ^ (k + 4) * (Λ.moment (k + 4) * Λ.latticeConst) * Λ.growthConst (k + 4)

lemma cutTail_nonneg (k : ℕ) : 0 ≤ cutTail Λ k := by
  have h1 := Λ.moment_nonneg' (k + 4)
  have h2 := Λ.latticeConst_nonneg
  have h3 := Λ.growthConst_nonneg (k + 4)
  unfold cutTail
  positivity

lemma norm_flow_sub_diskFlow_le (k : ℕ) (n : I) {r : ℝ} (hr : 0 ≤ r) (s t : ℝ) :
    ‖(S.slice s).flow t (V.term n s) - S.diskFlow n r s t (V.term n s)‖ ≤
      cutTail Λ k * size Λ (k + 4) n * ((1 + r) ^ k)⁻¹ * (1 + |t|) ^ (k + 8) := by
  have h0 := cutTail_nonneg (Λ := Λ) k
  have h1 := size_nonneg (Λ := Λ) (k + 4) n
  have ht := abs_nonneg t
  rcases (norm_nonneg (Λ.term n)).eq_or_lt with h | h
  · have h2 : V.term n s = 0 := norm_le_zero_iff.mp ((V.norm_le n s).trans h.symm.le)
    rw [S.flow_eq_zero h2, diskFlow, flow_eq_zero _ h2, sub_self, norm_zero]
    positivity
  · have h2 := Λ.moment_nonneg' (k + 4)
    have h3 := Λ.latticeConst_nonneg
    have h4 := Λ.tgrowth_le (k + 4) t
    have h5 := S.norm_flow_restrict_le k hr
      (LatticeSystem.locBd_of_mem_supp (V.term_mem n s) h (V.norm_le n s) (k + 4)) s t
    refine h5.trans ?_
    have h6 : Λ.tgrowth (k + 4) t * |t| ≤ Λ.growthConst (k + 4) * (1 + |t|) ^ (k + 8) := by
      calc Λ.tgrowth (k + 4) t * |t|
          ≤ (Λ.growthConst (k + 4) * (1 + |t|) ^ (k + 4 + 3)) * (1 + |t|) :=
            mul_le_mul h4 (by linarith) ht ((Λ.tgrowth_nonneg _ t).trans h4)
        _ = _ := by ring
    calc 4 * 2 ^ (k + 4) * (Λ.moment (k + 4) * Λ.latticeConst) *
          (Λ.tgrowth (k + 4) t * (‖Λ.term n‖ * (1 + Λ.diam n) ^ (k + 4))) * ((1 + r) ^ k)⁻¹ * |t|
        = 4 * 2 ^ (k + 4) * (Λ.moment (k + 4) * Λ.latticeConst) * size Λ (k + 4) n *
          ((1 + r) ^ k)⁻¹ * (Λ.tgrowth (k + 4) t * |t|) := by rw [size]; ring
      _ ≤ 4 * 2 ^ (k + 4) * (Λ.moment (k + 4) * Λ.latticeConst) * size Λ (k + 4) n *
          ((1 + r) ^ k)⁻¹ * (Λ.growthConst (k + 4) * (1 + |t|) ^ (k + 8)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by rw [cutTail]; ring

/-- The constant in the decay of the pieces. -/
noncomputable def pieceConst (Λ : LatticeSystem ι I 𝔅) (W : ℝ → ℝ) (k : ℕ) : ℝ :=
  2 * (wMoment W 0 + 2 ^ k * (cutTail Λ k * wMoment W (k + 8)))

lemma pieceConst_nonneg (k : ℕ) : 0 ≤ pieceConst Λ W k := by
  have h0 := cutTail_nonneg (Λ := Λ) k
  have h1 := wMoment_nonneg W 0
  have h2 := wMoment_nonneg W (k + 8)
  unfold pieceConst
  positivity

/-- The partial integrals converge to the full integral faster than every power of the radius. -/
lemma norm_full_sub_part_le (hW : HasMoments W) (k : ℕ) (n : I) (j : ℕ) (s : ℝ) :
    ‖S.full V W n s - S.part V W n j s‖ ≤
      pieceConst Λ W k / 2 * size Λ (k + 4) n * ((1 + (j : ℝ)) ^ k)⁻¹ := by
  have h0 := cutTail_nonneg (Λ := Λ) k
  have h1 := wMoment_nonneg W 0
  have h2 := wMoment_nonneg W (k + 8)
  have h3 := size_nonneg (Λ := Λ) (k + 4) n
  have hc : pieceConst Λ W k / 2 = wMoment W 0 + 2 ^ k * (cutTail Λ k * wMoment W (k + 8)) := by
    unfold pieceConst
    ring
  rw [hc]
  cases j with
  | zero =>
    have h4 : ‖S.full V W n s‖ ≤ size Λ (k + 4) n * wMoment W 0 := by
      refine hW.norm_integral_smul_le fun t => ?_
      rw [(S.slice s).norm_flow (V.term_mem_quasi n s), pow_zero, mul_one]
      exact V.norm_term_le_size _ n s
    rw [part, sub_zero, Nat.cast_zero, add_zero, one_pow, inv_one, mul_one]
    refine h4.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h3
  | succ r =>
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h4 : S.full V W n s - S.part V W n (r + 1) s =
        ∫ t, W t • ((S.slice s).flow t (V.term n s) - S.diskFlow n r s t (V.term n s)) := by
      rw [full, part, ← integral_sub (S.integrable_full V hW n s) (S.integrable_diskFlow V hW n r s)]
      simp only [smul_sub]
    rw [h4]
    refine (hW.norm_integral_smul_le fun t => S.norm_flow_sub_diskFlow_le V k n hr s t).trans ?_
    have h5 : ((1 + (r : ℝ)) ^ k)⁻¹ ≤ 2 ^ k * ((1 + ((r + 1 : ℕ) : ℝ)) ^ k)⁻¹ :=
      inv_pow_le_of_le_mul (by positivity) (by positivity) (by push_cast; linarith) k
    have h6 : (0 : ℝ) ≤ ((1 + ((r + 1 : ℕ) : ℝ)) ^ k)⁻¹ := by positivity
    calc cutTail Λ k * size Λ (k + 4) n * ((1 + (r : ℝ)) ^ k)⁻¹ * wMoment W (k + 8)
        ≤ cutTail Λ k * size Λ (k + 4) n * (2 ^ k * ((1 + ((r + 1 : ℕ) : ℝ)) ^ k)⁻¹) *
          wMoment W (k + 8) := by gcongr
      _ = 2 ^ k * (cutTail Λ k * wMoment W (k + 8)) * size Λ (k + 4) n *
          ((1 + ((r + 1 : ℕ) : ℝ)) ^ k)⁻¹ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h3) h6
          exact le_add_of_nonneg_left h1

/-- **Decay of the pieces,** to every order in `r`, uniformly in `s`. -/
theorem norm_piece_le (hW : HasMoments W) (k : ℕ) (e : I × ℕ) (s : ℝ) :
    ‖S.piece V W e s‖ ≤
      pieceConst Λ W k * size Λ (k + 4) e.1 * ((1 + (e.2 : ℝ)) ^ k)⁻¹ := by
  have h1 := S.norm_full_sub_part_le V hW k e.1 e.2 s
  have h2 := S.norm_full_sub_part_le V hW k e.1 (e.2 + 1) s
  have h3 := size_nonneg (Λ := Λ) (k + 4) e.1
  have h4 := pieceConst_nonneg (Λ := Λ) (W := W) k
  have hr : (0 : ℝ) ≤ e.2 := Nat.cast_nonneg _
  have h5 : ((1 + ((e.2 + 1 : ℕ) : ℝ)) ^ k)⁻¹ ≤ ((1 + (e.2 : ℝ)) ^ k)⁻¹ := by
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ k)
    push_cast
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5
    (by positivity : 0 ≤ pieceConst Λ W k / 2 * size Λ (k + 4) e.1)
  have h7 : S.piece V W e s = (S.full V W e.1 s - S.part V W e.1 e.2 s) -
      (S.full V W e.1 s - S.part V W e.1 (e.2 + 1) s) := by
    rw [piece]
    abel
  rw [h7]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-! ## 5. Continuity in the parameter, support and symmetry -/

/-- The members of the family are Lipschitz in the parameter. -/
def IsLip : Prop := ∀ n s s', ‖S.term n s - S.term n s'‖ ≤ |s - s'| * ‖Λ.term n‖

variable {S}

omit [Nonempty I] in
lemma IsLip.restrict (h : S.IsLip) (P : I → Prop) : (S.restrict P).IsLip := fun n s s' => by
  by_cases hn : P n
  · rw [S.restrict_pos hn, S.restrict_pos hn]
    exact h n s s'
  · rw [S.restrict_neg hn, S.restrict_neg hn, sub_self, norm_zero]
    positivity

lemma IsLip.continuous_part (h : S.IsLip) (hV : V.IsLip) (hW : HasMoments W) (n : I) (j : ℕ) :
    Continuous (S.part V W n j) := by
  cases j with
  | zero => exact continuous_const
  | succ r =>
    have hd := Λ.diam_nonneg n
    set C : ℝ := (‖Λ.term n‖ + 1) * (1 + Λ.diam n) ^ 4 with hC
    have hC0 : 0 < C := by positivity
    have hloc : ∀ s, Λ.LocBd (Λ.base n) 4 C (V.term n s) := fun s =>
      LatticeSystem.locBd_of_mem_supp (V.term_mem n s) (by positivity)
        ((V.norm_le n s).trans (by linarith)) 4
    have hnC : ‖Λ.term n‖ ≤ C := by
      have h1 := norm_nonneg (Λ.term n)
      have h2 : (1 : ℝ) ≤ (1 + Λ.diam n) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have h2 := Λ.moment_nonneg' 4
    have h3 := Λ.latticeConst_nonneg
    refine (LipschitzWith.of_dist_le'
      (K := (64 * (Λ.moment 4 * Λ.latticeConst) * (Λ.growthConst 4 * C) + C) * wMoment W 8)
      fun s s' => ?_).continuous
    rw [dist_eq_norm, Real.dist_eq]
    change ‖(∫ t, W t • S.diskFlow n r s t (V.term n s)) -
      ∫ t, W t • S.diskFlow n r s' t (V.term n s')‖ ≤ _
    rw [← integral_sub (S.integrable_diskFlow V hW n r s) (S.integrable_diskFlow V hW n r s')]
    simp only [← smul_sub]
    refine (hW.norm_integral_smul_le (k := 8)
      (c := (64 * (Λ.moment 4 * Λ.latticeConst) * (Λ.growthConst 4 * C) + C) * |s - s'|)
      fun t => ?_).trans (le_of_eq (by ring))
    have ht := abs_nonneg t
    have h4 := Λ.tgrowth_le 4 t
    have h5 : ‖S.diskFlow n r s' t (V.term n s) - S.diskFlow n r s' t (V.term n s')‖ ≤
        C * |s - s'| * (1 + |t|) ^ 8 := by
      have i1 : S.diskFlow n r s' t (V.term n s) - S.diskFlow n r s' t (V.term n s') =
          S.diskFlow n r s' t (V.term n s - V.term n s') :=
        (((S.restrict fun m => Λ.supp m ⊆ Λ.sites (Λ.base n) r).slice s').flow_sub
          (V.term_mem_quasi n s) (V.term_mem_quasi n s') (t := t)).symm
      rw [i1, S.norm_diskFlow n r s' t (sub_mem (V.term_mem_quasi n s) (V.term_mem_quasi n s'))]
      have i2 : (1 : ℝ) ≤ (1 + |t|) ^ 8 := one_le_pow₀ (by linarith)
      calc ‖V.term n s - V.term n s'‖ ≤ |s - s'| * ‖Λ.term n‖ := hV n s s'
        _ ≤ |s - s'| * C := mul_le_mul_of_nonneg_left hnC (abs_nonneg _)
        _ = C * |s - s'| * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left i2 (by positivity)
    rw [add_mul, add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S.diskFlow n r s' t (V.term n s)) _).trans
      (add_le_add ?_ h5)
    refine ((S.restrict fun m => Λ.supp m ⊆ Λ.sites (Λ.base n) r).norm_flow_param_le
      (h.restrict _) (hloc s) s s' t).trans ?_
    have h6 : Λ.tgrowth 4 t * |t| ≤ Λ.growthConst 4 * (1 + |t|) ^ 8 := by
      calc Λ.tgrowth 4 t * |t| ≤ (Λ.growthConst 4 * (1 + |t|) ^ (4 + 3)) * (1 + |t|) :=
            mul_le_mul h4 (by linarith) ht ((Λ.tgrowth_nonneg _ t).trans h4)
        _ = _ := by ring
    calc 64 * (Λ.moment 4 * Λ.latticeConst) * (Λ.tgrowth 4 t * C) * |s - s'| * |t|
        = 64 * (Λ.moment 4 * Λ.latticeConst) * C * |s - s'| * (Λ.tgrowth 4 t * |t|) := by ring
      _ ≤ 64 * (Λ.moment 4 * Λ.latticeConst) * C * |s - s'| *
          (Λ.growthConst 4 * (1 + |t|) ^ 8) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring

variable (S)

lemma part_selfAdjoint (n : I) (j : ℕ) (s : ℝ) : IsSelfAdjoint (S.part V W n j s) := by
  cases j with
  | zero => exact IsSelfAdjoint.zero 𝔅
  | succ r =>
    refine integral_mem_submodule (P := selfAdjoint.submodule ℝ 𝔅)
      (isClosed_eq (by fun_prop) continuous_id) fun t => ?_
    refine (selfAdjoint.submodule ℝ 𝔅).smul_mem _ ?_
    have h1 := ((S.restrict fun m => Λ.supp m ⊆ Λ.sites (Λ.base n) r).slice s).flow_star
      (A := V.term n s) (V.term_mem_quasi n s) t
    rw [(V.selfAdjoint n s).star_eq] at h1
    exact h1.symm

lemma part_mem (n : I) {j r : ℕ} (hj : j ≤ r + 1) (s : ℝ) :
    S.part V W n j s ∈ Λ.loc (zone Λ (n, r)) := by
  cases j with
  | zero => exact zero_mem _
  | succ i =>
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.succ_le_succ_iff.mp hj
    refine integral_mem_submodule
      (P := (Λ.loc (zone Λ (n, r))).toSubalgebra.toSubmodule.restrictScalars ℝ)
      (Λ.loc_closed _) fun t => ?_
    refine Submodule.smul_mem _ _ ?_
    refine S.flow_restrict_mem (Z := zone Λ (n, r)) (fun x hx => ?_)
      (Λ.loc_mono _ _ Finset.subset_union_left (V.term_mem n s)) s t
    refine Finset.mem_union_right _ (LatticeSystem.mem_sites.mpr ?_)
    exact (LatticeSystem.mem_sites.mp hx).trans hi

lemma commute_part (n : I) {j r : ℕ} (hj : j ≤ r + 1) (s : ℝ) {X : Finset ι}
    (hX : Disjoint (zone Λ (n, r)) X) {A : 𝔅} (hA : A ∈ Λ.loc X) :
    Commute (S.part V W n j s) A := by
  cases j with
  | zero => exact Commute.zero_left A
  | succ i =>
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.succ_le_succ_iff.mp hj
    refine integral_mem_submodule (P := commutantOf A) (isClosed_commutantOf A) fun t => ?_
    refine (commutantOf A).smul_mem _ ?_
    have hV : Commute (V.term n s) A :=
      V.comm n s X (Finset.disjoint_of_subset_left Finset.subset_union_left hX) A hA
    set S' := S.restrict fun m => Λ.supp m ⊆ Λ.sites (Λ.base n) i with hS'
    have hK : ∀ m, Commute (S'.term m s) A := fun m => by
      by_cases hm : Λ.supp m ⊆ Λ.sites (Λ.base n) i
      · refine S'.comm m s X (Finset.disjoint_of_subset_left (fun x hx => ?_) hX) A hA
        exact Finset.mem_union_right _ (LatticeSystem.mem_sites.mpr
          ((LatticeSystem.mem_sites.mp (hm hx)).trans hi))
      · rw [hS', S.restrict_neg (P := fun m => Λ.supp m ⊆ Λ.sites (Λ.base n) i) hm s]
        exact Commute.zero_left A
    refine (isClosed_commutantOf A).mem_of_tendsto
      ((S'.slice s).tendsto_flow (A := V.term n s) (V.term_mem_quasi n s) t)
      (Eventually.of_forall fun J => ?_)
    have hJ : Commute ((S'.slice s).gen J) A := Commute.sum_left _ _ _ fun m _ => hK m
    exact ((commute_expI hJ t).mul_left hV).mul_left (commute_expI hJ (-t))

/-! ## 6. The pieces as a system -/

/-- `sup_s ‖K_{n,r}(s)‖`. -/
noncomputable def pieceSup (W : ℝ → ℝ) (e : I × ℕ) : ℝ := ⨆ s, ‖S.piece V W e s‖

lemma pieceSup_nonneg (e : I × ℕ) : 0 ≤ S.pieceSup V W e := Real.iSup_nonneg fun _ => norm_nonneg _

lemma norm_piece_le_pieceSup (hW : HasMoments W) (e : I × ℕ) (s : ℝ) :
    ‖S.piece V W e s‖ ≤ S.pieceSup V W e :=
  le_ciSup (f := fun s => ‖S.piece V W e s‖)
    ⟨_, Set.forall_mem_range.mpr fun s => S.norm_piece_le V hW 0 e s⟩ s

lemma pieceSup_le (hW : HasMoments W) (k : ℕ) (e : I × ℕ) :
    S.pieceSup V W e ≤ pieceConst Λ W k * size Λ (k + 4) e.1 * ((1 + (e.2 : ℝ)) ^ k)⁻¹ :=
  ciSup_le fun s => S.norm_piece_le V hW k e s

omit [Nonempty I] in
lemma dist_zone_le (e : I × ℕ) {x : ι} (hx : x ∈ zone Λ e) :
    ‖Λ.pos x - Λ.base e.1‖ ≤ Λ.diam e.1 + e.2 := by
  have h1 := Λ.diam_nonneg e.1
  have h2 : (0 : ℝ) ≤ e.2 := Nat.cast_nonneg _
  rcases Finset.mem_union.mp hx with h | h
  · linarith [Λ.dist_base_le h]
  · linarith [LatticeSystem.mem_sites.mp h]

omit [Nonempty I] in
lemma card_zone_le (e : I × ℕ) : ((zone Λ e).card : ℝ) ≤
    (Λ.supp e.1).card * (1 + Λ.density) * (1 + (e.2 : ℝ)) ^ 2 := by
  have h2 : (0 : ℝ) ≤ e.2 := Nat.cast_nonneg _
  have h3 := Λ.card_le (Λ.base e.1) e.2 h2 (Λ.sites (Λ.base e.1) e.2)
    fun x hx => LatticeSystem.mem_sites.mp hx
  have h4 : ((zone Λ e).card : ℝ) ≤ (Λ.supp e.1).card + (Λ.sites (Λ.base e.1) e.2).card := by
    exact_mod_cast Finset.card_union_le _ _
  have h5 : (1 : ℝ) ≤ (Λ.supp e.1).card := by
    exact_mod_cast (Λ.supp_nonempty e.1).card_pos
  have h6 := Λ.density_nonneg
  have h7 : (1 : ℝ) ≤ (1 + (e.2 : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
  have h8 : ((Λ.supp e.1).card : ℝ) ≤ (Λ.supp e.1).card * (1 + (e.2 : ℝ)) ^ 2 :=
    le_mul_of_one_le_right (by positivity) h7
  have h9 : Λ.density * (1 + (e.2 : ℝ)) ^ 2 ≤
      (Λ.supp e.1).card * (Λ.density * (1 + (e.2 : ℝ)) ^ 2) :=
    le_mul_of_one_le_left (by positivity) h5
  calc ((zone Λ e).card : ℝ) ≤ _ := h4
    _ ≤ (Λ.supp e.1).card * (1 + (e.2 : ℝ)) ^ 2 +
        (Λ.supp e.1).card * (Λ.density * (1 + (e.2 : ℝ)) ^ 2) := by linarith
    _ = _ := by ring

/-- The moments of the pieces. -/
noncomputable def pieceMoment (Λ : LatticeSystem ι I 𝔅) (W : ℝ → ℝ) (D : ℕ) : ℝ :=
  pieceConst Λ W (D + 8) * (1 + Λ.density) * 2 ^ D *
    ((Λ.moment (2 * D + 16) * Λ.latticeConst) * ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹)

/-- One piece in the moment sum at the site `y`. -/
lemma piece_moment_le (hW : HasMoments W) (D : ℕ) {y : ι} {e : I × ℕ} (hy : y ∈ zone Λ e) :
    S.pieceSup V W e * (zone Λ e).card * (1 + 2 * (Λ.diam e.1 + e.2)) ^ D ≤
      pieceConst Λ W (D + 8) * (1 + Λ.density) * 2 ^ D *
        ((‖Λ.term e.1‖ * (Λ.supp e.1).card * (1 + Λ.diam e.1) ^ (2 * D + 16) *
          ((1 + ‖Λ.pos y - Λ.base e.1‖) ^ 4)⁻¹) * (((e.2 : ℝ) + 1) ^ 2)⁻¹) := by
  have h1 := S.pieceSup_le V hW (D + 8) e
  have h2 := card_zone_le (Λ := Λ) e
  have h3 := dist_zone_le e hy
  have h4 := Λ.diam_nonneg e.1
  have h5 : (0 : ℝ) ≤ e.2 := Nat.cast_nonneg _
  have h6 := Λ.density_nonneg
  have h7 := pieceConst_nonneg (Λ := Λ) (W := W) (D + 8)
  have h8 := norm_nonneg (Λ.term e.1)
  have h9 := S.pieceSup_nonneg V (W := W) e
  set P := pieceConst Λ W (D + 8)
  set a := ‖Λ.term e.1‖
  set c : ℝ := ((Λ.supp e.1).card : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + Λ.diam e.1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 + (e.2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 + ‖Λ.pos y - Λ.base e.1‖ := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    positivity
  have hu1 : 1 ≤ u := by linarith
  have hv1 : 1 ≤ v := by linarith
  have hwuv : w ≤ u * v := by
    have : 0 ≤ Λ.diam e.1 * e.2 := by positivity
    rw [hw, hu, hv]
    nlinarith
  have hdiam : 1 + 2 * (Λ.diam e.1 + e.2) ≤ 2 * (u * v) := by
    have : 0 ≤ Λ.diam e.1 * e.2 := by positivity
    rw [hu, hv]
    nlinarith
  rw [size, ← hu, ← hv] at h1
  rw [← hv] at h2
  rw [← hu, ← hw, add_comm (e.2 : ℝ) 1, ← hv]
  have i1 : (1 + 2 * (Λ.diam e.1 + e.2)) ^ D ≤ (2 * (u * v)) ^ D :=
    pow_le_pow_left₀ (by positivity) hdiam D
  have i2 : 1 ≤ (u * v) ^ 4 * (w ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hw0.le hwuv 4
  have i3 : v ^ 2 * v ^ D * v ^ 4 * (v ^ (D + 8))⁻¹ = (v ^ 2)⁻¹ := by
    have : v ^ (D + 8) = v ^ 2 * v ^ D * v ^ 4 * v ^ 2 := by ring
    rw [this]
    have hv0 : v ≠ 0 := by linarith
    field_simp
  have hX : S.pieceSup V W e * (zone Λ e).card * (1 + 2 * (Λ.diam e.1 + e.2)) ^ D ≤
      P * (a * u ^ (D + 8 + 4)) * (v ^ (D + 8))⁻¹ * (c * (1 + Λ.density) * v ^ 2) *
        (2 * (u * v)) ^ D := by
    refine mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) i1 (by positivity)
      (by positivity)
  refine hX.trans ((le_mul_of_one_le_right (by positivity) i2).trans (le_of_eq ?_))
  calc P * (a * u ^ (D + 8 + 4)) * (v ^ (D + 8))⁻¹ * (c * (1 + Λ.density) * v ^ 2) *
        (2 * (u * v)) ^ D * ((u * v) ^ 4 * (w ^ 4)⁻¹)
      = P * (1 + Λ.density) * 2 ^ D * ((a * c * u ^ (2 * D + 16) * (w ^ 4)⁻¹) *
        (v ^ 2 * v ^ D * v ^ 4 * (v ^ (D + 8))⁻¹)) := by ring
    _ = _ := by rw [i3]

lemma sum_piece_moment_le (hW : HasMoments W) (D : ℕ) (y : ι) (J : Finset (I × ℕ)) :
    ∑ e ∈ J with y ∈ zone Λ e,
      S.pieceSup V W e * (zone Λ e).card * (1 + 2 * (Λ.diam e.1 + e.2)) ^ D ≤
        pieceMoment Λ W D := by
  classical
  have h7 := pieceConst_nonneg (Λ := Λ) (W := W) (D + 8)
  have h6 := Λ.density_nonneg
  set f : I → ℝ := fun n => ‖Λ.term n‖ * (Λ.supp n).card * (1 + Λ.diam n) ^ (2 * D + 16) *
    ((1 + ‖Λ.pos y - Λ.base n‖) ^ 4)⁻¹ with hf
  set g : ℕ → ℝ := fun r => (((r : ℝ) + 1) ^ 2)⁻¹ with hg
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    have := Λ.diam_nonneg n
    rw [hf]
    positivity
  have hg0 : ∀ r, 0 ≤ g r := fun r => by
    rw [hg]
    positivity
  refine (Finset.sum_le_sum fun e he =>
    S.piece_moment_le V hW D (Finset.mem_filter.mp he).2).trans ?_
  rw [← Finset.mul_sum, pieceMoment]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ e ∈ J with y ∈ zone Λ e, f e.1 * g e.2
      ≤ ∑ e ∈ J.image Prod.fst ×ˢ J.image Prod.snd, f e.1 * g e.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset _ _).trans Finset.subset_product)
          fun e _ _ => mul_nonneg (hf0 _) (hg0 _)
    _ = (∑ n ∈ J.image Prod.fst, f n) * ∑ r ∈ J.image Prod.snd, g r := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ _ := by
        refine mul_le_mul (Λ.sum_base_le (2 * D + 16) (Λ.pos y) _)
          (summable_shell.sum_le_tsum _ fun r _ => hg0 r) (Finset.sum_nonneg fun r _ => hg0 r) ?_
        exact mul_nonneg (Λ.moment_nonneg' _) Λ.latticeConst_nonneg

/-- The dominating system of the pieces, on the same sites and local algebras. -/
noncomputable def pieceLattice (hW : HasMoments W) : LatticeSystem ι (I × ℕ) 𝔅 where
  pos := Λ.pos
  density := Λ.density
  card_le := Λ.card_le
  loc := Λ.loc
  loc_closed := Λ.loc_closed
  loc_mono := Λ.loc_mono
  term e := S.pieceSup V W e • (1 : 𝔅)
  supp := zone Λ
  diam e := 2 * (Λ.diam e.1 + e.2)
  selfAdjoint e := (IsSelfAdjoint.all _).smul (.one 𝔅)
  supp_nonempty e := (Λ.supp_nonempty e.1).mono Finset.subset_union_left
  dist_le e x hx y hy := by
    have h1 := dist_zone_le e hx
    have h2 := dist_zone_le e hy
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Λ.pos x) (Λ.base e.1) (Λ.pos y)
    rw [norm_sub_rev (Λ.base e.1)] at h3
    linarith
  term_mem e := by
    rw [← Complex.coe_smul]
    exact (Λ.loc _).smul_mem (one_mem _) _
  comm e X _ A _ := (Commute.one_left A).smul_left _
  moment := pieceMoment Λ W
  moment_le D y J := by
    refine le_trans (Finset.sum_le_sum fun e _ => ?_) (S.sum_piece_moment_le V hW D y J)
    have h1 := Λ.diam_nonneg e.1
    have h2 : ‖S.pieceSup V W e • (1 : 𝔅)‖ ≤ S.pieceSup V W e := by
      rw [norm_smul, Real.norm_of_nonneg (S.pieceSup_nonneg V e)]
      refine mul_le_of_le_one_right (S.pieceSup_nonneg V e) ?_
      rcases subsingleton_or_nontrivial 𝔅 with h | h
      · rw [Subsingleton.elim (1 : 𝔅) 0, norm_zero]
        exact zero_le_one
      · exact CStarRing.norm_one.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
      (by positivity)

variable {S} in
/-- **The filtered generator as a system of local terms.** -/
noncomputable def filtered (hW : HasMoments W) (hS : S.IsLip) (hV : V.IsLip) :
    TimeSystem (S.pieceLattice V hW) where
  term := S.piece V W
  continuous e := (hS.continuous_part V hV hW e.1 _).sub (hS.continuous_part V hV hW e.1 _)
  selfAdjoint e s := (S.part_selfAdjoint V e.1 _ s).sub (S.part_selfAdjoint V e.1 _ s)
  norm_le e s := by
    rcases subsingleton_or_nontrivial 𝔅 with h | h
    · rw [Subsingleton.elim (S.piece V W e s) 0, norm_zero]
      exact norm_nonneg _
    · change _ ≤ ‖S.pieceSup V W e • (1 : 𝔅)‖
      rw [norm_smul, CStarRing.norm_one, mul_one, Real.norm_of_nonneg (S.pieceSup_nonneg V e)]
      exact S.norm_piece_le_pieceSup V hW e s
  term_mem e s := sub_mem (S.part_mem V e.1 le_rfl s) (S.part_mem V e.1 (Nat.le_succ _) s)
  comm e s X hX A hA := (S.commute_part V e.1 le_rfl s hX hA).sub_left
    (S.commute_part V e.1 (Nat.le_succ _) s hX hA)

/-- Localization for the pieces and for the original system is the same notion. -/
lemma locBd_pieceLattice {hW : HasMoments W} {p : ℂ} {D : ℕ} {C : ℝ} {A : 𝔅} :
    (S.pieceLattice V hW).LocBd p D C A ↔ Λ.LocBd p D C A :=
  ⟨fun h => ⟨h.pos, h.norm_le, h.far_le⟩, fun h => ⟨h.pos, h.norm_le, h.far_le⟩⟩

lemma pieceLattice_quasi (hW : HasMoments W) : (S.pieceLattice V hW).quasi = Λ.quasi := rfl

end TimeSystem

end LaughlinFQHE.Abstract
