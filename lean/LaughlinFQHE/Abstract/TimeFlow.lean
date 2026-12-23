/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.TimeLR

/-!
# Flows with a time-dependent generator

For a `TimeSystem` the automorphisms `A ↦ W_J(s) A W_J(s)*`, `|s| ≤ 1`, of finite sets `J` of terms
converge on the quasi-local algebra, together with their inverses. Both keep localized observables,
uniformly in `J`. The limits are *-automorphisms that are inverse to each other.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology
open Filter

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-! ## 1. Limits of conjugations with unitaries -/

section ConjLim

variable {κ : Type*} (l : Filter κ) (u : κ → 𝔅)

/-- The limit of `u_j A u_j*`. -/
noncomputable def conjLim (A : 𝔅) : 𝔅 := limUnder l fun j => u j * A * star (u j)

/-- The unitaries `u_j` have a limit of conjugations on the *-algebra `Q`, which it leaves
invariant. -/
structure ConjConverges (Q : StarSubalgebra ℂ 𝔅) : Prop where
  unit : ∀ j, u j ∈ unitary 𝔅
  exists_lim : ∀ A ∈ Q, ∃ L ∈ Q, Tendsto (fun j => u j * A * star (u j)) l (𝓝 L)

variable {l u} [l.NeBot] {Q : StarSubalgebra ℂ 𝔅} {A B : 𝔅}

namespace ConjConverges

lemma tendsto (h : ConjConverges l u Q) (hA : A ∈ Q) :
    Tendsto (fun j => u j * A * star (u j)) l (𝓝 (conjLim l u A)) := by
  obtain ⟨L, -, hL⟩ := h.exists_lim A hA
  exact tendsto_nhds_limUnder ⟨L, hL⟩

lemma mem (h : ConjConverges l u Q) (hA : A ∈ Q) : conjLim l u A ∈ Q := by
  obtain ⟨L, hLQ, hL⟩ := h.exists_lim A hA
  rwa [tendsto_nhds_unique (h.tendsto hA) hL]

lemma norm_eq (h : ConjConverges l u Q) (hA : A ∈ Q) : ‖conjLim l u A‖ = ‖A‖ := by
  refine tendsto_nhds_unique (h.tendsto hA).norm ?_
  simp only [norm_conj_unitary (h.unit _)]
  exact tendsto_const_nhds

lemma map_add (h : ConjConverges l u Q) (hA : A ∈ Q) (hB : B ∈ Q) :
    conjLim l u (A + B) = conjLim l u A + conjLim l u B := by
  refine tendsto_nhds_unique (h.tendsto (add_mem hA hB)) ?_
  simp only [mul_add, add_mul]
  exact (h.tendsto hA).add (h.tendsto hB)

lemma map_sub (h : ConjConverges l u Q) (hA : A ∈ Q) (hB : B ∈ Q) :
    conjLim l u (A - B) = conjLim l u A - conjLim l u B := by
  refine tendsto_nhds_unique (h.tendsto (sub_mem hA hB)) ?_
  simp only [mul_sub, sub_mul]
  exact (h.tendsto hA).sub (h.tendsto hB)

lemma map_smul (h : ConjConverges l u Q) (hA : A ∈ Q) (c : ℂ) :
    conjLim l u (c • A) = c • conjLim l u A := by
  refine tendsto_nhds_unique (h.tendsto (Q.smul_mem hA c)) ?_
  simp only [mul_smul_comm, smul_mul_assoc]
  exact (h.tendsto hA).const_smul c

lemma map_mul (h : ConjConverges l u Q) (hA : A ∈ Q) (hB : B ∈ Q) :
    conjLim l u (A * B) = conjLim l u A * conjLim l u B := by
  refine tendsto_nhds_unique (h.tendsto (mul_mem hA hB)) ?_
  refine ((h.tendsto hA).mul (h.tendsto hB)).congr fun j => ?_
  calc u j * A * star (u j) * (u j * B * star (u j))
      = u j * A * (star (u j) * u j) * B * star (u j) := by simp only [mul_assoc]
    _ = u j * (A * B) * star (u j) := by
        rw [(Unitary.mem_iff.mp (h.unit j)).1, mul_one, mul_assoc (u j)]

lemma map_star (h : ConjConverges l u Q) (hA : A ∈ Q) :
    conjLim l u (star A) = star (conjLim l u A) := by
  refine tendsto_nhds_unique (h.tendsto (star_mem hA)) ?_
  refine (h.tendsto hA).star.congr fun j => ?_
  simp only [star_mul, star_star, mul_assoc]

/-- The limits for `u_j` and `u_j*` are inverse to each other. -/
lemma left_inv (h : ConjConverges l u Q) (h' : ConjConverges l (fun j => star (u j)) Q)
    (hA : A ∈ Q) : conjLim l (fun j => star (u j)) (conjLim l u A) = A := by
  refine tendsto_nhds_unique (h'.tendsto (h.mem hA)) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (h.tendsto hA)).congr fun j => ?_
  have h1 : star (u j) * conjLim l u A * star (star (u j)) - A =
      -(star (u j) * (u j * A * star (u j) - conjLim l u A) * star (star (u j))) := by
    have h2 := (Unitary.mem_iff.mp (h.unit j)).1
    have h3 : star (u j) * (u j * A * star (u j)) * u j = A := by
      calc star (u j) * (u j * A * star (u j)) * u j
          = (star (u j) * u j) * A * (star (u j) * u j) := by simp only [mul_assoc]
        _ = A := by rw [h2, one_mul, mul_one]
    rw [star_star, mul_sub, sub_mul, h3]
    abel
  rw [h1, norm_neg, norm_conj_unitary (h'.unit j)]

/-- The limit as a *-automorphism of an invariant *-algebra `S ⊆ Q`. -/
noncomputable def equiv (h : ConjConverges l u Q) (h' : ConjConverges l (fun j => star (u j)) Q)
    (S : StarSubalgebra ℂ 𝔅) (hS : S ≤ Q) (hinv : ∀ A ∈ S, conjLim l u A ∈ S)
    (hinv' : ∀ A ∈ S, conjLim l (fun j => star (u j)) A ∈ S) : S ≃⋆ₐ[ℂ] S where
  toFun A := ⟨conjLim l u A, hinv A A.2⟩
  invFun A := ⟨conjLim l (fun j => star (u j)) A, hinv' A A.2⟩
  left_inv A := Subtype.ext (h.left_inv h' (hS A.2))
  right_inv A := Subtype.ext <| by
    have h2 : ConjConverges l (fun j => star (star (u j))) Q := by simpa only [star_star] using h
    have h3 := h'.left_inv h2 (hS A.2)
    simpa only [star_star] using h3
  map_mul' A B := Subtype.ext (h.map_mul (hS A.2) (hS B.2))
  map_add' A B := Subtype.ext (h.map_add (hS A.2) (hS B.2))
  map_star' A := Subtype.ext (h.map_star (hS A.2))
  map_smul' c A := Subtype.ext (h.map_smul (hS A.2) c)

end ConjConverges

end ConjLim

/-! ## 2. Locality of the flow of a time-dependent system -/

namespace TimeSystem

variable {ι I : Type*} [DecidableEq ι] {Λ : LatticeSystem ι I 𝔅} (S : TimeSystem Λ)

lemma abs_one_le : |(1 : ℝ)| ≤ 1 := by rw [abs_one]

/-- The propagator started at the time `s`. -/
lemma isPropagator_reparam {J : Finset I} {W : ℝ → 𝔅} (hW : IsPropagator (S.gen J) W) (T : ℝ)
    {σ : ℝ} (hσ : |σ| ≤ 1) :
    IsPropagator ((S.reparam T hσ).gen J) fun r => star (W T) * W (T + σ * r) := by
  rw [reparam_gen]
  exact hW.reparam T σ

/-- Adding terms changes `W(t) A W(t)*`, `0 ≤ t ≤ 1`, by at most the weight of the new terms on the
support of `A`. -/
lemma norm_dress_sub_le [DecidableEq I] (D : ℕ) {J J' : Finset I} (h : J ⊆ J') {W W' : ℝ → 𝔅}
    (hW : IsPropagator (S.gen J) W) (hW' : IsPropagator (S.gen J') W') {X : Finset ι} {A : 𝔅}
    (hA : A ∈ Λ.loc X) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖W' t * A * star (W' t) - W t * A * star (W t)‖ ≤
      ∑ n ∈ J' \ J, Λ.shortConst D * ‖A‖ * (‖Λ.term n‖ * ∑ x ∈ X, Λ.weight D n x) := by
  set B : ℝ := ∑ n ∈ J' \ J, Λ.shortConst D * ‖A‖ * (‖Λ.term n‖ * ∑ x ∈ X, Λ.weight D n x) with hB
  have hK := S.gen_selfAdjoint J
  have hK' := S.gen_selfAdjoint J'
  set Y : 𝔅 := W t * A * star (W t) with hY
  let C : ℝ → 𝔅 := fun s => star (W s) * Y * W s
  have hC : ∀ s, HasDerivAt C (-(Complex.I • (S.gen J s * C s - C s * S.gen J s))) s := fun s => by
    refine (((hW.hasDerivAt_star hK s).mul_const Y).mul (hW.deriv s)).congr_deriv ?_
    simp only [C, smul_mul_assoc, mul_smul_comm, neg_mul, smul_sub, mul_assoc]
    abel
  let g : ℝ → 𝔅 := fun s => W' s * C s * star (W' s)
  have hg : ∀ s, HasDerivAt g (Complex.I • (W' s * ((S.gen J' s - S.gen J s) * C s -
      C s * (S.gen J' s - S.gen J s)) * star (W' s))) s := fun s => by
    refine (((hW'.deriv s).mul (hC s)).mul (hW'.hasDerivAt_star hK' s)).congr_deriv ?_
    simp only [Pi.mul_apply]
    generalize C s = Z
    simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, mul_sub, sub_mul, add_mul,
      smul_sub, mul_assoc]
    abel
  have hdiff : ∀ s, S.gen J' s - S.gen J s = ∑ n ∈ J' \ J, S.term n s := fun s => by
    rw [gen, gen, ← Finset.sum_sdiff h, add_sub_cancel_right]
  have hbound : ∀ s, 0 ≤ s → s ≤ t → ‖(S.gen J' s - S.gen J s) * C s -
      C s * (S.gen J' s - S.gen J s)‖ ≤ B := fun s hs hst => by
    rw [hdiff, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    have h1 := (S.reparam s abs_one_le).short_time D J (S.isPropagator_reparam hW s abs_one_le) hA
      n 0 (t := t - s) (by linarith) (by linarith)
    have h2 : (S.reparam s abs_one_le).term n 0 = S.term n s := by
      change (1 : ℝ) • S.term n (s + 1 * 0) = _
      rw [one_smul, mul_zero, add_zero]
    have h3 : s + 1 * (t - s) = t := by ring
    simp only [h2, h3] at h1
    refine le_of_eq_of_le (congrArg norm ?_) h1
    simp only [C, hY, star_mul, star_star, mul_assoc]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbound 0 le_rfl ht)
  have h1 : ‖g t - g 0‖ ≤ B * (t - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun s => Complex.I • (W' s *
      ((S.gen J' s - S.gen J s) * C s - C s * (S.gen J' s - S.gen J s)) * star (W' s)))
      (fun s _ => (hg s).hasDerivWithinAt) (fun s hs => ?_) t ⟨ht, le_rfl⟩
    rw [norm_smul, Complex.norm_I, one_mul, hW'.norm_dress]
    exact hbound s hs.1 hs.2.le
  have h2 : g t = W' t * A * star (W' t) := by
    have h3 : C t = A := by
      simp only [C, hY]
      calc star (W t) * (W t * A * star (W t)) * W t
          = (star (W t) * W t) * A * (star (W t) * W t) := by simp only [mul_assoc]
        _ = A := by rw [hW.star_mul_self, one_mul, mul_one]
    simp only [g, h3]
  have h3 : g 0 = Y := by
    simp only [g, C, hW.zero, hW'.zero, star_one, one_mul, mul_one]
  rw [h2, h3, sub_zero] at h1
  exact h1.trans (by nlinarith)

variable [Nonempty I]

/-- One unit of time, as for time-independent systems. -/
lemma exists_cut (k : ℕ) (J : Finset I) {W : ℝ → 𝔅} (hW : IsPropagator (S.gen J) W) {p : ℂ}
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) {A : 𝔅} (hA : A ∈ Λ.loc (Λ.sites p r)) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ B ∈ Λ.loc (Λ.sites p (r + R)), ‖B‖ = ‖A‖ ∧ ‖W t * A * star (W t) - B‖ ≤
      Λ.cutConst k * ‖A‖ * (1 + r) ^ 2 * ((1 + R) ^ k)⁻¹ := by
  classical
  set J₀ := J.filter fun n => Λ.supp n ⊆ Λ.sites p (r + R) with hJ₀
  have hm := Λ.moment_nonneg' (k + 4)
  have hl := Λ.latticeConst_nonneg
  have hs := Λ.shortConst_nonneg (k + 4)
  obtain ⟨V, hV0, hVu, hVd, hVm⟩ := exists_propagator (S.continuous_gen J₀) (S.gen_selfAdjoint J₀)
  have hV : IsPropagator (S.gen J₀) V := ⟨hV0, hVu, hVd⟩
  have hVloc := hVm (Λ.loc (Λ.sites p (r + R))) (Λ.loc_closed _)
    (S.gen_mem J₀ fun n hn => (Finset.mem_filter.mp hn).2) t
  have hA' : A ∈ Λ.loc (Λ.sites p (r + R)) := by
    refine Λ.loc_mono _ _ (fun x hx => ?_) hA
    rw [LatticeSystem.mem_sites] at hx ⊢
    linarith
  refine ⟨V t * A * star (V t), mul_mem (mul_mem hVloc hA') (star_mem hVloc), hV.norm_dress t A, ?_⟩
  refine (S.norm_dress_sub_le (k + 4) (Finset.filter_subset _ _) hV hW hA ht ht1).trans ?_
  have h1 : ∀ x ∈ Λ.sites p r, ∑ n ∈ J \ J₀, ‖Λ.term n‖ * Λ.weight (k + 4) n x ≤
      Λ.moment (k + 4) * Λ.latticeConst * ((1 + R) ^ k)⁻¹ := by
    intro x hx
    refine Λ.sum_wt_far k (J \ J₀) (Λ.pos x) hR fun n hn => ?_
    rw [Finset.mem_sdiff, hJ₀, Finset.mem_filter, not_and] at hn
    obtain ⟨y, hy1, hy2⟩ := Finset.not_subset.mp (hn.2 hn.1)
    refine ⟨y, hy1, ?_⟩
    rw [LatticeSystem.mem_sites, not_le] at hy2
    rw [LatticeSystem.mem_sites] at hx
    have h2 := norm_sub_le_norm_sub_add_norm_sub (Λ.pos y) (Λ.pos x) p
    rw [norm_sub_rev (Λ.pos y) (Λ.pos x)] at h2
    linarith
  have h2 : ∑ n ∈ J \ J₀, Λ.shortConst (k + 4) * ‖A‖ *
      (‖Λ.term n‖ * ∑ x ∈ Λ.sites p r, Λ.weight (k + 4) n x) =
      Λ.shortConst (k + 4) * ‖A‖ *
        ∑ x ∈ Λ.sites p r, ∑ n ∈ J \ J₀, ‖Λ.term n‖ * Λ.weight (k + 4) n x := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
  rw [h2]
  have h3 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [nsmul_eq_mul] at h3
  have h4 : ((Λ.sites p r).card : ℝ) ≤ Λ.density * (1 + r) ^ 2 :=
    Λ.card_le p r hr _ fun x hx => LatticeSystem.mem_sites.mp hx
  have h5 := h3.trans (mul_le_mul_of_nonneg_right h4
    (by positivity : 0 ≤ Λ.moment (k + 4) * Λ.latticeConst * ((1 + R) ^ k)⁻¹))
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  rw [LatticeSystem.cutConst]
  ring

/-- The growth of the localization constants under the flow. -/
noncomputable def flowGrowth (Λ : LatticeSystem ι I 𝔅) (D : ℕ) : ℝ :=
  2 * 2 ^ D + 3 * Λ.cutConst (D + 2) * 2 ^ (D + 2)

lemma one_le_flowGrowth (D : ℕ) : 1 ≤ flowGrowth Λ D := by
  have h1 : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have h2 := Λ.cutConst_nonneg (D + 2)
  have h3 : 0 ≤ 3 * Λ.cutConst (D + 2) * 2 ^ (D + 2) := by positivity
  unfold flowGrowth
  linarith

/-- **The flow keeps localized observables,** uniformly in the finite set and in `0 ≤ t ≤ 1`. -/
theorem locBd_dress {D : ℕ} (J : Finset I) {W : ℝ → 𝔅} (hW : IsPropagator (S.gen J) W) {p : ℂ}
    {C : ℝ} {A : 𝔅} (h : Λ.LocBd p D C A) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Λ.LocBd p D (flowGrowth Λ D * C) (W t * A * star (W t)) := by
  have hC := h.pos
  have hc := Λ.cutConst_nonneg (D + 2)
  have hg := one_le_flowGrowth (Λ := Λ) D
  refine ⟨by positivity, ?_, fun ρ hρ => ?_⟩
  · rw [hW.norm_dress]
    exact h.norm_le.trans (le_mul_of_one_le_left hC.le hg)
  · obtain ⟨B, hB, hAB⟩ := h.exists_near (r := ρ / 2) (by positivity)
    obtain ⟨B', hB', -, hBB'⟩ := S.exists_cut (D + 2) J hW (r := ρ / 2) (R := ρ / 2)
      (by positivity) (by positivity) hB ht ht1
    rw [add_halves] at hB'
    have hBn : ‖B‖ ≤ 3 * C := by
      have h1 : ‖B‖ ≤ ‖A‖ + ‖A - B‖ := by
        have := norm_sub_le A (A - B)
        rwa [sub_sub_cancel] at this
      have h2 : ((1 + ρ / 2) ^ D)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      have h3 := h.norm_le
      nlinarith
    have i1 : ((1 + ρ / 2) ^ D)⁻¹ ≤ 2 ^ D * ((1 + ρ) ^ D)⁻¹ :=
      inv_pow_le_of_le_mul (by positivity) (by positivity) (by linarith) D
    have i2 : ((1 + ρ / 2) ^ (D + 2))⁻¹ ≤ 2 ^ (D + 2) * ((1 + ρ) ^ (D + 2))⁻¹ :=
      inv_pow_le_of_le_mul (by positivity) (by positivity) (by linarith) (D + 2)
    have i3 : (1 + ρ) ^ 2 * ((1 + ρ) ^ (D + 2))⁻¹ = ((1 + ρ) ^ D)⁻¹ := by
      rw [pow_add]
      field_simp
    have i4 : (1 + ρ / 2) ^ 2 ≤ (1 + ρ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine (Λ.far_le_of_mem hB').trans ?_
    have h1 : W t * A * star (W t) - B' =
        W t * (A - B) * star (W t) + (W t * B * star (W t) - B') := by
      rw [mul_sub, sub_mul]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [hW.norm_dress]
    have h2 : 2 * (C * ((1 + ρ / 2) ^ D)⁻¹) ≤ 2 * (C * (2 ^ D * ((1 + ρ) ^ D)⁻¹)) := by gcongr
    have h3 : Λ.cutConst (D + 2) * ‖B‖ * (1 + ρ / 2) ^ 2 * ((1 + ρ / 2) ^ (D + 2))⁻¹ ≤
        Λ.cutConst (D + 2) * (3 * C) * (1 + ρ) ^ 2 *
          (2 ^ (D + 2) * ((1 + ρ) ^ (D + 2))⁻¹) := by gcongr
    calc _ ≤ 2 * (C * (2 ^ D * ((1 + ρ) ^ D)⁻¹)) + Λ.cutConst (D + 2) * (3 * C) * (1 + ρ) ^ 2 *
            (2 ^ (D + 2) * ((1 + ρ) ^ (D + 2))⁻¹) :=
          add_le_add (hAB.trans h2) (hBB'.trans h3)
      _ = 2 * (C * (2 ^ D * ((1 + ρ) ^ D)⁻¹)) + 3 * Λ.cutConst (D + 2) * 2 ^ (D + 2) *
          C * ((1 + ρ) ^ 2 * ((1 + ρ) ^ (D + 2))⁻¹) := by ring
      _ = _ := by rw [i3, flowGrowth]; ring

/-! ## 3. Convergence -/

/-- The flows of the finite systems converge on the quasi-local algebra, for `0 ≤ t ≤ 1`. -/
theorem exists_tendsto_dress {W : Finset I → ℝ → 𝔅} (hW : ∀ J, IsPropagator (S.gen J) (W J))
    {A : 𝔅} (hA : A ∈ Λ.quasi) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ L, Tendsto (fun J => W J t * A * star (W J t)) atTop (𝓝 L) := by
  classical
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨X, B, hB, hAB⟩ := Λ.exists_local hA (ε := ε / 3) (by positivity)
  have hsum : Summable fun n => Λ.shortConst 4 * ‖B‖ *
      (‖Λ.term n‖ * ∑ x ∈ X, Λ.weight 4 n x) := by
    refine Summable.mul_left _ ?_
    refine summable_of_sum_le (c := X.card • (Λ.moment 4 * Λ.latticeConst))
      (fun n => mul_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun x _ => (Λ.weight_pos 4 n x).le)) fun J => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_card_nsmul _ _ _ fun x _ => Λ.sum_wt_near J (Λ.pos x)
  obtain ⟨J, hJ⟩ := summable_iff_vanishing_norm.mp hsum (ε / 3) (by positivity)
  refine ⟨J, fun J' hJ' => ?_⟩
  have h1 := (S.norm_dress_sub_le 4 hJ' (hW J) (hW J') hB ht ht1).trans_lt
    ((le_abs_self _).trans_lt (hJ _ Finset.sdiff_disjoint))
  have h2 : W J' t * A * star (W J' t) - W J t * A * star (W J t) =
      W J' t * (A - B) * star (W J' t) + (W J' t * B * star (W J' t) - W J t * B * star (W J t)) -
        W J t * (A - B) * star (W J t) := by
    simp only [mul_sub, sub_mul]
    abel
  rw [dist_eq_norm, h2]
  refine (norm_sub_le _ _).trans_lt ?_
  have h3 := norm_add_le (W J' t * (A - B) * star (W J' t))
    (W J' t * B * star (W J' t) - W J t * B * star (W J t))
  rw [(hW J').norm_dress] at h3
  rw [(hW J).norm_dress]
  linarith

omit [Nonempty I] in
lemma gen_mem_quasi (J : Finset I) (s : ℝ) : S.gen J s ∈ Λ.quasi :=
  sum_mem fun n _ => Λ.mem_quasi_of_mem_loc (S.term_mem n s)

omit [Nonempty I] in
/-- A propagator lies in every closed *-algebra that contains its generator. -/
lemma propagator_mem {J : Finset I} {W : ℝ → 𝔅} (hW : IsPropagator (S.gen J) W)
    {Q : StarSubalgebra ℂ 𝔅} (hQ : IsClosed (Q : Set 𝔅)) (h : ∀ s, S.gen J s ∈ Q) (s : ℝ) :
    W s ∈ Q := by
  obtain ⟨V, hV0, hVu, hVd, hVm⟩ := exists_propagator (S.continuous_gen J) (S.gen_selfAdjoint J)
  have hV : IsPropagator (S.gen J) V := ⟨hV0, hVu, hVd⟩
  have h1 : ∀ r, HasDerivAt (fun r => W r * star (V r)) 0 r := fun r => by
    refine ((hW.deriv r).mul (hV.hasDerivAt_star (S.gen_selfAdjoint J) r)).congr_deriv ?_
    simp only [smul_mul_assoc, mul_smul_comm, mul_neg, mul_assoc]
    abel
  have h2 := is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv) s 0
  simp only [hW.zero, hV.zero, star_one, mul_one] at h2
  have h3 : W s = V s := by
    calc W s = W s * star (V s) * V s := by rw [mul_assoc, hV.star_mul_self, mul_one]
      _ = V s := by rw [h2, one_mul]
  rw [h3]
  exact hVm Q hQ h s

/-- **The flow and its inverse at the time `s`, `|s| ≤ 1`:** both nets of conjugations converge on the
quasi-local algebra, and both keep localized observables uniformly in the finite set. -/
theorem conjConverges {W : Finset I → ℝ → 𝔅} (hW : ∀ J, IsPropagator (S.gen J) (W J)) {s : ℝ}
    (hs : |s| ≤ 1) :
    (ConjConverges atTop (fun J => W J s) Λ.quasi ∧
      ConjConverges atTop (fun J => star (W J s)) Λ.quasi) ∧
    ∀ (J : Finset I) (D : ℕ) (p : ℂ) (C : ℝ) (A : 𝔅), Λ.LocBd p D C A →
      Λ.LocBd p D (flowGrowth Λ D * C) (W J s * A * star (W J s)) ∧
      Λ.LocBd p D (flowGrowth Λ D * C) (star (W J s) * A * W J s) := by
  have hWs : ∀ J, W J s ∈ Λ.quasi := fun J =>
    S.propagator_mem (hW J) Λ.quasi_closed (S.gen_mem_quasi J) s
  have hneg : |(-1 : ℝ)| ≤ 1 := by rw [abs_neg, abs_one]
  -- the three systems: direction of `s`, and the reversed time from `s` on
  obtain ⟨σ, hσ, hσs, hσ1⟩ : ∃ σ : ℝ, |σ| ≤ 1 ∧ σ * |s| = s ∧ |-σ| ≤ 1 := by
    rcases le_total 0 s with h | h
    · exact ⟨1, abs_one_le, by rw [one_mul, abs_of_nonneg h], hneg⟩
    · exact ⟨-1, hneg, by rw [abs_of_nonpos h]; ring, by rw [neg_neg]; exact abs_one_le⟩
  have hs0 := abs_nonneg s
  have hF := fun J => S.isPropagator_reparam (hW J) 0 hσ
  have hR := fun J => S.isPropagator_reparam (hW J) s hσ1
  have eF : ∀ J, star (W J 0) * W J (0 + σ * |s|) = W J s := fun J => by
    rw [(hW J).zero, star_one, one_mul, zero_add, hσs]
  have eR : ∀ J, star (W J s) * W J (s + -σ * |s|) = star (W J s) := fun J => by
    have h1 : s + -σ * |s| = 0 := by rw [neg_mul, hσs, add_neg_cancel]
    rw [h1, (hW J).zero, mul_one]
  refine ⟨⟨⟨fun J => (hW J).unit s, fun A hA => ?_⟩, ⟨fun J => Unitary.star_mem ((hW J).unit s),
    fun A hA => ?_⟩⟩, fun J D p C A hA => ⟨?_, ?_⟩⟩
  · obtain ⟨L, hL⟩ := (S.reparam 0 hσ).exists_tendsto_dress hF hA hs0 hs
    simp only [eF] at hL
    exact ⟨L, Λ.quasi_closed.mem_of_tendsto hL (Eventually.of_forall fun J =>
      mul_mem (mul_mem (hWs J) hA) (star_mem (hWs J))), hL⟩
  · obtain ⟨L, hL⟩ := (S.reparam s hσ1).exists_tendsto_dress hR hA hs0 hs
    simp only [eR] at hL
    exact ⟨L, Λ.quasi_closed.mem_of_tendsto hL (Eventually.of_forall fun J =>
      mul_mem (mul_mem (star_mem (hWs J)) hA) (star_mem (star_mem (hWs J)))), hL⟩
  · have h1 := (S.reparam 0 hσ).locBd_dress J (hF J) hA hs0 hs
    rwa [eF] at h1
  · have h1 := (S.reparam s hσ1).locBd_dress J (hR J) hA hs0 hs
    rwa [eR, star_star] at h1

end TimeSystem

end LaughlinFQHE.Abstract
