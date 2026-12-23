/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.LiebRobinson

/-!
# Short-time locality of lattice systems with rapidly decaying interactions

Sites with positions in the plane and at most quadratic density, local algebras, and self-adjoint
even terms `K n` with all moments. For times `|t| ≤ 1` the evolution of a local observable, generated
by any finite set of terms, stays local up to errors that decay faster than every power, and the
finite systems converge.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators

variable {𝔅 : Type*} [CStarAlgebra 𝔅]

/-! ## 1. Comparing two evolutions -/

lemma evolve_neg (K : 𝔅) (t : ℝ) (A : 𝔅) : evolve (-K) t A = evolve K (-t) A := by
  have h : ∀ s : ℝ, expI (-K) s = expI K (-s) := fun s => by
    rw [expI, expI, smul_neg, smul_neg, neg_smul]
  rw [evolve, evolve, h, h, neg_neg]

lemma evolve_sub (K : 𝔅) (t : ℝ) (A B : 𝔅) :
    evolve K t (A - B) = evolve K t A - evolve K t B := by
  simp only [evolve, mul_sub, sub_mul]

lemma evolve_evolve_neg (K : 𝔅) (t : ℝ) (A : 𝔅) : evolve K t (evolve K (-t) A) = A := by
  simp only [evolve, neg_neg]
  calc expI K t * (expI K (-t) * A * expI K t) * expI K (-t)
      = (expI K t * expI K (-t)) * A * (expI K t * expI K (-t)) := by simp only [mul_assoc]
    _ = A := by rw [expI_mul_neg, one_mul, mul_one]

lemma evolve_add (K : 𝔅) (s t : ℝ) (A : 𝔅) : evolve K (s + t) A = evolve K s (evolve K t A) := by
  simp only [evolve]
  rw [expI_add, neg_add, add_comm (-s), expI_add]
  simp only [mul_assoc]

lemma hasDerivAt_evolve (K : 𝔅) (t : ℝ) (A : 𝔅) :
    HasDerivAt (fun s => evolve K s A)
      (Complex.I • (K * evolve K t A - evolve K t A * K)) t := by
  have h1 : HasDerivAt (fun s => expI K (-s)) (-(expI K (-t) * (Complex.I • K))) t := by
    refine ((hasDerivAt_expI K (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    simp
  refine (((hasDerivAt_expI' K t).mul_const A).mul h1).congr_deriv ?_
  simp only [evolve, smul_mul_assoc, mul_smul_comm, mul_neg, smul_sub, mul_assoc]
  abel

/-- Duhamel: two evolutions of `A` differ by at most the time integral of `[K - L, τ^L_s(A)]`. -/
lemma norm_evolve_sub_le {K L A : 𝔅} (hK : IsSelfAdjoint K) {c t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s, 0 ≤ s → s ≤ t → ‖(K - L) * evolve L s A - evolve L s A * (K - L)‖ ≤ c) :
    ‖evolve K t A - evolve L t A‖ ≤ c * t := by
  let f : ℝ → 𝔅 := fun s => evolve K (-s) (evolve L s A)
  have hf : ∀ s, HasDerivAt f (-(Complex.I • evolve K (-s)
      ((K - L) * evolve L s A - evolve L s A * (K - L)))) s := fun s => by
    have h1 : HasDerivAt (fun r => expI K (-r)) (-((Complex.I • K) * expI K (-s))) s := by
      refine ((hasDerivAt_expI' K (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
      simp
    have h1' : HasDerivAt (fun r => expI K (-r)) (-(expI K (-s) * (Complex.I • K))) s := by
      refine ((hasDerivAt_expI K (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun r => expI K r) ((Complex.I • K) * expI K s) s := hasDerivAt_expI' K s
    have h3 := (h1'.mul (hasDerivAt_evolve L s A)).mul h2
    have h4 : f = fun r => expI K (-r) * evolve L r A * expI K r := by
      funext r
      simp only [f, evolve, neg_neg]
    rw [h4]
    refine h3.congr_deriv ?_
    have h5 : evolve K (-s) ((K - L) * evolve L s A - evolve L s A * (K - L)) =
        expI K (-s) * ((K - L) * evolve L s A - evolve L s A * (K - L)) * expI K s := by
      rw [evolve, neg_neg]
    rw [h5]
    change (-(expI K (-s) * (Complex.I • K)) * evolve L s A + expI K (-s) *
      (Complex.I • (L * evolve L s A - evolve L s A * L))) * expI K s +
      expI K (-s) * evolve L s A * ((Complex.I • K) * expI K s) = _
    generalize evolve L s A = X
    simp only [smul_mul_assoc, mul_smul_comm, neg_mul, mul_sub, sub_mul, add_mul, smul_sub,
      mul_assoc]
    abel
  have h1 : ‖f t - f 0‖ ≤ c * (t - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun s => -(Complex.I • evolve K (-s)
      ((K - L) * evolve L s A - evolve L s A * (K - L)))) (fun s _ => (hf s).hasDerivWithinAt)
      (fun s hs => ?_) t ⟨ht, le_rfl⟩
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul, norm_evolve hK]
    exact hb s hs.1 hs.2.le
  have h2 : evolve K t (f t - f 0) = evolve L t A - evolve K t A := by
    rw [evolve_sub]
    simp only [f]
    rw [evolve_evolve_neg, neg_zero, evolve_zero, evolve_zero]
  rw [← norm_neg, neg_sub, ← h2, norm_evolve hK]
  simpa using h1

/-! ## 2. Lattice systems -/

/-- Sites with positions in the plane of at most quadratic density, closed local algebras, and
self-adjoint terms with finite supports that commute with the local algebra of every disjoint set,
with bounded moments of every order in the diameter. -/
structure LatticeSystem (ι I 𝔅 : Type*) [CStarAlgebra 𝔅] [DecidableEq ι] where
  pos : ι → ℂ
  density : ℝ
  card_le : ∀ (y : ℂ) (r : ℝ), 0 ≤ r → ∀ s : Finset ι, (∀ x ∈ s, ‖pos x - y‖ ≤ r) →
    (s.card : ℝ) ≤ density * (1 + r) ^ 2
  loc : Finset ι → StarSubalgebra ℂ 𝔅
  loc_closed : ∀ X, IsClosed (loc X : Set 𝔅)
  loc_mono : ∀ X Y, X ⊆ Y → loc X ≤ loc Y
  term : I → 𝔅
  supp : I → Finset ι
  diam : I → ℝ
  selfAdjoint : ∀ n, IsSelfAdjoint (term n)
  supp_nonempty : ∀ n, (supp n).Nonempty
  dist_le : ∀ n, ∀ x ∈ supp n, ∀ y ∈ supp n, ‖pos x - pos y‖ ≤ diam n
  term_mem : ∀ n, term n ∈ loc (supp n)
  comm : ∀ n X, Disjoint (supp n) X → ∀ A ∈ loc X, Commute (term n) A
  moment : ℕ → ℝ
  moment_le : ∀ (D : ℕ) (y : ι) (J : Finset I),
    ∑ n ∈ J with y ∈ supp n, ‖term n‖ * (supp n).card * (1 + diam n) ^ D ≤ moment D

namespace LatticeSystem

variable {ι I : Type*} [DecidableEq ι] [DecidableEq I] (Λ : LatticeSystem ι I 𝔅)

/-- The generator of a finite set of terms. -/
def gen (J : Finset I) : 𝔅 := ∑ n ∈ J, Λ.term n

omit [DecidableEq I] in
lemma gen_selfAdjoint (J : Finset I) : IsSelfAdjoint (Λ.gen J) := by
  rw [IsSelfAdjoint, gen, star_sum]
  exact Finset.sum_congr rfl fun n _ => (Λ.selfAdjoint n).star_eq

/-- The weight `ρ_n(y) = ∑_{z ∈ Z_n} (1 + |y - z|)^{-D}` around the support of a term. -/
noncomputable def weight (D : ℕ) (n : I) (y : ι) : ℝ :=
  ∑ z ∈ Λ.supp n, ((1 + ‖Λ.pos y - Λ.pos z‖) ^ D)⁻¹

omit [DecidableEq I] in
lemma diam_nonneg (n : I) : 0 ≤ Λ.diam n := by
  obtain ⟨x, hx⟩ := Λ.supp_nonempty n
  exact (norm_nonneg _).trans (Λ.dist_le n x hx x hx)

omit [DecidableEq I] in
lemma moment_nonneg (D : ℕ) (n : I) : 0 ≤ Λ.moment D := by
  obtain ⟨x, _⟩ := Λ.supp_nonempty n
  simpa using Λ.moment_le D x ∅

omit [DecidableEq I] in
lemma weight_pos (D : ℕ) (n : I) (y : ι) : 0 < Λ.weight D n y :=
  Finset.sum_pos (fun z _ => by positivity) (Λ.supp_nonempty n)

omit [DecidableEq I] in
/-- The weight changes over a term `m` by at most `(1 + diam m)^D`. -/
lemma weight_le (D : ℕ) (n m : I) {y y' : ι} (hy : y ∈ Λ.supp m) (hy' : y' ∈ Λ.supp m) :
    Λ.weight D n y' ≤ (1 + Λ.diam m) ^ D * Λ.weight D n y := by
  unfold weight
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h1 : 1 + ‖Λ.pos y - Λ.pos z‖ ≤ (1 + Λ.diam m) * (1 + ‖Λ.pos y' - Λ.pos z‖) := by
    have h2 := Λ.dist_le m y hy y' hy'
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Λ.pos y) (Λ.pos y') (Λ.pos z)
    have h4 := norm_nonneg (Λ.pos y' - Λ.pos z)
    have h5 := Λ.diam_nonneg m
    nlinarith [mul_nonneg h5 h4]
  have h2 := pow_le_pow_left₀ (by positivity) h1 D
  rw [mul_pow] at h2
  rw [inv_eq_one_div, inv_eq_one_div, ← div_eq_mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h2

omit [DecidableEq I] in
/-- A term that contains `y` and meets the support of `n` forces `ρ_n(y) ≥ (1 + diam)^{-D}`. -/
lemma one_le_weight (D : ℕ) (n m : I) {y : ι} (hy : y ∈ Λ.supp m)
    (h : ¬ Disjoint (Λ.supp m) (Λ.supp n)) : 1 ≤ (1 + Λ.diam m) ^ D * Λ.weight D n y := by
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp h
  have h1 : ((1 + ‖Λ.pos y - Λ.pos z‖) ^ D)⁻¹ ≤ Λ.weight D n y :=
    Finset.single_le_sum (f := fun z => ((1 + ‖Λ.pos y - Λ.pos z‖) ^ D)⁻¹)
      (fun _ _ => by positivity) hz2
  have h2 : (1 + ‖Λ.pos y - Λ.pos z‖) ^ D ≤ (1 + Λ.diam m) ^ D :=
    pow_le_pow_left₀ (by positivity) (by linarith [Λ.dist_le m y hy z hz1]) D
  have h3 : 0 < (1 + ‖Λ.pos y - Λ.pos z‖) ^ D := by positivity
  calc (1 : ℝ) = (1 + ‖Λ.pos y - Λ.pos z‖) ^ D * ((1 + ‖Λ.pos y - Λ.pos z‖) ^ D)⁻¹ :=
        (mul_inv_cancel₀ h3.ne').symm
    _ ≤ _ := mul_le_mul h2 h1 (by positivity) (by have := Λ.diam_nonneg m; positivity)

/-- The finite family of terms in `J`, as an `Interaction`; `σ = 1` or `σ = -1` is the direction of
time. -/
noncomputable def interaction (J : Finset I) (σ : ℝ) : Interaction ι J 𝔅 where
  term n := σ • Λ.term n
  supp n := Λ.supp n
  selfAdjoint n := (IsSelfAdjoint.all σ).smul (Λ.selfAdjoint n)
  comm n m h := ((Λ.comm n _ h _ (Λ.term_mem m)).smul_left σ).smul_right σ

omit [DecidableEq I] in
lemma interaction_total (J : Finset I) (σ : ℝ) :
    (Λ.interaction J σ).total = σ • Λ.gen J := by
  rw [Interaction.total, gen, Finset.smul_sum, ← Finset.sum_coe_sort J]
  rfl

/-- The constant of the short-time bound. -/
noncomputable def shortConst (D : ℕ) : ℝ :=
  2 + 4 * Λ.moment D * Real.exp (2 * Λ.moment D + 1)

omit [DecidableEq I] in
/-- **Short-time Lieb-Robinson bound.** For `|t| ≤ 1` and `A` in the local algebra of `X`,
`‖[K_n, τ_t(A)]‖ ≤ C_D ‖A‖ ‖K_n‖ ∑_{x ∈ X} ρ_n(x)`, for every finite set `J` of terms. -/
theorem short_time (D : ℕ) (J : Finset I) {X : Finset ι} {A : 𝔅} (hA : A ∈ Λ.loc X) (n : I)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖Λ.term n * evolve (Λ.gen J) t A - evolve (Λ.gen J) t A * Λ.term n‖ ≤
      Λ.shortConst D * ‖A‖ * (‖Λ.term n‖ * ∑ x ∈ X, Λ.weight D n x) := by
  classical
  -- choose the direction of time
  obtain ⟨σ, s, hσ, hs0, hs1, hts⟩ : ∃ σ s : ℝ, |σ| = 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
      evolve (Λ.gen J) t A = evolve (σ • Λ.gen J) s A := by
    rcases le_total 0 t with h | h
    · exact ⟨1, t, abs_one, h, (le_abs_self t).trans ht, by rw [one_smul]⟩
    · refine ⟨-1, -t, by rw [abs_neg, abs_one], by linarith, (neg_le_abs t).trans ht, ?_⟩
      rw [neg_smul, one_smul, evolve_neg, neg_neg]
  set Φ := Λ.interaction J σ with hΦ
  have htot : Φ.total = σ • Λ.gen J := Λ.interaction_total J σ
  have hnorm : ∀ m : J, ‖Φ.term m‖ = ‖Λ.term m‖ := fun m => by
    change ‖σ • Λ.term m‖ = _
    rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
  have hsupp : ∀ m : J, Φ.supp m = Λ.supp m := fun _ => rfl
  have hm0 := Λ.moment_nonneg D n
  set κ : ℝ := 2 * Λ.moment D + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set M : ℝ := 2 * ‖Λ.term n‖ * Λ.moment D with hM
  have hM0 : 0 ≤ M := by positivity
  -- the sum over the terms at a site, moved from `J` as a type to `J` as a set
  have hmove : ∀ (y : ι) (g : I → ℝ), ∑ m : {m // m ∈ J}, (if y ∈ Λ.supp m.1 then g m.1 else 0) =
      ∑ m ∈ J with y ∈ Λ.supp m, g m := fun y g => by
    rw [Finset.sum_filter]
    exact Finset.sum_coe_sort J fun m => if y ∈ Λ.supp m then g m else 0
  have h1 : ∀ y, ∑ m with y ∈ Φ.supp m, 2 * ‖Φ.term m‖ * ∑ x ∈ Φ.supp m, Λ.weight D n x ≤
      κ * Λ.weight D n y := by
    intro y
    have hw := Λ.weight_pos D n y
    simp only [hnorm, hsupp]
    rw [Finset.sum_filter]
    refine (hmove y fun m => 2 * ‖Λ.term m‖ * ∑ x ∈ Λ.supp m, Λ.weight D n x).trans_le ?_
    calc ∑ m ∈ J with y ∈ Λ.supp m, 2 * ‖Λ.term m‖ * ∑ x ∈ Λ.supp m, Λ.weight D n x
        ≤ ∑ m ∈ J with y ∈ Λ.supp m,
          2 * (‖Λ.term m‖ * (Λ.supp m).card * (1 + Λ.diam m) ^ D) * Λ.weight D n y := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hy := (Finset.mem_filter.mp hm).2
          have h2 : ∑ x ∈ Λ.supp m, Λ.weight D n x ≤
              (Λ.supp m).card * ((1 + Λ.diam m) ^ D * Λ.weight D n y) := by
            rw [← nsmul_eq_mul]
            exact Finset.sum_le_card_nsmul _ _ _ fun x hx => Λ.weight_le D n m hy hx
          calc 2 * ‖Λ.term m‖ * ∑ x ∈ Λ.supp m, Λ.weight D n x
              ≤ 2 * ‖Λ.term m‖ * ((Λ.supp m).card * ((1 + Λ.diam m) ^ D * Λ.weight D n y)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
      _ = 2 * (∑ m ∈ J with y ∈ Λ.supp m, ‖Λ.term m‖ * (Λ.supp m).card * (1 + Λ.diam m) ^ D) *
          Λ.weight D n y := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * Λ.moment D * Λ.weight D n y := by
          have := Λ.moment_le D y J
          gcongr
      _ ≤ _ := by rw [hκ]; nlinarith
  have h2 : ∀ y, ∑ m with y ∈ Φ.supp m ∧ ¬ Disjoint (Φ.supp m) (Λ.supp n),
      2 * ‖Φ.term m‖ * ‖Λ.term n‖ ≤ M * Λ.weight D n y := by
    intro y
    have hw := Λ.weight_pos D n y
    rw [← Finset.filter_filter, Finset.sum_filter]
    simp only [hnorm, hsupp]
    rw [Finset.sum_filter]
    refine (hmove y fun m => if ¬ Disjoint (Λ.supp m) (Λ.supp n) then
      2 * ‖Λ.term m‖ * ‖Λ.term n‖ else 0).trans_le ?_
    calc _ ≤ ∑ m ∈ J with y ∈ Λ.supp m, 2 * ‖Λ.term n‖ *
          (‖Λ.term m‖ * (Λ.supp m).card * (1 + Λ.diam m) ^ D) * Λ.weight D n y := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hd := Λ.diam_nonneg m
          by_cases h3 : Disjoint (Λ.supp m) (Λ.supp n)
          · rw [if_neg (not_not.mpr h3)]
            have := (Λ.weight_pos D n y).le
            positivity
          · rw [if_pos h3]
            have h4 := Λ.one_le_weight D n m (Finset.mem_filter.mp hm).2 h3
            have h5 : (1 : ℝ) ≤ (Λ.supp m).card := by
              exact_mod_cast Finset.card_pos.mpr (Λ.supp_nonempty m)
            have h6 : 1 ≤ (Λ.supp m).card * ((1 + Λ.diam m) ^ D * Λ.weight D n y) := by
              nlinarith
            calc 2 * ‖Λ.term m‖ * ‖Λ.term n‖ = 2 * ‖Λ.term m‖ * ‖Λ.term n‖ * 1 := by ring
              _ ≤ 2 * ‖Λ.term m‖ * ‖Λ.term n‖ *
                  ((Λ.supp m).card * ((1 + Λ.diam m) ^ D * Λ.weight D n y)) :=
                mul_le_mul_of_nonneg_left h6 (by positivity)
              _ = _ := by ring
      _ = 2 * ‖Λ.term n‖ * (∑ m ∈ J with y ∈ Λ.supp m,
          ‖Λ.term m‖ * (Λ.supp m).card * (1 + Λ.diam m) ^ D) * Λ.weight D n y := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * ‖Λ.term n‖ * Λ.moment D * Λ.weight D n y := by
          have := Λ.moment_le D y J
          gcongr
      _ = _ := by rw [hM]
  have hsite : ∀ r, 0 ≤ r → ∀ y, Φ.siteComm (Λ.term n) r y ≤
      M * Λ.weight D n y * Real.exp (κ * r) := fun r hr y =>
    Φ.siteComm_le (B := Λ.term n) (Y := Λ.supp n)
      (fun m hm => (Λ.comm m _ hm _ (Λ.term_mem n)).smul_left σ) (Λ.weight_pos D n) hκ0.le hM0
      h1 h2 hr y
  have hstep := Φ.step (A := A) (B := Λ.term n) (X := X)
    (fun m hm => (Λ.comm m _ hm _ hA).smul_left σ) 1 (by simp)
    (P := fun r => (∑ x ∈ X, Λ.weight D n x) * M * (Real.exp (κ * r) / κ))
    (P' := fun r => (∑ x ∈ X, Λ.weight D n x) * M * Real.exp (κ * r)) hs0
    (fun r => by
      have e1 : HasDerivAt (fun r : ℝ => κ * r) κ r := by
        simpa using (hasDerivAt_id r).const_mul κ
      refine ((e1.exp.div_const κ).const_mul _).congr_deriv ?_
      field_simp)
    (fun r hr _ => by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => (hsite r hr x).trans (le_of_eq (by ring)))
  rw [htot, one_smul, one_smul, ← hts] at hstep
  rw [norm_sub_rev]
  refine hstep.trans ?_
  have hW : 0 ≤ ∑ x ∈ X, Λ.weight D n x := Finset.sum_nonneg fun x _ => (Λ.weight_pos D n x).le
  -- the commutator at time zero
  have h3 : ‖A * Λ.term n - Λ.term n * A‖ ≤
      2 * ‖A‖ * (‖Λ.term n‖ * ∑ x ∈ X, Λ.weight D n x) := by
    by_cases hd : Disjoint (Λ.supp n) X
    · rw [(Λ.comm n X hd A hA).eq, sub_self, norm_zero]
      positivity
    · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hd
      have h4 : 1 ≤ Λ.weight D n x := by
        have h5 : ((1 + ‖Λ.pos x - Λ.pos x‖) ^ D)⁻¹ ≤ Λ.weight D n x :=
          Finset.single_le_sum (f := fun z => ((1 + ‖Λ.pos x - Λ.pos z‖) ^ D)⁻¹)
            (fun _ _ => by positivity) hx1
        simpa using h5
      have h6 : 1 ≤ ∑ x ∈ X, Λ.weight D n x :=
        h4.trans (Finset.single_le_sum (f := fun x => Λ.weight D n x)
          (fun x _ => (Λ.weight_pos D n x).le) hx2)
      calc ‖A * Λ.term n - Λ.term n * A‖ ≤ ‖A‖ * ‖Λ.term n‖ + ‖Λ.term n‖ * ‖A‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ = 2 * ‖A‖ * (‖Λ.term n‖ * 1) := by ring
        _ ≤ _ := by gcongr
  have h4 : Real.exp (κ * s) / κ - Real.exp (κ * 0) / κ ≤ Real.exp κ := by
    have e1 : Real.exp (κ * s) ≤ Real.exp κ := Real.exp_le_exp.mpr (by nlinarith)
    have e2 : Real.exp (κ * s) / κ ≤ Real.exp κ := by
      rw [div_le_iff₀ hκ0]
      have := Real.exp_pos κ
      have : (1 : ℝ) ≤ κ := by rw [hκ]; linarith
      nlinarith
    have e3 : 0 ≤ Real.exp (κ * 0) / κ := by positivity
    linarith
  have h5 : 2 * ‖A‖ * ((∑ x ∈ X, Λ.weight D n x) * M * (Real.exp (κ * s) / κ) -
      (∑ x ∈ X, Λ.weight D n x) * M * (Real.exp (κ * 0) / κ)) ≤
      2 * ‖A‖ * ((∑ x ∈ X, Λ.weight D n x) * M * Real.exp κ) := by
    rw [← mul_sub]
    gcongr
  calc _ ≤ 2 * ‖A‖ * (‖Λ.term n‖ * ∑ x ∈ X, Λ.weight D n x) +
        2 * ‖A‖ * ((∑ x ∈ X, Λ.weight D n x) * M * Real.exp κ) := add_le_add h3 h5
    _ = _ := by rw [shortConst, hM, hκ]; ring

end LatticeSystem

end LaughlinFQHE.Abstract
