/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.PathCoeffs
public import LaughlinFQHE.Plane.SphereApproximant

/-! # The pinning path of the spheres near the pole -/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter Abstract Sphere

variable {η : ℝ → ℝ} {𝔅 : Type} [CStarAlgebra 𝔅]

/-! ## 1. Algebraic norm, Lipschitz, and polarization identities for pair densities -/

/-- The pair energy density `w (f g)* (f g)` built from two smeared fields. -/
private noncomputable def pinEnergyDens (w : ℝ) (fField gField : 𝔅) : 𝔅 :=
  (w : ℂ) • (star (fField * gField) * (fField * gField))

/-- The pair potential density `w i (B* B' - B'* B)` built from four smeared fields. -/
private noncomputable def pinPotDens (w : ℝ) (fField gField fVarField gVarField : 𝔅) : 𝔅 :=
  ((w : ℂ) * Complex.I) •
    (star (fField * gField) * (fVarField * gField + fField * gVarField) -
      star (fVarField * gField + fField * gVarField) * (fField * gField))

/-- The norm of a commutator is at most twice the product of the norms. -/
private lemma norm_comm_le (A B : 𝔅) : ‖A * B - B * A‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le A B
  have h2 : ‖B * A‖ ≤ ‖A‖ * ‖B‖ := (norm_mul_le B A).trans_eq (mul_comm _ _)
  linarith

/-- The commutator is Lipschitz in its first argument. -/
private lemma norm_comm_sub_comm_le (A A' B : 𝔅) :
    ‖(A * B - B * A) - (A' * B - B * A')‖ ≤ 2 * ‖A - A'‖ * ‖B‖ := by
  have h : (A * B - B * A) - (A' * B - B * A') = (A - A') * B - B * (A - A') := by
    simp only [sub_mul, mul_sub]
    abel
  rw [h]
  exact norm_comm_le (A - A') B

/-- Approximating both arguments by commuting elements bounds the commutator norm. -/
private lemma norm_comm_of_commute_approx {A A₀ B B₀ : 𝔅} (hcomm : Commute A₀ B₀) :
    ‖A * B - B * A‖ ≤ 2 * ‖A - A₀‖ * ‖B₀‖ + 2 * ‖A‖ * ‖B - B₀‖ := by
  have h0 : A₀ * B₀ - B₀ * A₀ = 0 := sub_eq_zero.mpr hcomm.eq
  have hdecomp : A * B - B * A =
      ((A - A₀) * B₀ - B₀ * (A - A₀)) + (A * (B - B₀) - (B - B₀) * A) := by
    have h1 : (A - A₀) * B₀ - B₀ * (A - A₀) + (A * (B - B₀) - (B - B₀) * A) =
        (A * B - B * A) - (A₀ * B₀ - B₀ * A₀) := by
      simp only [sub_mul, mul_sub]
      abel
    rw [h1, h0, sub_zero]
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add (norm_comm_le (A - A₀) B₀) (norm_comm_le A (B - B₀)))

/-- A product of two operators is Lipschitz on norm-bounded balls. -/
private lemma norm_mul_sub_mul_bound {a₁ a₂ b₁ b₂ : 𝔅} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha₁ : ‖a₁‖ ≤ M) (hb₂ : ‖b₂‖ ≤ M) (hd₁ : ‖a₁ - b₁‖ ≤ δ) (hd₂ : ‖a₂ - b₂‖ ≤ δ) :
    ‖a₁ * a₂ - b₁ * b₂‖ ≤ 2 * M * δ := by
  have h : a₁ * a₂ - b₁ * b₂ = a₁ * (a₂ - b₂) + (a₁ - b₁) * b₂ := by
    simp only [mul_sub, sub_mul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖a₁ * (a₂ - b₂)‖ ≤ M * δ :=
    (norm_mul_le _ _).trans (mul_le_mul ha₁ hd₂ (norm_nonneg _) hM)
  have h2 : ‖(a₁ - b₁) * b₂‖ ≤ M * δ :=
    (norm_mul_le _ _).trans ((mul_le_mul hd₁ hb₂ (norm_nonneg _) hδ).trans_eq (mul_comm _ _))
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- A quartic product `star (a₁ a₂) (a₃ a₄)` is Lipschitz on norm-bounded balls. -/
private lemma norm_quad_sub_quad_bound {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : 𝔅} {M δ : ℝ} (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (ha₁ : ‖a₁‖ ≤ M) (ha₂ : ‖a₂‖ ≤ M) (ha₃ : ‖a₃‖ ≤ M)
    (hb₂ : ‖b₂‖ ≤ M) (hb₃ : ‖b₃‖ ≤ M) (hb₄ : ‖b₄‖ ≤ M)
    (hd₁ : ‖a₁ - b₁‖ ≤ δ) (hd₂ : ‖a₂ - b₂‖ ≤ δ) (hd₃ : ‖a₃ - b₃‖ ≤ δ) (hd₄ : ‖a₄ - b₄‖ ≤ δ) :
    ‖star (a₁ * a₂) * (a₃ * a₄) - star (b₁ * b₂) * (b₃ * b₄)‖ ≤ 4 * M ^ 3 * δ := by
  have hL : ‖star (a₁ * a₂)‖ ≤ M ^ 2 := by
    rw [norm_star, sq]
    exact (norm_mul_le _ _).trans (mul_le_mul ha₁ ha₂ (norm_nonneg _) hM)
  have hR : ‖b₃ * b₄‖ ≤ M ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hb₃ hb₄ (norm_nonneg _) hM)
  have hdL : ‖star (a₁ * a₂) - star (b₁ * b₂)‖ ≤ 2 * M * δ := by
    rw [← star_sub, norm_star]
    exact norm_mul_sub_mul_bound hM hδ ha₁ hb₂ hd₁ hd₂
  have hdR : ‖a₃ * a₄ - b₃ * b₄‖ ≤ 2 * M * δ :=
    norm_mul_sub_mul_bound hM hδ ha₃ hb₄ hd₃ hd₄
  calc ‖star (a₁ * a₂) * (a₃ * a₄) - star (b₁ * b₂) * (b₃ * b₄)‖
      ≤ 2 * M ^ 2 * (2 * M * δ) :=
        norm_mul_sub_mul_bound (sq_nonneg M) (by positivity) hL hR hdL hdR
    _ = 4 * M ^ 3 * δ := by ring

/-- Norm bound for the pair energy density. -/
private lemma norm_pinEnergyDens_le {w M : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hM : 0 ≤ M)
    {fField gField : 𝔅} (hf : ‖fField‖ ≤ M) (hg : ‖gField‖ ≤ M) :
    ‖pinEnergyDens w fField gField‖ ≤ M ^ 4 := by
  unfold pinEnergyDens
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw0]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans ?_
  have hfg : ‖fField * gField‖ ≤ M ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hf hg (norm_nonneg _) hM)
  calc ‖star (fField * gField) * (fField * gField)‖
      ≤ ‖star (fField * gField)‖ * ‖fField * gField‖ := norm_mul_le _ _
    _ = ‖fField * gField‖ * ‖fField * gField‖ := by rw [norm_star]
    _ ≤ M ^ 2 * M ^ 2 := mul_le_mul hfg hfg (norm_nonneg _) (sq_nonneg M)
    _ = M ^ 4 := by ring

/-- Norm bound for the pair potential density. -/
private lemma norm_pinPotDens_le {w M : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hM : 0 ≤ M)
    {fField gField fVarField gVarField : 𝔅} (hf : ‖fField‖ ≤ M) (hg : ‖gField‖ ≤ M)
    (hf' : ‖fVarField‖ ≤ M) (hg' : ‖gVarField‖ ≤ M) :
    ‖pinPotDens w fField gField fVarField gVarField‖ ≤ 4 * M ^ 4 := by
  unfold pinPotDens
  rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hw0]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans ?_
  have hp : ‖fField * gField‖ ≤ M ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hf hg (norm_nonneg _) hM)
  have hv : ‖fVarField * gField + fField * gVarField‖ ≤ 2 * M ^ 2 := by
    have h1 : ‖fVarField * gField‖ ≤ M ^ 2 := by
      rw [sq]
      exact (norm_mul_le _ _).trans (mul_le_mul hf' hg (norm_nonneg _) hM)
    have h2 : ‖fField * gVarField‖ ≤ M ^ 2 := by
      rw [sq]
      exact (norm_mul_le _ _).trans (mul_le_mul hf hg' (norm_nonneg _) hM)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have h1 : ‖star (fField * gField) * (fVarField * gField + fField * gVarField)‖ ≤ 2 * M ^ 4 := by
    calc _ ≤ ‖star (fField * gField)‖ * ‖fVarField * gField + fField * gVarField‖ := norm_mul_le _ _
      _ = ‖fField * gField‖ * ‖fVarField * gField + fField * gVarField‖ := by rw [norm_star]
      _ ≤ M ^ 2 * (2 * M ^ 2) := mul_le_mul hp hv (norm_nonneg _) (sq_nonneg M)
      _ = 2 * M ^ 4 := by ring
  have h2 : ‖star (fVarField * gField + fField * gVarField) * (fField * gField)‖ ≤ 2 * M ^ 4 := by
    calc _ ≤ ‖star (fVarField * gField + fField * gVarField)‖ * ‖fField * gField‖ := norm_mul_le _ _
      _ = ‖fVarField * gField + fField * gVarField‖ * ‖fField * gField‖ := by rw [norm_star]
      _ ≤ (2 * M ^ 2) * M ^ 2 := mul_le_mul hv hp (norm_nonneg _) (by positivity)
      _ = 2 * M ^ 4 := by ring
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Lipschitz bound for the pair energy density on norm-bounded balls. -/
private lemma norm_pinEnergyDens_sub_le {w M δ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) {f₁ g₁ f₂ g₂ : 𝔅}
    (hf₁ : ‖f₁‖ ≤ M) (hg₁ : ‖g₁‖ ≤ M) (hf₂ : ‖f₂‖ ≤ M) (hg₂ : ‖g₂‖ ≤ M)
    (df : ‖f₁ - f₂‖ ≤ δ) (dg : ‖g₁ - g₂‖ ≤ δ) :
    ‖pinEnergyDens w f₁ g₁ - pinEnergyDens w f₂ g₂‖ ≤ 4 * M ^ 3 * δ := by
  unfold pinEnergyDens
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw0]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans ?_
  exact norm_quad_sub_quad_bound hM hδ hf₁ hg₁ hf₁ hg₂ hf₂ hg₂ df dg df dg

/-- Lipschitz bound for the pair potential density on norm-bounded balls. -/
private lemma norm_pinPotDens_sub_le {w M δ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) {f₁ g₁ f₁' g₁' f₂ g₂ f₂' g₂' : 𝔅}
    (hf₁ : ‖f₁‖ ≤ M) (hg₁ : ‖g₁‖ ≤ M) (hf₁' : ‖f₁'‖ ≤ M) (hg₁' : ‖g₁'‖ ≤ M)
    (hf₂ : ‖f₂‖ ≤ M) (hg₂ : ‖g₂‖ ≤ M) (hf₂' : ‖f₂'‖ ≤ M) (hg₂' : ‖g₂'‖ ≤ M)
    (df : ‖f₁ - f₂‖ ≤ δ) (dg : ‖g₁ - g₂‖ ≤ δ) (df' : ‖f₁' - f₂'‖ ≤ δ) (dg' : ‖g₁' - g₂'‖ ≤ δ) :
    ‖pinPotDens w f₁ g₁ f₁' g₁' - pinPotDens w f₂ g₂ f₂' g₂'‖ ≤ 16 * M ^ 3 * δ := by
  unfold pinPotDens
  rw [← smul_sub, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hw0]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans ?_
  have hsplit :
      (star (f₁ * g₁) * (f₁' * g₁ + f₁ * g₁') - star (f₁' * g₁ + f₁ * g₁') * (f₁ * g₁)) -
      (star (f₂ * g₂) * (f₂' * g₂ + f₂ * g₂') - star (f₂' * g₂ + f₂ * g₂') * (f₂ * g₂)) =
      ((star (f₁ * g₁) * (f₁' * g₁) - star (f₂ * g₂) * (f₂' * g₂)) +
        (star (f₁ * g₁) * (f₁ * g₁') - star (f₂ * g₂) * (f₂ * g₂'))) -
      ((star (f₁' * g₁) * (f₁ * g₁) - star (f₂' * g₂) * (f₂ * g₂)) +
        (star (f₁ * g₁') * (f₁ * g₁) - star (f₂ * g₂') * (f₂ * g₂))) := by
    simp only [star_add, mul_add, add_mul]
    abel
  rw [hsplit]
  have h1 := norm_quad_sub_quad_bound hM hδ hf₁ hg₁ hf₁' hg₂ hf₂' hg₂ df dg df' dg
  have h2 := norm_quad_sub_quad_bound hM hδ hf₁ hg₁ hf₁ hg₂ hf₂ hg₂' df dg df dg'
  have h3 := norm_quad_sub_quad_bound hM hδ hf₁' hg₁ hf₁ hg₂ hf₂ hg₂ df' dg df dg
  have h4 := norm_quad_sub_quad_bound hM hδ hf₁ hg₁' hf₁ hg₂' hf₂ hg₂ df dg' df dg
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    ((add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq (by ring)))

/-- Polarization expresses `i(X* Y - Y* X)` in terms of positive squares. -/
private lemma imag_star_mul_sub (X Y : 𝔅) :
    Complex.I • (star X * Y - star Y * X) =
      star (X + Complex.I • Y) * (X + Complex.I • Y) - star X * X - star Y * Y := by
  have hstar : star (X + Complex.I • Y) = star X - Complex.I • star Y := by
    rw [star_add, star_smul, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [hstar, sub_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub]
  abel

/-- `pinPotDens` is a linear combination of six `pairEnergy` terms via polarization. -/
private lemma pinPotDens_eq_pairEnergy (w : ℝ) (A B A' B' : 𝔅) :
    pinPotDens w A B A' B' =
      (w : ℂ) •
        ((pairEnergy 1 0 (A + Complex.I • A') B - pairEnergy 1 0 A B - pairEnergy 1 0 A' B) +
          (pairEnergy 1 0 A (B + Complex.I • B') - pairEnergy 1 0 A B - pairEnergy 1 0 A B')) := by
  have hp : ∀ U V : 𝔅, pairEnergy 1 0 U V = star (U * V) * (U * V) := fun U V => by
    simp [pairEnergy]
  have h1 : Complex.I • (star (A * B) * (A' * B) - star (A' * B) * (A * B)) =
      pairEnergy 1 0 (A + Complex.I • A') B - pairEnergy 1 0 A B - pairEnergy 1 0 A' B := by
    rw [hp, hp, hp, add_mul, smul_mul_assoc]
    exact imag_star_mul_sub (A * B) (A' * B)
  have h2 : Complex.I • (star (A * B) * (A * B') - star (A * B') * (A * B)) =
      pairEnergy 1 0 A (B + Complex.I • B') - pairEnergy 1 0 A B - pairEnergy 1 0 A B' := by
    rw [hp, hp, hp, mul_add, mul_smul_comm]
    exact imag_star_mul_sub (A * B) (A * B')
  rw [← h1, ← h2, ← smul_add, smul_smul, pinPotDens]
  congr 1
  simp only [star_add, mul_add, add_mul]
  abel

/-! ## 2. Coefficient truncation, flux scaling, continuity, and integral helpers -/

/-- Setting a coefficient sequence to zero on a finite set of slots. -/
private def zeroOn (X : Finset Slot) (u : Slot → ℂ) (x : Slot) : ℂ :=
  if x ∈ X then 0 else u x

/-- Dropping slots from a coefficient sequence can only decrease finite square sums. -/
private lemma sum_zeroOn_le (X : Finset Slot) (u : Slot → ℂ) (σ : Finset Slot) :
    ∑ x ∈ σ, ‖zeroOn X u x‖ ^ 2 ≤ ∑ x ∈ σ, ‖u x‖ ^ 2 := by
  refine Finset.sum_le_sum fun x _ => ?_
  unfold zeroOn
  split_ifs
  · simp [sq_nonneg]
  · exact le_rfl

/-- The difference between a sequence and its truncation outside `X` is supported on `X`. -/
private lemma sum_sub_zeroOn_le (X : Finset Slot) (u : Slot → ℂ) (σ : Finset Slot) :
    ∑ x ∈ σ, ‖u x - zeroOn X u x‖ ^ 2 ≤ ∑ x ∈ X, ‖u x‖ ^ 2 := by
  calc ∑ x ∈ σ, ‖u x - zeroOn X u x‖ ^ 2
      = ∑ x ∈ σ, if x ∈ X then ‖u x‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold zeroOn
        split_ifs <;> simp
    _ = ∑ x ∈ σ.filter (· ∈ X), ‖u x‖ ^ 2 := by rw [← Finset.sum_filter]
    _ ≤ ∑ x ∈ X, ‖u x‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2) ?_
        intro x _ _
        positivity

/-- Square-sum bound for the linear combination `u + i v`. -/
private lemma sum_add_I_mul_le {u v : Slot → ℂ} {c : ℝ}
    (hu : ∀ σ : Finset Slot, ∑ x ∈ σ, ‖u x‖ ^ 2 ≤ c)
    (hv : ∀ σ : Finset Slot, ∑ x ∈ σ, ‖v x‖ ^ 2 ≤ c) (σ : Finset Slot) :
    ∑ x ∈ σ, ‖u x + Complex.I * v x‖ ^ 2 ≤ 4 * c := by
  have hpt : ∀ x : Slot, ‖u x + Complex.I * v x‖ ^ 2 ≤ 2 * ‖u x‖ ^ 2 + 2 * ‖v x‖ ^ 2 := fun x => by
    have htri : ‖u x + Complex.I * v x‖ ≤ ‖u x‖ + ‖v x‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_I, one_mul]
    have hsq : ‖u x + Complex.I * v x‖ ^ 2 ≤ (‖u x‖ + ‖v x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]
  calc ∑ x ∈ σ, ‖u x + Complex.I * v x‖ ^ 2
      ≤ ∑ x ∈ σ, (2 * ‖u x‖ ^ 2 + 2 * ‖v x‖ ^ 2) := Finset.sum_le_sum fun x _ => hpt x
    _ = 2 * (∑ x ∈ σ, ‖u x‖ ^ 2) + 2 * (∑ x ∈ σ, ‖v x‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * c := by linarith [hu σ, hv σ]

/-- Every slot center has norm at most twice its window number. -/
private lemma norm_center_le_two_num (x : Slot) : ‖x.center‖ ≤ 2 * (x.num : ℝ) := by
  rw [norm_center]
  have h1 : 2 * ((x.num : ℝ) ^ 2 - 1) ≤ (2 * (x.num : ℝ)) ^ 2 := by nlinarith
  exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])

/-- For positive flux, `(1 + √q / 8)^(-2r) ≤ 64^r q^(-r)`. -/
private lemma inv_one_add_sqrt_div_eight_le {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ((1 + Real.sqrt (q : ℝ) / 8) ^ (2 * r))⁻¹ ≤ (64 : ℝ) ^ r * ((q : ℝ) ^ r)⁻¹ := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs0 : 0 < Real.sqrt (q : ℝ) / 8 := by positivity
  have hle : (Real.sqrt (q : ℝ) / 8) ^ (2 * r) ≤ (1 + Real.sqrt (q : ℝ) / 8) ^ (2 * r) :=
    pow_le_pow_left₀ hs0.le (by linarith) _
  have hinv : ((1 + Real.sqrt (q : ℝ) / 8) ^ (2 * r))⁻¹ ≤ ((Real.sqrt (q : ℝ) / 8) ^ (2 * r))⁻¹ :=
    inv_anti₀ (pow_pos hs0 _) hle
  refine hinv.trans_eq ?_
  have hsq : (Real.sqrt (q : ℝ) / 8) ^ 2 = (q : ℝ) / 64 := by
    rw [div_pow, Real.sq_sqrt hq0.le]
    norm_num
  rw [pow_mul, hsq, div_pow, inv_div, div_eq_mul_inv]

/-- Uniform polynomial flux bound on the squared coefficient sums of the pinning orbitals. -/
private lemma exists_pin_sq_bound (hη : IsCutoff η) :
    ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧ ∀ (q : ℕ) (z : ℂ) (σ : Finset Slot) (s : ℝ) (u : ℂ → ℕ → ℂ),
      1 ≤ q → InDisk q z → |s| ≤ 1 → IsOrbitalPair q u →
      ∑ x ∈ σ, ‖allCoeff η q (pinVec s u z) x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2 ∧
      ∑ x ∈ σ, ‖allCoeff η q (pinVecCurv s u z) x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2 ∧
      ∑ x ∈ σ, ‖northCoeff η q (pinVec s u z) z x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2 ∧
      ∑ x ∈ σ, ‖northCoeff η q (pinVecCurv s u z) z x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2 := by
  obtain ⟨c, n, hc, hpin⟩ := pin_bessel hη
  refine ⟨Real.sqrt c, (n + 1) / 2, Real.sqrt_nonneg c, fun q z σ s u hq hz hs hu => ?_⟩
  have h1 := hpin q z σ s u hq hz hs hu
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hn : n ≤ 2 * ((n + 1) / 2) := by omega
  have hpow : c * (q : ℝ) ^ n ≤ (Real.sqrt c * (q : ℝ) ^ ((n + 1) / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc, ← pow_mul, mul_comm ((n + 1) / 2) 2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 hn) hc
  have ha1 : ∑ x ∈ σ, ‖allCoeff η q (pinVec s u z) x‖ ^ 2 ≤
      (Real.sqrt c * (q : ℝ) ^ ((n + 1) / 2)) ^ 2 := by
    simpa only [norm_allCoeff] using h1.1.trans hpow
  have ha2 : ∑ x ∈ σ, ‖allCoeff η q (pinVecCurv s u z) x‖ ^ 2 ≤
      (Real.sqrt c * (q : ℝ) ^ ((n + 1) / 2)) ^ 2 := by
    simpa only [norm_allCoeff] using h1.2.trans hpow
  exact ⟨ha1, ha2, sum_northCoeff_le z σ ha1, sum_northCoeff_le z σ ha2⟩

/-- Combining density truncation and observable localization bounds the commutator norm. -/
private lemma norm_comm_outer_step {A A₀ B B₀ : 𝔅} {M δ C cD : ℝ} {q m r : ℕ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hcD : 0 ≤ cD) (hq : 1 ≤ q)
    (hA : ‖A‖ ≤ M * (q : ℝ) ^ (4 * m)) (hdA : ‖A - A₀‖ ≤ δ * ((q : ℝ) ^ r)⁻¹)
    (hcomm : Commute A₀ B₀) (hB₀ : ‖B₀‖ ≤ 3 * C)
    (hBB₀ : ‖B - B₀‖ ≤ cD * C * ((q : ℝ) ^ (4 * m + r + 2))⁻¹) :
    ‖A * B - B * A‖ ≤ (6 * δ + 2 * M * cD) * C * ((q : ℝ) ^ r)⁻¹ := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (q : ℝ) ^ (4 * m) * ((q : ℝ) ^ (4 * m + r + 2))⁻¹ ≤ ((q : ℝ) ^ r)⁻¹ := by
    rw [add_assoc, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), one_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1 (by omega : r ≤ r + 2))
  refine (norm_comm_of_commute_approx hcomm).trans ?_
  have h1 : 2 * ‖A - A₀‖ * ‖B₀‖ ≤ 6 * δ * C * ((q : ℝ) ^ r)⁻¹ := by
    have h1a := mul_le_mul (mul_le_mul_of_nonneg_left hdA (by norm_num : (0 : ℝ) ≤ 2)) hB₀
      (norm_nonneg _) (by positivity)
    exact h1a.trans_eq (by ring)
  have h2 : 2 * ‖A‖ * ‖B - B₀‖ ≤ 2 * M * cD * C * ((q : ℝ) ^ r)⁻¹ := by
    have h2a := mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2)) hBB₀
      (norm_nonneg _) (by positivity)
    calc 2 * ‖A‖ * ‖B - B₀‖
        ≤ 2 * (M * (q : ℝ) ^ (4 * m)) * (cD * C * ((q : ℝ) ^ (4 * m + r + 2))⁻¹) := h2a
      _ = (2 * M * cD * C) * ((q : ℝ) ^ (4 * m) * ((q : ℝ) ^ (4 * m + r + 2))⁻¹) := by ring
      _ ≤ (2 * M * cD * C) * ((q : ℝ) ^ r)⁻¹ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * M * cD * C * ((q : ℝ) ^ r)⁻¹ := by ring
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- For bounded flux `1 ≤ q < 5`, the commutator difference is bounded by `const * C * q^(-r)`. -/
private lemma norm_comm_small_step {A A' B : 𝔅} {M C : ℝ} {q m r : ℕ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hq1 : 1 ≤ q) (hq5 : q < 5)
    (hA : ‖A‖ ≤ M * (q : ℝ) ^ (4 * m)) (hA' : ‖A'‖ ≤ M * (q : ℝ) ^ (4 * m)) (hB : ‖B‖ ≤ C) :
    ‖(A * B - B * A) - (A' * B - B * A')‖ ≤
      (4 * M * (4 : ℝ) ^ (4 * m + r)) * C * ((q : ℝ) ^ r)⁻¹ := by
  have hq4 : (q : ℝ) ≤ 4 := by exact_mod_cast (show q ≤ 4 by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq4m : (q : ℝ) ^ (4 * m) ≤ (4 : ℝ) ^ (4 * m) := pow_le_pow_left₀ (Nat.cast_nonneg q) hq4 _
  have hqr : (1 : ℝ) ≤ (4 : ℝ) ^ r * ((q : ℝ) ^ r)⁻¹ := by
    have hle : (q : ℝ) ^ r ≤ (4 : ℝ) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg q) hq4 _
    calc (1 : ℝ) = (q : ℝ) ^ r * ((q : ℝ) ^ r)⁻¹ := (mul_inv_cancel₀ (pow_ne_zero r hq0)).symm
      _ ≤ (4 : ℝ) ^ r * ((q : ℝ) ^ r)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
  have h1 : ‖A * B - B * A‖ ≤ 2 * (M * (4 : ℝ) ^ (4 * m)) * C := by
    refine (norm_comm_le A B).trans ?_
    have hA4 : ‖A‖ ≤ M * (4 : ℝ) ^ (4 * m) := hA.trans (mul_le_mul_of_nonneg_left hq4m hM)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA4 (by norm_num)) hB (norm_nonneg _) (by positivity)
  have h2 : ‖A' * B - B * A'‖ ≤ 2 * (M * (4 : ℝ) ^ (4 * m)) * C := by
    refine (norm_comm_le A' B).trans ?_
    have hA'4 : ‖A'‖ ≤ M * (4 : ℝ) ^ (4 * m) := hA'.trans (mul_le_mul_of_nonneg_left hq4m hM)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA'4 (by norm_num)) hB (norm_nonneg _) (by positivity)
  calc ‖(A * B - B * A) - (A' * B - B * A')‖
      ≤ ‖A * B - B * A‖ + ‖A' * B - B * A'‖ := norm_sub_le _ _
    _ ≤ 4 * M * (4 : ℝ) ^ (4 * m) * C * 1 := (add_le_add h1 h2).trans_eq (by ring)
    _ ≤ 4 * M * (4 : ℝ) ^ (4 * m) * C * ((4 : ℝ) ^ r * ((q : ℝ) ^ r)⁻¹) :=
        mul_le_mul_of_nonneg_left hqr (by positivity)
    _ = (4 * M * (4 : ℝ) ^ (4 * m + r)) * C * ((q : ℝ) ^ r)⁻¹ := by rw [pow_add]; ring

/-- Commuting with a fixed operator passes under a Bochner integral. -/
private lemma comm_integral {μ : Measure ℂ} {g : ℂ → 𝔅} (hg : Integrable g μ) (B : 𝔅) :
    Integrable (fun z => g z * B - B * g z) μ ∧
      (∫ z, g z ∂μ) * B - B * (∫ z, g z ∂μ) = ∫ z, (g z * B - B * g z) ∂μ := by
  have hR : Integrable (fun z => g z * B) μ := hg.mul_const B
  have hL : Integrable (fun z => B * g z) μ := hg.const_mul B
  let mulR : 𝔅 →L[ℝ] 𝔅 := LinearMap.mkContinuous
    { toFun := fun x => x * B
      map_add' := fun x y => add_mul x y B
      map_smul' := fun r x => by
        dsimp
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_mul_assoc] }
    ‖B‖ (fun x => (norm_mul_le x B).trans_eq (mul_comm _ _))
  let mulL : 𝔅 →L[ℝ] 𝔅 := LinearMap.mkContinuous
    { toFun := fun x => B * x
      map_add' := fun x y => mul_add B x y
      map_smul' := fun r x => by
        dsimp
        rw [← Complex.coe_smul, ← Complex.coe_smul, mul_smul_comm] }
    ‖B‖ (fun x => norm_mul_le B x)
  have h1 := mulR.integral_comp_comm hg
  have h2 := mulL.integral_comp_comm hg
  simp only [mulR, mulL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
  refine ⟨hR.sub hL, ?_⟩
  rw [integral_sub hR hL]
  first | rw [h1, h2] | rw [← h1, ← h2]

/-- Integrating a pointwise commutator difference over the Lambert disk gives a `O(q^{-k})` generator bound. -/
private lemma norm_generator_diff_of_dens {q k : ℕ} (hq : 1 ≤ q) {H : 𝔅} {g g' : ℂ → 𝔅} {B : 𝔅}
    {c C : ℝ} (hH : IntegrableOn g (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) ∧
      H = ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))), g z)
    (hg' : Integrable fun z => g' z * B - B * g' z)
    (hzero : ∀ z, ¬ InDisk q z → g' z = 0)
    (hpt : ∀ z, InDisk q z → ‖(g z * B - B * g z) - (g' z * B - B * g' z)‖ ≤
      c * C * ((q : ℝ) ^ (k + 1))⁻¹) :
    ‖Complex.I • (H * B - B * H) - Complex.I • ∫ z, (g' z * B - B * g' z)‖ ≤
      (2 * Real.pi * c) * C * ((q : ℝ) ^ k)⁻¹ := by
  set S := Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))
  have h1 := comm_integral hH.1 B
  have h2 : ∫ z, (g' z * B - B * g' z) = ∫ z in S, (g' z * B - B * g' z) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have hnot : ¬ InDisk q z := by simpa [S, InDisk, Metric.mem_ball, dist_zero_right] using hz
    simp [hzero z hnot]
  rw [hH.2, h1.2, h2, ← smul_sub, ← integral_sub h1.1 hg'.integrableOn, norm_smul, Complex.norm_I,
    one_mul]
  have hball : ∀ z ∈ S, ‖(g z * B - B * g z) - (g' z * B - B * g' z)‖ ≤
      c * C * ((q : ℝ) ^ (k + 1))⁻¹ := fun z hz =>
    hpt z (by simpa [S, InDisk, Metric.mem_ball, dist_zero_right] using hz)
  have hint := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_ball_lt_top hball
  rw [volume_disk q] at hint
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqcancel : ((q : ℝ) ^ (k + 1))⁻¹ * (q : ℝ) = ((q : ℝ) ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0, mul_one]
  refine hint.trans_eq ?_
  rw [← hqcancel]
  ring

/-- Every matrix entry of `Sphere.fieldOp q (f z)` is continuous when the coefficients are. -/
private lemma continuous_fieldOp_entry (q : ℕ) {f : ℂ → ℕ → ℂ}
    (hf : ∀ j, Continuous fun z => f z j) (S T : Occ q) :
    Continuous fun z => Sphere.fieldOp q (f z) S T := by
  have h : (fun z => Sphere.fieldOp q (f z) S T) =
      fun z => ∑ j : Orbital q, conj (f z j.val) * annihilate q j S T := by
    funext z
    simp [Sphere.fieldOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h]
  exact continuous_finset_sum _ fun j _ =>
    (Complex.continuous_conj.comp (hf j.val)).mul continuous_const

/-- Matrix multiplication preserves entrywise continuity of `FockOp q`-valued maps. -/
private lemma continuous_fockMul_entry {q : ℕ} {M N : ℂ → FockOp q}
    (hM : ∀ S T, Continuous fun z => M z S T) (hN : ∀ S T, Continuous fun z => N z S T)
    (S T : Occ q) : Continuous fun z => (M z * N z) S T := by
  have h : (fun z => (M z * N z) S T) = fun z => ∑ R : Occ q, M z S R * N z R T := by
    funext z
    exact Matrix.mul_apply
  rw [h]
  exact continuous_finset_sum _ fun R _ => (hM S R).mul (hN R T)

/-- Conjugate transpose preserves entrywise continuity of `FockOp q`-valued maps. -/
private lemma continuous_fockAdj_entry {q : ℕ} {M : ℂ → FockOp q}
    (hM : ∀ S T, Continuous fun z => M z S T) (S T : Occ q) :
    Continuous fun z => (M z).conjTranspose S T := by
  have h : (fun z => (M z).conjTranspose S T) = fun z => star (M z T S) := by
    funext z
    simp only [Matrix.conjTranspose_apply]
  rw [h]
  exact continuous_star.comp (hM T S)

/-- Every matrix entry of `pinPair q s z` is continuous in `z`. -/
private lemma continuous_pinPair_entry (q : ℕ) (s : ℝ) (S T : Occ q) :
    Continuous fun z => pinPair q s z S T :=
  continuous_fockMul_entry
    (continuous_fieldOp_entry q (continuous_pinVec s (continuous_excitedVec' q)))
    (continuous_fieldOp_entry q (continuous_pinVec s (continuous_coherentVec' q))) S T

/-- Every matrix entry of `pinPairCurv q s z` is continuous in `z`. -/
private lemma continuous_pinPairCurv_entry (q : ℕ) (s : ℝ) (S T : Occ q) :
    Continuous fun z => pinPairCurv q s z S T := by
  have h1 := continuous_fockMul_entry
    (continuous_fieldOp_entry q (continuous_pinVecCurv s (continuous_excitedVec' q)))
    (continuous_fieldOp_entry q (continuous_pinVec s (continuous_coherentVec' q))) S T
  have h2 := continuous_fockMul_entry
    (continuous_fieldOp_entry q (continuous_pinVec s (continuous_excitedVec' q)))
    (continuous_fieldOp_entry q (continuous_pinVecCurv s (continuous_coherentVec' q))) S T
  have hfun : (fun z => pinPairCurv q s z S T) = fun z =>
      (Sphere.fieldOp q (pinVecCurv s (excitedVec q) z) *
        Sphere.fieldOp q (pinVec s (coherentVec q) z)) S T +
      (Sphere.fieldOp q (pinVec s (excitedVec q) z) *
        Sphere.fieldOp q (pinVecCurv s (coherentVec q) z)) S T := by
    funext z
    simp only [pinPairCurv, Matrix.add_apply]
  rw [hfun]
  exact continuous_add.comp (h1.prodMk h2)

/-- A continuous complex-valued function on `ℂ` is integrable on every open ball. -/
private lemma continuous_integrableOn_ball {f : ℂ → ℂ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (Metric.ball (0 : ℂ) r) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r) hf.continuousOn).mono_set
    Metric.ball_subset_closedBall

namespace SlotFermions

variable (F : SlotFermions 𝔅) (hη : IsCutoff η)

/-! ## 3. Sphere and northern pinning densities, embeddings, and commutativity -/

/-- The embedded sphere field equals the smeared operator of `allCoeff`. -/
private lemma sphereField_eq_smearOf (η : ℝ → ℝ) (q : ℕ) (u : ℕ → ℂ) :
    F.sphereField η q u = smearOf F.a (allCoeff η q u) := rfl

/-- The embedded pinning Hamiltonian density of the sphere of flux `q`. -/
private noncomputable def sphereHamDens (η : ℝ → ℝ) (q : ℕ) (s : ℝ) (z : ℂ) : 𝔅 :=
  pinEnergyDens (pairNorm q)
    (F.sphereField η q (pinVec s (excitedVec q) z))
    (F.sphereField η q (pinVec s (coherentVec q) z))

/-- The embedded pinning potential density of the sphere of flux `q`. -/
private noncomputable def spherePotDens (η : ℝ → ℝ) (q : ℕ) (s : ℝ) (z : ℂ) : 𝔅 :=
  pinPotDens (pairNorm q)
    (F.sphereField η q (pinVec s (excitedVec q) z))
    (F.sphereField η q (pinVec s (coherentVec q) z))
    (F.sphereField η q (pinVecCurv s (excitedVec q) z))
    (F.sphereField η q (pinVecCurv s (coherentVec q) z))

/-- The northern pinning Hamiltonian density written with `smearOf`. -/
private noncomputable def northHamDens (η : ℝ → ℝ) (q : ℕ) (s : ℝ) (z : ℂ) : 𝔅 :=
  pinEnergyDens (pairNorm q)
    (smearOf F.a (northCoeff η q (pinVec s (excitedVec q) z) z))
    (smearOf F.a (northCoeff η q (pinVec s (coherentVec q) z) z))

/-- The northern pinning potential density written with `smearOf`. -/
private noncomputable def northPotDens (η : ℝ → ℝ) (q : ℕ) (s : ℝ) (z : ℂ) : 𝔅 :=
  pinPotDens (pairNorm q)
    (smearOf F.a (northCoeff η q (pinVec s (excitedVec q) z) z))
    (smearOf F.a (northCoeff η q (pinVec s (coherentVec q) z) z))
    (smearOf F.a (northCoeff η q (pinVecCurv s (excitedVec q) z) z))
    (smearOf F.a (northCoeff η q (pinVecCurv s (coherentVec q) z) z))

/-- Outside the Lambert disk, the northern pinning Hamiltonian density vanishes. -/
private lemma northHamDens_eq_zero {q : ℕ} {s : ℝ} {z : ℂ} (hz : ¬ InDisk q z) :
    F.northHamDens η q s z = 0 := by
  have h0 : ∀ u : ℕ → ℂ, northCoeff η q u z = 0 := fun u =>
    funext fun x => northCoeff_neg (fun h => hz h.2)
  simp [northHamDens, pinEnergyDens, smearOf, h0]

/-- Outside the Lambert disk, the northern pinning potential density vanishes. -/
private lemma northPotDens_eq_zero {q : ℕ} {s : ℝ} {z : ℂ} (hz : ¬ InDisk q z) :
    F.northPotDens η q s z = 0 := by
  have h0 : ∀ u : ℕ → ℂ, northCoeff η q u z = 0 := fun u =>
    funext fun x => northCoeff_neg (fun h => hz h.2)
  simp [northPotDens, pinPotDens, smearOf, h0]

include hη in
/-- The embedded pinning Hamiltonian is the integral of its density over the Lambert disk. -/
private lemma embedding_pathHam {q : ℕ} {ρ : FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : F.IsEmbedding η ρ) (s : ℝ) :
    IntegrableOn (F.sphereHamDens η q s) (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) ∧
      ρ (pathHam q s) =
        ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))), F.sphereHamDens η q s z := by
  set disk := Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))
  set G : ℂ → FockOp q := fun z =>
    (pairNorm q : ℂ) • ((pinPair q s z).conjTranspose * pinPair q s z)
  have hG : ∀ S T, IntegrableOn (fun z => G z S T) disk := fun S T => by
    have hmul := continuous_fockMul_entry (continuous_fockAdj_entry (continuous_pinPair_entry q s))
      (continuous_pinPair_entry q s) S T
    have hcont : Continuous fun z => G z S T := by
      have hfun : (fun z => G z S T) = fun z =>
          (pairNorm q : ℂ) * ((pinPair q s z).conjTranspose * pinPair q s z) S T := by
        funext z
        simp only [G, Matrix.smul_apply, smul_eq_mul]
      rw [hfun]
      exact continuous_const.mul hmul
    exact continuous_integrableOn_ball hcont _
  have hM : ∀ S T, pathHam q s S T = ∫ z in disk, G z S T := fun S T => by
    simp only [pathHam, G, disk, Matrix.of_apply, Matrix.smul_apply, Matrix.star_eq_conjTranspose,
      Complex.real_smul, smul_eq_mul, integral_const_mul] <;> ring
  have hE : ∀ z, ρ (G z) = F.sphereHamDens η q s z := fun z => by
    simp only [G, pinPair, ← Matrix.star_eq_conjTranspose, map_smul, map_mul, map_star,
      F.embedding_fieldOp hη hρ]
    rfl
  have h := map_integral ρ hG hM
  simp only [hE] at h
  exact h

include hη in
/-- The embedded pinning potential is the integral of its density over the Lambert disk. -/
private lemma embedding_pathPot {q : ℕ} {ρ : FockOp q →⋆ₐ[ℂ] 𝔅}
    (hρ : F.IsEmbedding η ρ) (s : ℝ) :
    IntegrableOn (F.spherePotDens η q s) (Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))) ∧
      ρ (pathPot q s) =
        ∫ z in Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))), F.spherePotDens η q s z := by
  set disk := Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ)))
  set G : ℂ → FockOp q := fun z => ((pairNorm q : ℂ) * Complex.I) •
    ((pinPair q s z).conjTranspose * pinPairCurv q s z -
      (pinPairCurv q s z).conjTranspose * pinPair q s z)
  have hG : ∀ S T, IntegrableOn (fun z => G z S T) disk := fun S T => by
    have h1 := continuous_fockMul_entry (continuous_fockAdj_entry (continuous_pinPair_entry q s))
      (continuous_pinPairCurv_entry q s) S T
    have h2 := continuous_fockMul_entry (continuous_fockAdj_entry (continuous_pinPairCurv_entry q s))
      (continuous_pinPair_entry q s) S T
    have hsub : Continuous fun z =>
        ((pinPair q s z).conjTranspose * pinPairCurv q s z) S T -
        ((pinPairCurv q s z).conjTranspose * pinPair q s z) S T :=
      continuous_sub.comp (h1.prodMk h2)
    have hcont : Continuous fun z => G z S T := by
      have hfun : (fun z => G z S T) = fun z => ((pairNorm q : ℂ) * Complex.I) *
          (((pinPair q s z).conjTranspose * pinPairCurv q s z) S T -
            ((pinPairCurv q s z).conjTranspose * pinPair q s z) S T) := by
        funext z
        simp only [G, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [hfun]
      exact continuous_const.mul hsub
    exact continuous_integrableOn_ball hcont _
  have hM : ∀ S T, pathPot q s S T = ∫ z in disk, G z S T := fun S T => by
    simp only [pathPot, G, disk, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.star_eq_conjTranspose, Complex.real_smul, smul_eq_mul, integral_const_mul] <;> ring
  have hE : ∀ z, ρ (G z) = F.spherePotDens η q s z := fun z => by
    simp only [G, pinPair, pinPairCurv, ← Matrix.star_eq_conjTranspose, map_smul, map_sub, map_add,
      map_mul, map_star, F.embedding_fieldOp hη hρ]
    rfl
  have h := map_integral ρ hG hM
  simp only [hE] at h
  exact h

/-- For `|s| ≤ 1`, the densities of `northPath` agree with `northHamDens` and `northPotDens`. -/
private lemma northPath_dens_eq (q : ℕ) {s : ℝ} (hs : |s| ≤ 1) (z : ℂ) :
    (F.northPath hη q).energyFam.dens s z = F.northHamDens η q s z ∧
      (F.northPath hη q).potFam.dens s z = F.northPotDens η q s z := by
  constructor
  · rw [PairModel.PinCoeffs.energyFam_dens]
    simp only [northPath, northFam, PairModel.PinCoeffs.pr, clamp_of_abs_le hs, northHamDens,
      pinEnergyDens]
    rfl
  · rw [PairModel.PinCoeffs.potFam_dens]
    simp only [northPath, northFam, PairModel.PinCoeffs.pr, PairModel.PinCoeffs.prv,
      clamp_of_abs_le hs, northPotDens, pinPotDens]
    rfl

/-- Combining two summable smeared fields with a complex weight `i`. -/
private lemma smearOf_add_I_smul {u v : Slot → ℂ}
    (hu : Summable fun x => u x • F.a x) (hv : Summable fun x => v x • F.a x) :
    smearOf F.a u + Complex.I • smearOf F.a v = smearOf F.a (fun x => u x + Complex.I * v x) := by
  have h1 : HasSum (fun x => u x • F.a x) (smearOf F.a u) := hu.hasSum
  have h2 : HasSum (fun x => Complex.I • (v x • F.a x)) (Complex.I • smearOf F.a v) :=
    hv.hasSum.const_smul Complex.I
  refine ((h1.add h2).congr_fun fun x => ?_).tsum_eq.symm
  rw [smul_smul, ← add_smul]

include hη in
/-- Any coefficient sequence vanishing on large window numbers yields a summable smeared field. -/
private lemma summable_smear_of_num_cutoff (N : ℕ) {u : Slot → ℂ}
    (hu : ∀ x : Slot, N < x.num → u x = 0) :
    Summable fun x : Slot => u x • F.a x := by
  refine summable_of_ne_finset_zero (s := (F.roof hη).sites 0 (2 * (N : ℝ))) fun x hx => ?_
  have hpos : (F.roof hη).pos x = x.center := rfl
  have hgt : 2 * (N : ℝ) < ‖x.center‖ := by
    by_contra hle
    have hmem : ‖(F.roof hη).pos x - 0‖ ≤ 2 * (N : ℝ) := by
      rw [sub_zero, hpos]
      linarith
    exact hx (LatticeSystem.mem_sites.mpr hmem)
  have hnum : N < x.num := by
    have hreal : (N : ℝ) < (x.num : ℝ) := by linarith [norm_center_le_two_num x]
    exact_mod_cast hreal
  simp [hu x hnum]

include hη in
/-- Truncated full and northern sphere coefficients are finitely supported, hence summable. -/
private lemma summable_zeroOn_all_north (X : Finset Slot) (q : ℕ) (u : ℕ → ℂ) (z : ℂ) :
    Summable (fun x => zeroOn X (allCoeff η q u) x • F.a x) ∧
      Summable (fun x => zeroOn X (northCoeff η q u z) x • F.a x) := by
  refine ⟨F.summable_smear_of_num_cutoff hη (q + 3) fun x hx => ?_,
    F.summable_smear_of_num_cutoff hη (q + 3) fun x hx => ?_⟩
  · simp [zeroOn, allCoeff, sphereFrameCoeff_eq_zero hη u hx]
  · simp [zeroOn, northCoeff, sphereFrameCoeff_eq_zero hη u hx]

/-- A pair energy density built from fields vanishing on `X` commutes with `modeAlgebra F.a X`. -/
private lemma commute_pinEnergyDens [Nontrivial 𝔅] (w : ℝ) {c : ℝ} {u v : Slot → ℂ}
    {X : Finset Slot}
    (hu : ∀ s : Finset Slot, ∑ x ∈ s, ‖u x‖ ^ 2 ≤ c)
    (hv : ∀ s : Finset Slot, ∑ x ∈ s, ‖v x‖ ^ 2 ≤ c)
    (hu0 : ∀ x ∈ X, u x = 0) (hv0 : ∀ x ∈ X, v x = 0)
    {M : 𝔅} (hM : M ∈ modeAlgebra F.a X) :
    Commute (pinEnergyDens w (smearOf F.a u) (smearOf F.a v)) M := by
  have h : pinEnergyDens w (smearOf F.a u) (smearOf F.a v) =
      pairEnergy w 0 (smearOf F.a u) (smearOf F.a v) := by
    simp [pinEnergyDens, pairEnergy]
  rw [h]
  exact commute_pairEnergy F.isCAR hu hv hu0 hv0 hM

/-- A pair potential density built from summable fields vanishing on `X` commutes with `modeAlgebra F.a X`. -/
private lemma commute_pinPotDens [Nontrivial 𝔅] (w : ℝ) {c : ℝ} {u₁ u₂ u₃ u₄ : Slot → ℂ}
    {X : Finset Slot}
    (h1 : ∀ s : Finset Slot, ∑ x ∈ s, ‖u₁ x‖ ^ 2 ≤ c)
    (h2 : ∀ s : Finset Slot, ∑ x ∈ s, ‖u₂ x‖ ^ 2 ≤ c)
    (h3 : ∀ s : Finset Slot, ∑ x ∈ s, ‖u₃ x‖ ^ 2 ≤ c)
    (h4 : ∀ s : Finset Slot, ∑ x ∈ s, ‖u₄ x‖ ^ 2 ≤ c)
    (hs1 : Summable fun x => u₁ x • F.a x) (hs2 : Summable fun x => u₂ x • F.a x)
    (hs3 : Summable fun x => u₃ x • F.a x) (hs4 : Summable fun x => u₄ x • F.a x)
    (h10 : ∀ x ∈ X, u₁ x = 0) (h20 : ∀ x ∈ X, u₂ x = 0)
    (h30 : ∀ x ∈ X, u₃ x = 0) (h40 : ∀ x ∈ X, u₄ x = 0)
    {M : 𝔅} (hM : M ∈ modeAlgebra F.a X) :
    Commute (pinPotDens w (smearOf F.a u₁) (smearOf F.a u₂) (smearOf F.a u₃) (smearOf F.a u₄))
      M := by
  rw [pinPotDens_eq_pairEnergy, F.smearOf_add_I_smul hs1 hs3, F.smearOf_add_I_smul hs2 hs4]
  have hc0 : 0 ≤ c := by simpa using h1 ∅
  have hle : ∀ {u : Slot → ℂ}, (∀ s, ∑ x ∈ s, ‖u x‖ ^ 2 ≤ c) → ∀ s, ∑ x ∈ s, ‖u x‖ ^ 2 ≤ 4 * c :=
    fun hu s => (hu s).trans (by linarith)
  have c1 := commute_pairEnergy (w₂ := 1) (w₁ := 0) F.isCAR (sum_add_I_mul_le h1 h3) (hle h2)
    (fun x hx => by simp [h10 x hx, h30 x hx]) h20 hM
  have c2 := commute_pairEnergy (w₂ := 1) (w₁ := 0) F.isCAR (hle h1) (hle h2) h10 h20 hM
  have c3 := commute_pairEnergy (w₂ := 1) (w₁ := 0) F.isCAR (hle h3) (hle h2) h30 h20 hM
  have c4 := commute_pairEnergy (w₂ := 1) (w₁ := 0) F.isCAR (hle h1) (sum_add_I_mul_le h2 h4)
    h10 (fun x hx => by simp [h20 x hx, h40 x hx]) hM
  have c5 := commute_pairEnergy (w₂ := 1) (w₁ := 0) F.isCAR (hle h1) (hle h4) h10 h40 hM
  exact (((c1.sub_left c2).sub_left c3).add_left ((c4.sub_left c2).sub_left c5)).smul_left (w : ℂ)

/-! ## 4. Open lemmas depending on `LocBd` from `Abstract/Quasilocal.lean` -/

/-- Localization at a higher decay order implies localization at order `4`. -/
private lemma locBd_mono_four {D : ℕ} {C : ℝ} {B : 𝔅} (hD : 4 ≤ D)
    (hB : (F.pathRoof hη).LocBd 0 D C B) : (F.pathRoof hη).LocBd 0 4 C B :=
  hB.mono hD le_rfl

/-- Extracting a local approximant and norm bounds from `LocBd` at the origin. -/
private lemma locBd_approx {D : ℕ} {C : ℝ} {B : 𝔅} (hB : (F.pathRoof hη).LocBd 0 D C B)
    {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ C ∧ ‖B‖ ≤ C ∧ ∃ B₀ ∈ modeAlgebra F.a ((F.roof hη).sites 0 R),
      ‖B - B₀‖ ≤ 2 * C * ((1 + R) ^ D)⁻¹ ∧ ‖B₀‖ ≤ 3 * C := by
  have hC := hB.pos
  obtain ⟨B₀, hB₀, hle⟩ := hB.exists_near hR
  rw [← mul_assoc] at hle
  refine ⟨hC.le, hB.norm_le, B₀, hB₀, hle, ?_⟩
  have h1 : ((1 + R) ^ D)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h2 : ‖B₀‖ ≤ ‖B‖ + ‖B - B₀‖ := by
    have h3 := norm_sub_le B (B - B₀)
    rwa [sub_sub_cancel] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C)
  linarith [hB.norm_le]

/-! ## 5. Pointwise density bounds on the Lambert disk -/

include hη in
/-- Near the pole, full and northern smeared pinning fields agree to any inverse power of flux. -/
private lemma exists_pin_tail_diff [Nontrivial 𝔅] (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (z : ℂ) (s : ℝ) (u : ℂ → ℕ → ℂ),
      1 ≤ q → InDisk q z → ‖z‖ ^ 2 ≤ (q : ℝ) / 16 → |s| ≤ 1 → IsOrbitalPair q u →
      ‖F.sphereField η q (pinVec s u z) - smearOf F.a (northCoeff η q (pinVec s u z) z)‖ ≤
          C * ((q : ℝ) ^ l)⁻¹ ∧
      ‖F.sphereField η q (pinVecCurv s u z) - smearOf F.a (northCoeff η q (pinVecCurv s u z) z)‖ ≤
          C * ((q : ℝ) ^ l)⁻¹ := by
  obtain ⟨K, m, hK, hsq⟩ := exists_pin_sq_bound hη
  obtain ⟨C, hC, htail⟩ := pin_tail hη (2 * l)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun q z s u hq hz hz16 hs hu => ?_⟩
  have hδ : 0 ≤ Real.sqrt C * ((q : ℝ) ^ l)⁻¹ := by positivity
  have hδsq : C * ((q : ℝ) ^ (2 * l))⁻¹ = (Real.sqrt C * ((q : ℝ) ^ l)⁻¹) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC, inv_pow, ← pow_mul, mul_comm l 2]
  constructor
  · rw [F.sphereField_eq_smearOf]
    exact norm_smearOf_sub_le F.isCAR hδ
      (fun σ => (hsq q z σ s u hq hz hs hu).1)
      (fun σ => (hsq q z σ s u hq hz hs hu).2.2.1)
      (fun σ => (sum_sub_northCoeff_le hz
        (fun τ hτ => (htail q z τ s u hq hz16 hs hu hτ).1) σ).trans_eq hδsq)
  · rw [F.sphereField_eq_smearOf]
    exact norm_smearOf_sub_le F.isCAR hδ
      (fun σ => (hsq q z σ s u hq hz hs hu).2.1)
      (fun σ => (hsq q z σ s u hq hz hs hu).2.2.2)
      (fun σ => (sum_sub_northCoeff_le hz
        (fun τ hτ => (htail q z τ s u hq hz16 hs hu hτ).2) σ).trans_eq hδsq)

include hη in
/-- Near the pole (`|z|² ≤ q/16`), the full and northern densities agree to any inverse flux power. -/
private lemma exists_dens_close_inner [Nontrivial 𝔅] (r : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (q : ℕ) (z : ℂ) (s : ℝ),
      1 ≤ q → InDisk q z → ‖z‖ ^ 2 ≤ (q : ℝ) / 16 → |s| ≤ 1 →
      ‖F.sphereHamDens η q s z - F.northHamDens η q s z‖ ≤ c * ((q : ℝ) ^ r)⁻¹ ∧
      ‖F.spherePotDens η q s z - F.northPotDens η q s z‖ ≤ c * ((q : ℝ) ^ r)⁻¹ := by
  obtain ⟨K, m, hK, hsq⟩ := exists_pin_sq_bound hη
  obtain ⟨C, hC, hdiff⟩ := F.exists_pin_tail_diff hη (3 * m + r)
  refine ⟨16 * K ^ 3 * C, by positivity, fun q z s hq hz hz16 hs => ?_⟩
  have hM : 0 ≤ K * (q : ℝ) ^ m := by positivity
  have hδ : 0 ≤ C * ((q : ℝ) ^ (3 * m + r))⁻¹ := by positivity
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (q : ℝ) ^ (3 * m) * ((q : ℝ) ^ (3 * m + r))⁻¹ = ((q : ℝ) ^ r)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), one_mul]
  have hf := norm_smearOf_le F.isCAR hM (fun σ => (hsq q z σ s _ hq hz hs (Or.inr rfl)).1)
  have hg := norm_smearOf_le F.isCAR hM (fun σ => (hsq q z σ s _ hq hz hs (Or.inl rfl)).1)
  have hf' := norm_smearOf_le F.isCAR hM (fun σ => (hsq q z σ s _ hq hz hs (Or.inr rfl)).2.1)
  have hg' := norm_smearOf_le F.isCAR hM (fun σ => (hsq q z σ s _ hq hz hs (Or.inl rfl)).2.1)
  have hfn := norm_smearOf_le F.isCAR hM (fun σ => (hsq q z σ s _ hq hz hs (Or.inr rfl)).2.2.1)
  have hgn := norm_smearOf_le F.isCAR hM (fun σ => (hsq q z σ s _ hq hz hs (Or.inl rfl)).2.2.1)
  have hfn' := norm_smearOf_le F.isCAR hM (fun σ => (hsq q z σ s _ hq hz hs (Or.inr rfl)).2.2.2)
  have hgn' := norm_smearOf_le F.isCAR hM (fun σ => (hsq q z σ s _ hq hz hs (Or.inl rfl)).2.2.2)
  have df := (hdiff q z s _ hq hz hz16 hs (Or.inr rfl)).1
  have dg := (hdiff q z s _ hq hz hz16 hs (Or.inl rfl)).1
  have df' := (hdiff q z s _ hq hz hz16 hs (Or.inr rfl)).2
  have dg' := (hdiff q z s _ hq hz hz16 hs (Or.inl rfl)).2
  have hH := norm_pinEnergyDens_sub_le (pairNorm_nonneg q) (pairNorm_le_one q) hM hδ
    hf hg hfn hgn df dg
  have hV := norm_pinPotDens_sub_le (pairNorm_nonneg q) (pairNorm_le_one q) hM hδ
    hf hg hf' hg' hfn hgn hfn' hgn' df dg df' dg'
  have hscale : 16 * (K * (q : ℝ) ^ m) ^ 3 * (C * ((q : ℝ) ^ (3 * m + r))⁻¹) =
      16 * K ^ 3 * C * ((q : ℝ) ^ r)⁻¹ := by
    calc _ = (16 * K ^ 3 * C) * ((q : ℝ) ^ (3 * m) * ((q : ℝ) ^ (3 * m + r))⁻¹) := by
            rw [mul_pow, ← pow_mul, mul_comm m 3]; ring
      _ = 16 * K ^ 3 * C * ((q : ℝ) ^ r)⁻¹ := by rw [hpow]
  have h4le : 4 * (K * (q : ℝ) ^ m) ^ 3 * (C * ((q : ℝ) ^ (3 * m + r))⁻¹) ≤
      16 * (K * (q : ℝ) ^ m) ^ 3 * (C * ((q : ℝ) ^ (3 * m + r))⁻¹) := by
    have h0 : 0 ≤ (K * (q : ℝ) ^ m) ^ 3 * (C * ((q : ℝ) ^ (3 * m + r))⁻¹) := by positivity
    rw [mul_assoc 4, mul_assoc 16]
    linarith
  exact ⟨(hH.trans h4le).trans_eq hscale, hV.trans_eq hscale⟩

/-- For `|z|² > q/16` and `q ≥ 5`, the pinning fields have tiny weight on slots within `√q/8`. -/
private lemma exists_pin_near_sq_bound (r : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (q : ℕ) (z : ℂ) (s : ℝ) (u : ℂ → ℕ → ℂ),
      5 ≤ q → InDisk q z → (q : ℝ) / 16 < ‖z‖ ^ 2 → |s| ≤ 1 → IsOrbitalPair q u →
      ∑ x ∈ (F.roof hη).sites 0 (Real.sqrt (q : ℝ) / 8), ‖allCoeff η q (pinVec s u z) x‖ ^ 2 ≤
          (c * ((q : ℝ) ^ r)⁻¹) ^ 2 ∧
      ∑ x ∈ (F.roof hη).sites 0 (Real.sqrt (q : ℝ) / 8), ‖allCoeff η q (pinVecCurv s u z) x‖ ^ 2 ≤
          (c * ((q : ℝ) ^ r)⁻¹) ^ 2 ∧
      ∑ x ∈ (F.roof hη).sites 0 (Real.sqrt (q : ℝ) / 8), ‖northCoeff η q (pinVec s u z) z x‖ ^ 2 ≤
          (c * ((q : ℝ) ^ r)⁻¹) ^ 2 ∧
      ∑ x ∈ (F.roof hη).sites 0 (Real.sqrt (q : ℝ) / 8), ‖northCoeff η q (pinVecCurv s u z) z x‖ ^ 2 ≤
          (c * ((q : ℝ) ^ r)⁻¹) ^ 2 := by
  obtain ⟨B, hB, hdec⟩ := north_pin_decay hη (2 * r + 1)
  refine ⟨Real.sqrt (F.roof hη).density * B * (64 : ℝ) ^ r, by positivity,
    fun q z s u hq5 hz hz2 hs hu => ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hcurv : ∀ x : Slot, 4 * x.num ^ 2 ≤ q →
      ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖ ≤ B * ((1 + ‖z - x.center‖) ^ (2 * r + 1))⁻¹ := by
    intro x hx
    have h3 := (hdec q z x s s u hq1 hz hx hs hs hu).2.2.1
    calc ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖
        = 1 * ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖ := (one_mul _).symm
      _ ≤ chartRho z * ‖sphereFrameCoeff η q (pinVecCurv s u z) x‖ :=
          mul_le_mul_of_nonneg_right (one_le_chartRho z) (norm_nonneg _)
      _ ≤ B * ((1 + ‖z - x.center‖) ^ (2 * r + 1))⁻¹ := h3
  have hfactor : Real.sqrt (F.roof hη).density * B * ((1 + Real.sqrt (q : ℝ) / 8) ^ (2 * r))⁻¹ ≤
      Real.sqrt (F.roof hη).density * B * (64 : ℝ) ^ r * ((q : ℝ) ^ r)⁻¹ := by
    rw [mul_assoc (Real.sqrt (F.roof hη).density * B)]
    exact mul_le_mul_of_nonneg_left (inv_one_add_sqrt_div_eight_le hq1 r) (by positivity)
  have hsq_mono :
      (Real.sqrt (F.roof hη).density * B * ((1 + Real.sqrt (q : ℝ) / 8) ^ (2 * r))⁻¹) ^ 2 ≤
        (Real.sqrt (F.roof hη).density * B * (64 : ℝ) ^ r * ((q : ℝ) ^ r)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfactor 2
  have ha1 := (F.sum_near_le hη hq5 hz2 hB (fun x hx =>
    (hdec q z x s s u hq1 hz hx hs hs hu).1)).trans hsq_mono
  have ha2 := (F.sum_near_le hη hq5 hz2 hB hcurv).trans hsq_mono
  exact ⟨ha1, ha2, sum_northCoeff_le z _ ha1, sum_northCoeff_le z _ ha2⟩

/-- Truncating a coefficient sequence on `X` preserves its norm bound and changes the smeared field by the weight on `X`. -/
private lemma smearOf_zeroOn_bounds [Nontrivial 𝔅] {X : Finset Slot} {v : Slot → ℂ} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hv : ∀ σ : Finset Slot, ∑ x ∈ σ, ‖v x‖ ^ 2 ≤ M ^ 2)
    (hvX : ∑ x ∈ X, ‖v x‖ ^ 2 ≤ δ ^ 2) :
    ‖smearOf F.a v‖ ≤ M ∧ ‖smearOf F.a (zeroOn X v)‖ ≤ M ∧
      ‖smearOf F.a v - smearOf F.a (zeroOn X v)‖ ≤ δ := by
  have hv0 : ∀ σ : Finset Slot, ∑ x ∈ σ, ‖zeroOn X v x‖ ^ 2 ≤ M ^ 2 :=
    fun σ => (sum_zeroOn_le X v σ).trans (hv σ)
  exact ⟨norm_smearOf_le F.isCAR hM hv, norm_smearOf_le F.isCAR hM hv0,
    norm_smearOf_sub_le F.isCAR hδ hv hv0 fun σ => (sum_sub_zeroOn_le X v σ).trans hvX⟩

/-- Truncating four coefficient sequences on `X` controls both pair densities. -/
private lemma dens_trunc_of_sq_bounds [Nontrivial 𝔅] {X : Finset Slot} {w M δ : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hM : 0 ≤ M) (hδ : 0 ≤ δ) {u₁ u₂ u₃ u₄ : Slot → ℂ}
    (h1 : ∀ σ, ∑ x ∈ σ, ‖u₁ x‖ ^ 2 ≤ M ^ 2) (h2 : ∀ σ, ∑ x ∈ σ, ‖u₂ x‖ ^ 2 ≤ M ^ 2)
    (h3 : ∀ σ, ∑ x ∈ σ, ‖u₃ x‖ ^ 2 ≤ M ^ 2) (h4 : ∀ σ, ∑ x ∈ σ, ‖u₄ x‖ ^ 2 ≤ M ^ 2)
    (h1X : ∑ x ∈ X, ‖u₁ x‖ ^ 2 ≤ δ ^ 2) (h2X : ∑ x ∈ X, ‖u₂ x‖ ^ 2 ≤ δ ^ 2)
    (h3X : ∑ x ∈ X, ‖u₃ x‖ ^ 2 ≤ δ ^ 2) (h4X : ∑ x ∈ X, ‖u₄ x‖ ^ 2 ≤ δ ^ 2) :
    ‖pinEnergyDens w (smearOf F.a u₁) (smearOf F.a u₂) -
        pinEnergyDens w (smearOf F.a (zeroOn X u₁)) (smearOf F.a (zeroOn X u₂))‖ ≤ 16 * M ^ 3 * δ ∧
      ‖pinPotDens w (smearOf F.a u₁) (smearOf F.a u₂) (smearOf F.a u₃) (smearOf F.a u₄) -
        pinPotDens w (smearOf F.a (zeroOn X u₁)) (smearOf F.a (zeroOn X u₂))
          (smearOf F.a (zeroOn X u₃)) (smearOf F.a (zeroOn X u₄))‖ ≤ 16 * M ^ 3 * δ := by
  have b1 := F.smearOf_zeroOn_bounds hM hδ h1 h1X
  have b2 := F.smearOf_zeroOn_bounds hM hδ h2 h2X
  have b3 := F.smearOf_zeroOn_bounds hM hδ h3 h3X
  have b4 := F.smearOf_zeroOn_bounds hM hδ h4 h4X
  have hE := norm_pinEnergyDens_sub_le hw0 hw1 hM hδ b1.1 b2.1 b1.2.1 b2.2.1 b1.2.2 b2.2.2
  have hV := norm_pinPotDens_sub_le hw0 hw1 hM hδ b1.1 b2.1 b3.1 b4.1
    b1.2.1 b2.2.1 b3.2.1 b4.2.1 b1.2.2 b2.2.2 b3.2.2 b4.2.2
  have hM3δ : 0 ≤ M ^ 3 * δ := by positivity
  refine ⟨hE.trans ?_, hV⟩
  rw [mul_assoc 4, mul_assoc 16]
  linarith

/-- Uniform polynomial flux norm bounds on all four pinning densities on the Lambert disk. -/
private lemma norm_dens_le_of_sq [Nontrivial 𝔅] {K : ℝ} {m q : ℕ} (hK : 0 ≤ K) {z : ℂ} {s : ℝ}
    (h1 : ∀ σ, ∑ x ∈ σ, ‖allCoeff η q (pinVec s (excitedVec q) z) x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2)
    (h2 : ∀ σ, ∑ x ∈ σ, ‖allCoeff η q (pinVec s (coherentVec q) z) x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2)
    (h3 : ∀ σ, ∑ x ∈ σ, ‖allCoeff η q (pinVecCurv s (excitedVec q) z) x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2)
    (h4 : ∀ σ, ∑ x ∈ σ, ‖allCoeff η q (pinVecCurv s (coherentVec q) z) x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2) :
    ‖F.sphereHamDens η q s z‖ ≤ 4 * K ^ 4 * (q : ℝ) ^ (4 * m) ∧
      ‖F.northHamDens η q s z‖ ≤ 4 * K ^ 4 * (q : ℝ) ^ (4 * m) ∧
      ‖F.spherePotDens η q s z‖ ≤ 4 * K ^ 4 * (q : ℝ) ^ (4 * m) ∧
      ‖F.northPotDens η q s z‖ ≤ 4 * K ^ 4 * (q : ℝ) ^ (4 * m) := by
  have hM : 0 ≤ K * (q : ℝ) ^ m := by positivity
  have hf := norm_smearOf_le F.isCAR hM h1
  have hg := norm_smearOf_le F.isCAR hM h2
  have hf' := norm_smearOf_le F.isCAR hM h3
  have hg' := norm_smearOf_le F.isCAR hM h4
  have hfn := norm_smearOf_le F.isCAR hM fun σ => sum_northCoeff_le z σ (h1 σ)
  have hgn := norm_smearOf_le F.isCAR hM fun σ => sum_northCoeff_le z σ (h2 σ)
  have hfn' := norm_smearOf_le F.isCAR hM fun σ => sum_northCoeff_le z σ (h3 σ)
  have hgn' := norm_smearOf_le F.isCAR hM fun σ => sum_northCoeff_le z σ (h4 σ)
  have hpow : (K * (q : ℝ) ^ m) ^ 4 = K ^ 4 * (q : ℝ) ^ (4 * m) := by
    rw [mul_pow, ← pow_mul, mul_comm m 4]
  have h0 : 0 ≤ K ^ 4 * (q : ℝ) ^ (4 * m) := by positivity
  have hSH : ‖F.sphereHamDens η q s z‖ ≤ 4 * K ^ 4 * (q : ℝ) ^ (4 * m) := by
    rw [sphereHamDens, F.sphereField_eq_smearOf, F.sphereField_eq_smearOf]
    refine (norm_pinEnergyDens_le (pairNorm_nonneg q) (pairNorm_le_one q) hM hf hg).trans ?_
    rw [hpow, mul_assoc]
    linarith
  have hNH : ‖F.northHamDens η q s z‖ ≤ 4 * K ^ 4 * (q : ℝ) ^ (4 * m) := by
    rw [northHamDens]
    refine (norm_pinEnergyDens_le (pairNorm_nonneg q) (pairNorm_le_one q) hM hfn hgn).trans ?_
    rw [hpow, mul_assoc]
    linarith
  have hSV : ‖F.spherePotDens η q s z‖ ≤ 4 * K ^ 4 * (q : ℝ) ^ (4 * m) := by
    rw [spherePotDens, F.sphereField_eq_smearOf, F.sphereField_eq_smearOf,
      F.sphereField_eq_smearOf, F.sphereField_eq_smearOf]
    refine (norm_pinPotDens_le (pairNorm_nonneg q) (pairNorm_le_one q) hM hf hg hf' hg').trans_eq ?_
    rw [hpow, mul_assoc]
  have hNV : ‖F.northPotDens η q s z‖ ≤ 4 * K ^ 4 * (q : ℝ) ^ (4 * m) := by
    rw [northPotDens]
    refine (norm_pinPotDens_le (pairNorm_nonneg q) (pairNorm_le_one q) hM hfn hgn hfn' hgn').trans_eq ?_
    rw [hpow, mul_assoc]
  exact ⟨hSH, hNH, hSV, hNV⟩

/-- Commutator bound for a single energy/potential density pair truncated on `X`. -/
private lemma outer_comm_pair [Nontrivial 𝔅] {K cN cD C : ℝ} {m q r : ℕ}
    {X : Finset Slot} {B B₀ : 𝔅} {u₁ u₂ u₃ u₄ : Slot → ℂ}
    (hK : 0 ≤ K) (hcN : 0 ≤ cN) (hcD : 0 ≤ cD) (hC : 0 ≤ C) (hq1 : 1 ≤ q)
    (hB₀mem : B₀ ∈ modeAlgebra F.a X) (hB₀norm : ‖B₀‖ ≤ 3 * C)
    (hBB₀ : ‖B - B₀‖ ≤ cD * C * ((q : ℝ) ^ (4 * m + r + 2))⁻¹)
    (hsq1 : ∀ σ, ∑ x ∈ σ, ‖u₁ x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2)
    (hsq2 : ∀ σ, ∑ x ∈ σ, ‖u₂ x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2)
    (hsq3 : ∀ σ, ∑ x ∈ σ, ‖u₃ x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2)
    (hsq4 : ∀ σ, ∑ x ∈ σ, ‖u₄ x‖ ^ 2 ≤ (K * (q : ℝ) ^ m) ^ 2)
    (hn1 : ∑ x ∈ X, ‖u₁ x‖ ^ 2 ≤ (cN * ((q : ℝ) ^ (3 * m + r))⁻¹) ^ 2)
    (hn2 : ∑ x ∈ X, ‖u₂ x‖ ^ 2 ≤ (cN * ((q : ℝ) ^ (3 * m + r))⁻¹) ^ 2)
    (hn3 : ∑ x ∈ X, ‖u₃ x‖ ^ 2 ≤ (cN * ((q : ℝ) ^ (3 * m + r))⁻¹) ^ 2)
    (hn4 : ∑ x ∈ X, ‖u₄ x‖ ^ 2 ≤ (cN * ((q : ℝ) ^ (3 * m + r))⁻¹) ^ 2)
    (hs1 : Summable fun x => zeroOn X u₁ x • F.a x) (hs2 : Summable fun x => zeroOn X u₂ x • F.a x)
    (hs3 : Summable fun x => zeroOn X u₃ x • F.a x) (hs4 : Summable fun x => zeroOn X u₄ x • F.a x) :
    ‖pinEnergyDens (pairNorm q) (smearOf F.a u₁) (smearOf F.a u₂) * B -
      B * pinEnergyDens (pairNorm q) (smearOf F.a u₁) (smearOf F.a u₂)‖ ≤
        (6 * (16 * K ^ 3 * cN) + 2 * (4 * K ^ 4) * cD) * C * ((q : ℝ) ^ r)⁻¹ ∧
    ‖pinPotDens (pairNorm q) (smearOf F.a u₁) (smearOf F.a u₂) (smearOf F.a u₃) (smearOf F.a u₄) * B -
      B * pinPotDens (pairNorm q) (smearOf F.a u₁) (smearOf F.a u₂) (smearOf F.a u₃) (smearOf F.a u₄)‖ ≤
        (6 * (16 * K ^ 3 * cN) + 2 * (4 * K ^ 4) * cD) * C * ((q : ℝ) ^ r)⁻¹ := by
  have hM : 0 ≤ K * (q : ℝ) ^ m := by positivity
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow3 : 16 * (K * (q : ℝ) ^ m) ^ 3 * (cN * ((q : ℝ) ^ (3 * m + r))⁻¹) =
      (16 * K ^ 3 * cN) * ((q : ℝ) ^ r)⁻¹ := by
    have hcancel : (q : ℝ) ^ (3 * m) * ((q : ℝ) ^ (3 * m + r))⁻¹ = ((q : ℝ) ^ r)⁻¹ := by
      rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), one_mul]
    calc _ = (16 * K ^ 3 * cN) * ((q : ℝ) ^ (3 * m) * ((q : ℝ) ^ (3 * m + r))⁻¹) := by
            rw [mul_pow, ← pow_mul, mul_comm m 3]; ring
      _ = (16 * K ^ 3 * cN) * ((q : ℝ) ^ r)⁻¹ := by rw [hcancel]
  have hpow4 : (K * (q : ℝ) ^ m) ^ 4 = K ^ 4 * (q : ℝ) ^ (4 * m) := by
    rw [mul_pow, ← pow_mul, mul_comm m 4]
  have htr := F.dens_trunc_of_sq_bounds (pairNorm_nonneg q) (pairNorm_le_one q) hM (by positivity)
    hsq1 hsq2 hsq3 hsq4 hn1 hn2 hn3 hn4
  rw [hpow3] at htr
  have hE_norm : ‖pinEnergyDens (pairNorm q) (smearOf F.a u₁) (smearOf F.a u₂)‖ ≤
      (4 * K ^ 4) * (q : ℝ) ^ (4 * m) := by
    have h0 : 0 ≤ K ^ 4 * (q : ℝ) ^ (4 * m) := by positivity
    refine (norm_pinEnergyDens_le (pairNorm_nonneg q) (pairNorm_le_one q) hM
      (norm_smearOf_le F.isCAR hM hsq1) (norm_smearOf_le F.isCAR hM hsq2)).trans ?_
    rw [hpow4, mul_assoc]
    linarith
  have hV_norm : ‖pinPotDens (pairNorm q) (smearOf F.a u₁) (smearOf F.a u₂)
      (smearOf F.a u₃) (smearOf F.a u₄)‖ ≤ (4 * K ^ 4) * (q : ℝ) ^ (4 * m) := by
    refine (norm_pinPotDens_le (pairNorm_nonneg q) (pairNorm_le_one q) hM
      (norm_smearOf_le F.isCAR hM hsq1) (norm_smearOf_le F.isCAR hM hsq2)
      (norm_smearOf_le F.isCAR hM hsq3) (norm_smearOf_le F.isCAR hM hsq4)).trans_eq ?_
    rw [hpow4, mul_assoc]
  have hz0 : ∀ (u : Slot → ℂ), ∀ x ∈ X, zeroOn X u x = 0 := fun u x hx => if_pos hx
  have hcE := F.commute_pinEnergyDens (pairNorm q) (fun σ => (sum_zeroOn_le X _ σ).trans (hsq1 σ))
    (fun σ => (sum_zeroOn_le X _ σ).trans (hsq2 σ)) (hz0 _) (hz0 _) hB₀mem
  have hcV := F.commute_pinPotDens (pairNorm q) (fun σ => (sum_zeroOn_le X _ σ).trans (hsq1 σ))
    (fun σ => (sum_zeroOn_le X _ σ).trans (hsq2 σ)) (fun σ => (sum_zeroOn_le X _ σ).trans (hsq3 σ))
    (fun σ => (sum_zeroOn_le X _ σ).trans (hsq4 σ)) hs1 hs2 hs3 hs4 (hz0 _) (hz0 _) (hz0 _) (hz0 _) hB₀mem
  exact ⟨norm_comm_outer_step (by positivity) (by positivity) hC hcD hq1 hE_norm htr.1 hcE hB₀norm hBB₀,
    norm_comm_outer_step (by positivity) (by positivity) hC hcD hq1 hV_norm htr.2 hcV hB₀norm hBB₀⟩

/-- For `|z|² > q/16` and `q ≥ 5`, both commutator differences are `O(C q^{-r})`. -/
private lemma exists_dens_comm_outer [Nontrivial 𝔅] (r : ℕ) :
    ∃ (D : ℕ) (c : ℝ), 4 ≤ D ∧ 0 ≤ c ∧ ∀ (q : ℕ), 5 ≤ q → ∀ (s : ℝ), |s| ≤ 1 →
      ∀ (z : ℂ), InDisk q z → (q : ℝ) / 16 < ‖z‖ ^ 2 → ∀ (C : ℝ) (B : 𝔅),
        (F.pathRoof hη).LocBd 0 D C B →
        ‖(F.sphereHamDens η q s z * B - B * F.sphereHamDens η q s z) -
          (F.northHamDens η q s z * B - B * F.northHamDens η q s z)‖ ≤ c * C * ((q : ℝ) ^ r)⁻¹ ∧
        ‖(F.spherePotDens η q s z * B - B * F.spherePotDens η q s z) -
          (F.northPotDens η q s z * B - B * F.northPotDens η q s z)‖ ≤ c * C * ((q : ℝ) ^ r)⁻¹ := by
  obtain ⟨K, m, hK, hsq⟩ := exists_pin_sq_bound hη
  obtain ⟨cN, hcN, hnear⟩ := F.exists_pin_near_sq_bound hη (3 * m + r)
  set D := 2 * (4 * m + r + 2)
  set cD : ℝ := 2 * (64 : ℝ) ^ (4 * m + r + 2)
  refine ⟨D, 2 * (6 * (16 * K ^ 3 * cN) + 2 * (4 * K ^ 4) * cD), by omega, by positivity,
    fun q hq5 s hs z hz hz2 C B hB => ?_⟩
  have hq1 : 1 ≤ q := by omega
  set X := (F.roof hη).sites 0 (Real.sqrt (q : ℝ) / 8)
  obtain ⟨hC, _, B₀, hB₀mem, hBB₀, hB₀norm⟩ := F.locBd_approx hη hB (by positivity : 0 ≤ Real.sqrt (q : ℝ) / 8)
  have hBB₀' : ‖B - B₀‖ ≤ cD * C * ((q : ℝ) ^ (4 * m + r + 2))⁻¹ := by
    calc ‖B - B₀‖ ≤ 2 * C * ((1 + Real.sqrt (q : ℝ) / 8) ^ (2 * (4 * m + r + 2)))⁻¹ := hBB₀
      _ ≤ 2 * C * ((64 : ℝ) ^ (4 * m + r + 2) * ((q : ℝ) ^ (4 * m + r + 2))⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_one_add_sqrt_div_eight_le hq1 _) (by positivity)
      _ = cD * C * ((q : ℝ) ^ (4 * m + r + 2))⁻¹ := by simp only [cD]; ring
  have hA := F.outer_comm_pair hK hcN (by positivity) hC hq1 hB₀mem hB₀norm hBB₀'
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inr rfl)).1)
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inl rfl)).1)
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inr rfl)).2.1)
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inl rfl)).2.1)
    (hnear q z s _ hq5 hz hz2 hs (Or.inr rfl)).1 (hnear q z s _ hq5 hz hz2 hs (Or.inl rfl)).1
    (hnear q z s _ hq5 hz hz2 hs (Or.inr rfl)).2.1 (hnear q z s _ hq5 hz hz2 hs (Or.inl rfl)).2.1
    (F.summable_zeroOn_all_north hη X q _ z).1 (F.summable_zeroOn_all_north hη X q _ z).1
    (F.summable_zeroOn_all_north hη X q _ z).1 (F.summable_zeroOn_all_north hη X q _ z).1
  have hN := F.outer_comm_pair hK hcN (by positivity) hC hq1 hB₀mem hB₀norm hBB₀'
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inr rfl)).2.2.1)
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inl rfl)).2.2.1)
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inr rfl)).2.2.2)
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inl rfl)).2.2.2)
    (hnear q z s _ hq5 hz hz2 hs (Or.inr rfl)).2.2.1 (hnear q z s _ hq5 hz hz2 hs (Or.inl rfl)).2.2.1
    (hnear q z s _ hq5 hz hz2 hs (Or.inr rfl)).2.2.2 (hnear q z s _ hq5 hz hz2 hs (Or.inl rfl)).2.2.2
    (F.summable_zeroOn_all_north hη X q _ z).2 (F.summable_zeroOn_all_north hη X q _ z).2
    (F.summable_zeroOn_all_north hη X q _ z).2 (F.summable_zeroOn_all_north hη X q _ z).2
  dsimp only [sphereHamDens, northHamDens, spherePotDens, northPotDens, sphereField_eq_smearOf]
  exact ⟨(norm_sub_le _ _).trans ((add_le_add hA.1 hN.1).trans_eq (by ring)),
    (norm_sub_le _ _).trans ((add_le_add hA.2 hN.2).trans_eq (by ring))⟩

include hη in
/-- For bounded flux `1 ≤ q < 5`, both commutator differences are `O(C q^{-r})`. -/
private lemma exists_dens_comm_small [Nontrivial 𝔅] (r : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (q : ℕ), 1 ≤ q → q < 5 → ∀ (s : ℝ), |s| ≤ 1 →
      ∀ (z : ℂ), InDisk q z → ∀ (C : ℝ) (B : 𝔅), 0 ≤ C → ‖B‖ ≤ C →
        ‖(F.sphereHamDens η q s z * B - B * F.sphereHamDens η q s z) -
          (F.northHamDens η q s z * B - B * F.northHamDens η q s z)‖ ≤ c * C * ((q : ℝ) ^ r)⁻¹ ∧
        ‖(F.spherePotDens η q s z * B - B * F.spherePotDens η q s z) -
          (F.northPotDens η q s z * B - B * F.northPotDens η q s z)‖ ≤ c * C * ((q : ℝ) ^ r)⁻¹ := by
  obtain ⟨K, m, hK, hsq⟩ := exists_pin_sq_bound hη
  refine ⟨4 * (4 * K ^ 4) * (4 : ℝ) ^ (4 * m + r), by positivity,
    fun q hq1 hq5 s hs z hz C B hC hB => ?_⟩
  have hns := F.norm_dens_le_of_sq hK
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inr rfl)).1)
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inl rfl)).1)
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inr rfl)).2.1)
    (fun σ => (hsq q z σ s _ hq1 hz hs (Or.inl rfl)).2.1)
  exact ⟨norm_comm_small_step (by positivity) hC hq1 hq5 hns.1 hns.2.1 hB,
    norm_comm_small_step (by positivity) hC hq1 hq5 hns.2.2.1 hns.2.2.2 hB⟩

/-- Pointwise commutator comparison of full and northern pinning densities on the Lambert disk. -/
private lemma exists_path_dens_close (k : ℕ) :
    ∃ (D : ℕ) (c : ℝ), 4 ≤ D ∧ 0 ≤ c ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (s : ℝ), |s| ≤ 1 →
      ∀ (z : ℂ), InDisk q z → ∀ (C : ℝ) (B : 𝔅), (F.pathRoof hη).LocBd 0 D C B →
        ‖(F.sphereHamDens η q s z * B - B * F.sphereHamDens η q s z) -
          (F.northHamDens η q s z * B - B * F.northHamDens η q s z)‖ ≤
            c * C * ((q : ℝ) ^ (k + 1))⁻¹ ∧
        ‖(F.spherePotDens η q s z * B - B * F.spherePotDens η q s z) -
          (F.northPotDens η q s z * B - B * F.northPotDens η q s z)‖ ≤
            c * C * ((q : ℝ) ^ (k + 1))⁻¹ := by
  rcases subsingleton_or_nontrivial 𝔅 with hsub | hnt
  · refine ⟨4, 0, le_rfl, le_rfl, fun q hq s hs z hz C B hB => ?_⟩
    have hz0 : ∀ x : 𝔅, x = 0 := fun x => Subsingleton.elim x 0
    simp [hz0]
  · obtain ⟨D, cOut, hD, hcOut, hout⟩ := F.exists_dens_comm_outer hη (k + 1)
    obtain ⟨cIn, hcIn, hin⟩ := F.exists_dens_close_inner hη (k + 1)
    obtain ⟨cSm, hcSm, hsm⟩ := F.exists_dens_comm_small hη (k + 1)
    set c := max (2 * cIn) (max cOut cSm)
    refine ⟨D, c, hD, by positivity, fun q hq s hs z hz C B hB => ?_⟩
    obtain ⟨hC, hBnorm, _⟩ := F.locBd_approx hη hB le_rfl
    have hCq : 0 ≤ C * ((q : ℝ) ^ (k + 1))⁻¹ := by positivity
    have hscale : ∀ {a x : ℝ}, a ≤ c → x ≤ a * C * ((q : ℝ) ^ (k + 1))⁻¹ →
        x ≤ c * C * ((q : ℝ) ^ (k + 1))⁻¹ := fun ha hx =>
      hx.trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right ha hCq)
    by_cases hz16 : ‖z‖ ^ 2 ≤ (q : ℝ) / 16
    · have hi := hin q z s hq hz hz16 hs
      have hc1 : 2 * cIn ≤ c := le_max_left _ _
      exact ⟨hscale hc1 ((norm_comm_sub_comm_le _ _ B).trans
          ((mul_le_mul (mul_le_mul_of_nonneg_left hi.1 (by norm_num : (0 : ℝ) ≤ 2)) hBnorm
            (norm_nonneg _) (by positivity)).trans_eq (by ring))),
        hscale hc1 ((norm_comm_sub_comm_le _ _ B).trans
          ((mul_le_mul (mul_le_mul_of_nonneg_left hi.2 (by norm_num : (0 : ℝ) ≤ 2)) hBnorm
            (norm_nonneg _) (by positivity)).trans_eq (by ring)))⟩
    · by_cases hq5 : 5 ≤ q
      · have ho := hout q hq5 s hs z hz (lt_of_not_ge hz16) C B hB
        exact ⟨hscale ((le_max_left _ _).trans (le_max_right _ _)) ho.1,
          hscale ((le_max_left _ _).trans (le_max_right _ _)) ho.2⟩
      · have hs' := hsm q hq (by omega) s hs z hz C B hC hBnorm
        exact ⟨hscale ((le_max_right _ _).trans (le_max_right _ _)) hs'.1,
          hscale ((le_max_right _ _).trans (le_max_right _ _)) hs'.2⟩

/-! ## 6. Main theorems -/

/-- **The Hamiltonian and the potential of the pinning path of the sphere near the pole,** compared with the
derivations of the northern systems, up to every power of `1/q`. -/
theorem path_generator_close (k : ℕ) : ∃ (D : ℕ) (c : ℝ), 4 ≤ D ∧ 0 ≤ c ∧ ∀ q : ℕ, 1 ≤ q →
    ∀ ρ : FockOp q →⋆ₐ[ℂ] 𝔅, F.IsEmbedding η ρ → ∀ s : ℝ, |s| ≤ 1 → ∀ (C : ℝ) (B : 𝔅),
      (F.pathRoof hη).LocBd 0 D C B →
      ‖Complex.I • (ρ (pathHam q s) * B - B * ρ (pathHam q s)) -
        ((F.northPath hη q).energyFam.sys.slice s).der B‖ ≤ c * C * ((q : ℝ) ^ k)⁻¹ ∧
      ‖Complex.I • (ρ (pathPot q s) * B - B * ρ (pathPot q s)) -
        ((F.northPath hη q).potFam.sys.slice s).der B‖ ≤ c * C * ((q : ℝ) ^ k)⁻¹ := by
  obtain ⟨D, c, hD, hc, hpt⟩ := F.exists_path_dens_close hη k
  refine ⟨D, 2 * Real.pi * c, hD, by positivity, fun q hq ρ hρ s hs C B hB => ?_⟩
  have hB4 : (F.pathModel hη).roof.LocBd 0 4 C B := F.locBd_mono_four hη hD hB
  have hdH := (F.northPath hη q).energyFam.der_sys hB4 s
  have hdV := (F.northPath hη q).potFam.der_sys hB4 s
  have hiH := (F.northPath hη q).energyFam.integrable_comm hB4 s
  have hiV := (F.northPath hη q).potFam.integrable_comm hB4 s
  have heqH : ∀ z, (F.northPath hη q).energyFam.dens s z = F.northHamDens η q s z :=
    fun z => (F.northPath_dens_eq hη q hs z).1
  have heqV : ∀ z, (F.northPath hη q).potFam.dens s z = F.northPotDens η q s z :=
    fun z => (F.northPath_dens_eq hη q hs z).2
  simp_rw [heqH] at hdH hiH
  simp_rw [heqV] at hdV hiV
  rw [hdH, hdV]
  exact ⟨norm_generator_diff_of_dens hq (F.embedding_pathHam hη hρ s) hiH
      (fun _ hz => F.northHamDens_eq_zero hz) (fun z hz => (hpt q hq s hs z hz C B hB).1),
    norm_generator_diff_of_dens hq (F.embedding_pathPot hη hρ s) hiV
      (fun _ hz => F.northPotDens_eq_zero hz) (fun z hz => (hpt q hq s hs z hz C B hB).2)⟩

include hη in
/-- The potential of the path grows at most like a power of the flux. -/
theorem norm_path_potential_le : ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ q : ℕ, 1 ≤ q →
    ∀ ρ : FockOp q →⋆ₐ[ℂ] 𝔅, F.IsEmbedding η ρ → ∀ s : ℝ, |s| ≤ 1 →
      ‖ρ (pathPot q s)‖ ≤ c * (q : ℝ) ^ n := by
  obtain ⟨K, m, hK, hsq⟩ := exists_pin_sq_bound hη
  refine ⟨8 * Real.pi * K ^ 4, 4 * m + 1, by positivity, fun q hq ρ hρ s hs => ?_⟩
  rcases subsingleton_or_nontrivial 𝔅 with hsub | hnt
  · rw [Subsingleton.elim (ρ (pathPot q s)) 0, norm_zero]
    positivity
  · have hemb := F.embedding_pathPot hη hρ s
    rw [hemb.2]
    have hbd : ∀ z ∈ Metric.ball (0 : ℂ) (Real.sqrt (2 * (q : ℝ))),
        ‖F.spherePotDens η q s z‖ ≤ 4 * K ^ 4 * (q : ℝ) ^ (4 * m) := by
      intro z hz
      have hzin : InDisk q z := by simpa [InDisk, Metric.mem_ball, dist_zero_right] using hz
      exact (F.norm_dens_le_of_sq hK
        (fun σ => (hsq q z σ s _ hq hzin hs (Or.inr rfl)).1)
        (fun σ => (hsq q z σ s _ hq hzin hs (Or.inl rfl)).1)
        (fun σ => (hsq q z σ s _ hq hzin hs (Or.inr rfl)).2.1)
        (fun σ => (hsq q z σ s _ hq hzin hs (Or.inl rfl)).2.1)).2.2.1
    have hint := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_ball_lt_top hbd
    rw [volume_disk q] at hint
    refine hint.trans_eq ?_
    rw [pow_succ]
    ring

end SlotFermions

end LaughlinFQHE.Plane
