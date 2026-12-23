/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.DominatedFamily

/-!
# The energy of a pinning path and its potential

Four families of coefficients `f, g, f', g'` with common decay, Lipschitz in `s`, give the pair operators
`B = a(f) a(g)` and `B' = a(f') a(g) + a(f) a(g')`, and the two densities `w B* B` and `w i(B* B' - B'* B)` under
the roof of a pair model.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology ComplexConjugate
open Filter MeasureTheory

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι : Type*} [DecidableEq ι]

/-- A product of four factors depends on them in a Lipschitz way. -/
lemma norm_mul_four_sub_le {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℂ} {e₁ e₂ e₃ e₄ δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : ‖a₁‖ ≤ e₁) (h₂ : ‖a₂‖ ≤ e₂) (h₃ : ‖a₃‖ ≤ e₃)
    (k₂ : ‖b₂‖ ≤ e₂) (k₃ : ‖b₃‖ ≤ e₃) (k₄ : ‖b₄‖ ≤ e₄)
    (d₁ : ‖a₁ - b₁‖ ≤ δ * e₁) (d₂ : ‖a₂ - b₂‖ ≤ δ * e₂) (d₃ : ‖a₃ - b₃‖ ≤ δ * e₃)
    (d₄ : ‖a₄ - b₄‖ ≤ δ * e₄) :
    ‖a₁ * a₂ * (a₃ * a₄) - b₁ * b₂ * (b₃ * b₄)‖ ≤ 4 * δ * (e₁ * e₂ * (e₃ * e₄)) := by
  have p₁ := (norm_nonneg _).trans h₁
  have p₂ := (norm_nonneg _).trans h₂
  have p₃ := (norm_nonneg _).trans h₃
  have p₄ := (norm_nonneg _).trans k₄
  have h : a₁ * a₂ * (a₃ * a₄) - b₁ * b₂ * (b₃ * b₄) =
      (a₁ - b₁) * b₂ * (b₃ * b₄) + a₁ * (a₂ - b₂) * (b₃ * b₄) + a₁ * a₂ * ((a₃ - b₃) * b₄) +
        a₁ * a₂ * (a₃ * (a₄ - b₄)) := by ring
  rw [h]
  have m : ∀ {x₁ x₂ x₃ x₄ : ℂ} {r₁ r₂ r₃ r₄ : ℝ}, ‖x₁‖ ≤ r₁ → ‖x₂‖ ≤ r₂ → ‖x₃‖ ≤ r₃ → ‖x₄‖ ≤ r₄ →
      ‖x₁ * x₂ * (x₃ * x₄)‖ ≤ r₁ * r₂ * (r₃ * r₄) := fun i₁ i₂ i₃ i₄ => by
    have q₁ := (norm_nonneg _).trans i₁
    have q₂ := (norm_nonneg _).trans i₂
    have q₃ := (norm_nonneg _).trans i₃
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul i₁ i₂ (norm_nonneg _) q₁) (mul_le_mul i₃ i₄ (norm_nonneg _) q₃)
      (by positivity) (mul_nonneg q₁ q₂)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (m d₁ k₂ k₃ k₄) (m h₁ d₂ k₃ k₄))) (m h₁ h₂ d₃ k₄)))
    (m h₁ h₂ h₃ d₄)).trans (le_of_eq (by ring)))

namespace PairModel

/-- A family of coefficients under the bounds of `P₀`, Lipschitz in the parameter. -/
structure CoefFam (P₀ : PairModel ι 𝔅) where
  u : ℝ → ℂ → ι → ℂ
  measurable_u : ∀ s x, Measurable fun z => u s z x
  le : ∀ D s z x, ‖u s z x‖ ≤ P₀.bd D * ((1 + ‖z - P₀.pos x‖) ^ D)⁻¹
  lip : ∀ D s s' z x, ‖u s z x - u s' z x‖ ≤ |s - s'| * (P₀.bd D * ((1 + ‖z - P₀.pos x‖) ^ D)⁻¹)

variable {P₀ : PairModel ι 𝔅}

/-- The common envelope of the coefficients. -/
noncomputable def env (P₀ : PairModel ι 𝔅) (z : ℂ) (x : ι) : ℝ := envelope P₀.bd ‖z - P₀.pos x‖

lemma env_nonneg (z : ℂ) (x : ι) : 0 ≤ P₀.env z x := envelope_nonneg P₀.bd_nonneg (norm_nonneg _)

lemma CoefFam.le_env (c : CoefFam P₀) (s : ℝ) (z : ℂ) (x : ι) : ‖c.u s z x‖ ≤ P₀.env z x :=
  le_ciInf fun D => c.le D s z x

lemma CoefFam.lip_env (c : CoefFam P₀) (s s' : ℝ) (z : ℂ) (x : ι) :
    ‖c.u s z x - c.u s' z x‖ ≤ |s - s'| * P₀.env z x := by
  rcases (abs_nonneg (s - s')).eq_or_lt with h | h
  · have h1 := c.lip 0 s s' z x
    rw [← h, zero_mul] at h1
    rw [← h, zero_mul]
    exact h1
  · rw [← div_le_iff₀' h]
    exact le_ciInf fun D => (div_le_iff₀' h).mpr (c.lip D s s' z x)

/-- The largest coefficient of a monomial with four modes. -/
lemma norm_dominating_inl (z : ℂ) (X : (ι × ι) × (ι × ι)) :
    ‖P₀.dominating.coeff z (Sum.inl X)‖ =
      P₀.wt * (P₀.env z X.1.1 * P₀.env z X.1.2 * (P₀.env z X.2.1 * P₀.env z X.2.2)) := by
  have h : ∀ x, ‖(P₀.env z x : ℂ)‖ = P₀.env z x := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (env_nonneg z x)]
  change ‖((P₀.wt : ℝ) : ℂ) * (conj ((P₀.env z X.1.1 : ℂ) * (P₀.env z X.1.2 : ℂ)) *
    ((P₀.env z X.2.1 : ℂ) * (P₀.env z X.2.2 : ℂ)))‖ = _
  simp only [norm_mul, RCLike.norm_conj, h, Complex.norm_real, Real.norm_of_nonneg P₀.wt_nonneg]

/-- The product of two adjoint pairs as a sum over the monomials. -/
lemma hasSum_star_mul_two {T : Type*} {u v : T → ℂ} {M : T → 𝔅} {A A' : 𝔅}
    (hu : Summable fun p => ‖u p • M p‖) (hv : Summable fun p => ‖v p • M p‖)
    (h : HasSum (fun p => u p • M p) A) (h' : HasSum (fun p => v p • M p) A') :
    HasSum (fun q : T × T => (conj (u q.1) * v q.2) • (star (M q.1) * M q.2)) (star A * A') := by
  have h1 : Summable fun p => ‖star (u p • M p)‖ := by simpa only [norm_star] using hu
  have h2 := (summable_mul_of_summable_norm h1 hv).hasSum
  rw [← tsum_mul_tsum_of_summable_norm h1 hv, h'.tsum_eq, h.star.tsum_eq] at h2
  refine h2.congr_fun fun q => ?_
  rw [star_smul, smul_mul_smul_comm]
  rfl

/-- The coefficients of a pinning path: `f, g`, their variations `f', g'` and the weight `w`. -/
structure PinCoeffs (P₀ : PairModel ι 𝔅) where
  f : CoefFam P₀
  g : CoefFam P₀
  f' : CoefFam P₀
  g' : CoefFam P₀
  w : ℝ
  w_nonneg : 0 ≤ w
  w_le : 16 * w ≤ P₀.wt

namespace PinCoeffs

variable (c : PinCoeffs P₀)

/-- `B = a(f) a(g)`. -/
noncomputable def pr (s : ℝ) (z : ℂ) : 𝔅 := P₀.smear (c.f.u s z) * P₀.smear (c.g.u s z)

/-- `B' = a(f') a(g) + a(f) a(g')`. -/
noncomputable def prv (s : ℝ) (z : ℂ) : 𝔅 :=
  P₀.smear (c.f'.u s z) * P₀.smear (c.g.u s z) + P₀.smear (c.f.u s z) * P₀.smear (c.g'.u s z)

/-- The coefficients of `B`. -/
noncomputable def pc (s : ℝ) (z : ℂ) (p : ι × ι) : ℂ := c.f.u s z p.1 * c.g.u s z p.2

/-- The coefficients of `B'`. -/
noncomputable def pcv (s : ℝ) (z : ℂ) (p : ι × ι) : ℂ :=
  c.f'.u s z p.1 * c.g.u s z p.2 + c.f.u s z p.1 * c.g'.u s z p.2

lemma le_dom (v : CoefFam P₀) (s : ℝ) (z : ℂ) (x : ι) : ‖v.u s z x‖ ≤ P₀.dom 0 z x := v.le (0 + 4) s z x

lemma hasSum_pr (s : ℝ) (z : ℂ) : Summable (fun p => ‖c.pc s z p • (P₀.a p.1 * P₀.a p.2)‖) ∧
    HasSum (fun p => c.pc s z p • (P₀.a p.1 * P₀.a p.2)) (c.pr s z) :=
  P₀.hasSum_smear_mul (le_dom c.f s z) (le_dom c.g s z)

lemma hasSum_prv (s : ℝ) (z : ℂ) : Summable (fun p => ‖c.pcv s z p • (P₀.a p.1 * P₀.a p.2)‖) ∧
    HasSum (fun p => c.pcv s z p • (P₀.a p.1 * P₀.a p.2)) (c.prv s z) := by
  obtain ⟨h1, h2⟩ := P₀.hasSum_smear_mul (le_dom c.f' s z) (le_dom c.g s z)
  obtain ⟨h3, h4⟩ := P₀.hasSum_smear_mul (le_dom c.f s z) (le_dom c.g' s z)
  constructor
  · refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) (h1.add h3)
    rw [pcv, add_smul]
    exact norm_add_le _ _
  · refine (h2.add h4).congr_fun fun p => ?_
    rw [pcv, add_smul]

/-- The coefficients of the energy density `w B* B`. -/
noncomputable def energyC (s : ℝ) (z : ℂ) : Index ι → ℂ
  | Sum.inl X => (c.w : ℂ) * (conj (c.pc s z X.1) * c.pc s z X.2)
  | Sum.inr _ => 0

/-- The coefficients of the density `w i(B* B' - B'* B)`. -/
noncomputable def potC (s : ℝ) (z : ℂ) : Index ι → ℂ
  | Sum.inl X => ((c.w : ℂ) * Complex.I) *
      (conj (c.pc s z X.1) * c.pcv s z X.2 - conj (c.pcv s z X.1) * c.pc s z X.2)
  | Sum.inr _ => 0

lemma hasSum_energyC (s : ℝ) (z : ℂ) : HasSum (fun X => c.energyC s z X • P₀.mono X)
    ((c.w : ℂ) • (star (c.pr s z) * c.pr s z)) := by
  have h0 : HasSum (fun X : ι × ι => c.energyC s z (Sum.inr X) • P₀.mono (Sum.inr X)) 0 := by
    simpa only [energyC, zero_smul] using hasSum_zero
  have h1 := hasSum_sumType (f := fun X => c.energyC s z X • P₀.mono X)
    (((hasSum_star_mul_two (c.hasSum_pr s z).1 (c.hasSum_pr s z).1 (c.hasSum_pr s z).2
      (c.hasSum_pr s z).2).const_smul (c.w : ℂ)).congr_fun fun X => by
        simp only [energyC, mono, smul_smul]) h0
  rwa [add_zero] at h1

lemma hasSum_potC (s : ℝ) (z : ℂ) : HasSum (fun X => c.potC s z X • P₀.mono X)
    (((c.w : ℂ) * Complex.I) • (star (c.pr s z) * c.prv s z - star (c.prv s z) * c.pr s z)) := by
  have h0 : HasSum (fun X : ι × ι => c.potC s z (Sum.inr X) • P₀.mono (Sum.inr X)) 0 := by
    simpa only [potC, zero_smul] using hasSum_zero
  have h1 := hasSum_sumType (f := fun X => c.potC s z X • P₀.mono X)
    ((((hasSum_star_mul_two (c.hasSum_pr s z).1 (c.hasSum_prv s z).1 (c.hasSum_pr s z).2
      (c.hasSum_prv s z).2).sub (hasSum_star_mul_two (c.hasSum_prv s z).1 (c.hasSum_pr s z).1
        (c.hasSum_prv s z).2 (c.hasSum_pr s z).2)).const_smul ((c.w : ℂ) * Complex.I)).congr_fun
      fun X => by
        simp only [potC, mono]
        rw [smul_sub, smul_smul, smul_smul, mul_sub, sub_smul]) h0
  rwa [add_zero] at h1

lemma norm_pc_le (s : ℝ) (z : ℂ) (p : ι × ι) : ‖c.pc s z p‖ ≤ P₀.env z p.1 * P₀.env z p.2 := by
  rw [pc, norm_mul]
  exact mul_le_mul (c.f.le_env s z _) (c.g.le_env s z _) (norm_nonneg _) (env_nonneg _ _)

/-- The coefficients of `B'` if `f', g'` are smaller by a factor `θ`. -/
lemma norm_pcv_le (s : ℝ) (z : ℂ) {θ : ℝ} (hθ : 0 ≤ θ) (hf : ∀ x, ‖c.f'.u s z x‖ ≤ θ * P₀.env z x)
    (hg : ∀ x, ‖c.g'.u s z x‖ ≤ θ * P₀.env z x) (p : ι × ι) :
    ‖c.pcv s z p‖ ≤ 2 * θ * (P₀.env z p.1 * P₀.env z p.2) := by
  have e1 := env_nonneg (P₀ := P₀) z p.1
  have e2 := env_nonneg (P₀ := P₀) z p.2
  rw [pcv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul (hf p.1) (c.g.le_env s z p.2) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (c.f.le_env s z p.1) (hg p.2) (norm_nonneg _) e1
  linarith

/-- The coefficients of the potential if `f', g'` are smaller by a factor `θ`. -/
lemma norm_potC_le (s : ℝ) (z : ℂ) {θ : ℝ} (hθ : 0 ≤ θ) (hf : ∀ x, ‖c.f'.u s z x‖ ≤ θ * P₀.env z x)
    (hg : ∀ x, ‖c.g'.u s z x‖ ≤ θ * P₀.env z x) (X : Index ι) :
    ‖c.potC s z X‖ ≤ θ * ‖P₀.dominating.coeff z X‖ := by
  rcases X with X | X
  · have h1 := c.norm_pc_le s z
    have h2 := c.norm_pcv_le s z hθ hf hg
    have e1 := env_nonneg (P₀ := P₀) z X.1.1
    have e2 := env_nonneg (P₀ := P₀) z X.1.2
    have e3 := env_nonneg (P₀ := P₀) z X.2.1
    have e4 := env_nonneg (P₀ := P₀) z X.2.2
    have hw := c.w_nonneg
    have hwt := c.w_le
    rw [norm_dominating_inl, potC, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hw]
    have h3 : ‖conj (c.pc s z X.1) * c.pcv s z X.2 - conj (c.pcv s z X.1) * c.pc s z X.2‖ ≤
        4 * θ * (P₀.env z X.1.1 * P₀.env z X.1.2 * (P₀.env z X.2.1 * P₀.env z X.2.2)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      have i1 := mul_le_mul (h1 X.1) (h2 X.2) (norm_nonneg _) (by positivity)
      have i2 := mul_le_mul (h2 X.1) (h1 X.2) (norm_nonneg _) (by positivity)
      linarith
    refine (mul_le_mul_of_nonneg_left h3 hw).trans ?_
    have h4 : 0 ≤ P₀.env z X.1.1 * P₀.env z X.1.2 * (P₀.env z X.2.1 * P₀.env z X.2.2) := by positivity
    calc c.w * (4 * θ * (P₀.env z X.1.1 * P₀.env z X.1.2 * (P₀.env z X.2.1 * P₀.env z X.2.2)))
        = (4 * c.w) * (θ * (P₀.env z X.1.1 * P₀.env z X.1.2 * (P₀.env z X.2.1 * P₀.env z X.2.2))) := by
          ring
      _ ≤ P₀.wt * (θ * (P₀.env z X.1.1 * P₀.env z X.1.2 * (P₀.env z X.2.1 * P₀.env z X.2.2))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · rw [potC, norm_zero]
    positivity

/-- One product of four coefficients depends on `s` in a Lipschitz way. -/
lemma norm_four_sub_le (u₁ u₂ u₃ u₄ : CoefFam P₀) (s s' : ℝ) (z : ℂ) (X : (ι × ι) × (ι × ι)) :
    ‖conj (u₁.u s z X.1.1 * u₂.u s z X.1.2) * (u₃.u s z X.2.1 * u₄.u s z X.2.2) -
      conj (u₁.u s' z X.1.1 * u₂.u s' z X.1.2) * (u₃.u s' z X.2.1 * u₄.u s' z X.2.2)‖ ≤
        4 * |s - s'| * (P₀.env z X.1.1 * P₀.env z X.1.2 * (P₀.env z X.2.1 * P₀.env z X.2.2)) := by
  have hc : ∀ (v : CoefFam P₀) (r : ℝ) (x : ι), ‖conj (v.u r z x)‖ ≤ P₀.env z x := fun v r x => by
    rw [RCLike.norm_conj]
    exact v.le_env r z x
  have hd : ∀ (v : CoefFam P₀) (x : ι), ‖conj (v.u s z x) - conj (v.u s' z x)‖ ≤
      |s - s'| * P₀.env z x := fun v x => by
    rw [← map_sub, RCLike.norm_conj]
    exact v.lip_env s s' z x
  simp only [map_mul]
  exact norm_mul_four_sub_le (abs_nonneg _) (hc u₁ s _) (hc u₂ s _) (u₃.le_env s z _) (hc u₂ s' _)
    (u₃.le_env s' z _) (u₄.le_env s' z _) (hd u₁ _) (hd u₂ _) (u₃.lip_env s s' z _)
    (u₄.lip_env s s' z _)

lemma measurable_pc (s : ℝ) (p : ι × ι) : Measurable fun z => c.pc s z p :=
  (c.f.measurable_u s _).mul (c.g.measurable_u s _)

lemma measurable_pcv (s : ℝ) (p : ι × ι) : Measurable fun z => c.pcv s z p :=
  ((c.f'.measurable_u s _).mul (c.g.measurable_u s _)).add
    ((c.f.measurable_u s _).mul (c.g'.measurable_u s _))

/-- **The energy `w B* B` as a family under the roof.** -/
noncomputable def energyFam : DomFamily P₀ where
  c := c.energyC
  measurable_c s X := by
    have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
    rcases X with X | X
    · exact ((hc.comp (c.measurable_pc s _)).mul (c.measurable_pc s _)).const_mul _
    · exact measurable_const
  norm_le s z X := by
    rcases X with X | X
    · have h1 := c.norm_pc_le s z
      have e1 := env_nonneg (P₀ := P₀) z X.1.1
      have e2 := env_nonneg (P₀ := P₀) z X.1.2
      have e3 := env_nonneg (P₀ := P₀) z X.2.1
      have e4 := env_nonneg (P₀ := P₀) z X.2.2
      have hw := c.w_nonneg
      have hwt := c.w_le
      rw [norm_dominating_inl, energyC, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hw]
      exact mul_le_mul (by linarith) (mul_le_mul (h1 X.1) (h1 X.2) (norm_nonneg _) (by positivity))
        (by positivity) (by linarith)
    · rw [energyC, norm_zero]
      exact norm_nonneg _
  lip s s' z X := by
    rcases X with X | X
    · have hw := c.w_nonneg
      have hwt := c.w_le
      have e1 := env_nonneg (P₀ := P₀) z X.1.1
      have e2 := env_nonneg (P₀ := P₀) z X.1.2
      have e3 := env_nonneg (P₀ := P₀) z X.2.1
      have e4 := env_nonneg (P₀ := P₀) z X.2.2
      rw [norm_dominating_inl, energyC, energyC, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hw]
      refine (mul_le_mul_of_nonneg_left (norm_four_sub_le c.f c.g c.f c.g s s' z X) hw).trans ?_
      have h4 : 0 ≤ |s - s'| *
        (P₀.env z X.1.1 * P₀.env z X.1.2 * (P₀.env z X.2.1 * P₀.env z X.2.2)) := by positivity
      have h5 := mul_le_mul_of_nonneg_right (show 4 * c.w ≤ P₀.wt by linarith) h4
      linarith
    · rw [energyC, energyC, sub_self, norm_zero]
      positivity
  selfAdjoint s z := by
    rw [(c.hasSum_energyC s z).tsum_eq, IsSelfAdjoint, star_smul, star_mul, star_star,
      Complex.star_def, Complex.conj_ofReal]

/-- **The potential `w i(B* B' - B'* B)` as a family under the roof.** -/
noncomputable def potFam : DomFamily P₀ where
  c := c.potC
  measurable_c s X := by
    have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
    rcases X with X | X
    · exact (((hc.comp (c.measurable_pc s _)).mul (c.measurable_pcv s _)).sub
        ((hc.comp (c.measurable_pcv s _)).mul (c.measurable_pc s _))).const_mul _
    · exact measurable_const
  norm_le s z X := by
    have h1 := c.norm_potC_le s z zero_le_one (fun x => by rw [one_mul]; exact c.f'.le_env s z x)
      (fun x => by rw [one_mul]; exact c.g'.le_env s z x) X
    rwa [one_mul] at h1
  lip s s' z X := by
    rcases X with X | X
    · have hw := c.w_nonneg
      have hwt := c.w_le
      have e1 := env_nonneg (P₀ := P₀) z X.1.1
      have e2 := env_nonneg (P₀ := P₀) z X.1.2
      have e3 := env_nonneg (P₀ := P₀) z X.2.1
      have e4 := env_nonneg (P₀ := P₀) z X.2.2
      rw [norm_dominating_inl, potC, potC, ← mul_sub, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hw]
      have k1 := norm_four_sub_le c.f c.g c.f' c.g s s' z X
      have k2 := norm_four_sub_le c.f c.g c.f c.g' s s' z X
      have k3 := norm_four_sub_le c.f' c.g c.f c.g s s' z X
      have k4 := norm_four_sub_le c.f c.g' c.f c.g s s' z X
      set E := P₀.env z X.1.1 * P₀.env z X.1.2 * (P₀.env z X.2.1 * P₀.env z X.2.2) with hE
      have hE0 : 0 ≤ E := by positivity
      have h3 : ‖conj (c.pc s z X.1) * c.pcv s z X.2 - conj (c.pcv s z X.1) * c.pc s z X.2 -
          (conj (c.pc s' z X.1) * c.pcv s' z X.2 - conj (c.pcv s' z X.1) * c.pc s' z X.2)‖ ≤
            16 * |s - s'| * E := by
        simp only [pc, pcv, map_add]
        have h4 : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℂ, ‖a₁ - b₁‖ ≤ 4 * |s - s'| * E →
            ‖a₂ - b₂‖ ≤ 4 * |s - s'| * E → ‖a₃ - b₃‖ ≤ 4 * |s - s'| * E → ‖a₄ - b₄‖ ≤ 4 * |s - s'| * E →
            ‖(a₁ + a₂ - (a₃ + a₄)) - (b₁ + b₂ - (b₃ + b₄))‖ ≤ 16 * |s - s'| * E :=
          fun a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ i1 i2 i3 i4 => by
            have h5 : (a₁ + a₂ - (a₃ + a₄)) - (b₁ + b₂ - (b₃ + b₄)) =
                ((a₁ - b₁) + (a₂ - b₂)) - ((a₃ - b₃) + (a₄ - b₄)) := by ring
            rw [h5]
            refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
            linarith
        have h5 := h4 _ _ _ _ _ _ _ _ k1 k2 k3 k4
        refine le_of_eq_of_le (congrArg norm ?_) h5
        ring
      refine (mul_le_mul_of_nonneg_left h3 hw).trans ?_
      have h6 := mul_le_mul_of_nonneg_right hwt (mul_nonneg (abs_nonneg (s - s')) hE0)
      linarith
    · rw [potC, potC, sub_self, norm_zero]
      positivity
  selfAdjoint s z := by
    have h1 : star ((c.w : ℂ) * Complex.I) = -((c.w : ℂ) * Complex.I) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [(c.hasSum_potC s z).tsum_eq, IsSelfAdjoint, star_smul, h1, star_sub, star_mul, star_mul,
      star_star, star_star, neg_smul, ← smul_neg, neg_sub]

lemma energyFam_dens (s : ℝ) (z : ℂ) : c.energyFam.dens s z = (c.w : ℂ) • (star (c.pr s z) * c.pr s z) :=
  (c.hasSum_energyC s z).tsum_eq

lemma potFam_dens (s : ℝ) (z : ℂ) : c.potFam.dens s z =
    ((c.w : ℂ) * Complex.I) • (star (c.pr s z) * c.prv s z - star (c.prv s z) * c.pr s z) :=
  (c.hasSum_potC s z).tsum_eq

/-- Pointwise convergence of the four coefficients and of the weights gives the convergence of both systems. -/
theorem converges [Nontrivial 𝔅] {cq : ℕ → PinCoeffs P₀} {c : PinCoeffs P₀}
    (hstop : ∀ v : PinCoeffs P₀, v = c ∨ (∃ q, v = cq q) → ∀ s, v.f.u s = v.f.u (clamp s) ∧
      v.g.u s = v.g.u (clamp s) ∧ v.f'.u s = v.f'.u (clamp s) ∧ v.g'.u s = v.g'.u (clamp s))
    (hf : ∀ s z x, Tendsto (fun q => (cq q).f.u s z x) atTop (𝓝 (c.f.u s z x)))
    (hg : ∀ s z x, Tendsto (fun q => (cq q).g.u s z x) atTop (𝓝 (c.g.u s z x)))
    (hf' : ∀ s z x, Tendsto (fun q => (cq q).f'.u s z x) atTop (𝓝 (c.f'.u s z x)))
    (hg' : ∀ s z x, Tendsto (fun q => (cq q).g'.u s z x) atTop (𝓝 (c.g'.u s z x)))
    (hw : Tendsto (fun q => (cq q).w) atTop (𝓝 c.w)) :
    TimeSystem.Converges (fun q => (cq q).energyFam.sys) c.energyFam.sys ∧
      TimeSystem.Converges (fun q => (cq q).potFam.sys) c.potFam.sys := by
  have hE : ∀ v : PinCoeffs P₀, v = c ∨ (∃ q, v = cq q) → ∀ s,
      v.energyC s = v.energyC (clamp s) ∧ v.potC s = v.potC (clamp s) := fun v hv s => by
    obtain ⟨h1, h2, h3, h4⟩ := hstop v hv s
    constructor <;> funext z X <;> rcases X with X | X <;>
      simp only [energyC, potC, pc, pcv, ← h1, ← h2, ← h3, ← h4]
  have hconj : ∀ {u : ℕ → ℂ} {v : ℂ}, Tendsto u atTop (𝓝 v) →
      Tendsto (fun q => conj (u q)) atTop (𝓝 (conj v)) := fun hu =>
    (Complex.continuous_conj.tendsto _).comp hu
  have hwc : Tendsto (fun q => ((cq q).w : ℂ)) atTop (𝓝 (c.w : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hw
  have hpc : ∀ s z p, Tendsto (fun q => (cq q).pc s z p) atTop (𝓝 (c.pc s z p)) := fun s z p =>
    (hf s z _).mul (hg s z _)
  have hpcv : ∀ s z p, Tendsto (fun q => (cq q).pcv s z p) atTop (𝓝 (c.pcv s z p)) := fun s z p =>
    ((hf' s z _).mul (hg s z _)).add ((hf s z _).mul (hg' s z _))
  constructor
  · refine DomFamily.converges c.energyFam (fun s => (hE c (Or.inl rfl) s).1)
      (fun q s => (hE _ (Or.inr ⟨q, rfl⟩) s).1) fun s z X => ?_
    rcases X with X | X
    · exact hwc.mul ((hconj (hpc s z _)).mul (hpc s z _))
    · exact tendsto_const_nhds
  · refine DomFamily.converges c.potFam (fun s => (hE c (Or.inl rfl) s).2)
      (fun q s => (hE _ (Or.inr ⟨q, rfl⟩) s).2) fun s z X => ?_
    rcases X with X | X
    · exact (hwc.mul_const _).mul (((hconj (hpc s z _)).mul (hpcv s z _)).sub
        ((hconj (hpcv s z _)).mul (hpc s z _)))
    · exact tendsto_const_nhds

end PinCoeffs

end PairModel

end LaughlinFQHE.Abstract
