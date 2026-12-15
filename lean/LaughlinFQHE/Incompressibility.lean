/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core

/-!
# Grand-Canonical Bulk Incompressibility (Theorem 1.4, Section 6)

Proves `thm4_grand_canonical_incompressibility` as deductions from the abstract
`GrandCanonicalFockSystem` interface (plus a concrete `Nonempty` consistency witness):
open chemical-potential plateau `0 < (1/4) μ₀ ≤ μ_- < μ_+`, uniform sector-energy coercivity
`≥ (3/4) a |n - N|`, uniform positive charge gap `Δ_c ≥ (3/2) a > 0`, unique `N`-sector
grand-canonical ground state with gap `Δ_GC(μ') > 0`, exact finite-volume affine pressure
increment, uniform limit of pressure increments, constant bulk density `1/(6π)`, vanishing
compressibility `κ = 0`, and grand-canonical GNS form lower bound from the transfer interface.
-/

@[expose] public section

namespace LaughlinFQHE

private lemma minSectorEnergy_le (f : ℕ → ℝ) :
    ∀ {m n : ℕ}, n ≤ m → minSectorEnergy f m ≤ f n
  | 0, n, hn => by
    have h0 : n = 0 := Nat.le_zero.mp hn
    subst h0
    simp [minSectorEnergy]
  | m + 1, n, hn => by
    simp only [minSectorEnergy]
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (minSectorEnergy_le f (Nat.lt_succ_iff.mp hlt))

private lemma le_minSectorEnergy (f : ℕ → ℝ) (c : ℝ) :
    ∀ {m : ℕ}, (∀ n, n ≤ m → c ≤ f n) → c ≤ minSectorEnergy f m
  | 0, h => h 0 (le_refl 0)
  | m + 1, h => by
    simp only [minSectorEnergy]
    exact le_min (le_minSectorEnergy f c (fun n hn => h n (Nat.le_succ_of_le hn)))
      (h (m + 1) (le_refl _))

private lemma minSectorEnergy_eq_of_min (f : ℕ → ℝ) {m N : ℕ}
    (hN : N ≤ m) (hmin : ∀ n, n ≤ m → f N ≤ f n) :
    minSectorEnergy f m = f N :=
  le_antisymm (minSectorEnergy_le f hN) (le_minSectorEnergy f (f N) hmin)

private lemma aCoerc_pos (G : GrandCanonicalFockSystem) : 0 < G.aCoerc := by
  unfold GrandCanonicalFockSystem.aCoerc
  apply lt_min G.hμ₀_pos
  have h1 : (0 : ℝ) < 2 * (1 + G.C_num) := by linarith [G.hC_num_nonneg]
  exact inv_pos.mpr h1

private lemma aCoerc_le_μ₀ (G : GrandCanonicalFockSystem) : G.aCoerc ≤ G.μ₀ :=
  min_le_left _ _

private lemma sector_coercive_three_fourths (G : GrandCanonicalFockSystem)
    (N n : ℕ) (s : ℝ) (φ : G.Disorder)
    (hN : G.NStar ≤ N) (hn : n ≤ 3 * (N - 1) + 1) (hs : |s| ≤ G.lamStar) :
    G.E0 N n s φ - G.E0 N N s φ - G.μ₀ * ((n : ℝ) - (N : ℝ)) ≥
      (3 / 4 : ℝ) * G.aCoerc * |(n : ℝ) - (N : ℝ)| := by
  have h0 := G.hCoerciveSector N n s φ hN hn hs
  have hC1s : G.C₁ * |s| ≤ 1 / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hs G.hC₁_nonneg) G.hC₁Lam
  have h1 : (3 / 4 : ℝ) ≤ 1 - G.C₁ * |s| := by linarith
  have ha : 0 ≤ G.aCoerc := le_of_lt (aCoerc_pos G)
  have hprod : (3 / 4 : ℝ) * G.aCoerc * |(n : ℝ) - (N : ℝ)| ≤
      (1 - G.C₁ * |s|) * G.aCoerc * |(n : ℝ) - (N : ℝ)| := by
    have hmul := mul_le_mul_of_nonneg_right h1 ha
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
  exact le_trans hprod h0

private lemma gc_sector_gap (G : GrandCanonicalFockSystem)
    (μ' s : ℝ) (φ : G.Disorder)
    (hlo : G.μMinus < μ') (hhi : μ' < G.μPlus) (hs : |s| ≤ G.lamStar)
    (N n : ℕ) (hN : G.NStar ≤ N) (hn : n ≤ 3 * (N - 1) + 1) (hne : n ≠ N) :
    (G.E0 N n s φ - μ' * (n : ℝ)) - (G.E0 N N s φ - μ' * (N : ℝ)) ≥ G.ΔGC μ' := by
  have hsec := sector_coercive_three_fourths G N n s φ hN hn hs
  have habs_μ : |μ' - G.μ₀| < (3 / 4 : ℝ) * G.aCoerc := by
    unfold GrandCanonicalFockSystem.μMinus at hlo
    unfold GrandCanonicalFockSystem.μPlus at hhi
    rw [abs_lt]
    constructor <;> linarith
  have hdiff_ge_one : (1 : ℝ) ≤ |(n : ℝ) - (N : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have hle : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hlin : (G.μ₀ - μ') * ((n : ℝ) - (N : ℝ)) ≥ -(|μ' - G.μ₀| * |(n : ℝ) - (N : ℝ)|) := by
    have h1 : |((G.μ₀ - μ') * ((n : ℝ) - (N : ℝ)))| = |μ' - G.μ₀| * |(n : ℝ) - (N : ℝ)| := by
      rw [abs_mul, abs_sub_comm]
    have h2 := neg_abs_le ((G.μ₀ - μ') * ((n : ℝ) - (N : ℝ)))
    linarith
  have hsplit : (G.E0 N n s φ - μ' * (n : ℝ)) - (G.E0 N N s φ - μ' * (N : ℝ)) =
      (G.E0 N n s φ - G.E0 N N s φ - G.μ₀ * ((n : ℝ) - (N : ℝ))) +
        (G.μ₀ - μ') * ((n : ℝ) - (N : ℝ)) := by
    ring
  have hstep1 : ((3 / 4 : ℝ) * G.aCoerc - |μ' - G.μ₀|) * |(n : ℝ) - (N : ℝ)| ≥
      (3 / 4 : ℝ) * G.aCoerc - |μ' - G.μ₀| := by
    have hpos : 0 ≤ (3 / 4 : ℝ) * G.aCoerc - |μ' - G.μ₀| := by linarith
    nlinarith
  have hmin : G.ΔGC μ' ≤ (3 / 4 : ℝ) * G.aCoerc - |μ' - G.μ₀| := min_le_right _ _
  linarith

private lemma gc_pressure_eval (G : GrandCanonicalFockSystem)
    (N : ℕ) (μ' s : ℝ) (φ : G.Disorder)
    (hN : G.NStar ≤ N) (hlo : G.μMinus < μ') (hhi : μ' < G.μPlus) (hs : |s| ≤ G.lamStar) :
    G.pressure N μ' s φ =
      -(1 / (2 * Real.pi * (3 * ((N : ℝ) - 1)))) * (G.E0 N N s φ - μ' * (N : ℝ)) := by
  have hN2 : 2 ≤ N := le_trans G.hNStar_ge hN
  have hNle : N ≤ 3 * (N - 1) + 1 := by omega
  have hΔpos : 0 < G.ΔGC μ' := by
    unfold GrandCanonicalFockSystem.ΔGC
    unfold GrandCanonicalFockSystem.μMinus at hlo
    unfold GrandCanonicalFockSystem.μPlus at hhi
    apply lt_min (by norm_num)
    have : |μ' - G.μ₀| < (3 / 4 : ℝ) * G.aCoerc := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  unfold GrandCanonicalFockSystem.pressure
  congr 1
  apply minSectorEnergy_eq_of_min _ hNle
  intro n hn
  by_cases hne : n = N
  · subst hne; exact le_refl _
  · have hgap := gc_sector_gap G μ' s φ hlo hhi hs N n hN hn hne
    linarith

private noncomputable def grandCanonicalWitness : GrandCanonicalFockSystem where
  Disorder := Unit
  Obs := Unit
  isRloc := fun _ => True
  μ₀ := 1
  hμ₀_pos := by norm_num
  C_num := 0
  hC_num_nonneg := by norm_num
  lamStar := 1 / 4
  hlamStar_pos := by norm_num
  hlamStar_le := by norm_num
  C₁ := 1
  hC₁_nonneg := by norm_num
  hC₁Lam := by norm_num
  NStar := 2
  hNStar_ge := le_refl 2
  E0 := fun N n _ _ => (n : ℝ) + |(n : ℝ) - (N : ℝ)|
  E1N := fun N _ _ => (N : ℝ) + 1
  hCoerciveSector := by
    intro N n s _ _ _ hs
    have hmin : min (1 : ℝ) (2 * (1 + (0 : ℝ)))⁻¹ = 1 / 2 := by norm_num
    rw [hmin]
    have hs0 : 0 ≤ |s| := abs_nonneg s
    have habs0 : 0 ≤ |(n : ℝ) - (N : ℝ)| := abs_nonneg _
    have hsub : ((n : ℝ) + |(n : ℝ) - (N : ℝ)|) - ((N : ℝ) + |(N : ℝ) - (N : ℝ)|) -
        1 * ((n : ℝ) - (N : ℝ)) = |(n : ℝ) - (N : ℝ)| := by
      simp
    rw [hsub]
    nlinarith
  hNSectorGap := by
    intro N s _ _ _
    simp only [sub_self, abs_zero, add_zero]
    norm_num
  dirichletGC := fun _ _ _ _ => 1
  varNorm := fun _ _ _ => 0
  hGNSGapTransfer := by
    intro _ _ _ _ _ _ _ _ _
    simp

/-- Theorem 1.4 (Section 6): Grand-canonical bulk incompressibility `κ = 0` and open
chemical-potential plateau `(μ_-, μ_+)`, together with a concrete non-vacuity witness for
`GrandCanonicalFockSystem`. -/
theorem thm4_grand_canonical_incompressibility :
    (∀ G : GrandCanonicalFockSystem,
      0 < (1 / 4 : ℝ) * G.μ₀ ∧
      (1 / 4 : ℝ) * G.μ₀ ≤ G.μMinus ∧
      G.μMinus < G.μPlus ∧
      (∀ (N n : ℕ) (s : ℝ) (φ : G.Disorder),
        G.NStar ≤ N → n ≤ 3 * (N - 1) + 1 → |s| ≤ G.lamStar →
        G.E0 N n s φ - G.E0 N N s φ - G.μ₀ * ((n : ℝ) - (N : ℝ)) ≥
          (3 / 4 : ℝ) * G.aCoerc * |(n : ℝ) - (N : ℝ)|) ∧
      (∀ (N : ℕ) (s : ℝ) (φ : G.Disorder),
        G.NStar ≤ N → |s| ≤ G.lamStar →
        G.E0 N (N + 1) s φ + G.E0 N (N - 1) s φ - 2 * G.E0 N N s φ ≥
          (3 / 2 : ℝ) * G.aCoerc ∧ (3 / 2 : ℝ) * G.aCoerc > 0) ∧
      (∀ (μ' s : ℝ) (φ : G.Disorder),
        G.μMinus < μ' → μ' < G.μPlus → |s| ≤ G.lamStar →
        0 < G.ΔGC μ' ∧
        (∀ N : ℕ, G.NStar ≤ N →
          (G.E1N N s φ - μ' * (N : ℝ)) - (G.E0 N N s φ - μ' * (N : ℝ)) ≥ G.ΔGC μ' ∧
          (∀ n : ℕ, n ≤ 3 * (N - 1) + 1 → n ≠ N →
            (G.E0 N n s φ - μ' * (n : ℝ)) - (G.E0 N N s φ - μ' * (N : ℝ)) ≥ G.ΔGC μ') ∧
          G.pressure N μ' s φ - G.pressure N G.μ₀ s φ =
            ((N : ℝ) / (6 * Real.pi * ((N : ℝ) - 1))) * (μ' - G.μ₀) ∧
          |(G.pressure N μ' s φ - G.pressure N G.μ₀ s φ) -
            (1 / (6 * Real.pi)) * (μ' - G.μ₀)| ≤
            ((3 / 4 : ℝ) * G.aCoerc) / (6 * Real.pi * ((N : ℝ) - 1))) ∧
        Filter.Tendsto
          (fun N : ℕ => G.pressure N μ' s φ - G.pressure N G.μ₀ s φ)
          Filter.atTop (nhds ((1 / (6 * Real.pi)) * (μ' - G.μ₀))) ∧
        HasDerivAt (fun x : ℝ => (1 / (6 * Real.pi)) * (x - G.μ₀)) (1 / (6 * Real.pi)) μ' ∧
        HasDerivAt (fun _ : ℝ => (1 / (6 * Real.pi))) 0 μ' ∧
        (∀ A : G.Obs, G.isRloc A → G.dirichletGC s φ μ' A ≥ G.ΔGC μ' * G.varNorm s φ A))) ∧
    Nonempty GrandCanonicalFockSystem := by
  refine ⟨fun G => ?_, ⟨grandCanonicalWitness⟩⟩
  have ha_pos : 0 < G.aCoerc := aCoerc_pos G
  have ha_le : G.aCoerc ≤ G.μ₀ := aCoerc_le_μ₀ G
  have h14 : 0 < (1 / 4 : ℝ) * G.μ₀ := by linarith [G.hμ₀_pos]
  have hμlo : (1 / 4 : ℝ) * G.μ₀ ≤ G.μMinus := by
    unfold GrandCanonicalFockSystem.μMinus
    linarith
  have hμord : G.μMinus < G.μPlus := by
    unfold GrandCanonicalFockSystem.μMinus GrandCanonicalFockSystem.μPlus
    linarith
  have hμ₀_lo : G.μMinus < G.μ₀ := by
    unfold GrandCanonicalFockSystem.μMinus; linarith
  have hμ₀_hi : G.μ₀ < G.μPlus := by
    unfold GrandCanonicalFockSystem.μPlus; linarith
  refine ⟨h14, hμlo, hμord, ?_, ?_, ?_⟩
  · exact sector_coercive_three_fourths G
  · intro N s φ hN hs
    have hN2 : 2 ≤ N := le_trans G.hNStar_ge hN
    have h1 : N + 1 ≤ 3 * (N - 1) + 1 := by omega
    have h2 : N - 1 ≤ 3 * (N - 1) + 1 := by omega
    have hp := sector_coercive_three_fourths G N (N + 1) s φ hN h1 hs
    have hm := sector_coercive_three_fourths G N (N - 1) s φ hN h2 hs
    have hcast_p : (((N + 1 : ℕ) : ℝ) - (N : ℝ)) = 1 := by push_cast; ring
    have hcast_m : (((N - 1 : ℕ) : ℝ) - (N : ℝ)) = -1 := by
      have hN1 : 1 ≤ N := by omega
      rw [Nat.cast_sub hN1]
      push_cast; ring
    rw [hcast_p] at hp
    rw [hcast_m] at hm
    simp only [abs_one, abs_neg, mul_one, mul_neg] at hp hm
    exact ⟨by linarith, by linarith⟩
  · intro μ' s φ hlo hhi hs
    have habs_μ : |μ' - G.μ₀| < (3 / 4 : ℝ) * G.aCoerc := by
      unfold GrandCanonicalFockSystem.μMinus at hlo
      unfold GrandCanonicalFockSystem.μPlus at hhi
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hΔpos : 0 < G.ΔGC μ' := by
      unfold GrandCanonicalFockSystem.ΔGC
      exact lt_min (by norm_num) (by linarith)
    have hNbody : ∀ N : ℕ, G.NStar ≤ N →
        (G.E1N N s φ - μ' * (N : ℝ)) - (G.E0 N N s φ - μ' * (N : ℝ)) ≥ G.ΔGC μ' ∧
        (∀ n : ℕ, n ≤ 3 * (N - 1) + 1 → n ≠ N →
          (G.E0 N n s φ - μ' * (n : ℝ)) - (G.E0 N N s φ - μ' * (N : ℝ)) ≥ G.ΔGC μ') ∧
        G.pressure N μ' s φ - G.pressure N G.μ₀ s φ =
          ((N : ℝ) / (6 * Real.pi * ((N : ℝ) - 1))) * (μ' - G.μ₀) ∧
        |(G.pressure N μ' s φ - G.pressure N G.μ₀ s φ) -
          (1 / (6 * Real.pi)) * (μ' - G.μ₀)| ≤
          ((3 / 4 : ℝ) * G.aCoerc) / (6 * Real.pi * ((N : ℝ) - 1)) := by
      intro N hN
      have hN2 : 2 ≤ N := le_trans G.hNStar_ge hN
      have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      have h6pi_pos : (0 : ℝ) < 6 * Real.pi := by positivity
      have hden_pos : (0 : ℝ) < 6 * Real.pi * ((N : ℝ) - 1) := mul_pos h6pi_pos hNm1_pos
      have hE1 : (G.E1N N s φ - μ' * (N : ℝ)) - (G.E0 N N s φ - μ' * (N : ℝ)) ≥ G.ΔGC μ' := by
        have hgap := G.hNSectorGap N s φ hN hs
        have hmin : G.ΔGC μ' ≤ (1 / 50 : ℝ) := min_le_left _ _
        linarith
      have hsec : ∀ n : ℕ, n ≤ 3 * (N - 1) + 1 → n ≠ N →
          (G.E0 N n s φ - μ' * (n : ℝ)) - (G.E0 N N s φ - μ' * (N : ℝ)) ≥ G.ΔGC μ' :=
        fun n hn hne => gc_sector_gap G μ' s φ hlo hhi hs N n hN hn hne
      have hp1 := gc_pressure_eval G N μ' s φ hN hlo hhi hs
      have hp0 := gc_pressure_eval G N G.μ₀ s φ hN hμ₀_lo hμ₀_hi hs
      have hdiff : G.pressure N μ' s φ - G.pressure N G.μ₀ s φ =
          ((N : ℝ) / (6 * Real.pi * ((N : ℝ) - 1))) * (μ' - G.μ₀) := by
        rw [hp1, hp0]
        field_simp [ne_of_gt hNm1_pos, ne_of_gt Real.pi_pos]
        ring
      have herr : |(G.pressure N μ' s φ - G.pressure N G.μ₀ s φ) -
          (1 / (6 * Real.pi)) * (μ' - G.μ₀)| ≤
          ((3 / 4 : ℝ) * G.aCoerc) / (6 * Real.pi * ((N : ℝ) - 1)) := by
        rw [hdiff]
        have hsub : ((N : ℝ) / (6 * Real.pi * ((N : ℝ) - 1))) * (μ' - G.μ₀) -
            (1 / (6 * Real.pi)) * (μ' - G.μ₀) =
            (μ' - G.μ₀) / (6 * Real.pi * ((N : ℝ) - 1)) := by
          field_simp [ne_of_gt hNm1_pos, ne_of_gt Real.pi_pos]
          ring
        rw [hsub, abs_div, abs_of_pos hden_pos]
        exact div_le_div_of_nonneg_right (le_of_lt habs_μ) (le_of_lt hden_pos)
      exact ⟨hE1, hsec, hdiff, herr⟩
    have htend : Filter.Tendsto
        (fun N : ℕ => G.pressure N μ' s φ - G.pressure N G.μ₀ s φ)
        Filter.atTop (nhds ((1 / (6 * Real.pi)) * (μ' - G.μ₀))) := by
      have hbound_zero : Filter.Tendsto
          (fun N : ℕ => ((3 / 4 : ℝ) * G.aCoerc) / (6 * Real.pi * ((N : ℝ) - 1)))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) - 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
        have h2 : Filter.Tendsto (fun N : ℕ => 6 * Real.pi * ((N : ℝ) - 1))
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) h1
        exact tendsto_const_nhds.div_atTop h2
      rw [Metric.tendsto_atTop] at hbound_zero ⊢
      intro ε hε
      obtain ⟨M, hM⟩ := hbound_zero ε hε
      refine ⟨max M G.NStar, fun N hN => ?_⟩
      have hN1 : M ≤ N := le_trans (le_max_left _ _) hN
      have hN2 : G.NStar ≤ N := le_trans (le_max_right _ _) hN
      have hNge2 : 2 ≤ N := le_trans G.hNStar_ge hN2
      have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge2
        linarith
      have hden_pos : (0 : ℝ) < 6 * Real.pi * ((N : ℝ) - 1) := by positivity
      have hbpos : 0 ≤ ((3 / 4 : ℝ) * G.aCoerc) / (6 * Real.pi * ((N : ℝ) - 1)) := by positivity
      have hMb := hM N hN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hbpos] at hMb
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hNbody N hN2).2.2.2 hMb
    have hderiv1 : HasDerivAt (fun x : ℝ => (1 / (6 * Real.pi)) * (x - G.μ₀))
        (1 / (6 * Real.pi)) μ' := by
      have h1 : HasDerivAt (fun x : ℝ => x - G.μ₀) 1 μ' :=
        (hasDerivAt_id μ').sub_const G.μ₀
      simpa using h1.const_mul (1 / (6 * Real.pi))
    have hderiv2 : HasDerivAt (fun _ : ℝ => (1 / (6 * Real.pi))) 0 μ' :=
      hasDerivAt_const μ' (1 / (6 * Real.pi))
    have hgns : ∀ A : G.Obs, G.isRloc A → G.dirichletGC s φ μ' A ≥ G.ΔGC μ' * G.varNorm s φ A :=
      G.hGNSGapTransfer s φ μ' (G.ΔGC μ') hs hΔpos
        (fun N hN => ⟨(hNbody N hN).1, (hNbody N hN).2.1⟩)
    exact ⟨hΔpos, hNbody, htend, hderiv1, hderiv2, hgns⟩

end LaughlinFQHE
