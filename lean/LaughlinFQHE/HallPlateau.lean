/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import LaughlinFQHE.Core
public import LaughlinFQHE.BergmanChern

/-!
# Exact Quantization of Fractional Hall Conductance `σ_H = 1/3` (Theorem 1.2)

Proves the Theorem 1.2 deductions from the explicit typed interface `ContinuumKuboSystem`
(Proposition 4.5(1)--(2) algebraic GNS filter identities, Theorem 4.7 staggered-box two-corner
disorder plateau constancy, Theorem 4.10 ramp cancellation derived from the input `4L^2` spatial
ramp-averaging identity, assembly with the unconditional Bergman Chern commutator
`+2π i * bergmanChernTrace = +1`, and an abstract consistency witness for `ContinuumKuboSystem`).
-/

@[expose] public section

namespace LaughlinFQHE

open scoped BigOperators

private lemma filter_spectral_identities (ΔStar : ℝ) (F Ftilde : ℝ → ℝ) (hΔ : 0 < ΔStar)
    (hF_hi : ∀ ω : ℝ, ΔStar ≤ |ω| → F ω = -ω⁻¹)
    (hF_lo : ∀ ω : ℝ, |ω| ≤ ΔStar / 2 → F ω = 0)
    (hFt_hi : ∀ ω : ℝ, ΔStar ≤ |ω| → Ftilde ω = -ω⁻¹)
    (hFt_lo : ∀ ω : ℝ, |ω| ≤ ΔStar / 2 → Ftilde ω = 0) :
    ∀ ω : ℝ, ω = 0 ∨ ΔStar ≤ ω →
      -(ω * F ω) = (if ω = 0 then (0 : ℝ) else 1) ∧ Ftilde ω = F ω := by
  intro ω hω
  rcases hω with rfl | hge
  · have h0 : |(0 : ℝ)| ≤ ΔStar / 2 := by simp; linarith
    simp [hF_lo 0 h0, hFt_lo 0 h0]
  · have hne : ω ≠ 0 := by linarith
    have habs : ΔStar ≤ |ω| := le_trans hge (le_abs_self ω)
    rw [hF_hi ω habs, hFt_hi ω habs]
    refine ⟨?_, rfl⟩
    simp only [hne, ↓reduceIte]
    field_simp [hne]

private lemma gns_finite_box_cancel (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω q₁ q₂ k₁ k₂ : H)
    (hΩ : ‖Ω‖ = 1)
    (hr₁ : (@inner ℂ H _ Ω q₁).im = 0)
    (hr₂ : (@inner ℂ H _ Ω q₂).im = 0)
    (hk₁ : k₁ = q₁ - @inner ℂ H _ Ω q₁ • Ω)
    (hk₂ : k₂ = q₂ - @inner ℂ H _ Ω q₂ • Ω) :
    (@inner ℂ H _ k₁ k₂ - @inner ℂ H _ k₂ k₁) =
      (@inner ℂ H _ q₁ q₂ - @inner ℂ H _ q₂ q₁) := by
  set c₁ : ℂ := @inner ℂ H _ Ω q₁
  set c₂ : ℂ := @inner ℂ H _ Ω q₂
  have hΩΩ : @inner ℂ H _ Ω Ω = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hc₁_conj : starRingEnd ℂ c₁ = c₁ := Complex.conj_eq_iff_im.mpr hr₁
  have hc₂_conj : starRingEnd ℂ c₂ = c₂ := Complex.conj_eq_iff_im.mpr hr₂
  have hq₁Ω : @inner ℂ H _ q₁ Ω = c₁ := by
    rw [← inner_conj_symm, hc₁_conj]
  have hq₂Ω : @inner ℂ H _ q₂ Ω = c₂ := by
    rw [← inner_conj_symm, hc₂_conj]
  have h12 : @inner ℂ H _ k₁ k₂ = @inner ℂ H _ q₁ q₂ - c₁ * c₂ := by
    rw [hk₁, hk₂, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
      hΩΩ, hq₁Ω]
    change @inner ℂ H _ q₁ q₂ - c₂ * c₁ - (starRingEnd ℂ c₁ * c₂ - starRingEnd ℂ c₁ * (c₂ * 1)) =
      @inner ℂ H _ q₁ q₂ - c₁ * c₂
    rw [hc₁_conj]
    ring
  have h21 : @inner ℂ H _ k₂ k₁ = @inner ℂ H _ q₂ q₁ - c₂ * c₁ := by
    rw [hk₁, hk₂, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
      hΩΩ, hq₂Ω]
    change @inner ℂ H _ q₂ q₁ - c₁ * c₂ - (starRingEnd ℂ c₂ * c₁ - starRingEnd ℂ c₂ * (c₁ * 1)) =
      @inner ℂ H _ q₂ q₁ - c₂ * c₁
    rw [hc₂_conj]
    ring
  rw [h12, h21]
  ring

private lemma eq_zero_of_norm_le_div_sq {z : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ L : ℝ, 1 ≤ L → ‖z‖ ≤ C / L ^ 2) : z = 0 := by
  by_contra hne
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
  set L : ℝ := max 1 (Real.sqrt (2 * C / ‖z‖) + 1)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL2 : Real.sqrt (2 * C / ‖z‖) < L :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hLsq : 2 * C / ‖z‖ < L ^ 2 := by
    have hnn : 0 ≤ 2 * C / ‖z‖ := by positivity
    calc
      2 * C / ‖z‖ = (Real.sqrt (2 * C / ‖z‖)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ < L ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * C / ‖z‖)]
  have hle := h L hL1
  have hLpos : 0 < L ^ 2 := by positivity
  have h1 : ‖z‖ * L ^ 2 ≤ C := (le_div_iff₀ hLpos).mp hle
  have h2 : 2 * C < ‖z‖ * L ^ 2 := by
    have := (div_lt_iff₀ hpos).mp hLsq
    linarith
  linarith

private lemma clean_dressComm_zero (S : ContinuumKuboSystem) (φ : S.Disorder) :
    S.dressComm 0 φ 0 0 = 0 := by
  obtain ⟨C₀, hC₀_pos, hlat⟩ := sec4_bergman_chern_commutator_and_geometry.2.2.2.2.2.2.2.2.2.2.2
  refine eq_zero_of_norm_le_div_sq (C := S.C_lat * C₀) (mul_nonneg S.hC_lat_nonneg hC₀_pos.le) ?_
  intro L hL
  have hLpos : 0 < L := by linarith
  have h4L : ‖((4 * L ^ 2 : ℝ) : ℂ) * S.dressComm 0 φ 0 0‖ =
      4 * L ^ 2 * ‖S.dressComm 0 φ 0 0‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcorner : ∀ σ τ : ℤ, (σ = -1 ∨ σ = 1) → (τ = -1 ∨ τ = 1) →
      ‖S.cornerComm φ L σ τ‖ ≤ S.C_lat * C₀ := by
    intro σ τ hσ hτ
    have h1 := S.hCornerBound L φ σ τ hL hσ hτ
    have h2 := (hlat ((σ : ℝ) * L) ((τ : ℝ) * L)).2
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 S.hC_lat_nonneg)
  have hsum : ‖((4 * L ^ 2 : ℝ) : ℂ) * S.dressComm 0 φ 0 0‖ ≤ 4 * (S.C_lat * C₀) := by
    rw [S.hRampAvg L φ hL]
    have h1 := norm_add_le
      (S.cornerComm φ L (-1) (-1) + S.cornerComm φ L (-1) 1 + S.cornerComm φ L 1 (-1))
      (S.cornerComm φ L 1 1)
    have h2 := norm_add_le
      (S.cornerComm φ L (-1) (-1) + S.cornerComm φ L (-1) 1)
      (S.cornerComm φ L 1 (-1))
    have h3 := norm_add_le
      (S.cornerComm φ L (-1) (-1))
      (S.cornerComm φ L (-1) 1)
    have hc1 := hcorner (-1) (-1) (Or.inl rfl) (Or.inl rfl)
    have hc2 := hcorner (-1) 1 (Or.inl rfl) (Or.inr rfl)
    have hc3 := hcorner 1 (-1) (Or.inr rfl) (Or.inl rfl)
    have hc4 := hcorner 1 1 (Or.inr rfl) (Or.inr rfl)
    linarith
  rw [h4L] at hsum
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma clean_sigmaH_eq_third (S : ContinuumKuboSystem) (φ : S.Disorder) :
    S.sigmaH 0 φ = (1 / 3 : ℂ) := by
  unfold ContinuumKuboSystem.sigmaH
  rw [S.hCleanChern φ, clean_dressComm_zero S φ, sub_zero]
  have hchern : (2 * Real.pi * Complex.I) * bergmanChernTrace = 1 :=
    sec4_bergman_chern_commutator_and_geometry.2.2.2.2.2.1
  calc
    (2 * Real.pi * Complex.I) * ((1 / 3 : ℂ) * bergmanChernTrace)
      = (1 / 3 : ℂ) * ((2 * Real.pi * Complex.I) * bergmanChernTrace) := by ring
    _ = (1 / 3 : ℂ) * 1 := by rw [hchern]
    _ = (1 / 3 : ℂ) := by ring

private lemma compact_disorder_constancy (S : ContinuumKuboSystem) (s : ℝ) (φ : S.Disorder)
    (hs : |s| ≤ S.lamStar) (R : ℝ) (hR : 1 ≤ R) :
    S.sigmaH s (S.cutoff φ R) = S.sigmaH 0 φ := by
  have hdiff_zero :
      (S.chernExpect s (S.cutoff φ R) 0 0 - S.dressComm s (S.cutoff φ R) 0 0) -
        (S.chernExpect 0 φ 0 0 - S.dressComm 0 φ 0 0) = 0 := by
    refine eq_zero_of_norm_le_div_sq (C := 16 * R ^ 2 * (S.C_box + S.C_rem)) (by
      have := S.hC_box_nonneg
      have := S.hC_rem_nonneg
      positivity) ?_
    intro L hL
    set M : ℝ := 4 * R * L
    have hM2 : 2 ≤ M := by nlinarith
    have hM4R : 4 * R ≤ M := by nlinarith
    have hbc := S.hBoxCancel M s (S.cutoff φ R) hM2 hs
    have htc := S.hTwoCorner M s (S.cutoff φ R) hM2 hs
    rw [hbc, sub_self, zero_sub, norm_neg] at htc
    have hrc := S.hRemoteClean R M s φ hR hM4R hs
    have hclean_eq :
        S.chernExpect 0 (S.cutoff φ R) 0 M - S.dressComm 0 (S.cutoff φ R) 0 M =
        S.chernExpect 0 φ 0 0 - S.dressComm 0 φ 0 0 := by
      have h1 := S.hCleanTransInv (S.cutoff φ R) 0 M
      have h2 := S.hCleanIndep (S.cutoff φ R) φ 0 0
      rw [h1.1, h1.2, h2.1, h2.2]
    rw [hclean_eq] at hrc
    have htri :
        ‖(S.chernExpect s (S.cutoff φ R) 0 0 - S.dressComm s (S.cutoff φ R) 0 0) -
          (S.chernExpect 0 φ 0 0 - S.dressComm 0 φ 0 0)‖ ≤
        S.C_box / M ^ 2 + S.C_rem / (M - R) ^ 2 := by
      have hsplit :
          (S.chernExpect s (S.cutoff φ R) 0 0 - S.dressComm s (S.cutoff φ R) 0 0) -
            (S.chernExpect 0 φ 0 0 - S.dressComm 0 φ 0 0) =
          ((S.chernExpect s (S.cutoff φ R) 0 0 - S.dressComm s (S.cutoff φ R) 0 0) -
            (S.chernExpect s (S.cutoff φ R) 0 M - S.dressComm s (S.cutoff φ R) 0 M)) +
          ((S.chernExpect s (S.cutoff φ R) 0 M - S.dressComm s (S.cutoff φ R) 0 M) -
            (S.chernExpect 0 φ 0 0 - S.dressComm 0 φ 0 0)) := by ring
      rw [hsplit]
      exact le_trans (norm_add_le _ _) (add_le_add htc hrc)
    have hM_ge : L ≤ M := by nlinarith
    have hMR_ge : L ≤ M - R := by nlinarith
    have hLpos : 0 < L := by linarith
    have h1 : S.C_box / M ^ 2 ≤ S.C_box / L ^ 2 :=
      div_le_div_of_nonneg_left S.hC_box_nonneg (by positivity)
        (pow_le_pow_left₀ hLpos.le hM_ge 2)
    have h2 : S.C_rem / (M - R) ^ 2 ≤ S.C_rem / L ^ 2 :=
      div_le_div_of_nonneg_left S.hC_rem_nonneg (by positivity)
        (pow_le_pow_left₀ hLpos.le hMR_ge 2)
    have h3 : (S.C_box + S.C_rem) / L ^ 2 ≤ 16 * R ^ 2 * (S.C_box + S.C_rem) / L ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsum_nn : 0 ≤ S.C_box + S.C_rem := add_nonneg S.hC_box_nonneg S.hC_rem_nonneg
      have h16 : 1 ≤ 16 * R ^ 2 := by nlinarith
      nlinarith
    calc
      ‖(S.chernExpect s (S.cutoff φ R) 0 0 - S.dressComm s (S.cutoff φ R) 0 0) -
          (S.chernExpect 0 φ 0 0 - S.dressComm 0 φ 0 0)‖
        ≤ S.C_box / M ^ 2 + S.C_rem / (M - R) ^ 2 := htri
      _ ≤ S.C_box / L ^ 2 + S.C_rem / L ^ 2 := add_le_add h1 h2
      _ = (S.C_box + S.C_rem) / L ^ 2 := (add_div _ _ _).symm
      _ ≤ 16 * R ^ 2 * (S.C_box + S.C_rem) / L ^ 2 := h3
  unfold ContinuumKuboSystem.sigmaH
  have heq : S.chernExpect s (S.cutoff φ R) 0 0 - S.dressComm s (S.cutoff φ R) 0 0 =
      S.chernExpect 0 φ 0 0 - S.dressComm 0 φ 0 0 := sub_eq_zero.mp hdiff_zero
  rw [heq]

private lemma kubo_plateau_constancy (S : ContinuumKuboSystem) (s : ℝ) (φ : S.Disorder)
    (hs : |s| ≤ S.lamStar) :
    S.sigmaH s φ = S.sigmaH 0 φ ∧ S.dressComm 0 φ 0 0 = 0 ∧ S.sigmaH s φ = (1 / 3 : ℂ) := by
  have hconst : S.sigmaH s φ = S.sigmaH 0 φ := by
    have hzero : S.sigmaH s φ - S.sigmaH 0 φ = 0 := by
      refine eq_zero_of_norm_le_div_sq S.hC_cut_nonneg ?_
      intro R hR
      rw [← compact_disorder_constancy S s φ hs R hR]
      exact S.hCutoffOrigin R s φ hR hs
    exact sub_eq_zero.mp hzero
  refine ⟨hconst, clean_dressComm_zero S φ, ?_⟩
  rw [hconst, clean_sigmaH_eq_third S φ]

private noncomputable def nv_continuumKuboSystem : ContinuumKuboSystem where
  Disorder := Unit
  lamStar := 1
  hlamStar_pos := zero_lt_one
  hlamStar_le := le_rfl
  cutoff := fun _ _ => ()
  chernExpect := fun _ _ _ _ => (1 / 3 : ℂ) * bergmanChernTrace
  dressComm := fun _ _ _ _ => 0
  boxQComm := fun _ _ _ => 0
  boxKComm := fun _ _ _ => 0
  cornerComm := fun _ _ _ _ => 0
  C_box := 0
  hC_box_nonneg := le_rfl
  C_rem := 0
  hC_rem_nonneg := le_rfl
  C_cut := 0
  hC_cut_nonneg := le_rfl
  C_lat := 0
  hC_lat_nonneg := le_rfl
  hBoxCancel := fun _ _ _ _ _ => rfl
  hTwoCorner := fun _ _ _ _ _ => by simp
  hRemoteClean := fun _ _ _ _ _ _ _ => by simp
  hCleanIndep := fun _ _ _ _ => ⟨rfl, rfl⟩
  hCleanTransInv := fun _ _ _ => ⟨rfl, rfl⟩
  hCutoffOrigin := fun _ _ _ _ _ => by simp
  hCleanChern := fun _ => rfl
  hRampAvg := fun _ _ _ => by simp
  hCornerBound := fun _ _ _ _ _ _ _ => by simp

/-- Theorem 1.2 (Proposition 4.5(1)--(2), Theorem 4.7, Theorem 4.10):
(1) Algebraic GNS spectral-filter identities (finite-box cancellation and filter independence;
the ordered linear-response limit equivalence of Prop. 4.5(3) is not separately formalized);
(2) Exact disorder plateau constancy `σ_H(ω_{λ,φ}) = σ_H(ω₀)` and exact clean-point evaluation
`σ_H(ω_{λ,φ}) = 1/3` across all `|λ| ≤ λ_*` and bounded scalar disorder `φ`;
(3) Concrete non-vacuity witness for `ContinuumKuboSystem`. -/
theorem thm2_hall_conductance_plateau :
    (∀ (ΔStar : ℝ) (F Ftilde : ℝ → ℝ), 0 < ΔStar →
      (∀ ω : ℝ, ΔStar ≤ |ω| → F ω = -ω⁻¹) →
      (∀ ω : ℝ, |ω| ≤ ΔStar / 2 → F ω = 0) →
      (∀ ω : ℝ, ΔStar ≤ |ω| → Ftilde ω = -ω⁻¹) →
      (∀ ω : ℝ, |ω| ≤ ΔStar / 2 → Ftilde ω = 0) →
      (∀ ω : ℝ, ω = 0 ∨ ΔStar ≤ ω →
        -(ω * F ω) = (if ω = 0 then (0 : ℝ) else 1) ∧
        Ftilde ω = F ω)) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Ω q₁ q₂ k₁ k₂ : H),
      ‖Ω‖ = 1 →
      (@inner ℂ H _ Ω q₁).im = 0 →
      (@inner ℂ H _ Ω q₂).im = 0 →
      k₁ = q₁ - @inner ℂ H _ Ω q₁ • Ω →
      k₂ = q₂ - @inner ℂ H _ Ω q₂ • Ω →
      (@inner ℂ H _ k₁ k₂ - @inner ℂ H _ k₂ k₁) =
        (@inner ℂ H _ q₁ q₂ - @inner ℂ H _ q₂ q₁)) ∧
    (∀ (S : ContinuumKuboSystem) (s : ℝ) (φ : S.Disorder),
      |s| ≤ S.lamStar →
      S.sigmaH s φ = S.sigmaH 0 φ ∧
      S.dressComm 0 φ 0 0 = 0 ∧
      S.sigmaH s φ = (1 / 3 : ℂ)) ∧
    Nonempty ContinuumKuboSystem :=
  ⟨filter_spectral_identities, gns_finite_box_cancel, kubo_plateau_constancy,
    ⟨nv_continuumKuboSystem⟩⟩

end LaughlinFQHE
