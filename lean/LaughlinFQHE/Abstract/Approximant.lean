/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Converge

/-!
# Finite systems that approximate a lattice system

Bounded generators `H_q(s)` and potentials `P_q(s)` in the algebra, with `‖P_q(s)‖ = O(q^n)`, whose commutators
with localized observables agree with the derivations of lattice systems `S_q`, `V_q` up to
`O(q^{-k})` for every `k`, where `S_q`, `V_q` converge to `S`, `V` (`Approximant`). Then

- the dynamics of `H_q(s)` converges strongly to the dynamics of `S`,
- the commutators with the filtered generators `D_q(s) = ∫ W(t) τ_t^{(q,s)}(P_q(s)) dt` converge to the
  derivation of the filtered generator of `S`, `V`, and are bounded uniformly in `q` and `s`,
- the flows of `D_q` converge strongly to the flow of the filtered generator.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology
open Filter MeasureTheory

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι I : Type*} [DecidableEq ι]

/-- The generators `H_q(s)` and the potentials `P_q(s)` approximate the lattice systems `S` and `V`
through lattice systems `S_q` and `V_q`. -/
structure Approximant (Λ : LatticeSystem ι I 𝔅) (S V : TimeSystem Λ) (Sq Vq : ℕ → TimeSystem Λ)
    (H : ℕ → ℝ → 𝔅) (P : ℕ → ℝ → 𝔅) : Prop where
  conv_S : TimeSystem.Converges Sq S
  conv_V : TimeSystem.Converges Vq V
  H_selfAdjoint : ∀ q s, IsSelfAdjoint (H q s)
  norm_P : ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ q : ℕ, 1 ≤ q → ∀ s : ℝ, |s| ≤ 1 → ‖P q s‖ ≤ c * (q : ℝ) ^ n
  close_H : ∀ k : ℕ, ∃ (D : ℕ) (c : ℝ), 4 ≤ D ∧ 0 ≤ c ∧ ∀ q : ℕ, 1 ≤ q → ∀ s : ℝ, |s| ≤ 1 →
    ∀ (C : ℝ) (B : 𝔅), Λ.LocBd 0 D C B →
      ‖Complex.I • (H q s * B - B * H q s) - ((Sq q).slice s).der B‖ ≤ c * C * ((q : ℝ) ^ k)⁻¹
  close_P : ∀ k : ℕ, ∃ (D : ℕ) (c : ℝ), 4 ≤ D ∧ 0 ≤ c ∧ ∀ q : ℕ, 1 ≤ q → ∀ s : ℝ, |s| ≤ 1 →
    ∀ (C : ℝ) (B : 𝔅), Λ.LocBd 0 D C B →
      ‖Complex.I • (P q s * B - B * P q s) - ((Vq q).slice s).der B‖ ≤ c * C * ((q : ℝ) ^ k)⁻¹

namespace Approximant

variable {Λ : LatticeSystem ι I 𝔅} {S V : TimeSystem Λ} {Sq Vq : ℕ → TimeSystem Λ}
  {H : ℕ → ℝ → 𝔅} {P : ℕ → ℝ → 𝔅} [Nonempty I] {A B : 𝔅} {C K : ℝ}

lemma locBd_flow (T : TimeSystem Λ) {D : ℕ} (hD : 1 ≤ D) (h : Λ.LocBd 0 D C B) (s t : ℝ) :
    Λ.LocBd 0 D (Λ.tgrowth D t * C) ((T.slice s).flow t B) :=
  (T.locBd_slice (s := s)).mp (LatticeSystem.LocBd.flow_tgrowth hD
    ((T.locBd_slice (s := s)).mpr h) le_rfl)

/-- The dynamics of `H_q(s)` and of `S_q` agree up to `O(q^{-k})`. -/
lemma exists_evolve_close (h : Approximant Λ S V Sq Vq H P) (k : ℕ) :
    ∃ (D : ℕ) (c : ℝ), 4 ≤ D ∧ 0 ≤ c ∧ ∀ q : ℕ, 1 ≤ q → ∀ s : ℝ, |s| ≤ 1 → ∀ (t C : ℝ) (B : 𝔅),
      Λ.LocBd 0 D C B → ‖evolve (H q s) t B - ((Sq q).slice s).flow t B‖ ≤
        c * C * (1 + |t|) ^ (D + 4) * ((q : ℝ) ^ k)⁻¹ := by
  obtain ⟨D, c, hD, hc, hle⟩ := h.close_H k
  have hg := Λ.growthConst_nonneg D
  refine ⟨D, c * Λ.growthConst D, hD, by positivity, fun q hq s hs t C B hB => ?_⟩
  have hC := hB.pos
  have hD1 : 1 ≤ D := by omega
  have hB' : ((Sq q).slice s).LocBd 0 4 C B :=
    ((Sq q).locBd_slice (s := s)).mpr (hB.mono hD le_rfl)
  have h1 := hB'.norm_evolve_sub_flow_le (h.H_selfAdjoint q s)
    (c := c * (Λ.tgrowth D t * C) * ((q : ℝ) ^ k)⁻¹) (t := t) fun u hu => by
      refine hle q hq s hs _ _ ?_
      exact ((Sq q).locBd_slice (s := s)).mp (LatticeSystem.LocBd.flow_tgrowth hD1
        (((Sq q).locBd_slice (s := s)).mpr hB) hu)
  refine h1.trans ?_
  have h2 := Λ.tgrowth_le D t
  have h3 := Λ.tgrowth_nonneg D t
  have ht := abs_nonneg t
  have h4 : Λ.tgrowth D t * |t| ≤ Λ.growthConst D * (1 + |t|) ^ (D + 4) := by
    calc Λ.tgrowth D t * |t| ≤ (Λ.growthConst D * (1 + |t|) ^ (D + 3)) * (1 + |t|) :=
          mul_le_mul h2 (by linarith) ht (h3.trans h2)
      _ = _ := by ring
  calc c * (Λ.tgrowth D t * C) * ((q : ℝ) ^ k)⁻¹ * |t|
      = c * C * ((q : ℝ) ^ k)⁻¹ * (Λ.tgrowth D t * |t|) := by ring
    _ ≤ c * C * ((q : ℝ) ^ k)⁻¹ * (Λ.growthConst D * (1 + |t|) ^ (D + 4)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- **The dynamics of the finite systems converges strongly.** -/
theorem tendsto_evolve (h : Approximant Λ S V Sq Vq H P) (hA : A ∈ Λ.quasi) {s : ℝ} (hs : |s| ≤ 1)
    (t : ℝ) : Tendsto (fun q => evolve (H q s) t A) atTop (𝓝 ((S.slice s).flow t A)) := by
  refine Λ.tendsto_of_local (f := fun q => evolve (H q s) t) (g := (S.slice s).flow t)
    (fun q A _ B _ => ?_) (fun A hA B hB => ?_) (fun X B hB => ?_) hA
  · rw [← evolve_sub, norm_evolve (h.H_selfAdjoint q s)]
  · rw [← (S.slice s).flow_sub hA hB, (S.slice s).norm_flow (sub_mem hA hB)]
  · obtain ⟨D, c, _, _, hle⟩ := h.exists_evolve_close 1
    obtain ⟨C, hC⟩ := Λ.exists_locBd_of_mem_loc hB 0 D
    have h1 := h.conv_S.tendsto_flow (Λ.mem_quasi_of_mem_loc hB) s t
    have h2 : Tendsto (fun q : ℕ => c * C * (1 + |t|) ^ (D + 4) * ((q : ℝ) ^ 1)⁻¹) atTop
        (𝓝 (c * C * (1 + |t|) ^ (D + 4) * 0)) := by
      simp only [pow_one]
      exact tendsto_inv_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at h2
    have h3 : Tendsto (fun q => evolve (H q s) t B - ((Sq q).slice s).flow t B) atTop (𝓝 0) :=
      squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun q hq => hle q hq s hs t C B hC) h2
    simpa only [sub_add_cancel, zero_add] using h3.add h1

/-- `i[P_q(s), τ_{-t}^{(q,s)}(B)]`. -/
noncomputable def inner (H : ℕ → ℝ → 𝔅) (P : ℕ → ℝ → 𝔅) (B : 𝔅) (q : ℕ) (s t : ℝ) : 𝔅 :=
  Complex.I • (P q s * evolve (H q s) (-t) B - evolve (H q s) (-t) B * P q s)

/-- The commutators of the potential `P_q(s)` with evolved observables, compared with the derivation of
`V_q`. -/
lemma exists_inner_close (h : Approximant Λ S V Sq Vq H P) :
    ∃ (D m : ℕ) (c : ℝ), 8 ≤ D ∧ 0 ≤ c ∧ ∀ q : ℕ, 1 ≤ q → ∀ s : ℝ, |s| ≤ 1 → ∀ (t C : ℝ) (B : 𝔅),
      Λ.LocBd 0 D C B →
        ‖inner H P B q s t - ((Vq q).slice s).der (((Sq q).slice s).flow (-t) B)‖ ≤
          c * C * (1 + |t|) ^ m * ((q : ℝ))⁻¹ := by
  obtain ⟨cP, n, hcP, hP⟩ := h.norm_P
  obtain ⟨D₁, c₁, hD₁, hc₁, h1⟩ := h.exists_evolve_close (n + 1)
  obtain ⟨D₂, c₂, hD₂, hc₂, h2⟩ := h.close_P 1
  have hg := Λ.growthConst_nonneg D₂
  refine ⟨max 8 (max D₁ D₂), D₁ + 4 + (D₂ + 3), 2 * cP * c₁ + c₂ * Λ.growthConst D₂, le_max_left _ _,
    by positivity, fun q hq s hs t C B hB => ?_⟩
  have hC := hB.pos
  have hB1 : Λ.LocBd 0 D₁ C B := hB.mono ((le_max_left _ _).trans (le_max_right _ _)) le_rfl
  have hB2 : Λ.LocBd 0 D₂ C B := hB.mono ((le_max_right _ _).trans (le_max_right _ _)) le_rfl
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht := abs_nonneg t
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + |t| := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by linarith
  set E := evolve (H q s) (-t) B with hE
  set G := ((Sq q).slice s).flow (-t) B with hG
  have h3 := h1 q hq s hs (-t) C B hB1
  rw [abs_neg, ← hE, ← hG, ← hu] at h3
  have hG2 : Λ.LocBd 0 D₂ (Λ.tgrowth D₂ t * C) G := by
    have h5 := locBd_flow (Sq q) (by omega) hB2 s (-t)
    rwa [LatticeSystem.tgrowth, abs_neg] at h5
  have h4 := h2 q hq s hs _ _ hG2
  have h5 := Λ.tgrowth_le D₂ t
  rw [← hu] at h5 ⊢
  have h6 : inner H P B q s t - ((Vq q).slice s).der G =
      Complex.I • (P q s * (E - G) - (E - G) * P q s) +
        (Complex.I • (P q s * G - G * P q s) - ((Vq q).slice s).der G) := by
    rw [inner, ← hE, ← add_sub_assoc, ← smul_add]
    congr 2
    simp only [mul_sub, sub_mul]
    abel
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  have h7 : ‖Complex.I • (P q s * (E - G) - (E - G) * P q s)‖ ≤
      2 * cP * c₁ * C * u ^ (D₁ + 4) * ((q : ℝ))⁻¹ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have i1 := norm_sub_le (P q s * (E - G)) ((E - G) * P q s)
    have i2 := norm_mul_le (P q s) (E - G)
    have i3 := norm_mul_le (E - G) (P q s)
    have i4 : ‖P q s‖ ≤ cP * (q : ℝ) ^ n := hP q hq s hs
    have i5 : ‖P q s‖ * ‖E - G‖ ≤
        cP * (q : ℝ) ^ n * (c₁ * C * u ^ (D₁ + 4) * ((q : ℝ) ^ (n + 1))⁻¹) :=
      mul_le_mul i4 h3 (norm_nonneg _) (by positivity)
    have i6 : cP * (q : ℝ) ^ n * (c₁ * C * u ^ (D₁ + 4) * ((q : ℝ) ^ (n + 1))⁻¹) =
        cP * (c₁ * C * u ^ (D₁ + 4) * ((q : ℝ))⁻¹) := by
      have hq2 : (q : ℝ) ≠ 0 := by linarith
      have hq3 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq2
      rw [pow_succ (q : ℝ) n, mul_inv]
      calc cP * (q : ℝ) ^ n * (c₁ * C * u ^ (D₁ + 4) * (((q : ℝ) ^ n)⁻¹ * ((q : ℝ))⁻¹))
          = cP * (c₁ * C * u ^ (D₁ + 4) * ((q : ℝ))⁻¹) * ((q : ℝ) ^ n * ((q : ℝ) ^ n)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hq3, mul_one]
    rw [mul_comm ‖E - G‖] at i3
    linarith
  have h8 : c₂ * (Λ.tgrowth D₂ t * C) * ((q : ℝ) ^ 1)⁻¹ ≤
      c₂ * Λ.growthConst D₂ * C * u ^ (D₂ + 3) * ((q : ℝ))⁻¹ := by
    rw [pow_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc c₂ * (Λ.tgrowth D₂ t * C) = c₂ * C * Λ.tgrowth D₂ t := by ring
      _ ≤ c₂ * C * (Λ.growthConst D₂ * u ^ (D₂ + 3)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have h9 : u ^ (D₁ + 4) ≤ u ^ (D₁ + 4 + (D₂ + 3)) := pow_le_pow_right₀ hu1 (by omega)
  have h10 : u ^ (D₂ + 3) ≤ u ^ (D₁ + 4 + (D₂ + 3)) := pow_le_pow_right₀ hu1 (by omega)
  refine (add_le_add h7 (h4.trans h8)).trans ?_
  have hq1 : (0 : ℝ) ≤ ((q : ℝ))⁻¹ := by positivity
  calc 2 * cP * c₁ * C * u ^ (D₁ + 4) * ((q : ℝ))⁻¹ +
        c₂ * Λ.growthConst D₂ * C * u ^ (D₂ + 3) * ((q : ℝ))⁻¹
      ≤ 2 * cP * c₁ * C * u ^ (D₁ + 4 + (D₂ + 3)) * ((q : ℝ))⁻¹ +
        c₂ * Λ.growthConst D₂ * C * u ^ (D₁ + 4 + (D₂ + 3)) * ((q : ℝ))⁻¹ := by gcongr
    _ = _ := by ring

/-- **Uniform bound** for the commutators of the potential with evolved observables. -/
lemma exists_inner_bound (h : Approximant Λ S V Sq Vq H P) :
    ∃ (D m : ℕ) (c : ℝ), 8 ≤ D ∧ 0 ≤ c ∧ ∀ q : ℕ, 1 ≤ q → ∀ s : ℝ, |s| ≤ 1 → ∀ (t C : ℝ) (B : 𝔅),
      Λ.LocBd 0 D C B → ‖inner H P B q s t‖ ≤ c * C * (1 + |t|) ^ m := by
  obtain ⟨D, m, c, hD, hc, hle⟩ := h.exists_inner_close
  have hg := Λ.growthConst_nonneg 4
  have hcc := Λ.commConst_nonneg
  refine ⟨D, m + 7, c + Λ.commConst * Λ.growthConst 4, hD, by positivity,
    fun q hq s hs t C B hB => ?_⟩
  have hC := hB.pos
  have ht := abs_nonneg t
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + |t| := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by linarith
  have h1 := hle q hq s hs t C B hB
  have h2 : Λ.LocBd 0 4 (Λ.tgrowth 4 t * C) (((Sq q).slice s).flow (-t) B) := by
    have h5 := locBd_flow (Sq q) (by norm_num) (hB.mono (D' := 4) (by omega) le_rfl) s (-t)
    rwa [LatticeSystem.tgrowth, abs_neg] at h5
  have h3 : ‖((Vq q).slice s).der (((Sq q).slice s).flow (-t) B)‖ ≤
      Λ.commConst * (Λ.tgrowth 4 t * C) := (((Vq q).locBd_slice (s := s)).mpr h2).norm_der_le
  have h4 := Λ.tgrowth_le 4 t
  rw [← hu] at h1 h4 ⊢
  have h5 : c * C * u ^ m * ((q : ℝ))⁻¹ ≤ c * C * u ^ (m + 7) := by
    have i1 : ((q : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq0
    have i2 : u ^ m ≤ u ^ (m + 7) := pow_le_pow_right₀ hu1 (by omega)
    calc c * C * u ^ m * ((q : ℝ))⁻¹ ≤ c * C * u ^ m * 1 :=
          mul_le_mul_of_nonneg_left i1 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left i2 (by positivity)
  have h6 : Λ.commConst * (Λ.tgrowth 4 t * C) ≤
      Λ.commConst * Λ.growthConst 4 * C * u ^ (m + 7) := by
    have i2 : u ^ (4 + 3) ≤ u ^ (m + 7) := pow_le_pow_right₀ hu1 (by omega)
    calc Λ.commConst * (Λ.tgrowth 4 t * C) = Λ.commConst * C * Λ.tgrowth 4 t := by ring
      _ ≤ Λ.commConst * C * (Λ.growthConst 4 * u ^ (m + 7)) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left i2 hg)) (by positivity)
      _ = _ := by ring
  have h7 := norm_le_norm_add_norm_sub' (inner H P B q s t)
    (((Vq q).slice s).der (((Sq q).slice s).flow (-t) B))
  calc ‖inner H P B q s t‖ ≤ Λ.commConst * Λ.growthConst 4 * C * u ^ (m + 7) +
        c * C * u ^ (m + 7) := by linarith
    _ = _ := by ring

/-- The commutators of the potential with evolved observables converge. -/
lemma tendsto_inner (h : Approximant Λ S V Sq Vq H P) (hB : ∀ D, ∃ C, Λ.LocBd 0 D C B) {s : ℝ}
    (hs : |s| ≤ 1) (t : ℝ) : Tendsto (fun q => inner H P B q s t) atTop
      (𝓝 ((V.slice s).der ((S.slice s).flow (-t) B))) := by
  obtain ⟨D, m, c, _, _, hle⟩ := h.exists_inner_close
  obtain ⟨C, hC⟩ := hB D
  obtain ⟨C', hC'⟩ := hB 8
  have h1 : Tendsto (fun q => ((Vq q).slice s).der (((Sq q).slice s).flow (-t) B)) atTop
      (𝓝 ((V.slice s).der ((S.slice s).flow (-t) B))) :=
    h.conv_V.tendsto_der (Eventually.of_forall fun q => locBd_flow (Sq q) (by norm_num) hC' s (-t))
      (locBd_flow S (by norm_num) hC' s (-t))
      (h.conv_S.tendsto_flow (hC'.mem_quasi (by norm_num)) s (-t)) s
  have h2 : Tendsto (fun q : ℕ => c * C * (1 + |t|) ^ m * ((q : ℝ))⁻¹) atTop
      (𝓝 (c * C * (1 + |t|) ^ m * 0)) := tendsto_inv_atTop_nhds_zero_nat.const_mul _
  rw [mul_zero] at h2
  have h3 := squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun q hq =>
    hle q hq s hs t C B hC) h2
  simpa only [sub_add_cancel, zero_add] using h3.add h1

/-! ## The filtered generators -/

variable {W : ℝ → ℝ}

/-- `D_q(s) = ∫ W(t) τ_t^{(q,s)}(P_q(s)) dt`. -/
noncomputable def filt (H : ℕ → ℝ → 𝔅) (P : ℕ → ℝ → 𝔅) (W : ℝ → ℝ) (q : ℕ) (s : ℝ) : 𝔅 :=
  ∫ t, W t • evolve (H q s) t (P q s)

lemma continuous_evolve (M A : 𝔅) : Continuous fun t => evolve M t A :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_evolve M t A).continuousAt

omit [Nonempty I] in
/-- The commutator with the filtered generator as a time integral. -/
lemma filt_comm (h : Approximant Λ S V Sq Vq H P) (hW : HasMoments W) (q : ℕ) (s : ℝ) (B : 𝔅) :
    Complex.I • (filt H P W q s * B - B * filt H P W q s) =
      ∫ t, W t • evolve (H q s) t (inner H P B q s t) := by
  have h0 : Integrable fun t => W t • evolve (H q s) t (P q s) :=
    hW.integrable_smul (continuous_evolve _ _) fun t => (norm_evolve (h.H_selfAdjoint q s) t _).le
  have h1 := (commL B).integral_comp_comm h0
  rw [commL_apply] at h1
  rw [filt, ← h1, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change Complex.I • commL B (W t • evolve (H q s) t (P q s)) = W t • evolve (H q s) t (inner H P B q s t)
  rw [map_smul, commL_apply, smul_comm, inner, evolve_smul, evolve_sub, evolve_mul, evolve_mul,
    evolve_evolve_neg]

/-- **Uniform bound** for the commutators with the filtered generators. -/
theorem exists_filt_bound (h : Approximant Λ S V Sq Vq H P) (hW : HasMoments W) :
    ∃ (D : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ q : ℕ, 1 ≤ q → ∀ s : ℝ, |s| ≤ 1 → ∀ (C : ℝ) (B : 𝔅),
      Λ.LocBd 0 D C B → ‖filt H P W q s * B - B * filt H P W q s‖ ≤ c * C := by
  obtain ⟨D, m, c, _, hc, hle⟩ := h.exists_inner_bound
  have hw := wMoment_nonneg W m
  refine ⟨D, c * wMoment W m, by positivity, fun q hq s hs C B hB => ?_⟩
  have h1 : ‖Complex.I • (filt H P W q s * B - B * filt H P W q s)‖ ≤ c * C * wMoment W m := by
    rw [h.filt_comm hW]
    refine hW.norm_integral_smul_le fun t => ?_
    rw [norm_evolve (h.H_selfAdjoint q s)]
    exact hle q hq s hs t C B hB
  rw [norm_smul, Complex.norm_I, one_mul] at h1
  exact h1.trans (le_of_eq (by ring))

/-- **The commutators with the filtered generators converge** to the derivation of the filtered
generator of the limit systems. -/
theorem tendsto_filt_comm [Countable I] (h : Approximant Λ S V Sq Vq H P) (hW : HasMoments W)
    (hS : S.IsLip) (hV : V.IsLip) (hB : ∀ D, ∃ C, Λ.LocBd 0 D C B) {s : ℝ} (hs : |s| ≤ 1) :
    Tendsto (fun q => Complex.I • (filt H P W q s * B - B * filt H P W q s)) atTop
      (𝓝 (((TimeSystem.filtered V hW hS hV).slice s).der B)) := by
  obtain ⟨C₄, hC₄⟩ := hB 4
  obtain ⟨D, m, c, _, hc, hle⟩ := h.exists_inner_bound
  obtain ⟨C, hC⟩ := hB D
  have hBq : B ∈ Λ.quasi := hC₄.mem_quasi (by norm_num)
  rw [TimeSystem.filtered_der V hW hS hV hC₄ s]
  simp only [h.filt_comm hW]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => c * C * (|W t| * (1 + |t|) ^ m)) (Eventually.of_forall fun q => ?_)
    ((eventually_ge_atTop 1).mono fun q hq => Eventually.of_forall fun t => ?_)
    ((hW.integrable_abs_mul m).const_mul _) (Eventually.of_forall fun t => ?_)
  · -- measurability
    have h1 : Continuous fun t => evolve (H q s) t (inner H P B q s t) := by
      have h2 : ∀ t, evolve (H q s) t (inner H P B q s t) = Complex.I •
          (evolve (H q s) t (P q s) * B - B * evolve (H q s) t (P q s)) := fun t => by
        rw [inner, evolve_smul, evolve_sub, evolve_mul, evolve_mul, evolve_evolve_neg]
      simp only [h2]
      have h3 := continuous_evolve (H q s) (P q s)
      exact ((h3.mul continuous_const).sub (continuous_const.mul h3)).const_smul _
    exact hW.integrable.aestronglyMeasurable.smul h1.aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, norm_evolve (h.H_selfAdjoint q s)]
    refine (mul_le_mul_of_nonneg_left (hle q hq s hs t C B hC) (abs_nonneg _)).trans
      (le_of_eq (by ring))
  · -- pointwise convergence
    refine Tendsto.const_smul ?_ _
    set X := (V.slice s).der ((S.slice s).flow (-t) B) with hX
    have hXq : X ∈ Λ.quasi := by
      have h1 := locBd_flow S (by norm_num) hC₄ s (-t)
      exact ((V.locBd_slice (s := s)).mpr h1).der_mem_quasi
    have h1 := h.tendsto_inner hB hs t
    have h2 := h.tendsto_evolve hXq hs t
    have h3 : Tendsto (fun q => evolve (H q s) t (inner H P B q s t - X)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine (tendsto_iff_norm_sub_tendsto_zero.mp h1).congr fun q => ?_
      rw [norm_evolve (h.H_selfAdjoint q s)]
    have h4 := h3.add h2
    simp only [evolve_sub, sub_add_cancel, zero_add] at h4
    exact h4

end Approximant

end LaughlinFQHE.Abstract
