/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core

/-!
# Section 5.3 Analytic Engine: Gamma Cutoff and Charge Integrals

Proves `sec5_gamma_cutoff_and_charge_integrals` unconditionally from Lean's standard axioms:
1. Smooth radial cutoff integration-by-parts identity `χ̂_R(j) - χ̂_R(j + 1)` and density
   normalization `∫ g_R = 1` (Proposition 5.4);
2. Exact azimuthal average of coherent-state projectors (Proposition 5.4);
3. Radial weight integral bound `≤ 12 / R^{3/2}` (Proposition 5.4 / Lemma A.2(2));
4. Polar integral bound `≤ 8π / (11 R)` (Proposition 5.5).
-/

@[expose] public section

namespace LaughlinFQHE

open MeasureTheory

/-! ## Helper: Explicit Inverse-Power Improper Integrals -/

private lemma integral_Ioi_one_add_sub_rpow_neg (b p : ℝ) (hp : 1 < p) :
    IntegrableOn (fun t : ℝ => (1 + (t - b)) ^ (-p)) (Set.Ioi b) volume ∧
    (∫ t in Set.Ioi b, (1 + (t - b)) ^ (-p)) = (p - 1)⁻¹ := by
  have hpm1 : 0 < p - 1 := by linarith
  let g : ℝ → ℝ := fun x => -(1 + (x - b)) ^ (1 - p) / (p - 1)
  let g' : ℝ → ℝ := fun t => (1 + (t - b)) ^ (-p)
  have h1 : ∀ t ∈ Set.Ici b, HasDerivAt g (g' t) t := by
    intro t ht
    have hpos : 0 < 1 + (t - b) := by linarith [Set.mem_Ici.mp ht]
    have hd0 : HasDerivAt (fun x : ℝ => x - b) 1 t := (hasDerivAt_id t).sub_const b
    have hd1 : HasDerivAt (fun x : ℝ => 1 + (x - b)) 1 t := hd0.const_add 1
    have hd2 := hd1.rpow_const (p := 1 - p) (Or.inl (ne_of_gt hpos))
    have hd3 := (hd2.neg).div_const (p - 1)
    convert hd3 using 1
    dsimp [g']
    have hexp : (1 - p) - 1 = -p := by ring
    rw [hexp]
    field_simp [ne_of_gt hpm1]
    ring
  have hcont : ContinuousWithinAt g (Set.Ici b) b :=
    (h1 b (Set.mem_Ici.mpr (le_refl b))).continuousAt.continuousWithinAt
  have hlim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hadd : Filter.Tendsto (fun x : ℝ => 1 + (x - b)) Filter.atTop Filter.atTop := by
      have hsub : Filter.Tendsto (fun x : ℝ => x - b) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ (-b) Filter.tendsto_id
      exact Filter.tendsto_atTop_add_const_left _ 1 hsub
    have hrpow : Filter.Tendsto (fun x : ℝ => (1 + (x - b)) ^ (1 - p)) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_rpow_neg_atTop hpm1).comp hadd
      refine h0.congr (fun x => ?_)
      change (1 + (x - b)) ^ (-(p - 1)) = (1 + (x - b)) ^ (1 - p)
      congr 1; ring
    simpa [g] using (hrpow.neg).div_const (p - 1)
  have hnonneg : ∀ t ∈ Set.Ioi b, 0 ≤ g' t := fun t ht =>
    Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  have hint : IntegrableOn g' (Set.Ioi b) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont (fun t ht => h1 t (le_of_lt ht)) hnonneg hlim
  have heq : (∫ t in Set.Ioi b, g' t) = 0 - g b :=
    integral_Ioi_of_hasDerivAt_of_nonneg hcont (fun t ht => h1 t (le_of_lt ht)) hnonneg hlim
  refine ⟨hint, ?_⟩
  rw [heq]
  simp only [g, sub_self, add_zero, Real.one_rpow, zero_sub, neg_div, neg_neg, one_div]

/-! ## Part 1: Smooth Cutoff IBP and Density Normalization -/

private lemma gCutoff_properties (χ : ℝ → ℝ) (R : ℝ)
    (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_anti : Antitone χ)
    (hχ_le0 : ∀ s : ℝ, s ≤ 0 → χ s = 1)
    (hχ_ge1 : ∀ s : ℝ, 1 ≤ s → χ s = 0)
    (hR : 4 ≤ R) :
    (∀ u : ℝ, 0 ≤ gCutoff χ R u) ∧
    (∀ u : ℝ, u < R ^ 2 / 2 ∨ R ^ 2 / 2 + R ^ (3 / 2 : ℝ) < u → gCutoff χ R u = 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), gCutoff χ R u) = 1 ∧
    (∀ j : ℕ,
      chiHat χ R j - chiHat χ R (j + 1) =
        ∫ u in Set.Ioi (0 : ℝ),
          gCutoff χ R u * (u ^ (j + 1) * Real.exp (-u) / ((j + 1).factorial : ℝ))) := by
  have hR_pos : 0 < R := by linarith
  have hW_pos : 0 < R ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
  set a : ℝ := R ^ 2 / 2
  set W : ℝ := R ^ (3 / 2 : ℝ)
  set b : ℝ := a + W
  set f : ℝ → ℝ := fun t => χ ((t - a) / W)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    hχ_smooth.comp ((contDiff_id.sub contDiff_const).div_const W)
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by decide)
  have hf_anti : Antitone f := by
    intro x y hxy
    apply hχ_anti
    exact div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (le_of_lt hW_pos)
  have hf_deriv_cont : Continuous (deriv f) :=
    hf_smooth.continuous_deriv (by decide)
  have hg_nonneg : ∀ u : ℝ, 0 ≤ gCutoff χ R u := by
    intro u
    change 0 ≤ -deriv f u
    have hle : deriv f u ≤ 0 := by
      have hhd := (hf_diff u).hasDerivAt
      have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hhd
      have hsl_right : Filter.Tendsto (fun t : ℝ => t⁻¹ • (f (u + t) - f u))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv f u)) :=
        hsl.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt (Set.mem_Ioi.mp ht)))
      have hnonpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          t⁻¹ • (f (u + t) - f u) ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := Set.mem_Ioi.mp ht
        have hdiff_le : f (u + t) - f u ≤ 0 := sub_nonpos.mpr (hf_anti (by linarith))
        simpa [smul_eq_mul] using
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht_pos)) hdiff_le
      exact le_of_tendsto hsl_right hnonpos
    linarith
  have hg_supp : ∀ u : ℝ, u < a ∨ b < u → gCutoff χ R u = 0 := by
    intro u hu
    change -deriv f u = 0
    rcases hu with hlt | hgt
    · have hev : f =ᶠ[nhds u] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        apply hχ_le0
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt ht)) (le_of_lt hW_pos)
      rw [hev.deriv_eq, deriv_const, neg_zero]
    · have hev : f =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        apply hχ_ge1
        rw [le_div_iff₀ hW_pos]
        linarith [Set.mem_Ioi.mp ht]
      rw [hev.deriv_eq, deriv_const, neg_zero]
  have hf_zero_above : ∀ u : ℝ, b ≤ u → f u = 0 := by
    intro u hu
    apply hχ_ge1
    rw [le_div_iff₀ hW_pos]
    linarith
  have hf_zero_0 : f 0 = 1 := by
    apply hχ_le0
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hW_pos)
  have hf_b : f b = 0 := hf_zero_above b (le_refl b)
  have hIoi_union : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases hxb : x ≤ b; exact Or.inl ⟨hx, hxb⟩; exact Or.inr (lt_of_not_ge hxb)
    · rintro (⟨hx, _⟩ | hx); exact hx; exact lt_trans hb_pos hx
  have hIoi_eq_interval : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ u, b < u → φ u = 0) →
      (∫ u in Set.Ioi (0 : ℝ), φ u) = ∫ u in (0 : ℝ)..b, φ u := by
    intro φ hφ_cont hφ_zero
    have hint1 : IntegrableOn φ (Set.Ioc 0 b) volume :=
      (hφ_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn φ (Set.Ioi b) volume := by
      have h0 : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi b) volume := integrableOn_zero
      exact h0.congr_fun (fun u hu => (hφ_zero u (Set.mem_Ioi.mp hu)).symm) measurableSet_Ioi
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) b) (Set.Ioi b) :=
      Set.disjoint_left.mpr (fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2)
    have hzero_int : (∫ u in Set.Ioi b, φ u) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => hφ_zero u (Set.mem_Ioi.mp hu))]
      simp
    rw [hIoi_union, setIntegral_union hdisj measurableSet_Ioi hint1 hint2, hzero_int, add_zero,
      intervalIntegral.integral_of_le (le_of_lt hb_pos)]
  have hint_g : (∫ u in Set.Ioi (0 : ℝ), gCutoff χ R u) = 1 := by
    have hg_cont : Continuous (gCutoff χ R) := hf_deriv_cont.neg
    rw [hIoi_eq_interval (gCutoff χ R) hg_cont (fun u hu => hg_supp u (Or.inr hu))]
    have hFTC : ∫ u in (0 : ℝ)..b, (-deriv f u) = (-f b) - (-f 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => (hf_diff u).hasDerivAt.neg)
        (hf_deriv_cont.neg.intervalIntegrable 0 b)
    change ∫ u in (0 : ℝ)..b, (-deriv f u) = 1
    rw [hFTC, hf_b, hf_zero_0]
    ring
  have hibp : ∀ j : ℕ,
      chiHat χ R j - chiHat χ R (j + 1) =
        ∫ u in Set.Ioi (0 : ℝ),
          gCutoff χ R u * (u ^ (j + 1) * Real.exp (-u) / ((j + 1).factorial : ℝ)) := by
    intro j
    let P : ℕ → ℝ → ℝ := fun k u => u ^ k * Real.exp (-u) / (k.factorial : ℝ)
    have hP_cont : ∀ k, Continuous (P k) := fun k => by
      dsimp [P]; fun_prop
    have hP_deriv : ∀ u : ℝ, HasDerivAt (P (j + 1)) (P j u - P (j + 1) u) u := by
      intro u
      have h1 : HasDerivAt (fun t : ℝ => t ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * u ^ j) u := by
        simpa using hasDerivAt_pow (j + 1) u
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      have h3 := (h1.mul h2).div_const (((j + 1).factorial : ℝ))
      convert h3 using 1
      dsimp [P]
      have hfac : (((j + 1).factorial : ℝ)) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [hfac]
      field_simp [hfac_ne, hj1_ne]
      ring
    have hc1 : chiHat χ R j = ∫ u in (0 : ℝ)..b, f u * P j u :=
      hIoi_eq_interval (fun u => f u * P j u) (hf_diff.continuous.mul (hP_cont j))
        (fun u hu => by rw [hf_zero_above u (le_of_lt hu), zero_mul])
    have hc2 : chiHat χ R (j + 1) = ∫ u in (0 : ℝ)..b, f u * P (j + 1) u :=
      hIoi_eq_interval (fun u => f u * P (j + 1) u) (hf_diff.continuous.mul (hP_cont (j + 1)))
        (fun u hu => by rw [hf_zero_above u (le_of_lt hu), zero_mul])
    have hrhs : (∫ u in Set.Ioi (0 : ℝ), gCutoff χ R u * P (j + 1) u) =
        ∫ u in (0 : ℝ)..b, (-deriv f u) * P (j + 1) u :=
      hIoi_eq_interval (fun u => gCutoff χ R u * P (j + 1) u)
        (hf_deriv_cont.neg.mul (hP_cont (j + 1)))
        (fun u hu => by rw [hg_supp u (Or.inr hu), zero_mul])
    change chiHat χ R j - chiHat χ R (j + 1) = ∫ u in Set.Ioi (0 : ℝ), gCutoff χ R u * P (j + 1) u
    rw [hc1, hc2, hrhs]
    have hint1 : IntervalIntegrable (fun u => f u * P j u) volume 0 b :=
      (hf_diff.continuous.mul (hP_cont j)).intervalIntegrable 0 b
    have hint2 : IntervalIntegrable (fun u => f u * P (j + 1) u) volume 0 b :=
      (hf_diff.continuous.mul (hP_cont (j + 1))).intervalIntegrable 0 b
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hsub_eq : (fun u => f u * P j u - f u * P (j + 1) u) =
        (fun u => f u * (P j u - P (j + 1) u)) := by
      ext u; ring
    rw [hsub_eq]
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := f) (v := P (j + 1)) (u' := deriv f) (v' := fun u => P j u - P (j + 1) u)
      (fun u _ => (hf_diff u).hasDerivAt)
      (fun u _ => hP_deriv u)
      (hf_deriv_cont.intervalIntegrable 0 b)
      (((hP_cont j).sub (hP_cont (j + 1))).intervalIntegrable 0 b)]
    have hP0 : P (j + 1) 0 = 0 := by simp [P]
    rw [hf_b, hP0, zero_mul, mul_zero, sub_self, zero_sub]
    rw [← intervalIntegral.integral_neg]
    congr 1; ext u; ring
  exact ⟨hg_nonneg, hg_supp, hint_g, hibp⟩

/-! ## Part 2: Azimuthal Average of Coherent-State Projectors -/

private lemma azimuthal_coherent_average (u : ℝ) (m n : ℕ) (hu : 0 ≤ u) :
    (1 / (2 * Real.pi : ℂ)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        coherentCoeff ((Real.sqrt (2 * u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) m *
          starRingEnd ℂ
            (coherentCoeff ((Real.sqrt (2 * u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) n)) =
      if m = n then ((u ^ m * Real.exp (-u) / (m.factorial : ℝ)) : ℂ) else 0 := by
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < 2 * Real.pi))
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  have hcoeff_simp : ∀ (k : ℕ) (θ : ℝ),
      coherentCoeff ((Real.sqrt (2 * u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) k =
        (((Real.sqrt u) ^ k / Real.sqrt (k.factorial : ℝ) * Real.exp (-u / 2) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
    intro k θ
    unfold coherentCoeff
    have hnsq : Complex.normSq ((Real.sqrt (2 * u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        2 * u := by
      rw [map_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by linarith)]
      have hexp1 : Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
        rw [Complex.normSq_eq_norm_sq, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
        norm_num
      rw [hexp1, mul_one]
    rw [hnsq]
    have hconj : starRingEnd ℂ ((Real.sqrt (2 * u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        (Real.sqrt (2 * u) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      ring_nf
    rw [hconj]
    have hratio : (Real.sqrt (2 * u) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) /
        (Real.sqrt 2 : ℂ) = (Real.sqrt u : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
      have hsq : Real.sqrt (2 * u) = Real.sqrt 2 * Real.sqrt u := Real.sqrt_mul (by norm_num) u
      rw [hsq, Complex.ofReal_mul]
      field_simp [hsqrt2_ne]
    rw [hratio, mul_pow, ← Complex.exp_nat_mul]
    have hexp_real : Complex.exp (-((2 * u : ℝ) / 4 : ℂ)) = ((Real.exp (-u / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hexp_real]
    push_cast
    have hexp_eq : Complex.exp ((k : ℂ) * -(Complex.I * (θ : ℂ))) =
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
      congr 1; ring
    rw [hexp_eq]
    ring
  set A : ℂ := ((((Real.sqrt u) ^ m / Real.sqrt (m.factorial : ℝ) * Real.exp (-u / 2)) *
    ((Real.sqrt u) ^ n / Real.sqrt (n.factorial : ℝ) * Real.exp (-u / 2)) : ℝ) : ℂ)
  have hint_eq : ∀ θ : ℝ,
      coherentCoeff ((Real.sqrt (2 * u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) m *
        starRingEnd ℂ
          (coherentCoeff ((Real.sqrt (2 * u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) n) =
      A * Complex.exp (Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [hcoeff_simp m θ, hcoeff_simp n θ]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj_exp : (starRingEnd ℂ) (-(Complex.I * (n : ℂ) * (θ : ℂ))) =
        Complex.I * (n : ℂ) * (θ : ℂ) := by
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj_exp]
    have hmul : A * Complex.exp (Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        A * (Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) *
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hmul]
    dsimp [A]
    push_cast
    ring
  simp_rw [hint_eq]
  rw [intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ↓reduceIte]
    have hcancel : (1 / (2 * Real.pi : ℂ)) * (A * ((2 * Real.pi : ℝ) : ℂ)) = A := by
      push_cast
      field_simp [hpi_ne]
    rw [hcancel]
    dsimp [A]
    have hreal :
        (Real.sqrt u ^ m / Real.sqrt (m.factorial : ℝ) * Real.exp (-u / 2)) *
          (Real.sqrt u ^ m / Real.sqrt (m.factorial : ℝ) * Real.exp (-u / 2)) =
        u ^ m * Real.exp (-u) / (m.factorial : ℝ) := by
      have h1 : (Real.sqrt u) ^ m * (Real.sqrt u) ^ m = u ^ m := by
        rw [← mul_pow, Real.mul_self_sqrt hu]
      have h2 : Real.sqrt (m.factorial : ℝ) * Real.sqrt (m.factorial : ℝ) = (m.factorial : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have h3 : Real.exp (-u / 2) * Real.exp (-u / 2) = Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (Real.sqrt u ^ m / Real.sqrt (m.factorial : ℝ) * Real.exp (-u / 2)) *
            (Real.sqrt u ^ m / Real.sqrt (m.factorial : ℝ) * Real.exp (-u / 2))
          = ((Real.sqrt u ^ m * Real.sqrt u ^ m) * (Real.exp (-u / 2) * Real.exp (-u / 2))) /
              (Real.sqrt (m.factorial : ℝ) * Real.sqrt (m.factorial : ℝ)) := by ring
        _ = u ^ m * Real.exp (-u) / (m.factorial : ℝ) := by rw [h1, h2, h3]
    rw [hreal]
    push_cast
    rfl
  · simp only [hmn, ↓reduceIte]
    set k : ℤ := (n : ℤ) - (m : ℤ)
    have hk_ne : k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn)
    have hc_ne : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk_ne)
    have hint0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) = 0 := by
      have hcont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
        fun_prop
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ)))
        (f' := fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        (fun θ _ => by
          have hd1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
          have hd2 := (hd1.cexp).div_const (Complex.I * (k : ℂ))
          simpa [mul_div_cancel_right₀ _ hc_ne] using hd2)
        (hcont.intervalIntegrable 0 (2 * Real.pi))
      rw [hFTC]
      have h2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [this]
        exact Complex.exp_int_mul_two_pi_mul_I k
      rw [h2pi]
      simp
    rw [hint0, mul_zero, mul_zero]

/-! ## Part 3: Radial Weight Integral Bound `≤ 12 / R^{3/2}` -/

private lemma infDist_Icc_ge_sub_left {a b r : ℝ} (hab : a ≤ b) (hr : r ≤ a) :
    a - r ≤ Metric.infDist r (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_refl a, hab⟩
  rw [Metric.le_infDist hne]
  intro y hy
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1])]
  linarith [hy.1]

private lemma infDist_Icc_ge_sub_right {a b r : ℝ} (hab : a ≤ b) (hr : b ≤ r) :
    r - b ≤ Metric.infDist r (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_refl a, hab⟩
  rw [Metric.le_infDist hne]
  intro y hy
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.2])]
  linarith [hy.2]

private lemma radial_weight_integral_bound (R : ℝ) (q : ℕ) (hR : 4 ≤ R) :
    ∫ r in (0 : ℝ)..(Real.sqrt (2 * (q : ℝ))),
      (1 / (1 + r ^ 2 / 2)) *
        (R⁻¹ * (1 + Metric.infDist r
          (Set.Icc R (Real.sqrt (R ^ 2 + 2 * R ^ (3 / 2 : ℝ))))) ^ (-6 : ℝ)) * r ≤
      12 / R ^ (3 / 2 : ℝ) := by
  have hR_pos : 0 < R := by linarith
  have hR32_pos : 0 < R ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
  have hR12_pos : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
  set b : ℝ := Real.sqrt (R ^ 2 + 2 * R ^ (3 / 2 : ℝ))
  set J : Set ℝ := Set.Icc R b
  have hRb : R ≤ b := by
    rw [Real.le_sqrt (le_of_lt hR_pos) (by positivity)]
    linarith
  have hb_le : b ≤ R + R ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hmul : R * R ^ (1 / 2 : ℝ) = R ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR_pos]
      norm_num
    have hsq : (R ^ (1 / 2 : ℝ)) ^ 2 = R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hR_pos)]
      norm_num
    nlinarith [hmul, hsq, hR_pos]
  set g : ℝ → ℝ := fun r =>
    (1 / (1 + r ^ 2 / 2)) * (R⁻¹ * (1 + Metric.infDist r J) ^ (-6 : ℝ)) * r
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun r : ℝ => 1 / (1 + r ^ 2 / 2)) :=
      continuous_const.div (continuous_const.add ((continuous_pow 2).div_const 2))
        (fun r => by positivity)
    have h2 : Continuous (fun r : ℝ => (1 + Metric.infDist r J) ^ (-6 : ℝ)) :=
      (continuous_const.add (Metric.continuous_infDist_pt J)).rpow_const (fun r => by
        left
        change 1 + Metric.infDist r J ≠ 0
        linarith [Metric.infDist_nonneg (x := r) (s := J)])
    exact (h1.mul (continuous_const.mul h2)).mul continuous_id
  have hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := by
    intro r hr
    dsimp [g]
    have h1 : 0 ≤ 1 / (1 + r ^ 2 / 2) := by positivity
    have h2 : 0 ≤ (1 + Metric.infDist r J) ^ (-6 : ℝ) :=
      Real.rpow_nonneg (by linarith [Metric.infDist_nonneg (x := r) (s := J)]) _
    positivity
  -- Bound on (b, ∞)
  have hdom_tail : IntegrableOn (fun r : ℝ => (4 / R ^ 2) * (1 + (r - b)) ^ (-6 : ℝ))
      (Set.Ioi b) volume ∧
      (∫ r in Set.Ioi b, (4 / R ^ 2) * (1 + (r - b)) ^ (-6 : ℝ)) = (4 / R ^ 2) * (1 / 5) := by
    have h6 := integral_Ioi_one_add_sub_rpow_neg b 6 (by norm_num)
    refine ⟨h6.1.const_mul _, ?_⟩
    rw [integral_const_mul, h6.2]
    norm_num
  have hg_le_tail : ∀ r ∈ Set.Ioi b, g r ≤ (4 / R ^ 2) * (1 + (r - b)) ^ (-6 : ℝ) := by
    intro r hr
    have hrb : b < r := Set.mem_Ioi.mp hr
    have hr_pos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le hR_pos hRb) (le_of_lt hrb)
    have hfrac : (1 / (1 + r ^ 2 / 2)) * r ≤ 4 / R := by
      have h1 : (1 / (1 + r ^ 2 / 2)) * r ≤ 2 / r := by
        rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hr_pos]
        nlinarith
      have h2 : 2 / r ≤ 4 / R := by
        rw [div_le_div_iff₀ hr_pos hR_pos]
        linarith
      exact le_trans h1 h2
    have hinf : r - b ≤ Metric.infDist r J := infDist_Icc_ge_sub_right hRb (le_of_lt hrb)
    have hrpow : (1 + Metric.infDist r J) ^ (-6 : ℝ) ≤ (1 + (r - b)) ^ (-6 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    dsimp [g]
    calc
      (1 / (1 + r ^ 2 / 2)) * (R⁻¹ * (1 + Metric.infDist r J) ^ (-6 : ℝ)) * r
        = ((1 / (1 + r ^ 2 / 2)) * r) * R⁻¹ * (1 + Metric.infDist r J) ^ (-6 : ℝ) := by ring
      _ ≤ (4 / R) * R⁻¹ * (1 + (r - b)) ^ (-6 : ℝ) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hfrac (by positivity)
          · exact hrpow
          · exact Real.rpow_nonneg (by linarith [Metric.infDist_nonneg (x := r) (s := J)]) _
          · positivity
      _ = (4 / R ^ 2) * (1 + (r - b)) ^ (-6 : ℝ) := by field_simp [ne_of_gt hR_pos]
  have hg_int_tail : IntegrableOn g (Set.Ioi b) volume := by
    apply hdom_tail.1.mono' hg_cont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le hR_pos hRb) (le_of_lt hr)
    rw [Real.norm_of_nonneg (hg_nonneg r (le_of_lt hr_pos))]
    exact hg_le_tail r hr
  have hI4 : (∫ r in Set.Ioi b, g r) ≤ (4 / R ^ 2) * (1 / 5) := by
    rw [← hdom_tail.2]
    exact setIntegral_mono_on hg_int_tail hdom_tail.1 measurableSet_Ioi hg_le_tail
  -- Bound on [0, R/2]
  have hI1 : (∫ r in (0 : ℝ)..(R / 2), g r) ≤ 32 / R ^ 6 := by
    have hpt : ∀ r ∈ Set.Icc (0 : ℝ) (R / 2), g r ≤ 64 / R ^ 7 := by
      intro r hr
      have hrhi : r ≤ R / 2 := hr.2
      have hfrac : (1 / (1 + r ^ 2 / 2)) * r ≤ 1 := by
        rw [one_div, inv_mul_eq_div, div_le_one (by positivity)]
        nlinarith [sq_nonneg (r - 1)]
      have hinf : R / 2 ≤ Metric.infDist r J := by
        have := infDist_Icc_ge_sub_left hRb (by linarith : r ≤ R)
        linarith
      have hrpow : (1 + Metric.infDist r J) ^ (-6 : ℝ) ≤ (R / 2) ^ (-6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have hrpow_val : (R / 2) ^ (-6 : ℝ) = 64 / R ^ 6 := by
        have h1 : (-6 : ℝ) = ((-6 : ℤ) : ℝ) := by norm_num
        rw [h1, Real.rpow_intCast, zpow_neg, inv_eq_one_div]
        norm_cast
        field_simp [ne_of_gt hR_pos]
        norm_num
      dsimp [g]
      calc
        (1 / (1 + r ^ 2 / 2)) * (R⁻¹ * (1 + Metric.infDist r J) ^ (-6 : ℝ)) * r
          = ((1 / (1 + r ^ 2 / 2)) * r) * R⁻¹ * (1 + Metric.infDist r J) ^ (-6 : ℝ) := by ring
        _ ≤ 1 * R⁻¹ * (64 / R ^ 6) := by
            rw [← hrpow_val]
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hfrac (by positivity)
            · exact hrpow
            · exact Real.rpow_nonneg (by linarith [Metric.infDist_nonneg (x := r) (s := J)]) _
            · positivity
        _ = 64 / R ^ 7 := by field_simp [ne_of_gt hR_pos]
    calc
      (∫ r in (0 : ℝ)..(R / 2), g r) ≤ ∫ _ in (0 : ℝ)..(R / 2), (64 / R ^ 7) :=
        intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
          intervalIntegrable_const hpt
      _ = 32 / R ^ 6 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [ne_of_gt hR_pos]
        ring
  -- Bound on [R/2, R]
  have hI2 : (∫ r in (R / 2)..R, g r) ≤ (4 / R ^ 2) * (1 / 5) := by
    have hpt : ∀ r ∈ Set.Icc (R / 2) R, g r ≤ (4 / R ^ 2) * (1 + (R - r)) ^ (-6 : ℝ) := by
      intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hfrac : (1 / (1 + r ^ 2 / 2)) * r ≤ 4 / R := by
        have h1 : (1 / (1 + r ^ 2 / 2)) * r ≤ 2 / r := by
          rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hr_pos]
          nlinarith
        have h2 : 2 / r ≤ 4 / R := by
          rw [div_le_div_iff₀ hr_pos hR_pos]
          linarith [hr.1]
        exact le_trans h1 h2
      have hinf : R - r ≤ Metric.infDist r J := infDist_Icc_ge_sub_left hRb hr.2
      have hrpow : (1 + Metric.infDist r J) ^ (-6 : ℝ) ≤ (1 + (R - r)) ^ (-6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hr.2]) (by linarith) (by norm_num)
      dsimp [g]
      calc
        (1 / (1 + r ^ 2 / 2)) * (R⁻¹ * (1 + Metric.infDist r J) ^ (-6 : ℝ)) * r
          = ((1 / (1 + r ^ 2 / 2)) * r) * R⁻¹ * (1 + Metric.infDist r J) ^ (-6 : ℝ) := by ring
        _ ≤ (4 / R) * R⁻¹ * (1 + (R - r)) ^ (-6 : ℝ) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hfrac (by positivity)
            · exact hrpow
            · exact Real.rpow_nonneg (by linarith [Metric.infDist_nonneg (x := r) (s := J)]) _
            · positivity
        _ = (4 / R ^ 2) * (1 + (R - r)) ^ (-6 : ℝ) := by field_simp [ne_of_gt hR_pos]
    have hcont_rhs : ContinuousOn (fun r : ℝ => (4 / R ^ 2) * (1 + (R - r)) ^ (-6 : ℝ))
        (Set.uIcc (R / 2) R) := by
      rw [Set.uIcc_of_le (by linarith)]
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.rpow_const
      · exact continuousOn_const.add (continuousOn_const.sub continuousOn_id)
      · intro r hr; left; linarith [hr.2]
    have hFTC : (∫ r in (R / 2)..R, (1 + (R - r)) ^ (-6 : ℝ)) =
        (1 / 5 : ℝ) - (1 + R / 2) ^ (-5 : ℝ) / 5 := by
      have hderiv : ∀ r ∈ Set.uIcc (R / 2) R,
          HasDerivAt (fun x : ℝ => (1 + (R - x)) ^ (-5 : ℝ) / 5) ((1 + (R - r)) ^ (-6 : ℝ)) r := by
        intro r hr
        rw [Set.uIcc_of_le (by linarith)] at hr
        have hpos : 0 < 1 + (R - r) := by linarith [hr.2]
        have hd0 : HasDerivAt (fun x : ℝ => R - x) (-1) r := (hasDerivAt_id r).const_sub R
        have hd1 : HasDerivAt (fun x : ℝ => 1 + (R - x)) (-1) r := hd0.const_add 1
        have hd2 := (hd1.rpow_const (p := (-5 : ℝ)) (Or.inl (ne_of_gt hpos))).div_const 5
        convert hd2 using 1
        have hexp : (-5 : ℝ) - 1 = -6 := by norm_num
        rw [hexp]; ring
      have hcont' : ContinuousOn (fun r : ℝ => (1 + (R - r)) ^ (-6 : ℝ)) (Set.uIcc (R / 2) R) := by
        rw [Set.uIcc_of_le (by linarith)]
        apply ContinuousOn.rpow_const
        · exact continuousOn_const.add (continuousOn_const.sub continuousOn_id)
        · intro r hr; left; linarith [hr.2]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont'.intervalIntegrable]
      have hsub : R - R / 2 = R / 2 := by ring
      rw [sub_self, add_zero, Real.one_rpow, hsub]
    calc
      (∫ r in (R / 2)..R, g r)
        ≤ ∫ r in (R / 2)..R, (4 / R ^ 2) * (1 + (R - r)) ^ (-6 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
            hcont_rhs.intervalIntegrable hpt
      _ = (4 / R ^ 2) * ((1 / 5 : ℝ) - (1 + R / 2) ^ (-5 : ℝ) / 5) := by
          rw [intervalIntegral.integral_const_mul, hFTC]
      _ ≤ (4 / R ^ 2) * (1 / 5) := by
          have hnn : 0 ≤ (1 + R / 2) ^ (-5 : ℝ) / 5 := by positivity
          have h4pos : 0 ≤ 4 / R ^ 2 := by positivity
          nlinarith
  -- Bound on [R, b]
  have hI3 : (∫ r in R..b, g r) ≤ 4 / R ^ (3 / 2 : ℝ) := by
    have hpt : ∀ r ∈ Set.Icc R b, g r ≤ 4 / R ^ 2 := by
      intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hfrac : (1 / (1 + r ^ 2 / 2)) * r ≤ 4 / R := by
        have h1 : (1 / (1 + r ^ 2 / 2)) * r ≤ 2 / r := by
          rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hr_pos]
          nlinarith
        have h2 : 2 / r ≤ 4 / R := by
          rw [div_le_div_iff₀ hr_pos hR_pos]
          linarith [hr.1]
        exact le_trans h1 h2
      have hrpow : (1 + Metric.infDist r J) ^ (-6 : ℝ) ≤ 1 := by
        calc
          (1 + Metric.infDist r J) ^ (-6 : ℝ) ≤ (1 : ℝ) ^ (-6 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one
              (by linarith [Metric.infDist_nonneg (x := r) (s := J)]) (by norm_num)
          _ = 1 := Real.one_rpow _
      dsimp [g]
      calc
        (1 / (1 + r ^ 2 / 2)) * (R⁻¹ * (1 + Metric.infDist r J) ^ (-6 : ℝ)) * r
          = ((1 / (1 + r ^ 2 / 2)) * r) * R⁻¹ * (1 + Metric.infDist r J) ^ (-6 : ℝ) := by ring
        _ ≤ (4 / R) * R⁻¹ * 1 := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hfrac (by positivity)
            · exact hrpow
            · exact Real.rpow_nonneg (by linarith [Metric.infDist_nonneg (x := r) (s := J)]) _
            · positivity
        _ = 4 / R ^ 2 := by field_simp [ne_of_gt hR_pos]
    calc
      (∫ r in R..b, g r) ≤ ∫ _ in R..b, (4 / R ^ 2) :=
        intervalIntegral.integral_mono_on hRb (hg_cont.intervalIntegrable _ _)
          intervalIntegrable_const hpt
      _ = (b - R) * (4 / R ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ R ^ (1 / 2 : ℝ) * (4 / R ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [hb_le]) (by positivity)
      _ = 4 / R ^ (3 / 2 : ℝ) := by
          have hcomb : R ^ (1 / 2 : ℝ) * R ^ (3 / 2 : ℝ) = R ^ 2 := by
            rw [← Real.rpow_add hR_pos]
            norm_num
          field_simp [ne_of_gt hR_pos, ne_of_gt hR32_pos]
          linarith
  -- Combine all four pieces over Set.Ioi 0
  have hg_int_Ioc : IntegrableOn g (Set.Ioc 0 b) volume :=
    (hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hIoi_union : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases hxb : x ≤ b; exact Or.inl ⟨hx, hxb⟩; exact Or.inr (lt_of_not_ge hxb)
    · rintro (⟨hx, _⟩ | hx); exact hx; exact lt_trans (lt_of_lt_of_le hR_pos hRb) hx
  have hg_int_Ioi : IntegrableOn g (Set.Ioi 0) volume := by
    rw [hIoi_union]
    exact hg_int_Ioc.union hg_int_tail
  have hIoc_total : (∫ r in (0 : ℝ)..b, g r) =
      (∫ r in (0 : ℝ)..(R / 2), g r) + (∫ r in (R / 2)..R, g r) + (∫ r in R..b, g r) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  have hIoi_split : (∫ r in Set.Ioi (0 : ℝ), g r) =
      (∫ r in (0 : ℝ)..b, g r) + (∫ r in Set.Ioi b, g r) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) b) (Set.Ioi b) :=
      Set.disjoint_left.mpr (fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2)
    rw [hIoi_union,
      setIntegral_union hdisj measurableSet_Ioi hg_int_Ioc hg_int_tail,
      ← intervalIntegral.integral_of_le (le_of_lt (lt_of_lt_of_le hR_pos hRb))]
  have hq_le_Ioi : (∫ r in (0 : ℝ)..(Real.sqrt (2 * (q : ℝ))), g r) ≤
      ∫ r in Set.Ioi (0 : ℝ), g r := by
    rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg _)]
    exact setIntegral_mono_set hg_int_Ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => hg_nonneg r (le_of_lt hr)))
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
  -- Elementary arithmetic to close ≤ 12 / R^(3/2)
  have hR12_ge2 : (2 : ℝ) ≤ R ^ (1 / 2 : ℝ) := by
    have h2 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc
      (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h2
      _ ≤ R ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hR (by norm_num)
  have hR32_le_R2 : R ^ (3 / 2 : ℝ) ≤ R ^ 2 := by
    have h1 : R ^ (3 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R ^ 2 := by
      rw [← Real.rpow_add hR_pos]; norm_num
    nlinarith [hR12_ge2, hR32_pos]
  have h32_bound : 32 / R ^ 6 ≤ 1 / R ^ (3 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hR32_pos]
    have hR2 : (16 : ℝ) ≤ R ^ 2 := by nlinarith
    have hR4 : (256 : ℝ) ≤ R ^ 4 := by nlinarith
    have hR6 : R ^ 6 = R ^ 2 * R ^ 4 := by ring
    nlinarith [hR32_le_R2, hR4, hR6, hR32_pos]
  have h45_bound : (4 / R ^ 2) * (1 / 5) ≤ 1 / R ^ (3 / 2 : ℝ) := by
    have h1 : (4 / R ^ 2) * (1 / 5) ≤ 1 / R ^ 2 := by
      have hrew : (4 / R ^ 2) * (1 / 5) = (4 / 5 : ℝ) * (1 / R ^ 2) := by ring
      have hnn : 0 ≤ 1 / R ^ 2 := by positivity
      linarith
    have h2 : 1 / R ^ 2 ≤ 1 / R ^ (3 / 2 : ℝ) :=
      one_div_le_one_div_of_le hR32_pos hR32_le_R2
    exact le_trans h1 h2
  have hsum7 : 1 / R ^ (3 / 2 : ℝ) + 1 / R ^ (3 / 2 : ℝ) + 4 / R ^ (3 / 2 : ℝ) +
      1 / R ^ (3 / 2 : ℝ) ≤ 12 / R ^ (3 / 2 : ℝ) := by
    have h1 : 1 / R ^ (3 / 2 : ℝ) + 1 / R ^ (3 / 2 : ℝ) + 4 / R ^ (3 / 2 : ℝ) +
        1 / R ^ (3 / 2 : ℝ) = 7 * (1 / R ^ (3 / 2 : ℝ)) := by ring
    have h2 : 12 / R ^ (3 / 2 : ℝ) = 12 * (1 / R ^ (3 / 2 : ℝ)) := by ring
    have hnn : 0 ≤ 1 / R ^ (3 / 2 : ℝ) := by positivity
    linarith
  calc
    (∫ r in (0 : ℝ)..(Real.sqrt (2 * (q : ℝ))), g r)
      ≤ ∫ r in Set.Ioi (0 : ℝ), g r := hq_le_Ioi
    _ = (∫ r in (0 : ℝ)..(R / 2), g r) + (∫ r in (R / 2)..R, g r) +
        (∫ r in R..b, g r) + (∫ r in Set.Ioi b, g r) := by rw [hIoi_split, hIoc_total]
    _ ≤ 32 / R ^ 6 + (4 / R ^ 2) * (1 / 5) + 4 / R ^ (3 / 2 : ℝ) + (4 / R ^ 2) * (1 / 5) := by
        linarith [hI1, hI2, hI3, hI4]
    _ ≤ 1 / R ^ (3 / 2 : ℝ) + 1 / R ^ (3 / 2 : ℝ) + 4 / R ^ (3 / 2 : ℝ) + 1 / R ^ (3 / 2 : ℝ) := by
        linarith [h32_bound, h45_bound]
    _ ≤ 12 / R ^ (3 / 2 : ℝ) := hsum7

/-! ## Part 4: Polar Integral Bound `≤ 8π / (11 R)` -/

private lemma polar_integral_bound (R : ℝ) (hR : 2 ≤ R) :
    ∫ r in Set.Ioi (R / 2), (2 * Real.pi * r) / (r ^ 2 * (1 + |r - R|) ^ 12) ≤
      8 * Real.pi / (11 * R) := by
  have hR_pos : 0 < R := by linarith
  have h12 := integral_Ioi_one_add_sub_rpow_neg 0 12 (by norm_num)
  have hpow_eq : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ (-12 : ℝ) = ((1 + t) ^ 12)⁻¹ := by
    intro t ht
    have h1 : (-12 : ℝ) = ((-12 : ℤ) : ℝ) := by norm_num
    rw [h1, Real.rpow_intCast, zpow_neg]
    norm_cast
  have hIoi_abs : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ 12)⁻¹) (Set.Ioi 0) volume ∧
      (∫ t in Set.Ioi (0 : ℝ), ((1 + |t|) ^ 12)⁻¹) = 1 / 11 := by
    have heq : Set.EqOn (fun t : ℝ => ((1 + |t|) ^ 12)⁻¹) (fun t : ℝ => (1 + (t - 0)) ^ (-12 : ℝ))
        (Set.Ioi 0) := by
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      dsimp only
      rw [sub_zero, abs_of_nonneg ht0, hpow_eq t ht0]
    refine ⟨h12.1.congr_fun heq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, h12.2]
    norm_num
  have hIic_abs : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ 12)⁻¹) (Set.Iic 0) volume ∧
      (∫ t in Set.Iic (0 : ℝ), ((1 + |t|) ^ 12)⁻¹) = 1 / 11 := by
    let f : ℝ → ℝ := fun t => ((1 + |t|) ^ 12)⁻¹
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp [Set.mem_Iio]
    have hcomp_eq : (f ∘ fun x : ℝ => -x) = f := by
      ext x; simp [f, abs_neg]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb : MeasurableEmbedding (fun x : ℝ => -x) :=
      (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hint_Iio : IntegrableOn f (Set.Iio 0) volume := by
      have h1 := (hmp.integrableOn_comp_preimage hemb (s := Set.Ioi (0 : ℝ)) (f := f)).mpr hIoi_abs.1
      rwa [hpre, hcomp_eq] at h1
    have hint_Iic : IntegrableOn f (Set.Iic 0) volume :=
      hint_Iio.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm
    have heq_Iic : (∫ t in Set.Iic (0 : ℝ), f t) = 1 / 11 := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← hpre]
      have h1 := hmp.setIntegral_preimage_emb hemb f (Set.Ioi (0 : ℝ))
      simpa [f, abs_neg, hIoi_abs.2] using h1
    exact ⟨hint_Iic, heq_Iic⟩
  have hfull_abs : Integrable (fun t : ℝ => ((1 + |t|) ^ 12)⁻¹) volume ∧
      (∫ t : ℝ, ((1 + |t|) ^ 12)⁻¹) = 2 / 11 := by
    have hunion : (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = Set.univ := Set.Iic_union_Ioi
    have hint_u : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ 12)⁻¹) Set.univ volume := by
      rw [← hunion]
      exact hIic_abs.1.union hIoi_abs.1
    refine ⟨integrableOn_univ.mp hint_u, ?_⟩
    rw [← MeasureTheory.setIntegral_univ, ← hunion,
      setIntegral_union (Set.Iic_disjoint_Ioi (le_refl (0 : ℝ))) measurableSet_Ioi
        hIic_abs.1 hIoi_abs.1,
      hIic_abs.2, hIoi_abs.2]
    norm_num
  have hshift_int : Integrable (fun r : ℝ => ((1 + |r - R|) ^ 12)⁻¹) volume :=
    hfull_abs.1.comp_sub_right R
  have hshift_eq : (∫ r : ℝ, ((1 + |r - R|) ^ 12)⁻¹) = 2 / 11 := by
    rw [MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => ((1 + |t|) ^ 12)⁻¹) R, hfull_abs.2]
  have hdom_int : IntegrableOn (fun r : ℝ => (4 * Real.pi / R) * ((1 + |r - R|) ^ 12)⁻¹)
      (Set.Ioi (R / 2)) volume :=
    (hshift_int.const_mul (4 * Real.pi / R)).integrableOn
  have hpt : ∀ r ∈ Set.Ioi (R / 2),
      (2 * Real.pi * r) / (r ^ 2 * (1 + |r - R|) ^ 12) ≤
        (4 * Real.pi / R) * ((1 + |r - R|) ^ 12)⁻¹ := by
    intro r hr
    have hr_gt : R / 2 < r := Set.mem_Ioi.mp hr
    have hr_pos : 0 < r := by linarith
    have hpow_pos : 0 < (1 + |r - R|) ^ 12 := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos (pow_pos hr_pos 2) hpow_pos) hpow_pos]
    have h1 : 2 * Real.pi * r ≤ (4 * Real.pi / R) * r ^ 2 := by
      have : 2 * Real.pi ≤ (4 * Real.pi / R) * r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR_pos]
        nlinarith [Real.pi_pos]
      nlinarith
    nlinarith [hpow_pos]
  have hf_cont : ContinuousOn (fun r : ℝ => (2 * Real.pi * r) / (r ^ 2 * (1 + |r - R|) ^ 12))
      (Set.Ioi (R / 2)) := by
    apply ContinuousOn.div
    · exact continuousOn_const.mul continuousOn_id
    · exact (continuousOn_pow 2).mul
        (((continuousOn_const.add (continuousOn_id.sub continuousOn_const).abs)).pow 12)
    · intro r hr
      have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
      positivity
  have hf_int : IntegrableOn (fun r : ℝ => (2 * Real.pi * r) / (r ^ 2 * (1 + |r - R|) ^ 12))
      (Set.Ioi (R / 2)) volume := by
    apply hdom_int.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt r hr
  calc
    (∫ r in Set.Ioi (R / 2), (2 * Real.pi * r) / (r ^ 2 * (1 + |r - R|) ^ 12))
      ≤ ∫ r in Set.Ioi (R / 2), (4 * Real.pi / R) * ((1 + |r - R|) ^ 12)⁻¹ :=
        setIntegral_mono_on hf_int hdom_int measurableSet_Ioi hpt
    _ = (4 * Real.pi / R) * (∫ r in Set.Ioi (R / 2), ((1 + |r - R|) ^ 12)⁻¹) :=
        integral_const_mul _ _
    _ ≤ (4 * Real.pi / R) * (∫ r : ℝ, ((1 + |r - R|) ^ 12)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hle := setIntegral_mono_set (f := fun r : ℝ => ((1 + |r - R|) ^ 12)⁻¹)
          hshift_int.integrableOn
          (Filter.Eventually.of_forall (fun r => by positivity))
          (Filter.Eventually.of_forall (Set.subset_univ (Set.Ioi (R / 2))))
        rwa [MeasureTheory.setIntegral_univ] at hle
    _ = 8 * Real.pi / (11 * R) := by
        rw [hshift_eq]
        ring

/-! ## Headline Theorem -/

/-- Integrals for Propositions 5.4 and 5.5: for a smooth decreasing cutoff and `R ≥ 4` the density `g_R` is nonnegative,
supported in the annulus, of integral one, and gives the differences `χ̂_R(j) - χ̂_R(j + 1)`. The average of the coherent
projections over the angle, the radial bound `12 / R^{3/2}` for `R ≥ 4`, and the polar bound `8π / (11 R)` for `R ≥ 2`. -/
theorem sec5_gamma_cutoff_and_charge_integrals :
    (∀ (χ : ℝ → ℝ) (R : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) χ →
      Antitone χ →
      (∀ s : ℝ, s ≤ 0 → χ s = 1) →
      (∀ s : ℝ, 1 ≤ s → χ s = 0) →
      4 ≤ R →
      (∀ u : ℝ, 0 ≤ gCutoff χ R u) ∧
      (∀ u : ℝ, u < R ^ 2 / 2 ∨ R ^ 2 / 2 + R ^ (3 / 2 : ℝ) < u → gCutoff χ R u = 0) ∧
      (∫ u in Set.Ioi (0 : ℝ), gCutoff χ R u) = 1 ∧
      (∀ j : ℕ,
        chiHat χ R j - chiHat χ R (j + 1) =
          ∫ u in Set.Ioi (0 : ℝ),
            gCutoff χ R u * (u ^ (j + 1) * Real.exp (-u) / ((j + 1).factorial : ℝ)))) ∧
    (∀ (u : ℝ) (m n : ℕ), 0 ≤ u →
      (1 / (2 * Real.pi : ℂ)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          coherentCoeff ((Real.sqrt (2 * u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) m *
            starRingEnd ℂ
              (coherentCoeff ((Real.sqrt (2 * u) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) n)) =
        if m = n then ((u ^ m * Real.exp (-u) / (m.factorial : ℝ)) : ℂ) else 0) ∧
    (∀ (R : ℝ) (q : ℕ), 4 ≤ R →
      ∫ r in (0 : ℝ)..(Real.sqrt (2 * (q : ℝ))),
        (1 / (1 + r ^ 2 / 2)) *
          (R⁻¹ * (1 + Metric.infDist r
            (Set.Icc R (Real.sqrt (R ^ 2 + 2 * R ^ (3 / 2 : ℝ))))) ^ (-6 : ℝ)) * r ≤
        12 / R ^ (3 / 2 : ℝ)) ∧
    (∀ R : ℝ, 2 ≤ R →
      ∫ r in Set.Ioi (R / 2), (2 * Real.pi * r) / (r ^ 2 * (1 + |r - R|) ^ 12) ≤
        8 * Real.pi / (11 * R)) :=
  ⟨gCutoff_properties, azimuthal_coherent_average, radial_weight_integral_bound,
    polar_integral_bound⟩

end LaughlinFQHE
