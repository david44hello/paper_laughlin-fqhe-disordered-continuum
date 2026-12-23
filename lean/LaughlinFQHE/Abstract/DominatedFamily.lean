/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.Dominated

/-!
# Families of densities under the roof of a pair model

A density `∑_X c_X(s, z) M_X` on the monomials of a pair model `P₀`, with coefficients that are dominated by
the largest coefficients that `P₀` allows and Lipschitz in the parameter `s`, is a `TimeSystem` over the roof
of `P₀`. If the coefficients of a sequence converge point by point, the systems converge.
-/

@[expose] public section

namespace LaughlinFQHE.Abstract

open scoped BigOperators Topology ComplexConjugate
open Filter MeasureTheory

variable {𝔅 : Type*} [CStarAlgebra 𝔅] {ι : Type*} [DecidableEq ι]

/-- Pointwise convergence to zero of functions with a common Lipschitz constant is uniform on `[-1, 1]`. -/
lemma exists_uniform_bound {a : ℕ → ℝ → ℝ} {L b : ℝ} (hL : 0 ≤ L) (h0 : ∀ q s, 0 ≤ a q s)
    (hb : ∀ q s, a q s ≤ b) (hlip : ∀ q s s', a q s ≤ a q s' + L * |s - s'|)
    (h : ∀ s, Tendsto (fun q => a q s) atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ, (∀ q, 0 ≤ e q) ∧ (∀ q, e q ≤ b) ∧ (∀ q s, |s| ≤ 1 → a q s ≤ e q) ∧
      Tendsto e atTop (𝓝 0) := by
  have hbdd : ∀ q, BddAbove (Set.range fun s : Set.Icc (-1 : ℝ) 1 => a q s) := fun q =>
    ⟨b, Set.forall_mem_range.mpr fun s => hb q s⟩
  haveI : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  refine ⟨fun q => ⨆ s : Set.Icc (-1 : ℝ) 1, a q s, fun q => Real.iSup_nonneg fun s => h0 q s,
    fun q => ciSup_le fun s => hb q s, fun q s hs => le_ciSup (hbdd q) ⟨s, abs_le.mp hs⟩, ?_⟩
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  have hδ : 0 < ε / (4 * (L + 1)) := by positivity
  obtain ⟨t, _, ht⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).finite_cover_balls hδ
  obtain ⟨htf, htc⟩ := ht
  have h1 : ∀ᶠ q in atTop, ∀ s' ∈ t, a q s' < ε / 4 :=
    (Set.Finite.eventually_all htf).mpr fun s' _ => (h s').eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  refine ⟨N, fun q hq => ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg
    (Real.iSup_nonneg fun s : Set.Icc (-1 : ℝ) 1 => h0 q s)]
  refine (ciSup_le fun s : Set.Icc (-1 : ℝ) 1 => ?_ : _ ≤ ε / 2).trans_lt (by linarith)
  obtain ⟨s', hs', hd⟩ := Set.mem_iUnion₂.mp (htc s.2)
  rw [Metric.mem_ball, Real.dist_eq] at hd
  have h2 := hN q hq.le s' hs'
  have h3 := hlip q s s'
  have h4 : L * |(s : ℝ) - s'| ≤ ε / 4 := by
    calc L * |(s : ℝ) - s'| ≤ (L + 1) * (ε / (4 * (L + 1))) :=
          mul_le_mul (by linarith) hd.le (abs_nonneg _) (by linarith)
      _ = ε / 4 := by field_simp
  linarith

namespace PairModel

/-- Coefficients on the monomials of `P₀` for a parameter `s`, dominated by the largest coefficients that `P₀`
allows, Lipschitz in `s`, with a self-adjoint density. -/
structure DomFamily (P₀ : PairModel ι 𝔅) where
  c : ℝ → ℂ → Index ι → ℂ
  measurable_c : ∀ s X, Measurable fun z => c s z X
  norm_le : ∀ s z X, ‖c s z X‖ ≤ ‖P₀.dominating.coeff z X‖
  lip : ∀ s s' z X, ‖c s z X - c s' z X‖ ≤ |s - s'| * ‖P₀.dominating.coeff z X‖
  selfAdjoint : ∀ s z, IsSelfAdjoint (∑' X, c s z X • P₀.mono X)

namespace DomFamily

variable {P₀ : PairModel ι 𝔅} (F : DomFamily P₀)

/-- The density at the parameter `s`. -/
noncomputable def fam (s : ℝ) : DensityFamily ι (Index ι) 𝔅 where
  pos := P₀.pos
  density := P₀.density
  card_le := P₀.card_le
  loc := modeAlgebra P₀.a
  loc_closed := P₀.dominating.family.loc_closed
  loc_mono := P₀.dominating.family.loc_mono
  supp := PairModel.supp
  supp_nonempty := P₀.dominating.family.supp_nonempty
  card_supp_le := P₀.dominating.family.card_supp_le
  mono := P₀.mono
  norm_mono_le := P₀.norm_mono_le
  mono_mem := P₀.mono_mem
  comm := P₀.mono_comm
  coeff := F.c s
  measurable_coeff := F.measurable_c s
  reach := P₀.reach
  le_reach := P₀.dominating.family.le_reach
  cst := P₀.dominating.cst
  sum_le D z J := by
    refine (Finset.sum_le_sum fun X _ => ?_).trans (P₀.dominating.sum_coeff_le D z J)
    have h1 := P₀.dominating.family.reach_nonneg z X
    exact mul_le_mul_of_nonneg_right (F.norm_le s z X) (pow_nonneg (add_nonneg zero_le_one h1) D)
  selfAdjoint := F.selfAdjoint s

/-- The density `∑_X c_X(s, z) M_X`. -/
noncomputable def dens (s : ℝ) (z : ℂ) : 𝔅 := (F.fam s).dens z

lemma norm_total_le (s : ℝ) (X : Index ι) :
    ‖(F.fam s).total X‖ ≤ ∫ z, ‖P₀.dominating.family.coeff z X‖ :=
  (norm_integral_le_integral_norm _).trans (integral_mono ((F.fam s).integrable_coeff X).norm
    (P₀.dominating.family.integrable_coeff X).norm fun z => F.norm_le s z X)

lemma norm_total_sub_le (s s' : ℝ) (X : Index ι) : ‖(F.fam s).total X - (F.fam s').total X‖ ≤
    |s - s'| * ∫ z, ‖P₀.dominating.family.coeff z X‖ := by
  rw [DensityFamily.total, DensityFamily.total, ← integral_sub ((F.fam s).integrable_coeff X)
    ((F.fam s').integrable_coeff X), ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    (((F.fam s).integrable_coeff X).sub ((F.fam s').integrable_coeff X)).norm
    ((P₀.dominating.family.integrable_coeff X).norm.const_mul _) fun z => F.lip s s' z X)

/-- The term `X` at the parameter `s`. -/
noncomputable def tm (s : ℝ) (X : Index ι) : 𝔅 := (F.fam s).lattice.term X

lemma tm_eq (s : ℝ) (X : Index ι) : F.tm s X = P₀.dominating.family.sym ((F.fam s).total X) X := rfl

lemma norm_tm_le (s : ℝ) (X : Index ι) : ‖F.tm s X‖ ≤ ‖P₀.roof.term X‖ :=
  DensityFamily.le_norm_smul_one ((P₀.dominating.family.norm_sym_le _ X).trans (F.norm_total_le s X))

lemma norm_tm_sub_le (s s' : ℝ) (X : Index ι) :
    ‖F.tm s X - F.tm s' X‖ ≤ |s - s'| * ‖P₀.roof.term X‖ := by
  have h1 : ‖F.tm s X - F.tm s' X‖ ≤ |s - s'| * ∫ z, ‖P₀.dominating.family.coeff z X‖ := by
    rw [tm_eq, tm_eq, DensityFamily.sym_sub]
    exact (P₀.dominating.family.norm_sym_le _ X).trans (F.norm_total_sub_le s s' X)
  rcases subsingleton_or_nontrivial 𝔅 with h | h
  · rw [Subsingleton.elim (F.tm s X - F.tm s' X) 0, norm_zero]
    positivity
  · have h2 : ‖P₀.roof.term X‖ = ∫ z, ‖P₀.dominating.family.coeff z X‖ := by
      change ‖(∫ z, ‖P₀.dominating.family.coeff z X‖) • (1 : 𝔅)‖ = _
      rw [norm_smul, CStarRing.norm_one, mul_one,
        Real.norm_of_nonneg (P₀.dominating.family.integral_coeff_nonneg X)]
    rwa [h2]

/-- The family as a system under the roof. -/
noncomputable def sys : TimeSystem P₀.roof where
  term X s := F.tm s X
  continuous X := by
    refine (LipschitzWith.of_dist_le' (K := ‖P₀.roof.term X‖) fun s s' => ?_).continuous
    rw [dist_eq_norm, Real.dist_eq, mul_comm]
    exact F.norm_tm_sub_le s s' X
  selfAdjoint X s := (F.fam s).lattice.selfAdjoint X
  norm_le X s := F.norm_tm_le s X
  term_mem X s := (F.fam s).lattice.term_mem X
  comm X s := (F.fam s).lattice.comm X

lemma sys_isLip : F.sys.IsLip := fun X s s' => F.norm_tm_sub_le s s' X

variable {A B : 𝔅} {p : ℂ} {C : ℝ}

lemma locBd_fam (s : ℝ) {D : ℕ} :
    (F.fam s).lattice.LocBd p D C B ↔ P₀.roof.LocBd p D C B :=
  ⟨fun h => ⟨h.pos, h.norm_le, h.far_le⟩, fun h => ⟨h.pos, h.norm_le, h.far_le⟩⟩

/-- The derivation of the family as an integral over the density. -/
lemma der_sys [Countable ι] (h : P₀.roof.LocBd p 4 C B) (s : ℝ) : (F.sys.slice s).der B =
    Complex.I • ∫ z, (F.dens s z * B - B * F.dens s z) :=
  DensityFamily.der_eq_integral ((F.locBd_fam s).mpr h)

/-- The commutator with the density, integrable in `z`. -/
lemma integrable_comm [Countable ι] (h : P₀.roof.LocBd p 4 C B) (s : ℝ) :
    Integrable fun z => F.dens s z * B - B * F.dens s z :=
  DensityFamily.integrable_comm_dens ((F.locBd_fam s).mpr h)

/-- The commutator with the density if its coefficients at `z` are smaller by a factor `θ`. -/
lemma norm_comm_dens_le {D : ℕ} (h : P₀.roof.LocBd p D C B) (s : ℝ) (z : ℂ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hc : ∀ X, ‖F.c s z X‖ ≤ θ * ‖P₀.dominating.coeff z X‖) :
    ‖F.dens s z * B - B * F.dens s z‖ ≤
      4 * 2 ^ D * (θ * P₀.dominating.cst D) * C * ((1 + ‖z - p‖) ^ D)⁻¹ := by
  refine DensityFamily.norm_comm_dens_le_of ((F.locBd_fam s).mpr h) z fun J => ?_
  refine le_trans (Finset.sum_le_sum fun X _ => ?_) ((Finset.mul_sum _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_left (P₀.dominating.sum_coeff_le D z J) hθ))
  have h1 := P₀.dominating.family.reach_nonneg z X
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc X) (pow_nonneg (add_nonneg zero_le_one h1) D)

/-- **Pointwise convergence of the coefficients gives convergence of the systems,** if the coefficients do not
change outside `[-1, 1]`. -/
theorem converges [Nontrivial 𝔅] {Fq : ℕ → DomFamily P₀} (hF : ∀ s, F.c s = F.c (clamp s))
    (hFq : ∀ q s, (Fq q).c s = (Fq q).c (clamp s))
    (h : ∀ s z X, Tendsto (fun q => (Fq q).c s z X) atTop (𝓝 (F.c s z X))) :
    TimeSystem.Converges (fun q => (Fq q).sys) F.sys := by
  have hnorm : ∀ X, ‖P₀.roof.term X‖ = ∫ z, ‖P₀.dominating.family.coeff z X‖ := fun X => by
    change ‖(∫ z, ‖P₀.dominating.family.coeff z X‖) • (1 : 𝔅)‖ = _
    rw [norm_smul, CStarRing.norm_one, mul_one,
      Real.norm_of_nonneg (P₀.dominating.family.integral_coeff_nonneg X)]
  have hterm : ∀ q X s, ‖(Fq q).tm s X - F.tm s X‖ ≤ ‖((Fq q).fam s).total X - (F.fam s).total X‖ :=
    fun q X s => by
      rw [tm_eq, tm_eq, DensityFamily.sym_sub]
      exact P₀.dominating.family.norm_sym_le _ X
  have hlim : ∀ X s, Tendsto (fun q => ‖((Fq q).fam s).total X - (F.fam s).total X‖) atTop (𝓝 0) :=
    fun X s => tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_integral_of_dominated_convergence (fun z => ‖P₀.dominating.family.coeff z X‖)
        (fun q => ((Fq q).fam s).integrable_coeff X |>.aestronglyMeasurable)
        (P₀.dominating.family.integrable_coeff X).norm
        (fun q => Eventually.of_forall fun z => (Fq q).norm_le s z X)
        (Eventually.of_forall fun z => h s z X))
  choose e he0 heb hele he using fun X => exists_uniform_bound
    (a := fun q s => ‖((Fq q).fam s).total X - (F.fam s).total X‖) (L := 2 * ‖P₀.roof.term X‖)
    (b := 2 * ‖P₀.roof.term X‖) (by positivity) (fun q s => norm_nonneg _)
    (fun q s => by
      rw [hnorm]
      exact (norm_sub_le _ _).trans (by linarith [(Fq q).norm_total_le s X, F.norm_total_le s X]))
    (fun q s s' => by
      have h1 := (Fq q).norm_total_sub_le s s' X
      have h2 := F.norm_total_sub_le s' s X
      rw [abs_sub_comm] at h2
      rw [hnorm]
      have h3 : ((Fq q).fam s).total X - (F.fam s).total X =
          (((Fq q).fam s).total X - ((Fq q).fam s').total X) +
            ((((Fq q).fam s').total X - (F.fam s').total X) +
              ((F.fam s').total X - (F.fam s).total X)) := by ring
      rw [h3]
      refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
      linarith) (hlim X)
  refine ⟨fun q X => e X q, fun q => ⟨fun X => he0 X q, fun X s => ?_, fun X => heb X q⟩, he⟩
  have h1 : ∀ T : DomFamily P₀, T.c s = T.c (clamp s) → T.tm s X = T.tm (clamp s) X := fun T hT => by
    have h2 : (T.fam s).total X = (T.fam (clamp s)).total X := by
      change ∫ z, T.c s z X = ∫ z, T.c (clamp s) z X
      rw [hT]
    rw [tm_eq, tm_eq, h2]
  change ‖(Fq q).tm s X - F.tm s X‖ ≤ _
  rw [h1 _ (hFq q s), h1 F (hF s)]
  exact (hterm q X _).trans (hele X q _ (abs_clamp_le s))

end DomFamily

end PairModel

end LaughlinFQHE.Abstract
