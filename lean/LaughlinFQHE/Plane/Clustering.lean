/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Abstract.DerLocal
public import LaughlinFQHE.Abstract.SignKernel
public import LaughlinFQHE.Plane.CleanLimit
public import LaughlinFQHE.Plane.FlowPlane
public import LaughlinFQHE.Plane.Parity
public import LaughlinFQHE.Plane.SignLocal
public import LaughlinFQHE.Sphere.SignIdentity

/-! # Clustering of the clean limit state -/

@[expose] public section

namespace LaughlinFQHE.Plane.SlotFermions

open scoped Topology
open Filter Abstract

section Aux

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

/-- Parity is an involution on the quasi-local algebra. -/
private lemma parity_parity_of_quasi {A : 𝔅} (hA : A ∈ (F.roof hη).quasi) :
    F.parity (F.parity A) = A := by
  have h1 : IsClosed {A : 𝔅 | F.parity (F.parity A) = A} :=
    isClosed_eq (F.continuous_parity.comp F.continuous_parity) continuous_id
  refine closure_minimal (fun B hB => ?_) h1 hA
  obtain ⟨X, hX⟩ := hB
  exact F.parity_parity (X := X) hX

/-- The disks of radius `|x - y|/3` around `x ≠ y` have no slot in common. -/
private lemma disjoint_sites {x y : ℂ} (h : x ≠ y) :
    Disjoint ((F.roof hη).sites x (‖x - y‖ / 3)) ((F.roof hη).sites y (‖x - y‖ / 3)) := by
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  have h1 := LatticeSystem.mem_sites.mp hz
  have h2 := LatticeSystem.mem_sites.mp hz'
  have h3 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have h4 := norm_sub_le ((F.roof hη).pos z - y) ((F.roof hη).pos z - x)
  rw [show (F.roof hη).pos z - y - ((F.roof hη).pos z - x) = x - y by ring] at h4
  linarith

/-- `(1 + d/3)^{-E} ≤ 3^E (1 + d)^{-D}` for `D ≤ E`. -/
private lemma decay_third {d : ℝ} (hd : 0 ≤ d) {D E : ℕ} (hDE : D ≤ E) :
    ((1 + d / 3) ^ E)⁻¹ ≤ 3 ^ E * ((1 + d) ^ D)⁻¹ := by
  refine (inv_pow_le_of_le_mul (a := 1 + d) (b := 1 + d / 3) (c := 3) (by positivity)
    (by positivity) (by linarith) E).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hDE)

/-- The commutator of the even parts and the anticommutator of the odd parts of two observables that
are localized around `x` and `y`. -/
private lemma local_comm_le {x y : ℂ} (hxy : x ≠ y) {D E : ℕ} (hDE : D ≤ E) {CA CQ : ℝ} {A Q : 𝔅}
    (hA : (F.roof hη).LocBd x E CA A) (hQ : (F.roof hη).LocBd y E CQ Q) :
    ‖F.evenPart A * F.evenPart Q - F.evenPart Q * F.evenPart A‖ ≤
        24 * 3 ^ E * CA * CQ * ((1 + ‖x - y‖) ^ D)⁻¹ ∧
      ‖F.oddPart A * F.oddPart Q + F.oddPart Q * F.oddPart A‖ ≤
        24 * 3 ^ E * CA * CQ * ((1 + ‖x - y‖) ^ D)⁻¹ := by
  have hr : 0 ≤ ‖x - y‖ / 3 := by positivity
  have hCA := hA.pos
  have hCQ := hQ.pos
  obtain ⟨A', hA', h1⟩ := hA.exists_near hr
  obtain ⟨Q', hQ', h2⟩ := hQ.exists_near hr
  set e : ℝ := ((1 + ‖x - y‖ / 3) ^ E)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hAe : 2 * (CA * e) ≤ 2 * CA := by nlinarith
  have hQe : 2 * (CQ * e) ≤ 2 * CQ := by nlinarith
  have h3 : ‖A'‖ ≤ 3 * CA := by
    have := norm_sub_le A (A - A')
    rw [sub_sub_cancel] at this
    linarith [hA.norm_le]
  have h4 : ‖Q'‖ ≤ 3 * CQ := by
    have := norm_sub_le Q (Q - Q')
    rw [sub_sub_cancel] at this
    linarith [hQ.norm_le]
  have h5 := F.parity_comm_le (F.disjoint_sites hη hxy) hA' hQ' h1 h2 (a := 3 * CA) (b := 3 * CQ)
    (by linarith [hA.norm_le]) h3 (by linarith [hQ.norm_le]) h4
  have h6 : 2 * (2 * (CA * e) * (3 * CQ) + 3 * CA * (2 * (CQ * e))) ≤
      24 * 3 ^ E * CA * CQ * ((1 + ‖x - y‖) ^ D)⁻¹ := by
    have h7 := mul_le_mul_of_nonneg_left (decay_third (norm_nonneg (x - y)) hDE)
      (by positivity : 0 ≤ 24 * CA * CQ)
    calc _ = 24 * CA * CQ * e := by ring
      _ ≤ 24 * CA * CQ * (3 ^ E * ((1 + ‖x - y‖) ^ D)⁻¹) := h7
      _ = _ := by ring
  exact ⟨h5.1.trans h6, h5.2.trans h6⟩

/-- From the two identities for `Q` to a commutator of even and an anticommutator of odd parts. -/
private lemma correlation_eq {ω : 𝔅 →L[ℂ] ℂ} (hω : ∀ X ∈ F.lllAlgebra η, ω (F.parity X) = ω X)
    (hq : F.lllAlgebra η ≤ (F.roof hη).quasi) {A B Q : 𝔅} (hA : A ∈ F.lllAlgebra η)
    (hQ : Q ∈ F.lllAlgebra η)
    (h : ∀ X ∈ F.lllAlgebra η, ω (X * Q) = 2 * ω (X * B) - ω X * ω B ∧ ω (Q * X) = ω X * ω B) :
    2 * (ω (A * B) - ω A * ω B) =
      ω (F.evenPart A * F.evenPart Q - F.evenPart Q * F.evenPart A) +
        ω (F.oddPart A * F.oddPart Q + F.oddPart Q * F.oddPart A) := by
  have hp : ∀ X ∈ F.lllAlgebra η, F.parity X ∈ F.lllAlgebra η := fun X hX =>
    F.gauge_mem_lll hη Real.pi X hX
  have pA := F.parity_parity_of_quasi hη (hq hA)
  have pQ := F.parity_parity_of_quasi hη (hq hQ)
  have mAe := F.evenPart_mem hA (hp A hA)
  have mAo := F.oddPart_mem hA (hp A hA)
  have mQe := F.evenPart_mem hQ (hp Q hQ)
  have mQo := F.oddPart_mem hQ (hp Q hQ)
  have odd : ∀ X ∈ F.lllAlgebra η, F.parity X = -X → ω X = 0 := fun X hX h1 => by
    have h2 := hω X hX
    rw [h1, map_neg] at h2
    linear_combination (-1 / 2 : ℂ) * h2
  have z1 : ω (F.evenPart A * F.oddPart Q) = 0 := odd _ (mul_mem mAe mQo) (by
    rw [map_mul, F.parity_evenPart pA, F.parity_oddPart pQ, mul_neg])
  have z2 : ω (F.oddPart Q * F.evenPart A) = 0 := odd _ (mul_mem mQo mAe) (by
    rw [map_mul, F.parity_evenPart pA, F.parity_oddPart pQ, neg_mul])
  have z3 : ω (F.oddPart A * F.evenPart Q) = 0 := odd _ (mul_mem mAo mQe) (by
    rw [map_mul, F.parity_oddPart pA, F.parity_evenPart pQ, neg_mul])
  have z4 : ω (F.evenPart Q * F.oddPart A) = 0 := odd _ (mul_mem mQe mAo) (by
    rw [map_mul, F.parity_oddPart pA, F.parity_evenPart pQ, mul_neg])
  have z5 : ω (F.oddPart A) = 0 := odd _ mAo (F.parity_oddPart pA)
  obtain ⟨e1, e2⟩ := h _ mAe
  obtain ⟨o1, o2⟩ := h _ mAo
  have hQs := F.even_add_odd Q
  rw [← hQs] at e1 e2 o1 o2
  rw [mul_add, map_add, z1, add_zero] at e1
  rw [add_mul, map_add, z2, add_zero] at e2
  rw [mul_add, map_add, z3, zero_add, z5, zero_mul, sub_zero] at o1
  rw [add_mul, map_add, z4, zero_add, z5, zero_mul] at o2
  have hAs : ω (A * B) = ω (F.evenPart A * B) + ω (F.oddPart A * B) := by
    rw [← map_add, ← add_mul, F.even_add_odd]
  have hAt : ω A = ω (F.evenPart A) := by
    conv_lhs => rw [← F.even_add_odd A, map_add, z5, add_zero]
  rw [map_sub, map_add, e1, e2, o1, o2, hAs, hAt]
  ring

end Aux

/-- **Correlations of the clean limit state decay faster than every power of the distance.** -/
theorem clean_clustering {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ}
    (hη : IsCutoff η) {lamStar : ℝ} {NStar : ℕ} {mu0 Cnum C1 : ℝ}
    (hS : Sphere.StabilityInput lamStar NStar mu0 Cnum C1) {ω₀ : F.lllAlgebra η →L[ℂ] ℂ}
    (hst : IsState ω₀)
    (hlim : ∀ Ω : (N : ℕ) → Sphere.FockVec (Sphere.laughlinFlux N),
      (∀ N, NStar ≤ N → Sphere.IsSectorGround (Sphere.hamiltonian (Sphere.laughlinFlux N)) N
        (1 / 25) (Ω N)) →
      ∀ A : F.lllAlgebra η, Tendsto (fun N => F.sphereState η (Ω N) A) atTop (𝓝 (ω₀ A)))
    (D : ℕ) : ∃ (D' : ℕ) (K : ℝ), 0 < K ∧ ∀ (x y : ℂ) (CA CB : ℝ) (A B : F.lllAlgebra η),
      (∀ E, ∃ C, (F.roof hη).LocBd y E C (B : 𝔅)) →
      (F.roof hη).LocBd x D' CA (A : 𝔅) → (F.roof hη).LocBd y D' CB (B : 𝔅) →
        ‖ω₀ (A * B) - ω₀ A * ω₀ B‖ ≤ K * CA * CB * ((1 + ‖x - y‖) ^ D)⁻¹ := by
  have ha := Sphere.coercivity_pos hS.mu0_pos hS.Cnum_nonneg
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  obtain ⟨j, hj, heven, htrans⟩ := exists_sign_kernel
    (lt_min (by norm_num) (by positivity) : 0 < min (1 / 50) (3 / 4 * Sphere.coercivity mu0 Cnum))
  obtain ⟨c, hc, hloc⟩ := F.exists_signDress_local hη h0 isDisorder_zero mu0
    (Nat.le_add_left 1 D) hj
  obtain ⟨Ω, -, ω, hΩ, -, hω, hw, hlim'⟩ := F.exists_setup hη hS hlim
  have hq : F.lllAlgebra η ≤ (F.roof hη).quasi := F.lll_le_quasi hη h0 isDisorder_zero
  have hnorm : ∀ X ∈ F.lllAlgebra η, ‖ω X‖ ≤ ‖X‖ := fun X hX =>
    le_of_tendsto (hlim' X hX).norm (eventually_atTop.mpr ⟨NStar, fun N hN => hw N hN X⟩)
  have hpar : ∀ X ∈ F.lllAlgebra η, ω (F.parity X) = ω X := fun X hX => by
    refine tendsto_nhds_unique (hlim' _ (F.gauge_mem_lll hη Real.pi X hX))
      ((hlim' X hX).congr' (eventually_atTop.mpr ⟨NStar, fun N hN => ?_⟩))
    exact (F.sphereCLM_gauge hη Real.pi (hΩ N hN).2.1 (F.lllAlgebra_le_allSlots hη hX)).symm
  refine ⟨2 * (D + 1) + 8, 24 * 3 ^ (D + 1) * c + 2, by positivity,
    fun x y CA CB A B _ hA hB => ?_⟩
  have hCA := hA.pos
  have hCB := hB.pos
  have hAB : ‖ω₀ (A * B) - ω₀ A * ω₀ B‖ = ‖ω ((A : 𝔅) * B) - ω A * ω B‖ := by
    rw [hω A, hω B, ← hω (A * B)]
    rfl
  rw [hAB]
  have hd : 0 ≤ ((1 + ‖x - y‖) ^ D)⁻¹ := by positivity
  by_cases hxy : x = y
  · have h1 := hnorm _ (mul_mem A.2 B.2)
    have h2 := mul_le_mul (hnorm _ A.2) (hnorm _ B.2) (norm_nonneg _) (norm_nonneg _)
    have h3 := norm_mul_le (A : 𝔅) B
    have h4 := mul_le_mul hA.norm_le hB.norm_le (norm_nonneg _) hCA.le
    have h5 := norm_sub_le (ω ((A : 𝔅) * B)) (ω A * ω B)
    rw [norm_mul] at h5
    rw [hxy, sub_self, norm_zero, add_zero, one_pow, inv_one, mul_one]
    have h6 : 0 ≤ 24 * 3 ^ (D + 1) * c * (CA * CB) := by positivity
    calc _ ≤ 2 * (CA * CB) := by linarith
      _ ≤ (24 * 3 ^ (D + 1) * c + 2) * CA * CB := by linarith
  · obtain ⟨B', hB', hQ⟩ := hloc y CB B ⟨hB.pos, hB.norm_le, hB.far_le⟩
    set Q := signDress (F.dynamics hη h0 isDisorder_zero mu0) j B B' with hQd
    have hid : ∀ X ∈ F.lllAlgebra η, ω (X * (Q : 𝔅)) = 2 * ω (X * (B : 𝔅)) - ω X * ω B ∧
        ω ((Q : 𝔅) * X) = ω X * ω B := fun X hX => by
      have h1 := F.clean_sign_identity hη hS hlim h0 hj heven htrans hB' ⟨X, hX⟩
      rw [← hω, ← hω, ← hω, ← hω, ← hω] at h1
      exact h1
    have h2 := F.correlation_eq hη hpar hq A.2 Q.2 hid
    have h3 := F.local_comm_le hη hxy (Nat.le_succ D)
      (hA.mono (D' := D + 1) (by omega) le_rfl) ⟨hQ.pos, hQ.norm_le, hQ.far_le⟩
    have hp : ∀ X ∈ F.lllAlgebra η, F.parity X ∈ F.lllAlgebra η := fun X hX =>
      F.gauge_mem_lll hη Real.pi X hX
    have mA := F.evenPart_mem A.2 (hp _ A.2)
    have mA' := F.oddPart_mem A.2 (hp _ A.2)
    have mQ := F.evenPart_mem Q.2 (hp _ Q.2)
    have mQ' := F.oddPart_mem Q.2 (hp _ Q.2)
    have h4 := (hnorm _ (sub_mem (mul_mem mA mQ) (mul_mem mQ mA))).trans h3.1
    have h5 := (hnorm _ (add_mem (mul_mem mA' mQ') (mul_mem mQ' mA'))).trans h3.2
    have h6 := congrArg norm h2
    rw [norm_mul, Complex.norm_two] at h6
    have h7 := h6.le.trans (norm_add_le _ _)
    have h8 : 0 ≤ 2 * CA * CB * ((1 + ‖x - y‖) ^ D)⁻¹ := by positivity
    calc _ ≤ 24 * 3 ^ (D + 1) * CA * (c * CB) * ((1 + ‖x - y‖) ^ D)⁻¹ := by
          simp only [Nat.succ_eq_add_one] at h4 h5
          linarith
      _ ≤ _ := by linarith

end LaughlinFQHE.Plane.SlotFermions
