/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Core
public import LaughlinFQHE.Defs.Model
public import LaughlinFQHE.Plane.CoordinatesAux

/-!
# Coordinates in the planar lowest Landau level, and the Parseval identity of the frame

`ϕ_0, ϕ_1, ...` is an orthonormal basis of `H_LLL`, and `∑_x |⟨z_x, ψ⟩|² = ‖ψ‖²` ((B.3), first part).
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate
open MeasureTheory

theorem isLLL_fockBargmann (j : ℕ) : IsLLL (fockBargmann j) := by
  exact ⟨⟨fun z => z ^ j / (fockNorm j : ℂ), by fun_prop, fockBargmann_eq j⟩, memLp_fockBargmann j⟩

theorem braket_fockBargmann (i j : ℕ) :
    braket (fockBargmann i) (fockBargmann j) = if i = j then 1 else 0 := by
  exact braket_fock_fock i j

/-- Parseval in the basis `ϕ_j`, in polarized form with convergence. -/
theorem hasSum_braket {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) :
    HasSum (fun j => conj (braket (fockBargmann j) ψ) * braket (fockBargmann j) χ)
      (braket ψ χ) := by
  have h := (hasSum_fock_L2 hχ).mapL (innerSL ℂ (hψ.2.toLp ψ))
  simp only [innerSL_apply_apply, inner_smul_right, inner_toLp_eq] at h
  refine h.congr_fun fun j => ?_
  rw [conj_braket, mul_comm]

theorem summable_coeff {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    Summable fun j => ‖braket (fockBargmann j) ψ‖ ^ 2 := by
  refine (hasSum_braket hψ hψ).summable.norm.congr fun j => ?_
  rw [norm_mul, RCLike.norm_conj, sq]

theorem isLLL_coherentState (w : ℂ) : IsLLL (coherentState w) := by
  rw [coherentState_eq_magTrans]
  exact (isLLL_fockBargmann 0).magTrans w

theorem coeff_coherentState (w : ℂ) (j : ℕ) :
    braket (fockBargmann j) (coherentState w) = coherentCoeff w j := by
  exact coeff_eq_of_hasSum (isLLL_coherentState w) (hasSum_coherentState w) j

theorem isLLL_magTrans {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (a : ℂ) : IsLLL (magTrans a ψ) := by
  exact hψ.magTrans a

theorem coeff_magTrans (a : ℂ) (j k : ℕ) :
    braket (fockBargmann k) (magTrans a (fockBargmann j)) = magTransMatrixElem j k a := by
  exact coeff_eq_of_hasSum (isLLL_magTrans (isLLL_fockBargmann j) a) (hasSum_magTrans_fock a j) k

theorem braket_magTrans {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) (a : ℂ) :
    braket (magTrans a ψ) (magTrans a χ) = braket ψ χ := by
  have hpt : ∀ z, conj (magTrans a ψ z) * magTrans a χ z = conj (ψ (z - a)) * χ (z - a) := by
    intro z
    have hphase : conj (Complex.exp ((z * conj a - conj z * a) / 4)) *
        Complex.exp ((z * conj a - conj z * a) / 4) = 1 := by
      rw [Complex.conj_mul', norm_magTrans_phase]
      simp
    unfold magTrans
    rw [map_mul, mul_mul_mul_comm, hphase, one_mul]
  unfold braket
  simp_rw [hpt]
  exact integral_sub_right_eq_self (fun z => conj (ψ z) * χ z) a

/-- The atoms are finite combinations of the `ϕ_j`. -/
theorem atomCoeff_support {η : ℝ → ℝ} (hη : IsCutoff η) (x : Slot) (j : ℕ)
    (hj : (x.num + 2) ^ 2 ≤ j) : atomCoeff η x j = 0 := by
  unfold atomCoeff
  rw [window_eq_zero_of_le hη hj, zero_div, Complex.ofReal_zero, zero_mul]

-- The atom is a finite combination of the `ϕ_j`.
private lemma atomFn_eq_sum {η : ℝ → ℝ} (hη : IsCutoff η) (x : Slot) :
    atomFn η x = fun z => ∑ j ∈ Finset.range ((x.num + 2) ^ 2),
      atomCoeff η x j * fockBargmann j z := by
  funext z
  unfold atomFn
  refine tsum_eq_sum fun j hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [atomCoeff_support hη x j hj, zero_mul]

theorem isLLL_atomFn {η : ℝ → ℝ} (hη : IsCutoff η) (x : Slot) : IsLLL (atomFn η x) := by
  rw [atomFn_eq_sum hη x]
  exact isLLL_sum_fock _ _

theorem coeff_atomFn {η : ℝ → ℝ} (hη : IsCutoff η) (x : Slot) (j : ℕ) :
    braket (fockBargmann j) (atomFn η x) = atomCoeff η x j := by
  refine coeff_eq_of_hasSum (isLLL_atomFn hη x) (fun z => ?_) j
  rw [atomFn_eq_sum hη x]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [atomCoeff_support hη x j hj, zero_mul]

-- `⟨ψ, z_x⟩` as a finite sum over the coordinates.
private lemma braket_atomFn {η : ℝ → ℝ} (hη : IsCutoff η) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) (x : Slot) :
    braket ψ (atomFn η x) = ∑ j ∈ Finset.range ((x.num + 2) ^ 2),
      conj (braket (fockBargmann j) ψ) * atomCoeff η x j := by
  have h := hasSum_braket hψ (isLLL_atomFn hη x)
  simp only [coeff_atomFn hη] at h
  refine h.unique (hasSum_sum_of_ne_finset_zero fun j hj => ?_)
  rw [Finset.mem_range, not_lt] at hj
  rw [atomCoeff_support hη x j hj, mul_zero]

-- The sum over the slots of one window.
private lemma sum_slots {η : ℝ → ℝ} (hη : IsCutoff η) {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ)
    (i : ℕ) :
    ∑ l : Fin (16 * (i + 2)), braket ψ (atomFn η ⟨i, l⟩) * conj (braket χ (atomFn η ⟨i, l⟩)) =
      ∑ j ∈ Finset.range ((i + 1 + 2) ^ 2), ((window η (i + 1) j ^ 2 : ℝ) : ℂ) *
        (conj (braket (fockBargmann j) ψ) * braket (fockBargmann j) χ) := by
  have hterm : ∀ l : Fin (16 * (i + 2)),
      braket ψ (atomFn η ⟨i, l⟩) * conj (braket χ (atomFn η ⟨i, l⟩)) =
      ∑ j ∈ Finset.range ((i + 1 + 2) ^ 2), ∑ j' ∈ Finset.range ((i + 1 + 2) ^ 2),
        (conj (braket (fockBargmann j) ψ) * braket (fockBargmann j') χ) *
          (atomCoeff η ⟨i, l⟩ j * conj (atomCoeff η ⟨i, l⟩ j')) := by
    intro l
    rw [braket_atomFn hη hψ, braket_atomFn hη hχ, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [map_mul, Complex.conj_conj]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_atomCoeff hη i j]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left hj, mul_comm]

-- The sum over all windows, with convergence.
private lemma hasSum_windows {η : ℝ → ℝ} (hη : IsCutoff η) {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ)
    (hχ : IsLLL χ) :
    HasSum (fun i : ℕ => ∑ j ∈ Finset.range ((i + 1 + 2) ^ 2),
      ((window η (i + 1) j ^ 2 : ℝ) : ℂ) *
        (conj (braket (fockBargmann j) ψ) * braket (fockBargmann j) χ)) (braket ψ χ) := by
  set c : ℕ → ℂ := fun j => conj (braket (fockBargmann j) ψ) * braket (fockBargmann j) χ with hc
  have hcs : HasSum c (braket ψ χ) := hasSum_braket hψ hχ
  have hfib : ∀ j, HasSum (fun i : ℕ => ((window η (i + 1) j ^ 2 : ℝ) : ℂ) * c j) (c j) := by
    intro j
    have := (Complex.hasSum_ofReal.mpr (hasSum_window_sq hη j)).mul_right (c j)
    simpa using this
  have hsum : Summable fun p : ℕ × ℕ => ((window η (p.2 + 1) p.1 ^ 2 : ℝ) : ℂ) * c p.1 := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).mpr ⟨fun j => ?_, ?_⟩)
    · exact (hfib j).summable.norm
    · refine hcs.summable.norm.congr fun j => ?_
      have h1 := (hasSum_window_sq hη j).mul_right ‖c j‖
      rw [one_mul] at h1
      rw [← h1.tsum_eq]
      refine tsum_congr fun i => ?_
      have h2 : ‖((window η (i + 1) j ^ 2 : ℝ) : ℂ) * c j‖ = window η (i + 1) j ^ 2 * ‖c j‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact h2.symm
  have hpair : HasSum (fun p : ℕ × ℕ => ((window η (p.2 + 1) p.1 ^ 2 : ℝ) : ℂ) * c p.1)
      (braket ψ χ) := by
    have h1 := hsum.hasSum
    rwa [(h1.prod_fiberwise hfib).unique hcs] at h1
  have hswap : HasSum (fun p : ℕ × ℕ => ((window η (p.1 + 1) p.2 ^ 2 : ℝ) : ℂ) * c p.2)
      (braket ψ χ) := (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hpair
  refine hswap.prod_fiberwise fun i => hasSum_sum_of_ne_finset_zero fun j hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  simp [window_eq_zero_of_le hη hj]

-- Square summability over the slots.
private lemma summable_slots {η : ℝ → ℝ} (hη : IsCutoff η) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    Summable fun x : Slot => ‖braket ψ (atomFn η x)‖ ^ 2 := by
  refine (summable_sigma_of_nonneg fun x => sq_nonneg _).mpr
    ⟨fun i => (hasSum_fintype _).summable, ?_⟩
  refine (hasSum_windows hη hψ hψ).summable.norm.congr fun i => ?_
  rw [← sum_slots hη hψ hψ i, tsum_fintype]
  have : ∀ l : Fin (16 * (i + 2)), braket ψ (atomFn η ⟨i, l⟩) * conj (braket ψ (atomFn η ⟨i, l⟩)) =
      ((‖braket ψ (atomFn η ⟨i, l⟩)‖ ^ 2 : ℝ) : ℂ) := by
    intro l
    rw [Complex.mul_conj']
    push_cast
    rfl
  simp_rw [this]
  rw [← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg _)]

/-- (B.3), first part, polarized: `∑_x ⟨ψ, z_x⟩ ⟨z_x, χ⟩ = ⟨ψ, χ⟩`. -/
theorem hasSum_frame {η : ℝ → ℝ} (hη : IsCutoff η) {ψ χ : ℂ → ℂ} (hψ : IsLLL ψ) (hχ : IsLLL χ) :
    HasSum (fun x : Slot => braket ψ (atomFn η x) * conj (braket χ (atomFn η x)))
      (braket ψ χ) := by
  refine HasSum.sigma_of_hasSum (hasSum_windows hη hψ hχ) (fun i => ?_) ?_
  · rw [← sum_slots hη hψ hχ i]
    exact hasSum_fintype _
  · refine Summable.of_norm_bounded ((summable_slots hη hψ).add (summable_slots hη hχ))
      fun x => ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖braket ψ (atomFn η x)‖ - ‖braket χ (atomFn η x)‖),
      sq_nonneg ‖braket ψ (atomFn η x)‖, sq_nonneg ‖braket χ (atomFn η x)‖]

theorem summable_frame {η : ℝ → ℝ} (hη : IsCutoff η) {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    Summable fun x : Slot => ‖braket ψ (atomFn η x)‖ ^ 2 := by
  exact summable_slots hη hψ

end LaughlinFQHE.Plane
