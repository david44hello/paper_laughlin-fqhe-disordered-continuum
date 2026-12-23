/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import LaughlinFQHE.Plane.Conc

/-!
# The current of a linear step is a total derivative

For the linear function `ℓ(u) = u₂` the boundary current density of the clean interaction is
`j_z^ℓ = -∂h_z/∂z₁`. This is the center-of-mass commutation of Lemma 4.8 (1), as an identity of
densities.
-/

@[expose] public section

namespace LaughlinFQHE.Plane

open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter

/-- The infinitesimal translation `D ϕ_j = ∂_t W_t ϕ_j |_{t=0}` in the direction `x₁`:
`(D ϕ_j)(u) = (i u₂/2) ϕ_j(u) - ∂_{u₁} ϕ_j(u)`, in the basis
`D ϕ_j = (√(j+1) ϕ_{j+1} - √j ϕ_{j-1}) / √2`. -/
noncomputable def shiftGen (j : ℕ) (u : ℂ) : ℂ :=
  ((Real.sqrt ((j : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) * fockBargmann (j + 1) u -
    ((Real.sqrt (j : ℝ) / Real.sqrt 2 : ℝ) : ℂ) * fockBargmann (j - 1) u

-- The normalization constant of `ϕ_{j+1}` in terms of `ϕ_j`.
private lemma fockNorm_succ (j : ℕ) :
    fockNorm (j + 1) = Real.sqrt 2 * Real.sqrt ((j : ℝ) + 1) * fockNorm j := by
  unfold fockNorm
  have h1 : 2 * Real.pi * (2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ) =
      2 * ((j : ℝ) + 1) * (2 * Real.pi * (2 : ℝ) ^ j * (j.factorial : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]

-- Multiplying `ϕ_j` by the coordinate `u` raises the index by one.
private lemma mul_fockBargmann (j : ℕ) (u : ℂ) :
    u * fockBargmann j u =
      ((Real.sqrt 2 * Real.sqrt ((j : ℝ) + 1) : ℝ) : ℂ) * fockBargmann (j + 1) u := by
  rw [fockBargmann_eq j u, fockBargmann_eq (j + 1) u, fockNorm_succ j]
  have hc1 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hc2 : ((Real.sqrt ((j : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hc3 : (fockNorm j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (fockNorm_pos j))
  push_cast
  rw [pow_succ']
  field_simp [hc1, hc2, hc3]
  all_goals ring

-- `H_LLL` is closed under linear combinations.
private lemma isLLL_add_mul {u v : ℂ → ℂ} (hu : IsLLL u) (hv : IsLLL v) (c : ℂ) :
    IsLLL (fun w => u w + c * v w) := by
  obtain ⟨⟨fu, hfu, hu_eq⟩, hu_lp⟩ := hu
  obtain ⟨⟨fv, hfv, hv_eq⟩, hv_lp⟩ := hv
  refine ⟨⟨fun w => fu w + c * fv w, hfu.add (hfv.const_mul c), fun w => ?_⟩, ?_⟩
  · dsimp only
    rw [hu_eq w, hv_eq w]
    ring
  · have heq : (fun w => u w + c * v w) = u + c • v := by
      ext w
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact hu_lp.add (hv_lp.const_smul c)

-- A scalar multiple of a function in `H_LLL` belongs to `H_LLL`.
private lemma isLLL_const_mul {u : ℂ → ℂ} (hu : IsLLL u) (c : ℂ) :
    IsLLL (fun w => c * u w) := by
  obtain ⟨⟨fu, hfu, hu_eq⟩, hu_lp⟩ := hu
  refine ⟨⟨fun w => c * fu w, hfu.const_mul c, fun w => ?_⟩, ?_⟩
  · dsimp only
    rw [hu_eq w]
    ring
  · have heq : (fun w => c * u w) = c • u := by
      ext w
      simp [Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact hu_lp.const_smul c

-- `shiftGen j` belongs to `H_LLL`.
private lemma isLLL_shiftGen (j : ℕ) : IsLLL (shiftGen j) := by
  have h1 := isLLL_const_mul (isLLL_fockBargmann (j + 1))
    ((Real.sqrt ((j : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ)
  have h2 := isLLL_const_mul (isLLL_fockBargmann (j - 1))
    (-((Real.sqrt (j : ℝ) / Real.sqrt 2 : ℝ) : ℂ))
  convert isLLL_add_mul h1 h2 1 using 1
  ext u
  simp [shiftGen, sub_eq_add_neg]

-- Two functions in `H_LLL` with the same `ϕ_k` coefficients are equal.
private lemma eq_of_braket_fock_eq {u v : ℂ → ℂ} (hu : IsLLL u) (hv : IsLLL v)
    (h : ∀ k : ℕ, braket (fockBargmann k) u = braket (fockBargmann k) v) : u = v := by
  ext z
  have h1 := hasSum_fock hu z
  have h2 := hasSum_fock hv z
  simp_rw [h] at h1
  exact h1.unique h2

-- Scaling the first argument of `braket` pulls out the conjugate scalar.
private lemma braket_const_mul_left (c : ℂ) (u v : ℂ → ℂ) :
    braket (fun w => c * u w) v = conj c * braket u v := by
  unfold braket
  simp_rw [map_mul, mul_assoc]
  exact integral_const_mul (conj c) _

-- Scaling the second argument of `braket` pulls out the scalar.
private lemma braket_const_mul_right (c : ℂ) (u v : ℂ → ℂ) :
    braket u (fun w => c * v w) = c * braket u v := by
  unfold braket
  have h : (fun w => conj (u w) * (c * v w)) = fun w => c * (conj (u w) * v w) := by
    ext w
    ring
  rw [h]
  exact integral_const_mul c _

-- The Bergman kernel product with an `L²` function is integrable.
private lemma integrable_bergmanKernel_mul {v : ℂ → ℂ} (hv : MemLp v 2 volume) (z : ℂ) :
    Integrable fun w => bergmanKernel z w * v w := by
  have h : (fun w => bergmanKernel z w * v w) =
      fun w => ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (conj (coherentState z w) * v w) := by
    ext w
    rw [bergmanKernel_eq z w, mul_assoc]
  rw [h]
  exact (integrable_conj_mul (isLLL_coherentState z).2 hv).const_mul _

-- The Bergman projection is linear on `L²` functions.
private lemma bergProj_linear {v₁ v₂ : ℂ → ℂ} (hv₁ : MemLp v₁ 2 volume)
    (hv₂ : MemLp v₂ 2 volume) (c₁ c₂ : ℂ) :
    bergProj (fun w => c₁ * v₁ w + c₂ * v₂ w) =
      fun z => c₁ * bergProj v₁ z + c₂ * bergProj v₂ z := by
  ext z
  unfold bergProj
  have h : (fun w => bergmanKernel z w * (c₁ * v₁ w + c₂ * v₂ w)) =
      fun w => c₁ * (bergmanKernel z w * v₁ w) + c₂ * (bergmanKernel z w * v₂ w) := by
    ext w
    ring
  rw [h, integral_add ((integrable_bergmanKernel_mul hv₁ z).const_mul c₁)
    ((integrable_bergmanKernel_mul hv₂ z).const_mul c₂),
    integral_const_mul, integral_const_mul]

-- `conj u · ϕ_j` is square integrable.
private lemma memLp_conj_mul_fockBargmann (j : ℕ) :
    MemLp (fun u => conj u * fockBargmann j u) 2 volume := by
  have hmul : IsLLL (fun u => u * fockBargmann j u) := by
    convert isLLL_const_mul (isLLL_fockBargmann (j + 1))
      ((Real.sqrt 2 * Real.sqrt ((j : ℝ) + 1) : ℝ) : ℂ) using 1
    ext u
    exact mul_fockBargmann j u
  refine hmul.2.mono
    ((Complex.continuous_conj.mul (isLLL_fockBargmann j).continuous).aestronglyMeasurable) ?_
  filter_upwards with u
  exact le_of_eq (by rw [norm_mul, norm_mul, starRingEnd_apply, norm_star])

-- `Π(conj u · ϕ_j) = √2 √j ϕ_{j-1}`.
private lemma bergProj_conj_mul_fockBargmann (j : ℕ) :
    bergProj (fun u => conj u * fockBargmann j u) =
      fun u => ((Real.sqrt 2 * Real.sqrt (j : ℝ) : ℝ) : ℂ) * fockBargmann (j - 1) u := by
  have hv := memLp_conj_mul_fockBargmann j
  refine eq_of_braket_fock_eq (isLLL_bergProj hv)
    (isLLL_const_mul (isLLL_fockBargmann (j - 1)) _) fun k => ?_
  rw [braket_bergProj (isLLL_fockBargmann k) hv, braket_const_mul_right, braket_fock_fock]
  have hswap : braket (fockBargmann k) (fun u => conj u * fockBargmann j u) =
      braket (fun u => u * fockBargmann k u) (fockBargmann j) := by
    unfold braket
    congr 1
    ext u
    rw [map_mul]
    ring
  rw [hswap]
  simp_rw [mul_fockBargmann k]
  rw [braket_const_mul_left, Complex.conj_ofReal, braket_fock_fock]
  cases j with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff, Nat.cast_add, Nat.cast_one]
    split_ifs with hkm
    · subst hkm
      simp
    · simp

/-- `Π (u₂ ϕ_j) = -i D ϕ_j`. -/
theorem toeplitz_im_fockBargmann (j : ℕ) :
    toeplitz (fun u => u.im) (fockBargmann j) = fun u => -Complex.I * shiftGen j u := by
  have hu_lll : IsLLL (fun u => u * fockBargmann j u) := by
    convert isLLL_const_mul (isLLL_fockBargmann (j + 1))
      ((Real.sqrt 2 * Real.sqrt ((j : ℝ) + 1) : ℝ) : ℂ) using 1
    ext u
    exact mul_fockBargmann j u
  have him : (fun u => (u.im : ℂ) * fockBargmann j u) =
      fun u => (2 * Complex.I)⁻¹ * (u * fockBargmann j u) +
        (-(2 * Complex.I)⁻¹) * (conj u * fockBargmann j u) := by
    ext u
    have hu : (u.im : ℂ) = (2 * Complex.I)⁻¹ * (u - conj u) := by
      have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      rw [eq_inv_mul_iff_mul_eq₀ h2i]
      apply Complex.ext <;> simp <;> ring
    rw [hu]
    ring
  unfold toeplitz
  rw [him, bergProj_linear hu_lll.2 (memLp_conj_mul_fockBargmann j),
    bergProj_self hu_lll, bergProj_conj_mul_fockBargmann j]
  ext u
  dsimp only
  rw [mul_fockBargmann j u]
  have hcoeff : (2 * Complex.I)⁻¹ * (Real.sqrt 2 : ℂ) = -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hs2, h2i]
    linear_combination h2 + 2 * Complex.I_sq
  simp only [shiftGen, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv]
  linear_combination (Real.sqrt ((j : ℝ) + 1) : ℂ) * fockBargmann (j + 1) u * hcoeff -
    (Real.sqrt (j : ℝ) : ℂ) * fockBargmann (j - 1) u * hcoeff

-- Pointwise formula for a magnetic translation.
private lemma magTrans_apply (a : ℂ) (ψ : ℂ → ℂ) (z : ℂ) :
    magTrans a ψ z = Complex.exp ((z * conj a - conj z * a) / 4) * ψ (z - a) := rfl

-- Kernel intertwining identity for magnetic translations.
private lemma bergmanKernel_mul_magTrans_phase (y w z : ℂ) :
    bergmanKernel y w * Complex.exp ((w * conj z - conj w * z) / 4) =
      Complex.exp ((y * conj z - conj y * z) / 4) * bergmanKernel (y - z) (w - z) := by
  rw [bergmanKernel_eq y w, bergmanKernel_eq (y - z) (w - z),
    coherentState_eq_magTrans y, coherentState_eq_magTrans (y - z),
    magTrans_apply, magTrans_apply]
  have hsub : w - z - (y - z) = w - y := by ring
  rw [hsub, map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
  have hexp :
      Complex.exp (conj ((w * conj y - conj w * y) / 4)) *
          Complex.exp ((w * conj z - conj w * z) / 4) =
        Complex.exp ((y * conj z - conj y * z) / 4) *
          Complex.exp (conj (((w - z) * conj (y - z) - conj (w - z) * (y - z)) / 4)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_sub, map_mul, Complex.conj_conj, map_ofNat]
    ring
  linear_combination ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * conj (fockBargmann 0 (w - y)) * hexp

/-- The projection commutes with magnetic translations, and the symbol is translated. -/
theorem toeplitz_magTrans (g : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) :
    toeplitz g (magTrans z u) = magTrans z (toeplitz (fun w => g (w + z)) u) := by
  ext y
  unfold toeplitz bergProj
  rw [magTrans_apply z _ y]
  have h : (fun w => bergmanKernel y w * ((g w : ℂ) * magTrans z u w)) =
      fun w => Complex.exp ((y * conj z - conj y * z) / 4) *
        (bergmanKernel (y - z) (w - z) * ((g w : ℂ) * u (w - z))) := by
    ext w
    rw [magTrans_apply z u w]
    linear_combination (g w : ℂ) * u (w - z) * bergmanKernel_mul_magTrans_phase y w z
  rw [h, integral_const_mul, ← integral_add_right_eq_self
    (fun w => bergmanKernel (y - z) (w - z) * ((g w : ℂ) * u (w - z))) z]
  simp only [add_sub_cancel_right]

-- Expanding `‖u - t‖²` for a real shift `t`.
private lemma norm_sub_ofReal_sq (u : ℂ) (t : ℝ) :
    ‖u - (t : ℂ)‖ ^ 2 = ‖u‖ ^ 2 - 2 * u.re * t + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

-- Holomorphic auxiliary family `(u - w)^k exp(u w / 2 - w² / 4 - |u|² / 4)` for Taylor expansion.
private noncomputable def shiftAux (k : ℕ) (u w : ℂ) : ℂ :=
  (u - w) ^ k * Complex.exp (u / 2 * w - w ^ 2 / 4 - ((‖u‖ ^ 2 / 4 : ℝ) : ℂ))

-- Writing `W_t ϕ_j (u)` in terms of `shiftAux`.
private lemma magTrans_real_fockBargmann (j : ℕ) (u : ℂ) (t : ℝ) :
    magTrans (t : ℂ) (fockBargmann j) u = (fockNorm j : ℂ)⁻¹ * shiftAux j u (t : ℂ) := by
  rw [magTrans_apply, fockBargmann_eq j, shiftAux]
  have hexp :
      Complex.exp ((u * conj (t : ℂ) - conj u * (t : ℂ)) / 4) *
          Complex.exp (-((‖u - (t : ℂ)‖ ^ 2 / 4 : ℝ) : ℂ)) =
        Complex.exp (u / 2 * (t : ℂ) - (t : ℂ) ^ 2 / 4 - ((‖u‖ ^ 2 / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [norm_sub_ofReal_sq u t, Complex.conj_ofReal]
    have hu : u - conj u + 2 * (u.re : ℂ) = 2 * u := by
      apply Complex.ext <;> simp <;> ring
    push_cast
    linear_combination (t : ℂ) / 4 * hu
  calc Complex.exp ((u * conj (t : ℂ) - conj u * (t : ℂ)) / 4) *
        ((u - (t : ℂ)) ^ j / (fockNorm j : ℂ) *
          Complex.exp (-((‖u - (t : ℂ)‖ ^ 2 / 4 : ℝ) : ℂ)))
      = (fockNorm j : ℂ)⁻¹ * ((u - (t : ℂ)) ^ j *
          (Complex.exp ((u * conj (t : ℂ) - conj u * (t : ℂ)) / 4) *
            Complex.exp (-((‖u - (t : ℂ)‖ ^ 2 / 4 : ℝ) : ℂ)))) := by ring
    _ = (fockNorm j : ℂ)⁻¹ * ((u - (t : ℂ)) ^ j *
          Complex.exp (u / 2 * (t : ℂ) - (t : ℂ) ^ 2 / 4 - ((‖u‖ ^ 2 / 4 : ℝ) : ℂ))) := by
        rw [hexp]

-- Complex derivative of `shiftAux k u`.
private lemma hasDerivAt_shiftAux (k : ℕ) (u w : ℂ) :
    HasDerivAt (shiftAux k u)
      ((1 / 2 : ℂ) * shiftAux (k + 1) u w - (k : ℂ) * shiftAux (k - 1) u w) w := by
  have hpow : HasDerivAt (fun x : ℂ => (u - x) ^ k) (-(k : ℂ) * (u - w) ^ (k - 1)) w := by
    have h := ((hasDerivAt_id w).const_sub u).pow k
    have hfun : ((fun x => u - id x) ^ k : ℂ → ℂ) = fun x => (u - x) ^ k := by
      ext x; simp
    rw [hfun] at h
    convert h using 1
    simp only [id_eq]; ring
  have hE : HasDerivAt (fun x : ℂ => u / 2 * x - x ^ 2 / 4 - ((‖u‖ ^ 2 / 4 : ℝ) : ℂ))
      ((u - w) / 2) w := by
    convert (((hasDerivAt_id w).const_mul (u / 2)).sub
      (((hasDerivAt_id w).pow 2).div_const 4)).sub_const ((‖u‖ ^ 2 / 4 : ℝ) : ℂ) using 1
    · ext x; simp
    · norm_num; ring
  have hexp := (Complex.hasDerivAt_exp _).comp w hE
  have hmul := hpow.mul hexp
  have hfun : (fun x : ℂ => (u - x) ^ k) *
      (Complex.exp ∘ fun x : ℂ => u / 2 * x - x ^ 2 / 4 - ((‖u‖ ^ 2 / 4 : ℝ) : ℂ)) =
      shiftAux k u := by
    ext x; simp [shiftAux]
  rw [hfun] at hmul
  convert hmul using 1
  simp only [shiftAux, Function.comp_apply]
  rw [pow_succ]; ring

-- First real derivative of `t ↦ shiftAux j u t`.
private noncomputable def shiftAuxDeriv1 (j : ℕ) (u : ℂ) (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * shiftAux (j + 1) u (t : ℂ) - (j : ℂ) * shiftAux (j - 1) u (t : ℂ)

-- Second real derivative of `t ↦ shiftAux j u t`.
private noncomputable def shiftAuxDeriv2 (j : ℕ) (u : ℂ) (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * shiftAuxDeriv1 (j + 1) u t - (j : ℂ) * shiftAuxDeriv1 (j - 1) u t

-- `shiftAuxDeriv1` is the real derivative of `t ↦ shiftAux j u t`.
private lemma hasDerivAt_shiftAux_real (j : ℕ) (u : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => shiftAux j u (s : ℂ)) (shiftAuxDeriv1 j u t) t :=
  (hasDerivAt_shiftAux j u (t : ℂ)).comp_ofReal

-- `shiftAuxDeriv2` is the real derivative of `shiftAuxDeriv1`.
private lemma hasDerivAt_shiftAuxDeriv1 (j : ℕ) (u : ℂ) (t : ℝ) :
    HasDerivAt (shiftAuxDeriv1 j u) (shiftAuxDeriv2 j u t) t := by
  unfold shiftAuxDeriv1 shiftAuxDeriv2
  exact ((hasDerivAt_shiftAux_real (j + 1) u t).const_mul (1 / 2 : ℂ)).sub
    ((hasDerivAt_shiftAux_real (j - 1) u t).const_mul (j : ℂ))

-- `shiftAuxDeriv2 j u` is continuous in `t`.
private lemma continuous_shiftAuxDeriv2 (j : ℕ) (u : ℂ) : Continuous (shiftAuxDeriv2 j u) := by
  have hc1 : ∀ k, Continuous (shiftAuxDeriv1 k u) := fun k =>
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_shiftAuxDeriv1 k u t).continuousAt
  unfold shiftAuxDeriv2
  exact ((hc1 (j + 1)).const_mul _).sub ((hc1 (j - 1)).const_mul _)

-- At `t = 0`, `(fockNorm j)⁻¹ * shiftAuxDeriv1 j u 0` equals `shiftGen j u`.
private lemma shiftAuxDeriv1_zero (j : ℕ) (u : ℂ) :
    (fockNorm j : ℂ)⁻¹ * shiftAuxDeriv1 j u 0 = shiftGen j u := by
  unfold shiftAuxDeriv1 shiftAux shiftGen
  simp only [Complex.ofReal_zero, sub_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, zero_sub]
  rw [fockBargmann_eq (j + 1) u, fockBargmann_eq (j - 1) u]
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h1 : (fockNorm j : ℂ)⁻¹ * (1 / 2 : ℂ) =
      ((Real.sqrt ((j : ℝ) + 1) / Real.sqrt 2 : ℝ) : ℂ) / (fockNorm (j + 1) : ℂ) := by
    rw [fockNorm_succ j]
    have hsj : Real.sqrt ((j : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hfj : fockNorm j ≠ 0 := ne_of_gt (fockNorm_pos j)
    have hreal : (fockNorm j)⁻¹ * (1 / 2 : ℝ) =
        (Real.sqrt ((j : ℝ) + 1) / Real.sqrt 2) /
          (Real.sqrt 2 * Real.sqrt ((j : ℝ) + 1) * fockNorm j) := by
      field_simp [hs2, hsj, hfj]; ring_nf; rw [Real.sq_sqrt (by norm_num)]
    simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using congrArg Complex.ofReal hreal
  have h2 : (fockNorm j : ℂ)⁻¹ * (j : ℂ) =
      ((Real.sqrt (j : ℝ) / Real.sqrt 2 : ℝ) : ℂ) / (fockNorm (j - 1) : ℂ) := by
    cases j with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]; rw [fockNorm_succ m]
      have hsm : Real.sqrt ((m : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hfm : fockNorm m ≠ 0 := ne_of_gt (fockNorm_pos m)
      have hreal : (Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) * fockNorm m)⁻¹ * ((m + 1 : ℕ) : ℝ) =
          (Real.sqrt ((m + 1 : ℕ) : ℝ) / Real.sqrt 2) / fockNorm m := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hs2, hsm, hfm]
        ring_nf; rw [Real.sq_sqrt (by positivity)]
      simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_natCast] using congrArg Complex.ofReal hreal
  rw [div_eq_mul_inv (u ^ (j + 1)), div_eq_mul_inv (u ^ (j - 1))]
  rw [div_eq_mul_inv] at h1 h2
  linear_combination u ^ (j + 1) * Complex.exp (-((‖u‖ ^ 2 / 4 : ℝ) : ℂ)) * h1 -
    u ^ (j - 1) * Complex.exp (-((‖u‖ ^ 2 / 4 : ℝ) : ℂ)) * h2

-- Elementary Gaussian decay bound: `(1 + r)^n exp(-r²/4) ≤ C_n` for `r ≥ 0`.
private lemma pow_mul_exp_neg_sq_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ n * Real.exp (-(r ^ 2 / 4)) ≤
      (2 : ℝ) ^ n * (2 + (4 * ((n : ℝ) + 1)) ^ (n + 1)) := by
  set x : ℝ := r ^ 2 / 4
  have hx : 0 ≤ x := by positivity
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hexp2 : (x / ((n : ℝ) + 1)) ^ (n + 1) ≤ Real.exp x := by
    have hstep : x / ((n : ℝ) + 1) ≤ Real.exp (x / ((n : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (x / ((n : ℝ) + 1))]
    calc (x / ((n : ℝ) + 1)) ^ (n + 1)
        ≤ (Real.exp (x / ((n : ℝ) + 1))) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hstep _
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * (x / ((n : ℝ) + 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp x := by congr 1; push_cast; field_simp [ne_of_gt hm]
  have hr_pow : r ^ n ≤ 1 + r ^ (2 * (n + 1)) := by
    rcases le_total r 1 with hle | hge
    · linarith [pow_le_one₀ (n := n) hr hle, pow_nonneg hr (2 * (n + 1))]
    · linarith [pow_le_pow_right₀ hge (show n ≤ 2 * (n + 1) by omega)]
  have hr_exp : r ^ (2 * (n + 1)) ≤ (4 * ((n : ℝ) + 1)) ^ (n + 1) * Real.exp x := by
    have hrew : r ^ (2 * (n + 1)) =
        (4 * ((n : ℝ) + 1)) ^ (n + 1) * (x / ((n : ℝ) + 1)) ^ (n + 1) := by
      rw [pow_mul, ← mul_pow]; congr 1; simp only [x]; field_simp [ne_of_gt hm]
    rw [hrew]; exact mul_le_mul_of_nonneg_left hexp2 (by positivity)
  have h1 : (1 + r) ^ n ≤ (2 : ℝ) ^ n * (2 + (4 * ((n : ℝ) + 1)) ^ (n + 1)) * Real.exp x := by
    have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    calc (1 + r) ^ n ≤ (2 : ℝ) ^ n * (1 + r ^ n) := one_add_pow_le_two_pow hr n
      _ ≤ (2 : ℝ) ^ n * (2 + r ^ (2 * (n + 1))) := by nlinarith
      _ ≤ (2 : ℝ) ^ n * (2 * Real.exp x + (4 * ((n : ℝ) + 1)) ^ (n + 1) * Real.exp x) := by
            nlinarith
      _ = (2 : ℝ) ^ n * (2 + (4 * ((n : ℝ) + 1)) ^ (n + 1)) * Real.exp x := by ring
  rw [Real.exp_neg]
  calc (1 + r) ^ n * (Real.exp x)⁻¹
      ≤ ((2 : ℝ) ^ n * (2 + (4 * ((n : ℝ) + 1)) ^ (n + 1)) * Real.exp x) * (Real.exp x)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt (Real.exp_pos x)))
    _ = (2 : ℝ) ^ n * (2 + (4 * ((n : ℝ) + 1)) ^ (n + 1)) := by
        rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.exp_pos x)), mul_one]

-- Uniform polynomial decay bound on `shiftAux k u t` for `|t| ≤ 1`.
private lemma norm_shiftAux_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ) (t : ℝ), |t| ≤ 1 →
      ‖shiftAux k u (t : ℂ)‖ ≤ C * ((1 + ‖u‖) ^ 4)⁻¹ := by
  let B : ℝ := (2 : ℝ) ^ (k + 4) * (2 + (4 * (((k + 4 : ℕ) : ℝ) + 1)) ^ (k + 4 + 1))
  refine ⟨16 * B, by positivity, fun u t ht => ?_⟩
  have hre : (u / 2 * (t : ℂ) - (t : ℂ) ^ 2 / 4 - ((‖u‖ ^ 2 / 4 : ℝ) : ℂ)).re =
      -(‖u - (t : ℂ)‖ ^ 2 / 4) := by
    rw [norm_sub_ofReal_sq u t,
      show (t : ℂ) ^ 2 / 4 = ((t ^ 2 / 4 : ℝ) : ℂ) by push_cast; rfl,
      show u / 2 * (t : ℂ) = u * ((t / 2 : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm : ‖shiftAux k u (t : ℂ)‖ =
      ‖u - (t : ℂ)‖ ^ k * Real.exp (-(‖u - (t : ℂ)‖ ^ 2 / 4)) := by
    unfold shiftAux
    rw [norm_mul, norm_pow, Complex.norm_exp, hre]
  set r : ℝ := ‖u - (t : ℂ)‖
  have hr : 0 ≤ r := norm_nonneg _
  have hu_le : 1 + ‖u‖ ≤ 2 * (1 + r) := by
    have htri : ‖u‖ ≤ r + |t| := by
      calc ‖u‖ = ‖(u - (t : ℂ)) + (t : ℂ)‖ := by ring_nf
        _ ≤ ‖u - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ = r + |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hpow4 : (1 + ‖u‖) ^ 4 ≤ 16 * (1 + r) ^ 4 := by
    calc (1 + ‖u‖) ^ 4 ≤ (2 * (1 + r)) ^ 4 := pow_le_pow_left₀ (by positivity) hu_le 4
      _ = 16 * (1 + r) ^ 4 := by ring
  have hpos : 0 < (1 + ‖u‖) ^ 4 := by positivity
  rw [hnorm, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc r ^ k * Real.exp (-(r ^ 2 / 4)) * (1 + ‖u‖) ^ 4
      ≤ (1 + r) ^ k * Real.exp (-(r ^ 2 / 4)) * (16 * (1 + r) ^ 4) := by
        refine mul_le_mul ?_ hpow4 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (by linarith) k)
          (le_of_lt (Real.exp_pos _))
    _ = 16 * ((1 + r) ^ (k + 4) * Real.exp (-(r ^ 2 / 4))) := by rw [pow_add]; ring
    _ ≤ 16 * B := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_sq_le (k + 4) hr) (by norm_num)

-- Uniform polynomial decay bound on `shiftAuxDeriv1 k u t` for `|t| ≤ 1`.
private lemma norm_shiftAuxDeriv1_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ) (t : ℝ), |t| ≤ 1 →
      ‖shiftAuxDeriv1 k u t‖ ≤ C * ((1 + ‖u‖) ^ 4)⁻¹ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_shiftAux_le (k + 1)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := norm_shiftAux_le (k - 1)
  refine ⟨(1 / 2) * C₁ + (k : ℝ) * C₂, by positivity, fun u t ht => ?_⟩
  unfold shiftAuxDeriv1
  have h1 : ‖(1 / 2 : ℂ) * shiftAux (k + 1) u (t : ℂ)‖ ≤
      (1 / 2) * C₁ * ((1 + ‖u‖) ^ 4)⁻¹ := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC₁ u t ht) (by norm_num)
  have h2 : ‖(k : ℂ) * shiftAux (k - 1) u (t : ℂ)‖ ≤
      (k : ℝ) * C₂ * ((1 + ‖u‖) ^ 4)⁻¹ := by
    rw [norm_mul, show ‖(k : ℂ)‖ = (k : ℝ) by simp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC₂ u t ht) (Nat.cast_nonneg k)
  calc ‖(1 / 2 : ℂ) * shiftAux (k + 1) u (t : ℂ) - (k : ℂ) * shiftAux (k - 1) u (t : ℂ)‖
      ≤ ‖(1 / 2 : ℂ) * shiftAux (k + 1) u (t : ℂ)‖ +
          ‖(k : ℂ) * shiftAux (k - 1) u (t : ℂ)‖ := norm_sub_le _ _
    _ ≤ (1 / 2) * C₁ * ((1 + ‖u‖) ^ 4)⁻¹ + (k : ℝ) * C₂ * ((1 + ‖u‖) ^ 4)⁻¹ := add_le_add h1 h2
    _ = ((1 / 2) * C₁ + (k : ℝ) * C₂) * ((1 + ‖u‖) ^ 4)⁻¹ := by ring

-- Uniform polynomial decay bound on `shiftAuxDeriv2 j u t` for `|t| ≤ 1`.
private lemma norm_shiftAuxDeriv2_le (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ) (t : ℝ), |t| ≤ 1 →
      ‖shiftAuxDeriv2 j u t‖ ≤ C * ((1 + ‖u‖) ^ 4)⁻¹ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_shiftAuxDeriv1_le (j + 1)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := norm_shiftAuxDeriv1_le (j - 1)
  refine ⟨(1 / 2) * C₁ + (j : ℝ) * C₂, by positivity, fun u t ht => ?_⟩
  unfold shiftAuxDeriv2
  have h1 : ‖(1 / 2 : ℂ) * shiftAuxDeriv1 (j + 1) u t‖ ≤
      (1 / 2) * C₁ * ((1 + ‖u‖) ^ 4)⁻¹ := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC₁ u t ht) (by norm_num)
  have h2 : ‖(j : ℂ) * shiftAuxDeriv1 (j - 1) u t‖ ≤
      (j : ℝ) * C₂ * ((1 + ‖u‖) ^ 4)⁻¹ := by
    rw [norm_mul, show ‖(j : ℂ)‖ = (j : ℝ) by simp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC₂ u t ht) (Nat.cast_nonneg j)
  calc ‖(1 / 2 : ℂ) * shiftAuxDeriv1 (j + 1) u t - (j : ℂ) * shiftAuxDeriv1 (j - 1) u t‖
      ≤ ‖(1 / 2 : ℂ) * shiftAuxDeriv1 (j + 1) u t‖ +
          ‖(j : ℂ) * shiftAuxDeriv1 (j - 1) u t‖ := norm_sub_le _ _
    _ ≤ (1 / 2) * C₁ * ((1 + ‖u‖) ^ 4)⁻¹ + (j : ℝ) * C₂ * ((1 + ‖u‖) ^ 4)⁻¹ := add_le_add h1 h2
    _ = ((1 / 2) * C₁ + (j : ℝ) * C₂) * ((1 + ‖u‖) ^ 4)⁻¹ := by ring

-- Second-order Taylor remainder bound from a uniform bound on the second derivative.
private lemma taylor_second_order {f f' f'' : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : ∀ s, HasDerivAt f' (f'' s) s)
    (hc'' : Continuous f'') (hbound : ∀ s, |s| ≤ 1 → ‖f'' s‖ ≤ M)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖f t - f 0 - (t : ℂ) * f' 0‖ ≤ M * t ^ 2 := by
  have hc' : Continuous f' := continuous_iff_continuousAt.mpr fun s => (hf' s).continuousAt
  have huIcc_abs : ∀ {a x : ℝ}, x ∈ Set.uIcc 0 a → |x| ≤ |a| := by
    intro a x hx
    simp only [Set.uIcc, Set.mem_Icc] at hx
    rcases le_total 0 a with ha | ha
    · rw [min_eq_left ha, max_eq_right ha] at hx
      rw [abs_of_nonneg hx.1, abs_of_nonneg ha]; exact hx.2
    · rw [min_eq_right ha, max_eq_left ha] at hx
      rw [abs_of_nonpos hx.2, abs_of_nonpos ha]; linarith [hx.1]
  have hf'_bound : ∀ s ∈ Set.uIoc 0 t, ‖f' s - f' 0‖ ≤ M * |t| := by
    intro s hs
    have hs1 : |s| ≤ |t| := huIcc_abs (Set.Ioc_subset_Icc_self hs)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun r _ => hf' r) (hc''.intervalIntegrable 0 s)
    rw [← hint]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := M)
      (fun r hr => hbound r (le_trans (huIcc_abs (Set.Ioc_subset_Icc_self hr)) (le_trans hs1 ht)))
    rw [sub_zero] at hnorm
    exact le_trans hnorm (mul_le_mul_of_nonneg_left hs1 hM)
  let h : ℝ → ℂ := fun s => f s - (s : ℂ) * f' 0
  have hh : ∀ s, HasDerivAt h (f' s - f' 0) s := fun s => by
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * f' 0) (f' 0) s := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const (f' 0)).comp_ofReal
    exact (hf s).sub hlin
  have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hh s) ((hc'.sub continuous_const).intervalIntegrable 0 t)
  have hdiff : h t - h 0 = f t - f 0 - (t : ℂ) * f' 0 := by simp [h]; ring
  rw [← hdiff, ← hint2]
  have hnorm2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := M * |t|) hf'_bound
  rw [sub_zero, mul_assoc, ← sq, sq_abs] at hnorm2
  exact hnorm2

-- Magnetic translation by zero is the identity.
private lemma magTrans_zero (ψ : ℂ → ℂ) : magTrans 0 ψ = ψ := by
  ext w
  rw [magTrans_apply]
  simp

/-- `W_t ϕ_j = ϕ_j + t D ϕ_j + O(t²)` in `L²`. -/
theorem norm_magTrans_sub_le (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
    Real.sqrt (braket (fun u => magTrans (t : ℂ) (fockBargmann j) u - fockBargmann j u -
        (t : ℂ) * shiftGen j u)
      (fun u => magTrans (t : ℂ) (fockBargmann j) u - fockBargmann j u -
        (t : ℂ) * shiftGen j u)).re ≤ C * t ^ 2 := by
  obtain ⟨c, hc_pos, hc⟩ := memLp_of_conc
  obtain ⟨M, hM_pos, hM⟩ := norm_shiftAuxDeriv2_le j
  have hfn_pos : 0 < fockNorm j := fockNorm_pos j
  refine ⟨c * ((fockNorm j)⁻¹ * M), by positivity, fun t ht => ?_⟩
  let r : ℂ → ℂ := fun u =>
    magTrans (t : ℂ) (fockBargmann j) u - fockBargmann j u - (t : ℂ) * shiftGen j u
  have hconc : Conc 4 ((fockNorm j)⁻¹ * M * t ^ 2) 0 r := by
    intro u
    have h0 : fockBargmann j u = (fockNorm j : ℂ)⁻¹ * shiftAux j u ((0 : ℝ) : ℂ) := by
      have := magTrans_real_fockBargmann j u 0
      simpa [magTrans_zero] using this
    have hreq : r u = (fockNorm j : ℂ)⁻¹ *
        (shiftAux j u (t : ℂ) - shiftAux j u ((0 : ℝ) : ℂ) - (t : ℂ) * shiftAuxDeriv1 j u 0) := by
      simp only [r]
      rw [magTrans_real_fockBargmann j u t, h0, ← shiftAuxDeriv1_zero j u]
      ring
    have htay := taylor_second_order (M := M * ((1 + ‖u‖) ^ 4)⁻¹) (by positivity)
      (hasDerivAt_shiftAux_real j u) (hasDerivAt_shiftAuxDeriv1 j u)
      (continuous_shiftAuxDeriv2 j u) (fun s hs => hM u s hs) ht
    rw [hreq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hfn_pos),
      sub_zero]
    calc (fockNorm j)⁻¹ * ‖shiftAux j u (t : ℂ) - shiftAux j u ((0 : ℝ) : ℂ) -
            (t : ℂ) * shiftAuxDeriv1 j u 0‖
        ≤ (fockNorm j)⁻¹ * (M * ((1 + ‖u‖) ^ 4)⁻¹ * t ^ 2) :=
          mul_le_mul_of_nonneg_left htay (inv_nonneg.mpr (le_of_lt hfn_pos))
      _ = (fockNorm j)⁻¹ * M * t ^ 2 * ((1 + ‖u‖) ^ 4)⁻¹ := by ring
  have hcont : Continuous r :=
    (((isLLL_magTrans (isLLL_fockBargmann j) (t : ℂ)).continuous.sub
      (isLLL_fockBargmann j).continuous).sub (continuous_const.mul (isLLL_shiftGen j).continuous))
  have hbound := (hc 0 ((fockNorm j)⁻¹ * M * t ^ 2) r (by positivity) hconc
    hcont.aestronglyMeasurable).2
  simpa [mul_assoc] using hbound

-- Real scalar multiplication on a complex C*-algebra agrees with complex scalar multiplication.
private lemma ofReal_smul_eq {𝔅 : Type} [CStarAlgebra 𝔅] (r : ℝ) (x : 𝔅) :
    (r : ℂ) • x = r • x := by
  rw [show (r : ℂ) = algebraMap ℝ ℂ r from rfl, algebraMap_smul]

-- The adjoint map as a real continuous linear map on a C*-algebra.
private def starCLM {𝔅 : Type} [CStarAlgebra 𝔅] : 𝔅 →L[ℝ] 𝔅 where
  toFun := star
  map_add' := star_add
  map_smul' r x := by
    rw [RingHom.id_apply, ← ofReal_smul_eq, ← ofReal_smul_eq, star_smul, Complex.star_def,
      Complex.conj_ofReal]
  cont := continuous_star

-- Composition law for magnetic translations: `W_{z+a} = ζ(z,a) W_z W_a`.
private lemma magTrans_add_eq (z a : ℂ) (ψ : ℂ → ℂ) :
    magTrans (z + a) ψ =
      fun w => Complex.exp ((z * conj a - conj z * a) / 4) * magTrans z (magTrans a ψ) w := by
  ext w
  simp only [magTrans_apply]
  have hsub : w - (z + a) = w - z - a := by ring
  rw [hsub]
  have hexp :
      Complex.exp ((w * conj (z + a) - conj w * (z + a)) / 4) =
        Complex.exp ((z * conj a - conj z * a) / 4) *
          (Complex.exp ((w * conj z - conj w * z) / 4) *
            Complex.exp (((w - z) * conj a - conj (w - z) * a) / 4)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_add, map_sub]
    ring
  rw [hexp]
  ring

namespace SlotFermions

variable {𝔅 : Type} [CStarAlgebra 𝔅] (F : SlotFermions 𝔅) {η : ℝ → ℝ} (hη : IsCutoff η)

-- A finite linear combination of fermion annihilation modes squares to zero.
private lemma finset_sum_a_mul_self (c : Slot → ℂ) (s : Finset Slot) :
    (∑ x ∈ s, c x • F.a x) * (∑ x ∈ s, c x • F.a x) = 0 := by
  set S : 𝔅 := ∑ x ∈ s, c x • F.a x
  have hmul : S * S = ∑ x ∈ s, ∑ y ∈ s, (c x * c y) • (F.a x * F.a y) := by
    simp only [S]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => smul_mul_smul_comm _ _ _ _
  have h2 : (2 : ℂ) • (S * S) = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    calc S * S + S * S
        = ∑ x ∈ s, ∑ y ∈ s, (c x * c y) • (F.a x * F.a y) +
          ∑ y ∈ s, ∑ x ∈ s, (c y * c x) • (F.a y * F.a x) := by rw [hmul]
      _ = ∑ x ∈ s, ∑ y ∈ s, (c x * c y) • (F.a x * F.a y) +
          ∑ x ∈ s, ∑ y ∈ s, (c x * c y) • (F.a y * F.a x) := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [mul_comm (c y) (c x)]
      _ = ∑ x ∈ s, ∑ y ∈ s, (c x * c y) • (F.a x * F.a y + F.a y * F.a x) := by
            simp only [← Finset.sum_add_distrib, ← smul_add]
      _ = 0 := by simp [F.anti]
  have := congrArg ((2 : ℂ)⁻¹ • ·) h2
  simpa [smul_smul] using this

-- Anticommutator of a finite linear combination of fermion modes with its adjoint.
private lemma finset_sum_a_car (c : Slot → ℂ) (s : Finset Slot) :
    (∑ x ∈ s, c x • F.a x) * star (∑ x ∈ s, c x • F.a x) +
      star (∑ x ∈ s, c x • F.a x) * (∑ x ∈ s, c x • F.a x) =
      ((∑ x ∈ s, ‖c x‖ ^ 2 : ℝ) : ℂ) • (1 : 𝔅) := by
  have hstar : star (∑ x ∈ s, c x • F.a x) = ∑ x ∈ s, conj (c x) • star (F.a x) := by
    simp only [star_sum, star_smul, starRingEnd_apply]
  have h1 : (∑ x ∈ s, c x • F.a x) * (∑ y ∈ s, conj (c y) • star (F.a y)) =
      ∑ x ∈ s, ∑ y ∈ s, (c x * conj (c y)) • (F.a x * star (F.a y)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => smul_mul_smul_comm _ _ _ _
  have h2 : (∑ y ∈ s, conj (c y) • star (F.a y)) * (∑ x ∈ s, c x • F.a x) =
      ∑ y ∈ s, ∑ x ∈ s, (conj (c y) * c x) • (star (F.a y) * F.a x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => smul_mul_smul_comm _ _ _ _
  rw [hstar]
  calc (∑ x ∈ s, c x • F.a x) * (∑ y ∈ s, conj (c y) • star (F.a y)) +
        (∑ y ∈ s, conj (c y) • star (F.a y)) * (∑ x ∈ s, c x • F.a x)
      = ∑ x ∈ s, ∑ y ∈ s, (c x * conj (c y)) • (F.a x * star (F.a y)) +
        ∑ y ∈ s, ∑ x ∈ s, (conj (c y) * c x) • (star (F.a y) * F.a x) := by rw [h1, h2]
    _ = ∑ x ∈ s, ∑ y ∈ s, (c x * conj (c y)) • (F.a x * star (F.a y)) +
        ∑ x ∈ s, ∑ y ∈ s, (c x * conj (c y)) • (star (F.a y) * F.a x) := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [mul_comm (conj (c y)) (c x)]
    _ = ∑ x ∈ s, ∑ y ∈ s, (c x * conj (c y)) • (F.a x * star (F.a y) + star (F.a y) * F.a x) := by
          simp only [← Finset.sum_add_distrib, ← smul_add]
    _ = ∑ x ∈ s, (c x * conj (c x)) • (1 : 𝔅) :=
          Finset.sum_congr rfl fun x hx => by
            simp only [F.car, smul_ite, smul_zero, Finset.sum_ite_eq, if_pos hx]
    _ = ((∑ x ∈ s, ‖c x‖ ^ 2 : ℝ) : ℂ) • (1 : 𝔅) := by
          rw [← Finset.sum_smul, Complex.ofReal_sum]
          congr 1
          exact Finset.sum_congr rfl fun x _ => by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

-- C*-norm bound for a finite linear combination of fermion modes.
private lemma norm_finset_sum_a_sq_le (c : Slot → ℂ) (s : Finset Slot) :
    ‖∑ x ∈ s, c x • F.a x‖ ^ 2 ≤ ∑ x ∈ s, ‖c x‖ ^ 2 := by
  set S : 𝔅 := ∑ x ∈ s, c x • F.a x
  set T : 𝔅 := star S * S
  set r : ℝ := ∑ x ∈ s, ‖c x‖ ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSS : S * S = 0 := finset_sum_a_mul_self F c s
  have hcar : S * star S + T = (r : ℂ) • (1 : 𝔅) := finset_sum_a_car F c s
  have hTT : T * T = (r : ℂ) • T := by
    have h1 : S * star S = (r : ℂ) • (1 : 𝔅) - T := eq_sub_of_add_eq hcar
    calc T * T = star S * (S * star S) * S := by simp only [T, mul_assoc]
      _ = star S * ((r : ℂ) • (1 : 𝔅) - T) * S := by rw [h1]
      _ = (r : ℂ) • (star S * S) - star S * (star S * S) * S := by
            simp only [T, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
      _ = (r : ℂ) • T - (star S * star S) * (S * S) := by simp only [T, mul_assoc]
      _ = (r : ℂ) • T := by rw [hSS, mul_zero, sub_zero]
  have hT_star : star T = T := by simp [T]
  have hT_sq : ‖T‖ * ‖T‖ = r * ‖T‖ := by
    rw [← CStarRing.norm_star_mul_self, hT_star, hTT, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr]
  have hT_le : ‖T‖ ≤ r := by
    by_cases h0 : ‖T‖ = 0
    · linarith
    · exact le_of_eq (mul_right_cancel₀ h0 hT_sq)
  rw [sq, ← CStarRing.norm_star_mul_self]
  exact hT_le

include hη in
-- Square-summable coefficients give a norm-summable field series.
private lemma summable_field_aux {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    Summable fun x : Slot => braket ψ (atomFn η x) • F.a x := by
  have hc : Summable fun x : Slot => ‖braket ψ (atomFn η x)‖ ^ 2 := summable_frame hη hψ
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hc (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t ht => ?_⟩
  have h1 : ‖∑ x ∈ t, ‖braket ψ (atomFn η x)‖ ^ 2‖ < ε ^ 2 := hs t ht
  have h2 : ∑ x ∈ t, ‖braket ψ (atomFn η x)‖ ^ 2 < ε ^ 2 := by
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
  have h3 : ‖∑ x ∈ t, braket ψ (atomFn η x) • F.a x‖ ^ 2 < ε ^ 2 :=
    lt_of_le_of_lt (norm_finset_sum_a_sq_le F _ t) h2
  nlinarith [norm_nonneg (∑ x ∈ t, braket ψ (atomFn η x) • F.a x)]

include hη in
-- Norm bound `‖c(ψ)‖ ≤ √(Re ⟨ψ, ψ⟩)` for `ψ ∈ H_LLL`.
private lemma norm_field_le_aux {ψ : ℂ → ℂ} (hψ : IsLLL ψ) :
    ‖F.field η ψ‖ ≤ Real.sqrt (braket ψ ψ).re := by
  have hc : Summable fun x : Slot => ‖braket ψ (atomFn η x)‖ ^ 2 := summable_frame hη hψ
  have hHas : HasSum (fun x : Slot => braket ψ (atomFn η x) • F.a x) (F.field η ψ) :=
    (summable_field_aux F hη hψ).hasSum
  have htsum : (∑' x : Slot, ‖braket ψ (atomFn η x)‖ ^ 2) = (braket ψ ψ).re := by
    have hre : HasSum (fun x : Slot => (braket ψ (atomFn η x) * conj (braket ψ (atomFn η x))).re)
        (braket ψ ψ).re :=
      (hasSum_frame hη hψ hψ).map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
    have heq : (fun x : Slot => (braket ψ (atomFn η x) * conj (braket ψ (atomFn η x))).re) =
        fun x : Slot => ‖braket ψ (atomFn η x)‖ ^ 2 := by
      ext x
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [heq] at hre
    exact hre.tsum_eq
  have hsq : ‖F.field η ψ‖ ^ 2 ≤ (braket ψ ψ).re := by
    rw [← htsum]
    have htend : Tendsto (fun s : Finset Slot => ‖∑ x ∈ s, braket ψ (atomFn η x) • F.a x‖ ^ 2)
        atTop (𝓝 (‖F.field η ψ‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto _).comp hHas
    refine le_of_tendsto htend (Eventually.of_forall fun s => ?_)
    exact le_trans (norm_finset_sum_a_sq_le F _ s) (hc.sum_le_tsum s fun _ _ => sq_nonneg _)
  exact Real.le_sqrt_of_sq_le hsq

include hη in
/-- The smeared fields of `H_LLL` depend on the function in a conjugate-linear way. -/
theorem field_sub_smul {u v : ℂ → ℂ} (hu : IsLLL u) (hv : IsLLL v) (c : ℂ) :
    IsLLL (fun w => u w + c * v w) ∧
      F.field η (fun w => u w + c * v w) = F.field η u + conj c • F.field η v := by
  refine ⟨isLLL_add_mul hu hv c, ?_⟩
  have hu_sum : HasSum (fun x : Slot => braket u (atomFn η x) • F.a x) (F.field η u) :=
    (summable_field_aux F hη hu).hasSum
  have hv_sum : HasSum (fun x : Slot => braket v (atomFn η x) • F.a x) (F.field η v) :=
    (summable_field_aux F hη hv).hasSum
  have hcomb := hu_sum.add (hv_sum.const_smul (conj c))
  have hterm : (fun x : Slot => braket (fun w => u w + c * v w) (atomFn η x) • F.a x) =
      fun x : Slot => braket u (atomFn η x) • F.a x + conj c • (braket v (atomFn η x) • F.a x) := by
    ext x
    have hbr : braket (fun w => u w + c * v w) (atomFn η x) =
        braket u (atomFn η x) + conj c * braket v (atomFn η x) := by
      unfold braket
      have heq : (fun w => conj (u w + c * v w) * atomFn η x w) =
          fun w => conj (u w) * atomFn η x w + conj c * (conj (v w) * atomFn η x w) := by
        ext w; simp only [map_add, map_mul]; ring
      rw [heq, integral_add (integrable_conj_mul hu.2 (isLLL_atomFn hη x).2)
        ((integrable_conj_mul hv.2 (isLLL_atomFn hη x).2).const_mul (conj c)),
        integral_const_mul]
    rw [hbr, add_smul, mul_smul]
  unfold field
  rw [hterm]
  exact hcomb.tsum_eq

include hη in
-- Conjugate-homogeneity of the smeared field on `H_LLL`.
private lemma field_smul_aux {v : ℂ → ℂ} (hv : IsLLL v) (c : ℂ) :
    F.field η (fun w => c * v w) = conj c • F.field η v := by
  have h0_lll : IsLLL (fun _ : ℂ => (0 : ℂ)) := by
    simpa using isLLL_const_mul (isLLL_fockBargmann 0) 0
  have h0_field : F.field η (fun _ => 0) = 0 := by
    unfold field braket
    simp
  have h := (F.field_sub_smul hη h0_lll hv c).2
  simpa [h0_field] using h

include hη in
-- Second-order norm bound for the remainder of `c(W_z W_t ϕ_j)`.
private lemma norm_field_magTrans_sub_le (j : ℕ) (z : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann j))) -
        F.field η (magTrans z (fockBargmann j)) -
        t • F.field η (magTrans z (shiftGen j))‖ ≤ C * t ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := norm_magTrans_sub_le j
  refine ⟨C, hC_pos, fun t ht => ?_⟩
  let r : ℂ → ℂ := fun u =>
    magTrans (t : ℂ) (fockBargmann j) u - fockBargmann j u - (t : ℂ) * shiftGen j u
  have hr_lll : IsLLL r := by
    have h1 := isLLL_add_mul (isLLL_magTrans (isLLL_fockBargmann j) (t : ℂ))
      (isLLL_fockBargmann j) (-1)
    convert isLLL_add_mul h1 (isLLL_shiftGen j) (-(t : ℂ)) using 1
    ext u; simp only [r]; ring
  have hfield : F.field η (magTrans z r) =
      F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann j))) -
        F.field η (magTrans z (fockBargmann j)) -
        t • F.field η (magTrans z (shiftGen j)) := by
    have h1 := F.field_sub_smul hη
      (isLLL_magTrans (isLLL_magTrans (isLLL_fockBargmann j) (t : ℂ)) z)
      (isLLL_magTrans (isLLL_fockBargmann j) z) (-1)
    have h2 := (F.field_sub_smul hη h1.1 (isLLL_magTrans (isLLL_shiftGen j) z) (-(t : ℂ))).2
    have hlin : magTrans z r = fun u =>
        (fun w => magTrans z (magTrans (t : ℂ) (fockBargmann j)) w +
          (-1 : ℂ) * magTrans z (fockBargmann j) w) u +
          (-(t : ℂ)) * magTrans z (shiftGen j) u := by
      ext u; simp only [r, magTrans_apply]; ring
    rw [hlin, h2, h1.2]
    simp only [map_neg, map_one, Complex.conj_ofReal, neg_smul, one_smul, ofReal_smul_eq]
    abel
  rw [← hfield]
  calc ‖F.field η (magTrans z r)‖
      ≤ Real.sqrt (braket (magTrans z r) (magTrans z r)).re :=
        norm_field_le_aux F hη (isLLL_magTrans hr_lll z)
    _ = Real.sqrt (braket r r).re := by rw [braket_magTrans hr_lll hr_lll z]
    _ ≤ C * t ^ 2 := hC t ht

include hη in
/-- The translated fields are differentiable: up to a phase factor of norm one,
`c(W_{z+t} ϕ_j)` has the derivative `c(W_z D ϕ_j)` at `t = 0`. -/
theorem hasDerivAt_field_magTrans (j : ℕ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann j))))
      (F.field η (magTrans z (shiftGen j))) 0 := by
  obtain ⟨C, hC_pos, hC⟩ := norm_field_magTrans_sub_le F hη j z
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hδ : 0 < min 1 (c / C) := lt_min zero_lt_one (div_pos hc hC_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have ht1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
  have htc : |t| ≤ c / C := le_of_lt (lt_of_lt_of_le ht (min_le_right _ _))
  have hnorm : ‖F.field η (magTrans z (magTrans ((0 + t : ℝ) : ℂ) (fockBargmann j))) -
      F.field η (magTrans z (magTrans ((0 : ℝ) : ℂ) (fockBargmann j))) -
      t • F.field η (magTrans z (shiftGen j))‖ ≤ C * t ^ 2 := by
    rw [zero_add, Complex.ofReal_zero, magTrans_zero]
    exact hC t ht1
  have hmul : C * t ^ 2 ≤ c * |t| := by
    rw [← sq_abs, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hC_pos).mp htc) (abs_nonneg t)
  simpa [Real.norm_eq_abs] using le_trans hnorm hmul

include hη in
-- At `λ = 0`, `density 0 φ (z + t)` cancels the magnetic translation phase.
private lemma density_zero_eq (φ : ℂ → ℝ) (z : ℂ) (t : ℝ) :
    F.density η 0 φ (z + t) =
      ((1 / Real.pi : ℝ) : ℂ) •
        (star (F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 1))) *
            F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 0)))) *
          (F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 1))) *
            F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 0))))) := by
  let ζ : ℂ := Complex.exp ((z * conj (t : ℂ) - conj z * (t : ℂ)) / 4)
  have hζ : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_magTrans_phase (t : ℂ) z]
    norm_num
  have hstep : ∀ j : ℕ, F.field η (magTrans (z + (t : ℂ)) (fockBargmann j)) =
      conj ζ • F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann j))) := fun j => by
    rw [magTrans_add_eq z (t : ℂ) (fockBargmann j)]
    exact field_smul_aux F hη (isLLL_magTrans (isLLL_magTrans (isLLL_fockBargmann j) (t : ℂ)) z) ζ
  have hpair : F.pairField η (z + (t : ℂ)) =
      (conj ζ * conj ζ) • (F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 1))) *
        F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 0)))) := by
    unfold pairField
    rw [hstep 1, hstep 0, smul_mul_smul_comm]
  unfold density
  rw [hpair, zero_div, zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
  congr 1
  rw [star_smul, smul_mul_smul_comm]
  have hunit : star (conj ζ * conj ζ) * (conj ζ * conj ζ) = 1 := by
    simp only [Complex.star_def, map_mul, Complex.conj_conj]
    calc ζ * ζ * (conj ζ * conj ζ) = (ζ * conj ζ) * (ζ * conj ζ) := by ring
      _ = 1 := by rw [hζ, mul_one]
  rw [hunit, one_smul]

include hη in
-- `-current 0 φ Im z` matches the derivative of `π⁻¹ P* P` at `t = 0`.
private lemma neg_current_im_eq (φ : ℂ → ℝ) (z : ℂ) :
    -F.current η 0 φ (fun u => u.im) z =
      ((1 / Real.pi : ℝ) : ℂ) •
        (star (F.field η (magTrans z (shiftGen 1)) * F.field η (magTrans z (fockBargmann 0)) +
            F.field η (magTrans z (fockBargmann 1)) * F.field η (magTrans z (shiftGen 0))) *
            F.pairField η z +
          star (F.pairField η z) *
            (F.field η (magTrans z (shiftGen 1)) * F.field η (magTrans z (fockBargmann 0)) +
              F.field η (magTrans z (fockBargmann 1)) * F.field η (magTrans z (shiftGen 0)))) := by
  have hstep : ∀ j : ℕ,
      F.field η (toeplitz (fun u => u.im - z.im) (magTrans z (fockBargmann j))) =
        Complex.I • F.field η (magTrans z (shiftGen j)) := fun j => by
    rw [toeplitz_magTrans]
    have him : (fun w : ℂ => (w + z).im - z.im) = fun w => w.im := by ext w; simp
    rw [him, toeplitz_im_fockBargmann]
    have hpull : magTrans z (fun u => -Complex.I * shiftGen j u) =
        fun u => -Complex.I * magTrans z (shiftGen j) u := by
      ext u; simp only [magTrans_apply]; ring
    rw [hpull, field_smul_aux F hη (isLLL_magTrans (isLLL_shiftGen j) z) (-Complex.I)]
    simp [Complex.conj_I]
  set P' : 𝔅 :=
    F.field η (magTrans z (shiftGen 1)) * F.field η (magTrans z (fockBargmann 0)) +
      F.field η (magTrans z (fockBargmann 1)) * F.field η (magTrans z (shiftGen 0))
  have hcomm : F.pairFieldComm η (fun u => u.im - z.im) z = Complex.I • P' := by
    unfold pairFieldComm
    rw [hstep 1, hstep 0]
    simp only [P', smul_mul_assoc, mul_smul_comm, smul_add]
  unfold current
  rw [hcomm, zero_div, zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
  have hstarI : star (Complex.I • P') = (-Complex.I) • star P' := by
    rw [star_smul, Complex.star_def, Complex.conj_I]
  rw [hstarI, mul_smul_comm, smul_mul_assoc, neg_smul, sub_neg_eq_add, ← smul_add,
    smul_smul, smul_smul, ← neg_smul]
  have hcoeff : -(Complex.I * ((1 / Real.pi : ℝ) : ℂ) * Complex.I) = ((1 / Real.pi : ℝ) : ℂ) := by
    linear_combination -((1 / Real.pi : ℝ) : ℂ) * Complex.I_sq
  rw [hcoeff, add_comm]

include hη in
/-- **The current of the linear step is a total derivative**, `j_z^ℓ = -∂h_z/∂z₁` for `ℓ(u) = u₂`. -/
theorem hasDerivAt_density (φ : ℂ → ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => F.density η 0 φ (z + t)) (-F.current η 0 φ (fun u => u.im) z) 0 := by
  have h1 := F.hasDerivAt_field_magTrans hη 1 z
  have h0 := F.hasDerivAt_field_magTrans hη 0 z
  have hP := h1.mul h0
  have hPstar : HasDerivAt
      (fun t : ℝ => star (F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 1))) *
        F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 0)))))
      (star (F.field η (magTrans z (shiftGen 1)) *
          F.field η (magTrans z (magTrans ((0 : ℝ) : ℂ) (fockBargmann 0))) +
        F.field η (magTrans z (magTrans ((0 : ℝ) : ℂ) (fockBargmann 1))) *
          F.field η (magTrans z (shiftGen 0)))) 0 :=
    (starCLM (𝔅 := 𝔅)).hasFDerivAt.comp_hasDerivAt 0 hP
  have hmul := (hPstar.mul hP).const_smul (1 / Real.pi : ℝ)
  have hfun : ((1 / Real.pi : ℝ) •
      ((fun t : ℝ => star (F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 1))) *
          F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 0))))) *
        ((fun t : ℝ => F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 1)))) *
          fun t : ℝ => F.field η (magTrans z (magTrans (t : ℂ) (fockBargmann 0)))))) =
      fun t : ℝ => F.density η 0 φ (z + t) := by
    ext t
    simp only [Pi.smul_apply, Pi.mul_apply]
    rw [density_zero_eq F hη φ z t, ofReal_smul_eq]
  rw [hfun] at hmul
  convert hmul using 1
  rw [neg_current_im_eq F hη φ z, ofReal_smul_eq]
  simp only [Pi.mul_apply, Complex.ofReal_zero, magTrans_zero, pairField]

end SlotFermions

end LaughlinFQHE.Plane
