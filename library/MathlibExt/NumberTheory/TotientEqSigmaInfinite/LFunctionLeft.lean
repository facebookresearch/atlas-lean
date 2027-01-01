/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.ZMod
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LFunctionBound
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LocalZeros
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PolyaVinogradov
import MathlibExt.Analysis.SpecialFunctions.Gamma.StripUpperBound
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis

/-!
# Dirichlet `L`-functions to prime moduli left of the critical strip

The functional equation for `L(1 - z, χ)` when `re z > 0` holds for primitive characters `χ`
of nonzero modulus with `χ 0 = 0`, in particular for nontrivial characters of prime modulus.
For nontrivial characters of prime modulus we give a polynomial bound for `L(s, χ)` on
`re s ≥ -5 / 2`. For every character of nonzero modulus, `‖L(s, χ)‖ ≥ 1 / 4` on `re s = 2`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

/-- There are `C > 0` and a natural `n` such that `‖Γ(7/2 + i t)‖ e ^ (π |t| / 2) ≤ C (|t| + 2) ^ n`
for every real `t`. -/
private lemma norm_Gamma_seven_halves_mul_exp_le : ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ t : ℝ,
    ‖Complex.Gamma (7 / 2 + t * Complex.I)‖ * Real.exp (Real.pi * |t| / 2) ≤
      C * (|t| + 2) ^ n := by
  obtain ⟨C, A, hC, -, h⟩ :=
    Complex.exists_norm_Gamma_le_mul_rpow_mul_exp (7 / 2) (7 / 2) (by norm_num)
  have hΓ : 0 < Real.Gamma (7 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  set G := Real.Gamma (7 / 2) * Real.exp (Real.pi / 2) with hGdef
  have hG : 0 < G := mul_pos hΓ (Real.exp_pos _)
  refine ⟨C + G, by positivity, ⌈A⌉₊, fun t => ?_⟩
  set s : ℂ := 7 / 2 + t * Complex.I with hs
  have hsre : s.re = 7 / 2 := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have ht2 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hpow1 : 1 ≤ (|t| + 2) ^ ⌈A⌉₊ := one_le_pow₀ ht2
  rcases le_or_gt 1 |t| with ht | ht
  · have hg := h s (le_of_eq hsre.symm) (le_of_eq hsre) (by rw [hsim]; exact ht)
    rw [hsim] at hg
    have he : Real.exp (-(Real.pi / 2) * |t|) * Real.exp (Real.pi * |t| / 2) = 1 := by
      rw [← Real.exp_add, show -(Real.pi / 2) * |t| + Real.pi * |t| / 2 = 0 by ring,
        Real.exp_zero]
    have hA' : |t| ^ A ≤ (|t| + 2) ^ ⌈A⌉₊ := by
      calc |t| ^ A ≤ |t| ^ (⌈A⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil A)
        _ = |t| ^ ⌈A⌉₊ := Real.rpow_natCast _ _
        _ ≤ (|t| + 2) ^ ⌈A⌉₊ := pow_le_pow_left₀ (abs_nonneg t) (by linarith) _
    calc ‖Complex.Gamma s‖ * Real.exp (Real.pi * |t| / 2)
        ≤ C * |t| ^ A * Real.exp (-(Real.pi / 2) * |t|) * Real.exp (Real.pi * |t| / 2) :=
          mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
      _ = C * |t| ^ A := by rw [mul_assoc, he, mul_one]
      _ ≤ C * (|t| + 2) ^ ⌈A⌉₊ := mul_le_mul_of_nonneg_left hA' hC
      _ ≤ (C + G) * (|t| + 2) ^ ⌈A⌉₊ := by nlinarith
  · have hg := MetaMathlibExt.norm_Gamma_le_Gamma_re (s := s) (by rw [hsre]; norm_num)
    rw [hsre] at hg
    have he : Real.exp (Real.pi * |t| / 2) ≤ Real.exp (Real.pi / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, abs_nonneg t])
    calc ‖Complex.Gamma s‖ * Real.exp (Real.pi * |t| / 2) ≤ G :=
          mul_le_mul hg he (Real.exp_pos _).le hΓ.le
      _ ≤ (C + G) * (|t| + 2) ^ ⌈A⌉₊ := by nlinarith

/-- The functional equation for a primitive character `χ` modulo `r ≠ 0` with `χ 0 = 0`, for
`re z > 0`: `L(1 - z, χ)` equals
`r ^ (z - 1) (2 π) ^ (-z) Γ(z) (τ(χ) L(z, χ⁻¹)) (χ⁻¹(-1) e ^ (π i z / 2) + e ^ (-π i z / 2))`. -/
theorem LFunction_one_sub_eq {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hχ0 : χ 0 = 0) {z : ℂ} (hz : 0 < z.re) :
    χ.LFunction (1 - z) = (r : ℂ) ^ (z - 1) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
      (gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction z) *
      (χ⁻¹ (-1) * Complex.exp (Real.pi * Complex.I * z / 2) +
        Complex.exp (-Real.pi * Complex.I * z / 2)) := by
  have hzn : ∀ n : ℕ, z ≠ -n := fun n h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hFE := ZMod.LFunction_one_sub (χ : ZMod r → ℂ) hzn (Or.inl hχ0)
  set τ := gaussSum χ ZMod.stdAddChar with hτ
  have hF1 : ZMod.dft (χ : ZMod r → ℂ) = fun k => χ⁻¹ (-1) * τ * χ⁻¹ k := by
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, ← neg_one_mul k, map_mul]
    ring
  have hF2 : ZMod.dft (fun x => (χ : ZMod r → ℂ) (-x)) = fun k => τ * χ⁻¹ k := by
    rw [ZMod.dft_comp_neg]
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg]
    ring
  have hlin : ∀ (c : ℂ) (Ψ : ZMod r → ℂ),
      ZMod.LFunction (fun k => c * Ψ k) z = c * ZMod.LFunction Ψ z := by
    intro c Ψ
    simp only [ZMod.LFunction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hF1, hF2, hlin, hlin] at hFE
  have hLdef : ZMod.LFunction (fun k => χ⁻¹ k) z = χ⁻¹.LFunction z := rfl
  rw [show χ.LFunction (1 - z) = ZMod.LFunction (χ : ZMod r → ℂ) (1 - z) from rfl, hFE, hLdef]
  ring

/-- **The functional equation, in norm.** For a nontrivial character `χ` modulo a prime `r` and
`re s ≥ 1 / 2`, `‖L(1 - s, χ)‖ ≤ r ^ (re s) ‖Γ(s)‖ (2 e ^ (π |im s| / 2)) ‖L(s, χ⁻¹)‖`. -/
private theorem norm_LFunction_one_sub_le {r : ℕ} [NeZero r] (hr : r.Prime)
    {χ : DirichletCharacter ℂ r}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖χ.LFunction (1 - s)‖ ≤ (r : ℝ) ^ s.re * ‖Complex.Gamma s‖ *
      (2 * Real.exp (Real.pi * |s.im| / 2)) * ‖χ⁻¹.LFunction s‖ := by
  classical
  have hprim := isPrimitive_of_prime_of_ne_one hr hχ
  have : Fact r.Prime := ⟨hr⟩
  have hχ0 : χ 0 = 0 := MulChar.map_nonunit χ not_isUnit_zero
  rw [LFunction_one_sub_eq hprim hχ0 (by linarith : 0 < s.re)]
  set τ := gaussSum χ ZMod.stdAddChar with hτ
  set L := χ⁻¹.LFunction s
  -- norms
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hN : ‖((r : ℕ) : ℂ) ^ (s - 1)‖ = (r : ℝ) ^ (s.re - 1) := by
    rw [Complex.norm_natCast_cpow_of_pos hr.pos, Complex.sub_re, Complex.one_re]
  have h2pi : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ ≤ 1 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have he1 : ‖Complex.exp (Real.pi * Complex.I * s / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
    nlinarith [neg_abs_le s.im, Real.pi_pos]
  have he2 : ‖Complex.exp (-Real.pi * Complex.I * s / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
    nlinarith [le_abs_self s.im, Real.pi_pos]
  have hτ' : ‖τ‖ ≤ r := by
    rw [hτ, gaussSum]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ a : ZMod r, ‖χ a * ZMod.stdAddChar a‖ ≤ 1 := fun a => by
      rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
      exact DirichletCharacter.norm_le_one χ a
    refine (Finset.sum_le_sum fun a _ => this a).trans ?_
    simp
  have hχm : ‖χ⁻¹ (-1)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
  have hpow : (r : ℝ) ^ (s.re - 1) * r = (r : ℝ) ^ s.re := by
    rw [Real.rpow_sub_one hr0.ne', div_mul_cancel₀ _ hr0.ne']
  set E := Real.exp (Real.pi * |s.im| / 2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  calc ‖((r : ℕ) : ℂ) ^ (s - 1) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * (τ * L) *
        (χ⁻¹ (-1) * Complex.exp (Real.pi * Complex.I * s / 2) +
          Complex.exp (-Real.pi * Complex.I * s / 2))‖
      ≤ (r : ℝ) ^ (s.re - 1) * 1 * ‖Complex.Gamma s‖ * (r * ‖L‖) * (1 * E + E) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hN, norm_mul]
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ he2)
        rw [norm_mul]
        gcongr
    _ = (r : ℝ) ^ (s.re - 1) * r * ‖Complex.Gamma s‖ * (2 * E) * ‖L‖ := by ring
    _ = _ := by rw [hpow]

/-- **The line `re s = -5 / 2`.** There are `C > 0` and a natural `K ≥ 1` such that for every
prime `r`, every nontrivial Dirichlet character `χ` modulo `r` and every real `t`,
`‖L(-5/2 + i t, χ)‖ ≤ C (r (|t| + 2)) ^ K`. -/
private theorem norm_LFunction_le_line : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ (r : ℕ) [NeZero r],
    r.Prime → ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ t : ℝ,
      ‖χ.LFunction ((-5 / 2 : ℝ) + t * Complex.I)‖ ≤ C * ((r : ℝ) * (|t| + 2)) ^ K := by
  obtain ⟨C₁, hC₁, n, hG⟩ := norm_Gamma_seven_halves_mul_exp_le
  obtain ⟨C₂, hC₂, hright⟩ := norm_LFunction_le
  refine ⟨2 * C₁ * C₂, by positivity, n + 5, by omega, fun r _ hr χ hχ t => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_lt.le
  set s : ℂ := (7 / 2 : ℂ) + (-t : ℝ) * Complex.I with hs
  have hsre : s.re = 7 / 2 := by simp [hs]
  have hsim : s.im = -t := by simp [hs]
  have hw : ((-5 / 2 : ℝ) : ℂ) + t * Complex.I = 1 - s := by
    rw [hs]; push_cast; ring
  have hχinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  have hFE := norm_LFunction_one_sub_le hr hχ (s := s) (by rw [hsre]; norm_num)
  rw [← hw, hsre, hsim, abs_neg] at hFE
  have hL := hright r χ⁻¹ hχinv s (by rw [hsre]; norm_num)
  rw [hsim, abs_neg] at hL
  have hGs : ‖Complex.Gamma s‖ * Real.exp (Real.pi * |t| / 2) ≤ C₁ * (|t| + 2) ^ n := by
    have := hG (-t)
    rwa [abs_neg] at this
  have hr72 : (r : ℝ) ^ (7 / 2 : ℝ) ≤ (r : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have ht2 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  calc ‖χ.LFunction (((-5 / 2 : ℝ) : ℂ) + t * Complex.I)‖
      ≤ (r : ℝ) ^ (7 / 2 : ℝ) * ‖Complex.Gamma s‖ * (2 * Real.exp (Real.pi * |t| / 2)) *
          ‖χ⁻¹.LFunction s‖ := hFE
    _ = 2 * (r : ℝ) ^ (7 / 2 : ℝ) * (‖Complex.Gamma s‖ * Real.exp (Real.pi * |t| / 2)) *
          ‖χ⁻¹.LFunction s‖ := by ring
    _ ≤ 2 * (r : ℝ) ^ 4 * (C₁ * (|t| + 2) ^ n) * (C₂ * r * (|t| + 2)) := by gcongr
    _ = 2 * C₁ * C₂ * ((r : ℝ) ^ 5 * (|t| + 2) ^ (n + 1)) := by ring
    _ ≤ 2 * C₁ * C₂ * ((r : ℝ) * (|t| + 2)) ^ (n + 5) := by
        rw [mul_pow]
        have h1 : (r : ℝ) ^ 5 ≤ (r : ℝ) ^ (n + 5) := pow_le_pow_right₀ hr1 (by omega)
        have h2 : (|t| + 2) ^ (n + 1) ≤ (|t| + 2) ^ (n + 5) := pow_le_pow_right₀ ht2 (by omega)
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
          (by positivity)

/-- **Growth in the strip `-5/2 ≤ re s ≤ 1/2`.** For a nontrivial character `χ` modulo a prime
`r`, there is `C` (depending on `χ`) such that `‖L(s, χ)‖ ≤ C e ^ (π |im s|)` for every `s` with
`-5 / 2 ≤ re s ≤ 1 / 2`. -/
private theorem norm_LFunction_le_strip {r : ℕ} [NeZero r] (hr : r.Prime)
    {χ : DirichletCharacter ℂ r}
    (hχ : χ ≠ 1) : ∃ C : ℝ, ∀ s : ℂ, -5 / 2 ≤ s.re → s.re ≤ 1 / 2 →
      ‖χ.LFunction s‖ ≤ C * Real.exp (Real.pi * |s.im|) := by
  obtain ⟨C₂, hC₂, hright⟩ := norm_LFunction_le
  set G := max (Real.Gamma (1 / 2)) (Real.Gamma (7 / 2)) with hG
  have hG0 : 0 ≤ G := le_max_of_le_left (Real.Gamma_pos_of_pos (by norm_num)).le
  refine ⟨4 * G * C₂ * (r : ℝ) ^ 5, fun s' h1 h2 => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_lt.le
  set s : ℂ := 1 - s' with hs
  have hsre : s.re = 1 - s'.re := by simp [hs]
  have hsim : |s.im| = |s'.im| := by simp [hs, abs_neg]
  have hs' : s' = 1 - s := by rw [hs]; ring
  have hsre1 : 1 / 2 ≤ s.re := by rw [hsre]; linarith
  have hsre2 : s.re ≤ 7 / 2 := by rw [hsre]; linarith
  have hχinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  have hFE := norm_LFunction_one_sub_le hr hχ hsre1
  rw [← hs', hsim] at hFE
  have hL := hright r χ⁻¹ hχinv s hsre1
  rw [hsim] at hL
  have hΓ : ‖Complex.Gamma s‖ ≤ G := by
    refine (MetaMathlibExt.norm_Gamma_le_Gamma_re (by linarith)).trans ?_
    refine Real.convexOn_Gamma.le_on_segment (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 7 / 2) ?_
    rw [segment_eq_Icc (by norm_num)]
    exact ⟨hsre1, hsre2⟩
  have hrs : (r : ℝ) ^ s.re ≤ (r : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by push_cast; linarith)
  set t := |s'.im| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have hexp2 : t + 2 ≤ 2 * Real.exp (Real.pi * t / 2) := by
    have := Real.add_one_le_exp (Real.pi * t / 2)
    have hpi := Real.pi_gt_three
    nlinarith
  have hexp : Real.exp (Real.pi * t / 2) * Real.exp (Real.pi * t / 2) = Real.exp (Real.pi * t) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖χ.LFunction s'‖ ≤ (r : ℝ) ^ s.re * ‖Complex.Gamma s‖ *
        (2 * Real.exp (Real.pi * t / 2)) * ‖χ⁻¹.LFunction s‖ := hFE
    _ ≤ (r : ℝ) ^ 4 * G * (2 * Real.exp (Real.pi * t / 2)) * (C₂ * r * (t + 2)) := by
        gcongr
    _ ≤ (r : ℝ) ^ 4 * G * (2 * Real.exp (Real.pi * t / 2)) *
          (C₂ * r * (2 * Real.exp (Real.pi * t / 2))) := by gcongr
    _ = 4 * G * C₂ * ((r : ℝ) ^ 4 * r) *
          (Real.exp (Real.pi * t / 2) * Real.exp (Real.pi * t / 2)) := by ring
    _ = 4 * G * C₂ * (r : ℝ) ^ 5 * Real.exp (Real.pi * t) := by rw [hexp]; ring

/-- **Polynomial bound for `L(s, χ)` on `re s ≥ -5 / 2`.** There are `C > 0` and a natural `K`
such that for every prime `r`, every nontrivial Dirichlet character `χ` modulo `r` and every `s`
with `re s ≥ -5 / 2`, `‖L(s, χ)‖ ≤ C (r (|im s| + 2)) ^ K`. -/
theorem norm_LFunction_le_left : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ (r : ℕ) [NeZero r], r.Prime →
    ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ s : ℂ, -5 / 2 ≤ s.re →
      ‖χ.LFunction s‖ ≤ C * ((r : ℝ) * (|s.im| + 2)) ^ K := by
  obtain ⟨C₁, hC₁, K, hK, hline⟩ := norm_LFunction_le_line
  obtain ⟨C₂, hC₂, hright⟩ := norm_LFunction_le
  refine ⟨(C₁ * 2 ^ K + 2 * C₂) * 4 ^ K + C₂, by positivity, K, fun r _ hr χ hχ s hs => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_lt.le
  have hX1 : 1 ≤ (r : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
  have hXK : 0 ≤ ((r : ℝ) * (|s.im| + 2)) ^ K := by positivity
  rcases le_or_gt (1 / 2) s.re with hs2 | hs2
  · calc ‖χ.LFunction s‖ ≤ C₂ * r * (|s.im| + 2) := hright r χ hχ s hs2
      _ = C₂ * ((r : ℝ) * (|s.im| + 2)) ^ 1 := by ring
      _ ≤ C₂ * ((r : ℝ) * (|s.im| + 2)) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hK) hC₂.le
      _ ≤ _ := by
        have : 0 ≤ (C₁ * 2 ^ K + 2 * C₂) * 4 ^ K * ((r : ℝ) * (|s.im| + 2)) ^ K := by positivity
        nlinarith
  -- the strip `-5/2 ≤ re s ≤ 1/2`: Phragmén–Lindelöf for `L(s, χ) / (s - 4) ^ K`
  obtain ⟨C₃, hC₃⟩ := norm_LFunction_le_strip hr hχ
  have hz4 : ∀ z : ℂ, z.re ≤ 1 / 2 → 7 / 2 ≤ ‖z - 4‖ ∧ |z.im| ≤ ‖z - 4‖ := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - 4)
    have h2 := Complex.abs_im_le_norm (z - 4)
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
      sub_zero] at h1 h2
    rw [abs_of_neg (by linarith)] at h1
    exact ⟨by linarith, h2⟩
  have hz4' : ∀ z : ℂ, z.re ≤ 1 / 2 → (z - 4) ^ K ≠ 0 := fun z hz =>
    pow_ne_zero _ (norm_pos_iff.mp (by linarith [(hz4 z hz).1]))
  set g : ℂ → ℂ := fun z => χ.LFunction z / (z - 4) ^ K with hg
  have hgnorm : ∀ z : ℂ, z.re ≤ 1 / 2 → ‖g z‖ = ‖χ.LFunction z‖ / ‖z - 4‖ ^ K := by
    intro z _
    simp [g, norm_pow]
  set Cb := (C₁ * 2 ^ K + 2 * C₂) * (r : ℝ) ^ K with hCb
  have hdiff : DifferentiableOn ℂ g {z : ℂ | z.re ≤ 1 / 2} := fun z hz =>
    (((DirichletCharacter.differentiable_LFunction hχ) z).div (by fun_prop)
      (hz4' z hz)).differentiableWithinAt
  have hd : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo (-5 / 2) (1 / 2)) := by
    refine DifferentiableOn.diffContOnCl (hdiff.mono ?_)
    refine closure_minimal (fun z hz => le_of_lt hz.2) ?_
    exact isClosed_le Complex.continuous_re continuous_const
  have hB : ∃ c < Real.pi / (1 / 2 - -5 / 2), ∃ B, g =O[Filter.comap (_root_.abs ∘ Complex.im)
      Filter.atTop ⊓ Filter.principal (Complex.re ⁻¹' Set.Ioo (-5 / 2) (1 / 2))]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨1, by linarith [Real.pi_gt_three], |Real.log (max C₃ 1)| + Real.pi, ?_⟩
    refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_inf_principal.mpr
      (Filter.Eventually.of_forall fun z hz => ?_))
    have hzr : z.re ≤ 1 / 2 := le_of_lt hz.2
    have hL := hC₃ z (le_of_lt hz.1) hzr
    have hpow : 1 ≤ ‖z - 4‖ ^ K := one_le_pow₀ (by linarith [(hz4 z hzr).1])
    have hgz : ‖g z‖ ≤ max C₃ 1 * Real.exp (Real.pi * |z.im|) := by
      rw [hgnorm z hzr]
      calc ‖χ.LFunction z‖ / ‖z - 4‖ ^ K ≤ ‖χ.LFunction z‖ := div_le_self (norm_nonneg _) hpow
        _ ≤ C₃ * Real.exp (Real.pi * |z.im|) := hL
        _ ≤ max C₃ 1 * Real.exp (Real.pi * |z.im|) := by gcongr; exact le_max_left _ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    refine hgz.trans ?_
    have hm : max C₃ 1 * Real.exp (Real.pi * |z.im|) =
        Real.exp (Real.log (max C₃ 1) + Real.pi * |z.im|) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
    rw [hm]
    apply Real.exp_le_exp.mpr
    have he := Real.add_one_le_exp (1 * |z.im|)
    have habs := le_abs_self (Real.log (max C₃ 1))
    have hpi := Real.pi_pos
    have hprod := mul_le_mul_of_nonneg_left he
      (by positivity : (0 : ℝ) ≤ |Real.log (max C₃ 1)| + Real.pi)
    have hprod2 : 0 ≤ |Real.log (max C₃ 1)| * |z.im| := by positivity
    nlinarith [abs_nonneg z.im, abs_nonneg (Real.log (max C₃ 1))]
  have hle_a : ∀ z : ℂ, z.re = -5 / 2 → ‖g z‖ ≤ Cb := by
    intro z hz
    have hzr : z.re ≤ 1 / 2 := by rw [hz]; norm_num
    have hz' : z = ((-5 / 2 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz]
    have hL := hline r hr χ hχ z.im
    rw [← hz'] at hL
    obtain ⟨h47, him⟩ := hz4 z hzr
    have hn : 0 < ‖z - 4‖ := by linarith
    rw [hgnorm z hzr, div_le_iff₀ (by positivity)]
    calc ‖χ.LFunction z‖ ≤ C₁ * ((r : ℝ) * (|z.im| + 2)) ^ K := hL
      _ ≤ C₁ * ((r : ℝ) * (2 * ‖z - 4‖)) ^ K := by gcongr; linarith
      _ = C₁ * 2 ^ K * (r : ℝ) ^ K * ‖z - 4‖ ^ K := by ring
      _ ≤ Cb * ‖z - 4‖ ^ K := by
        rw [hCb]
        have : 0 ≤ 2 * C₂ * (r : ℝ) ^ K * ‖z - 4‖ ^ K := by positivity
        nlinarith
  have hle_b : ∀ z : ℂ, z.re = 1 / 2 → ‖g z‖ ≤ Cb := by
    intro z hz
    have hzr : z.re ≤ 1 / 2 := le_of_eq hz
    have hL := hright r χ hχ z (le_of_eq hz.symm)
    obtain ⟨h47, him⟩ := hz4 z hzr
    have hn1 : 1 ≤ ‖z - 4‖ := by linarith
    have hpow : ‖z - 4‖ ≤ ‖z - 4‖ ^ K := le_self_pow₀ hn1 (by omega)
    have hrK : (r : ℝ) ≤ (r : ℝ) ^ K := le_self_pow₀ hr1 (by omega)
    rw [hgnorm z hzr, div_le_iff₀ (by positivity)]
    calc ‖χ.LFunction z‖ ≤ C₂ * r * (|z.im| + 2) := hL
      _ ≤ C₂ * r * (2 * ‖z - 4‖) := by gcongr; linarith
      _ ≤ 2 * C₂ * (r : ℝ) ^ K * ‖z - 4‖ ^ K := by
        have h1 : C₂ * r * (2 * ‖z - 4‖) = 2 * C₂ * r * ‖z - 4‖ := by ring
        rw [h1]
        gcongr
      _ ≤ Cb * ‖z - 4‖ ^ K := by
        rw [hCb]
        have : 0 ≤ C₁ * 2 ^ K * (r : ℝ) ^ K * ‖z - 4‖ ^ K := by positivity
        nlinarith
  have hPL := PhragmenLindelof.vertical_strip hd hB hle_a hle_b hs hs2.le
  -- back to `L(s, χ)`
  obtain ⟨h47, him⟩ := hz4 s hs2.le
  have hs4 : ‖s - 4‖ ≤ 4 * (|s.im| + 2) := by
    have := norm_sub_le s 4
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.re| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3 : ‖(4 : ℂ)‖ = 4 := by norm_num
    linarith [abs_nonneg s.im]
  rw [hgnorm s hs2.le, div_le_iff₀ (by positivity)] at hPL
  calc ‖χ.LFunction s‖ ≤ Cb * ‖s - 4‖ ^ K := hPL
    _ ≤ Cb * (4 * (|s.im| + 2)) ^ K := by gcongr
    _ = (C₁ * 2 ^ K + 2 * C₂) * 4 ^ K * ((r : ℝ) * (|s.im| + 2)) ^ K := by
        rw [hCb, mul_pow, mul_pow]
        ring
    _ ≤ _ := by
        have : 0 ≤ C₂ * ((r : ℝ) * (|s.im| + 2)) ^ K := by positivity
        nlinarith

/-- **Lower bound on the line `re s = 2`.** For every Dirichlet character `χ` modulo `N ≠ 0` and
every `s` with `re s = 2`, `‖L(s, χ)‖ ≥ 1 / 4`. -/
theorem quarter_le_norm_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 2) : 1 / 4 ≤ ‖χ.LFunction s‖ := by
  have h := centre_lower' χ (show 1 < s.re by rw [hs]; norm_num)
  simp only [hs, Real.rpow_two, hasSum_zeta_two.tsum_eq] at h
  nlinarith [Real.pi_lt_d2, Real.pi_pos, norm_nonneg (χ.LFunction s)]

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
