/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.PeriodicInterpolation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Modulus of the Fourier coefficients

For `1 ≤ k < N`, writing `s = k/N` expresses the coefficient modulus
times `2πk` as a function of `s` alone. One of its two components
involves the cotangent. On the first half period we bound
the cotangent by differentiating a trigonometric inequality twice.
On the second half we reflect the argument.
-/

@[expose] public noncomputable section

namespace BerryEsseen.VanBeek

open Real

/-- The scaled modulus as a function of the normalized frequency.
We use this formula on `0 < s < 1`. -/
def kernel (s : ℝ) : ℝ :=
  √((s + π * s * (1 - s) * cot (π * s)) ^ 2 + (π * s * (1 - s)) ^ 2)

/-- The scaled modulus is nonnegative by `Real.sqrt_nonneg`. -/
theorem kernel_nonneg (s : ℝ) : 0 ≤ kernel s := sqrt_nonneg _

/-- The square of the scaled modulus is the sum of its two component
squares, by `Real.sq_sqrt`. -/
theorem kernel_sq (s : ℝ) :
    kernel s ^ 2 = (s + π * s * (1 - s) * cot (π * s)) ^ 2 + (π * s * (1 - s)) ^ 2 :=
  sq_sqrt (by positivity)

private theorem reciprocal_phase {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    1 / (1 - phase s) = (1 + cot (π * s) * Complex.I) / 2 := by
  have hd := sub_ne_zero.mpr (phase_ne_one hs hs').symm
  rw [div_eq_iff hd, cot_eq_cos_div_sin]
  let a := sin (π * s)
  let b := cos (π * s)
  have ha : (a : ℂ) ≠ 0 := by
    exact_mod_cast (sin_pos_of_pos_of_lt_pi (by positivity : 0 < π * s)
      (by nlinarith [Real.pi_pos])).ne'
  have he : phase s = ((b : ℂ) + a * Complex.I) ^ 2 := by
    rw [phase_eq, show 2 * (π : ℂ) * Complex.I * s = 2 * ((π * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, mul_assoc, two_mul, Complex.exp_add, Complex.exp_mul_I, sq,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h : (a : ℂ) ^ 2 + b ^ 2 = 1 := by exact_mod_cast sin_sq_add_cos_sq (π * s)
  rw [he, Complex.ofReal_div]
  change (1 : ℂ) = (1 + (b : ℂ) / (a : ℂ) * Complex.I) / 2 *
    (1 - ((b : ℂ) + a * Complex.I) ^ 2)
  symm
  field_simp
  ring_nf
  simp only [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul],
    Complex.I_sq]
  linear_combination ((a : ℂ) - b * Complex.I) * h

/-- For each `1 ≤ k < N` the modulus of the positive-frequency
coefficient times `2πk` is the scaled modulus at `k/N`. -/
theorem coeff_modulus {N k : ℕ} (hk : 0 < k) (hkn : k < N) :
    2 * π * k * ‖coeff N k‖ = kernel (k / (N : ℝ)) := by
  let s := (k : ℝ) / N
  have hn : 0 < N := hk.trans hkn
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := (div_lt_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hkn)
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let a := π * s * (1 - s)
  let b := s + a * cot (π * s)
  have he : (↑(2 * π * k : ℝ) : ℂ) * coeff N k = (a : ℂ) + b * Complex.I := by
    rw [coeff, show 1 / (N : ℂ) / (1 - phase s) =
      (1 / N) * (1 / (1 - phase s)) by ring, reciprocal_phase hs hs']
    unfold b a
    push_cast
    simp only [s, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp
    ring
  rw [← abs_of_pos (show 0 < 2 * π * k by positivity), ← Real.norm_eq_abs, ← Complex.norm_real,
    ← norm_mul, he]
  apply (sq_eq_sq₀ (norm_nonneg _) (kernel_nonneg _)).mp
  rw [kernel_sq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero, Complex.add_im, Complex.mul_I_im, zero_add]
  change a * a + b * b = b ^ 2 + a ^ 2
  ring

private theorem sine_aux {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    0 ≤ sin x - x * cos x := by
  let f (y : ℝ) := sin y - y * cos y
  have hm : MonotoneOn f (Set.Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    rw [interior_Icc]
    intro y hy
    have h : deriv f y = y * sin y := by simp (disch := fun_prop) [f]
    rw [h]
    exact mul_nonneg hy.1.le (sin_nonneg_of_nonneg_of_le_pi hy.1.le (by linarith [hy.2, pi_pos]))
  have h := hm (Set.left_mem_Icc.mpr (by positivity)) (show x ∈ Set.Icc 0 (π / 2) from
    ⟨hx, hx'⟩) hx
  simpa [f] using h

/-- For `0 < x ≤ π/2`, the product `x cot x` lies between `1 - x²/2`
and `1 - x²/3` and is nonnegative. The lower estimate uses
`Real.one_sub_sq_div_two_le_cos` and `Real.sin_le`. -/
theorem cot_bounds {x : ℝ} (hx : 0 < x) (hx' : x ≤ π / 2) :
    0 ≤ x * cot x ∧ 1 - x ^ 2 / 2 ≤ x * cot x ∧ x * cot x ≤ 1 - x ^ 2 / 3 := by
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith [pi_pos], hx'⟩)
  rw [cot_eq_cos_div_sin, ← mul_div_assoc]
  refine ⟨by positivity, one_sub_sq_div_two_le_cos.trans ((le_div_iff₀ hs).mpr ?_), ?_⟩
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (sin_le hx.le) hc
  let f (y : ℝ) := sin y - y * cos y - y * y * sin y / 3
  have hm : MonotoneOn f (Set.Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    rw [interior_Icc]
    intro y hy
    have h : deriv f y = y * (sin y - y * cos y) / 3 := by
      simp (disch := fun_prop) [f]
      ring
    rw [h]
    exact div_nonneg (mul_nonneg hy.1.le (sine_aux hy.1.le hy.2.le)) (by norm_num)
  have h := hm (Set.left_mem_Icc.mpr (by positivity)) (show x ∈ Set.Icc 0 (π / 2) from
    ⟨hx.le, hx'⟩) hx.le
  rw [div_le_iff₀ hs]
  simp [f] at h
  linarith

end BerryEsseen.VanBeek
