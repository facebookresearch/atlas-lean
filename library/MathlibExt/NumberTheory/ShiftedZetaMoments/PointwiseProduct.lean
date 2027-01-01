/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.LayerProducts
public import MathlibExt.NumberTheory.ShiftedZetaMoments.ExpLoss

/-!
# Pointwise estimate on a sequence of moderate layers

For `b > 0`, if the blocks on layers `i ≤ j < J` at coefficient level `i` stay within
their thresholds, the exponential of twice the sum of their real parts is at most
`exp 4` times the squared norm of the Taylor product. An auxiliary polynomial of norm
at least one at the point may be inserted to account for a failure on an earlier layer.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset Complex

variable {m : ℕ} {β α : Fin m → ℝ} {b J i j : ℕ} {L B D t : ℝ}

/-- A nonnegative term for cutoff index `i`, with pointwise penalty from `D`, allowance
`B` for the small primes, truncation loss and the squared norm of the Taylor product
multiplied by an auxiliary factor `f`. -/
noncomputable def layerTerm (β α : Fin m → ℝ) (b : ℕ) (L : ℝ) (J : ℕ) (D B : ℝ)
    (i : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.exp (64 * D * (blockSize b i : ℝ) ^ 4 + B + 4) *
    ‖f t * layerProduct β α b L J i t‖ ^ 2

/-- If `b > 0` and the block at `j` with coefficients from level `i` has norm at least
the cube of its size at `t`, its normalized power has norm at least one there. -/
theorem one_le_layerPower (hb : 0 < b)
    (h : (blockSize b j : ℝ) ^ 3 ≤ ‖layerValue β α b L i j t‖) :
    1 ≤ ‖layerPower β α b L i j t‖ := by
  have hx : 0 < (blockSize b j : ℝ) ^ 3 := pow_pos (blockSize_pos hb j) _
  rw [layerPower, norm_pow, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hx)]
  exact one_le_pow₀ ((one_le_inv_mul₀ hx).mpr h)

/-- For positive initial size, if every block with `i ≤ j < J` and coefficient level
`i` has norm at most the cube of its size at `t`, the exponential of twice the sum of
their real parts is bounded by `exp 4` times the squared norm of the Taylor product. -/
theorem exp_le_layerProduct (hb : 0 < b)
    (h : ∀ j ∈ Ico i J, ‖layerValue β α b L i j t‖ ≤ (blockSize b j : ℝ) ^ 3) :
    Real.exp (2 * ∑ j ∈ Ico i J, (layerValue β α b L i j t).re) ≤
      Real.exp 4 * ‖layerProduct β α b L J i t‖ ^ 2 := by
  rw [mul_sum, Real.exp_sum]
  have he (j) (hj : j ∈ Ico i J) := exp_le_truncExp
    (pow_pos (blockSize_pos hb j) 3) (h j hj) (M := 8 * blockSize b j ^ 3) (by push_cast; rfl)
  refine (prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) he).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum, prod_pow, layerProduct, norm_prod]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (truncation_loss hb _)) (sq_nonneg _)

/-- For positive `b, L` and `i ≤ J`, suppose twice the norm of the terminal block at
parameter `level b L i` is at most `B`, and the intervening layers at that parameter
have norms at most the cubes of their sizes. At that point the exponential estimate
at level `i` is at most the corresponding layer term for any `f` of norm at least one. -/
theorem exp_le_layerTerm (hb : 0 < b) (hL : 0 < L) (hi : i ≤ J) (D : ℝ)
    (hB : 2 * ‖block (cutCoeff β α (level b L i)) (levelPrimes b L J) t‖ ≤ B)
    (h : ∀ j ∈ Ico i J, ‖layerValue β α b L i j t‖ ≤ (blockSize b j : ℝ) ^ 3)
    {f : ℝ → ℂ} (hf : 1 ≤ ‖f t‖) :
    Real.exp (D * L / level b L i +
      2 * (block (cutCoeff β α (level b L i)) (levelPrimes b L i) t).re) ≤
        layerTerm β α b L J D B i f t := by
  let a := 64 * D * (blockSize b i : ℝ) ^ 4
  let y := ∑ j ∈ Ico i J, (layerValue β α b L i j t).re
  rw [level_penalty hb hL, block_split hb hL hi, add_re, re_sum]
  have ht := (mul_le_mul_of_nonneg_left (re_le_norm _) (by norm_num : (0 : ℝ) ≤ 2)).trans hB
  calc
    _ ≤ Real.exp (a + B + 2 * y) := by
      apply Real.exp_le_exp.mpr
      unfold a y layerValue
      linarith
    _ ≤ Real.exp (a + B) * (Real.exp 4 * ‖layerProduct β α b L J i t‖ ^ 2) := by
      rw [Real.exp_add (a + B)]
      exact mul_le_mul_of_nonneg_left (exp_le_layerProduct hb h) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, ← Real.exp_add, layerTerm, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _)
        (one_le_pow₀ hf)) (Real.exp_pos _).le

end MathlibExt.NumberTheory.ShiftedZetaMoments
