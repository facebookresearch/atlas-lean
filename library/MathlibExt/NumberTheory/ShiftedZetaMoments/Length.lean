/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Scales

/-!
# Length and truncation estimates over a family of scales

At size `s` the truncation index is `8s³`, and the degree used on a failed block is `s⁴`.
For `b ≥ 4` and `L > 0`, the total logarithmic length bound of the truncations over any
finite set of indices is at most `L / 8`. Each extra power costs `L / 32` in this bound.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

variable {b : ℕ} {L : ℝ}

/-- At positive initial size, a power of degree the fourth power of the size uses
logarithmic index bound `L/32` when applied to a block with bound twice the level. -/
theorem power_length (hb : 0 < b) (L : ℝ) (j : ℕ) :
    ((blockSize b j ^ 4 : ℕ) : ℝ) * (2 * level b L j) = L / 32 := by
  have := blockSize_pos hb j
  unfold level
  push_cast
  field_simp
  ring

/-- For initial size at least four and `L > 0`, the sum over any finite set of the
truncation indices multiplied by twice the respective levels is at most `L/8`. -/
theorem truncation_length (hb : 4 ≤ b) (hL : 0 < L) (s : Finset ℕ) :
    ∑ j ∈ s, ((8 * blockSize b j ^ 3 : ℕ) : ℝ) * (2 * level b L j) ≤ L / 8 := by
  have hb' : 0 < b := by omega
  have he (j) : ((8 * blockSize b j ^ 3 : ℕ) : ℝ) * (2 * level b L j) =
      L / 4 * (blockSize b j : ℝ)⁻¹ := by
    have := blockSize_pos hb' j
    unfold level
    push_cast
    field_simp
    ring
  simp_rw [he]
  rw [← mul_sum]
  have h : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hu : (2 : ℝ) / b ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left ((sum_inv_size hb' s).trans hu)
    (by positivity : 0 ≤ L / 4)).trans_eq (by ring)

/-- For positive initial size, the sum of `2 / s³` over any finite set of indices
is at most four. This bounds the cumulative logarithmic loss in truncation. -/
theorem truncation_loss (hb : 0 < b) (s : Finset ℕ) :
    ∑ j ∈ s, 2 / (blockSize b j : ℝ) ^ 3 ≤ 4 := by
  have h : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hu : (2 : ℝ) / b ≤ 2 := div_le_self (by norm_num) h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ((sum_inv_size hb s).trans hu)
    (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (blockSize_pos hb j)
    (le_self_pow₀ (h.trans (by exact_mod_cast le_blockSize b j)) (by decide))

/-- Multiplying the reciprocal level by `D L` gives `64 D` times the fourth power
of the size for positive `b` and `L`. -/
theorem level_penalty (hb : 0 < b) (hL : 0 < L) (D : ℝ) (j : ℕ) :
    D * L / level b L j = 64 * D * (blockSize b j : ℝ) ^ 4 := by
  have := blockSize_pos hb j
  unfold level
  field_simp

/-- For positive `b` at index `j`, the fourth power of the size is at least `j+1`,
so `j+1` copies of the exponential of minus twice this power sum to at most `exp(-j)`. -/
theorem witness_decay (hb : 0 < b) (j : ℕ) :
    (j + 1 : ℝ) * Real.exp (-2 * (blockSize b j : ℝ) ^ 4) ≤ Real.exp (-j) := by
  have hj : (j : ℝ) + 1 ≤ blockSize b j := by exact_mod_cast lt_blockSize hb j
  have hu := le_self_pow₀ (show (1 : ℝ) ≤ blockSize b j by linarith) (by decide : 4 ≠ 0)
  refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp j) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

end MathlibExt.NumberTheory.ShiftedZetaMoments
