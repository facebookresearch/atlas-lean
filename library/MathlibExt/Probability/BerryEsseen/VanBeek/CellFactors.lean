/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.Cells
public import MathlibExt.Probability.BerryEsseen.VanBeek.KernelBounds
public import MathlibExt.Probability.BerryEsseen.VanBeek.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds used in each hundredth

Integer division followed by addition of one rounds each positive
denominator quotient upward. For a nonnegative exponential argument
we use `exp(-a) ≤ (1 + a/32)^(-32)` before rounding. On a frequency
column we use the left endpoint for `1 - s`, and the right endpoint
for `s`. In the decay exponent we instead take lower bounds for both
factors and use the upper endpoint of the third moment ratio.
-/

@[expose] public noncomputable section

namespace BerryEsseen.VanBeek

open Real

/-- Endpoint `i/100` of the partition into hundredths. -/
def hundredth (i : ℕ) : ℝ := i / 100

/-- Integer division by a positive denominator followed by addition
of one gives a real upper bound, by `Nat.lt_mul_div_succ`. -/
theorem round_upper (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ ↑(a / b + 1) := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < b), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

/-- If `x/y ≤ a` with `x,y` natural and `y > 0`, then `exp(-a)` is
at most `expUnits x y` millionths by `Real.one_add_div_pow_le_exp`
and `Nat.lt_mul_div_succ`. -/
theorem exp_neg_le_units {x y : ℕ} (hy : 0 < y) {a : ℝ} (ha : (x : ℝ) / y ≤ a) :
    exp (-a) ≤ (expUnits x y : ℝ) / 1000000 := by
  have h := Real.one_add_div_pow_le_exp (m := 32) (x := (x : ℝ) / y)
    (by exact le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ x / y))
  norm_num only [Nat.cast_ofNat] at h
  have h' := h.trans (exp_le_exp.mpr ha)
  have hp : 0 < 1 + (x : ℝ) / y / 32 := by positivity
  rw [exp_neg]
  refine (inv_anti₀ (pow_pos hp 32) h').trans ?_
  have hr := round_upper (1000000 * (32 * y) ^ 32) (b := (32 * y + x) ^ 32) (by positivity)
  unfold expUnits
  rw [Nat.add_comm 1]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mpr
  refine le_trans (le_of_eq ?_) hr
  push_cast
  rw [← inv_pow, show (1 + (x : ℝ) / y / 32)⁻¹ = 32 * y / (32 * y + x) by field_simp]
  rw [div_pow]
  ring

variable {d i : ℕ} {δ s : ℝ}

/-- For `i < 100` and `0 < s < 1` in the closed column from
`i/100` to `(i+1)/100`, the ratio `kernelNum i / kernelDen i`
bounds the kernel above. -/
theorem column_kernel (hi : i < 100) (hs : 0 < s) (hs' : s < 1)
    (hl : hundredth i ≤ s) (hu : s ≤ hundredth (i + 1)) :
    kernel s ≤ (kernelNum i : ℝ) / kernelDen i := by
  unfold hundredth at hl hu
  push_cast at hu
  by_cases h : i < 50
  · have h' : (i : ℝ) + 1 ≤ 50 := by exact_mod_cast h
    simpa [kernelNum, kernelDen, h] using kernel_first hs (by linarith)
  have h' : (50 : ℝ) ≤ i := by exact_mod_cast le_of_not_gt h
  have hi' : (i : ℝ) < 100 := by exact_mod_cast hi
  refine (kernel_second (by linarith) hs').trans ?_
  have hw : 0 ≤ 1 - s := by linarith
  have hw' : 0 ≤ 1 - i / (100 : ℝ) := by linarith
  calc
    _ ≤ (3142 / 1000) * ((i + 1) / (100 : ℝ)) * (1 - i / (100 : ℝ)) *
        (1 + 5 / 4 * (1 - i / (100 : ℝ)) ^ 2) := by gcongr
    _ = _ := by
      rw [kernelNum, kernelDen, ite_eq_right h, ite_eq_right h]
      push_cast [Nat.cast_sub hi.le]
      ring

/-- If `δ > 0` is at most `(d+1)/100` and `s ≥ i/100`, then
`25 i² / (8(d+1)²)` bounds the Gaussian exponent below. -/
theorem column_exponent (hd : 0 < δ) (hu : δ ≤ hundredth (d + 1))
    (hl : hundredth i ≤ s) :
    (↑(25 * i * i) : ℝ) / ↑(8 * (d + 1) ^ 2 : ℕ) ≤ exponent δ s := by
  refine le_trans (le_of_eq (b := exponent (hundredth (d + 1)) (hundredth i)) ?_) ?_
  · unfold exponent hundredth
    push_cast
    field_simp
  have hi : 0 ≤ hundredth i := by unfold hundredth; positivity
  unfold exponent
  gcongr

/-- For `i < 100`, `0 < δ ≤ (d+1)/100` and
`i/100 ≤ s ≤ (i+1)/100`, the lower bound on the exponent
with factor `1-s` uses `(99-i)/100` for this factor. -/
theorem column_decay (hi : i < 100) (hd : 0 < δ) (hu : δ ≤ hundredth (d + 1))
    (hl : hundredth i ≤ s) (hr : s ≤ hundredth (i + 1)) :
    (↑(25 * i * i * (99 - i)) : ℝ) / ↑(8 * (d + 1) ^ 2 * 100 : ℕ) ≤
      exponent δ s * (1 - s) := by
  rw [Nat.cast_mul, Nat.cast_mul (8 * (d + 1) ^ 2), ← div_mul_div_comm]
  have hv := column_exponent hd hu hl
  have hw : (↑(99 - i) : ℝ) / ↑(100 : ℕ) ≤ 1 - s := by
    unfold hundredth at hr
    push_cast [Nat.cast_sub (show i ≤ 99 by omega)] at hr ⊢
    linarith
  exact mul_le_mul hv hw (by positivity) (by unfold exponent; positivity)

/-- If `d < 70` and `0 < δ ≤ (d+1)/100`, the lower estimate on
`fraction δ` is the larger of `2/3` and `1-((d+1)/100)²`. -/
theorem row_fraction (hd : d < 70) (hδ : 0 < δ) (hu : δ ≤ hundredth (d + 1)) :
    (↑(max 20000 (3 * (10000 - (d + 1) ^ 2)) : ℕ) : ℝ) / ↑(30000 : ℕ) ≤ fraction δ := by
  have hs : (d + 1) ^ 2 ≤ 10000 := le_trans
    (Nat.pow_le_pow_left (show d + 1 ≤ 70 by omega) 2) (by decide)
  rw [fraction, Nat.cast_max, ← max_div_div_right (by positivity)]
  refine max_le (le_trans (by norm_num) (le_max_left _ _)) ?_
  apply le_trans _ (le_max_right _ _)
  push_cast [Nat.cast_sub hs]
  unfold hundredth at hu
  push_cast at hu
  linarith [pow_le_pow_left₀ hδ.le hu 2]

end BerryEsseen.VanBeek
