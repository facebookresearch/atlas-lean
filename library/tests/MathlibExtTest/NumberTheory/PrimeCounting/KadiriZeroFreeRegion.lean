/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.PrimeCounting.KadiriZeroFreeRegion

/-!
# Boundary cases of Kadiri's zero-free region
-/

open MetaMathlibExt

-- Points exactly on the boundary `σ = 1 - 1 / (5.70176 log |t|)` are not zeros.
example (t : ℝ) (ht : 2 ≤ |t|) :
    riemannZeta ⟨1 - 1 / (5.70176 * Real.log |t|), t⟩ ≠ 0 :=
  kadiri_zero_free_region _ ht le_rfl

-- The lowest admissible height, below the real axis.
example : riemannZeta ⟨1 - 1 / (5.70176 * Real.log 2), -2⟩ ≠ 0 := by
  apply kadiri_zero_free_region <;> norm_num

-- A concrete point `0.95 + 10 i`: here `0 < log 10 < 3`, so `1 - 1 / (5.70176 log 10) < 0.95`.
example : riemannZeta ⟨0.95, 10⟩ ≠ 0 := by
  have h0 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h3 : Real.log 10 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hx : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (2.7 : ℝ) * 2.7 < Real.exp 1 * Real.exp 1 :=
      mul_lt_mul'' hx hx (by norm_num) (by norm_num)
    have h2 : (2.7 : ℝ) * 2.7 * 2.7 < Real.exp 1 * Real.exp 1 * Real.exp 1 :=
      mul_lt_mul'' h1 hx (by norm_num) (by norm_num)
    rw [he]
    calc (10 : ℝ) < 2.7 * 2.7 * 2.7 := by norm_num
      _ < Real.exp 1 * Real.exp 1 * Real.exp 1 := h2
      _ = Real.exp 1 ^ 3 := by ring
  have hpos : 0 < 5.70176 * Real.log 10 := mul_pos (by norm_num) h0
  have hb : 0.05 ≤ 1 / (5.70176 * Real.log 10) := by
    rw [le_div_iff₀ hpos]; linarith
  apply kadiri_zero_free_region
  · show (2 : ℝ) ≤ |(10 : ℝ)|
    norm_num
  · show 1 - 1 / (5.70176 * Real.log |(10 : ℝ)|) ≤ 0.95
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith

-- The region extends to the right of the line `Re s = 1`.
example (s : ℂ) (ht : 2 ≤ |s.im|) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := by
  refine kadiri_zero_free_region s ht (le_trans ?_ hs)
  have : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have : 0 < 1 / (5.70176 * Real.log |s.im|) := by positivity
  linarith
