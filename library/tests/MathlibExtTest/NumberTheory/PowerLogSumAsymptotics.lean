/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerLogSumAsymptotics
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

open Asymptotics Filter Finset
open MathlibExt.NumberTheory.PowerLogSumAsymptotics
open scoped Topology

-- The undivided sum at m = 1, n = 0 has the exact triangular-number formula.
private theorem triangular (x : ℕ) : ∑ l ∈ Icc 1 x, (l : ℝ) = x * (x + 1) / 2 := by
  rw [← Ico_succ_right_eq_Icc]
  change (∑ l ∈ Ico 1 (x + 1), (l : ℝ)) = _
  rw [sum_Ico_eq_sub (fun l : ℕ => (l : ℝ)) (show 1 ≤ x + 1 by omega)]
  simp only [sum_range_one, Nat.cast_zero, sub_zero]
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_range_id_mul_two (x + 1))
  rw [Nat.add_sub_cancel] at h
  push_cast at h
  simpa only [mul_comm (x : ℝ) ((x : ℝ) + 1)] using h

example : (fun x : ℕ => ∑ l ∈ Icc 1 x, (l : ℝ) ^ 1 * Real.log l ^ 0) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 2 / 2 := by
  simp only [pow_zero, mul_one, pow_one, triangular]
  apply isEquivalent_of_tendsto_one
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add (tendsto_inv_atTop_zero.comp hcast)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
  have hx' : (x : ℝ) ≠ 0 := (Nat.cast_pos.mpr hx : (0 : ℝ) < x).ne'
  change 1 + (x : ℝ)⁻¹ = ((x : ℝ) * (x + 1) / 2) / ((x : ℝ) ^ 2 / 2)
  field_simp

-- At a positive iterated-log exponent the lower endpoint is zero, not a singular term.
example : (∑ l ∈ Icc (1 : ℕ) 1, (l : ℝ) ^ 1 * Real.log l ^ 0 / Real.log (Real.log l) ^ 1) = 0 := by
  norm_num [Real.log_one, Real.log_zero]

-- The independent count for m = n = k = 0 yields exactly x, including x = 0.
example (x : ℕ) :
    (∑ l ∈ Icc 1 x, (l : ℝ) ^ 0 * Real.log l ^ 0 / Real.log (Real.log l) ^ 0) =
      (x : ℝ) ^ 1 * Real.log x ^ 0 / ((0 + 1 : ℝ) * Real.log (Real.log x) ^ 0) := by
  simp

example : (fun x : ℕ => ∑ l ∈ Icc 1 x, (l : ℝ) / Real.log (Real.log l)) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 2 / (2 * Real.log (Real.log x)) := by
  convert (sum_pow_mul_log_pow_isEquivalent 1 0 1).2 using 2 <;> norm_num
