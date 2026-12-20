/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.ExponentialFiberCounts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Set Complex Real

-- The literal exercise: the exponential misses exactly zero, and each nonzero fiber is infinite.
example : Set.range Complex.exp = {0}ᶜ ∧ ∀ w : ℂ, w ≠ 0 → {z | Complex.exp z = w}.Infinite := by
  refine ⟨Complex.range_exp, fun w hw => ?_⟩
  let f (k : ℤ) : ℂ := Complex.log w + k * (2 * π * I)
  have hinj : Function.Injective f := by
    intro k l h
    have hp : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
    have he : (k : ℂ) = (l : ℂ) := mul_right_cancel₀ hp (add_left_cancel h)
    exact_mod_cast he
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨k, rfl⟩
  exact (exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩).trans (exp_log hw)

-- Translating a half-open strip of exactly N periods does not change the count.
example {w : ℂ} (hw : w ≠ 0) (A : ℝ) (N : ℕ) :
    {z : ℂ | Complex.exp z = w ∧ z.im ∈ Ioc A (A + N * (2 * π))}.ncard = N := by
  rw [(finite_ncard_exp_fiber_strip hw A (A + N * (2 * π))).2]
  have h : (A + N * (2 * π) - w.arg) / (2 * π) = (A - w.arg) / (2 * π) + N := by
    field_simp [Real.pi_ne_zero]; ring
  simp [h]

-- The endpoints count: -2πi, 0, and 2πi all lie in this closed disk.
example : {z : ℂ | Complex.exp z = 1 ∧ z ∈ Metric.closedBall 0 (2 * π)}.ncard = 3 := by
  rw [(finite_ncard_exp_fiber_closedBall (w := 1) one_ne_zero 0 (2 * π)).2]
  norm_num [Real.sqrt_sq (by positivity : 0 ≤ 2 * π), Real.pi_ne_zero, Real.pi_pos.le,
    Int.ceil_neg]

-- At tangency the sole point really is a logarithm of 1.
example : {z : ℂ | Complex.exp z = 1 ∧ z ∈ Metric.closedBall 1 1}.ncard = 1 := by
  rw [(finite_ncard_exp_fiber_closedBall (w := 1) one_ne_zero 1 1).2]
  norm_num

-- A disk disjoint from the correct vertical line contains no logarithm, irrespective of phase.
example : {z : ℂ | Complex.exp z = 1 ∧ z ∈ Metric.closedBall 3 1}.ncard = 0 := by
  rw [(finite_ncard_exp_fiber_closedBall (w := 1) one_ne_zero 3 1).2]
  norm_num
