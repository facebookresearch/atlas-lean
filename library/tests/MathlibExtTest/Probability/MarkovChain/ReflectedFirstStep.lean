/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Probability.MarkovChain.ReflectedFirstStep

/-! # Tests for the first-step equations of a walk reflected at zero

* `p = 1` and the rewards `c k = (1/2)^k`: `m k = 2 (1/2)^k` solves the equations, and the
  value `(c 0 + ∑_{k ≥ 1} c k / p) * (p / (2 p - 1))` is `2 = m 0`.
* `p = 2/3` and the reward `1` at `0` only: `m k = 2 (1/2)^k` solves the equations, and the value
  is `2 = m 0`.
* `p = 3/4` and the rewards `(1/2)^k`: the existence theorem gives a solution of the equations
  tending to `0`, whose value at `0` is the stated one, `7/2`.
-/

open Filter Topology ProbabilityTheory

private lemma tendsto_two_mul_half_pow :
    Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 / 2) ^ k) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul 2

-- `p = 1` (the walk only moves up): the solution is the tail sum `m k = 2 (1/2)^k`.
example : (2 : ℝ) * (1 / 2) ^ 0 =
    ((1 / 2 : ℝ) ^ 0 + ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) / 1) * (1 / (2 * 1 - 1)) := by
  refine reflectedFirstStep_eq (p := 1) (c := fun k ↦ (1 / 2 : ℝ) ^ k)
    (m := fun k ↦ 2 * (1 / 2) ^ k) (by norm_num)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (by norm_num) (fun k ↦ ?_)
    tendsto_two_mul_half_pow
  simp only [pow_succ]
  ring

example : ((1 / 2 : ℝ) ^ 0 + ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) / 1) * (1 / (2 * 1 - 1)) = 2 := by
  have h : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_two]
    norm_num
  simp only [div_one, h]
  norm_num

-- `p = 2/3` and the reward `1` at `0` only: `m 0 = 1 / (1 - r) = 2` with `r = (1 - p) / p = 1/2`.
example : (2 : ℝ) * (1 / 2) ^ 0 =
    ((if (0 : ℕ) = 0 then 1 else 0) + ∑' k : ℕ, (if k + 1 = 0 then (1 : ℝ) else 0) / (2 / 3)) *
      ((2 / 3) / (2 * (2 / 3) - 1)) := by
  refine reflectedFirstStep_eq (p := 2 / 3) (c := fun k ↦ if k = 0 then 1 else 0)
    (m := fun k ↦ 2 * (1 / 2) ^ k) (by norm_num) (summable_of_ne_finset_zero (s := {0})
      (fun k hk ↦ by simpa using hk)) (by norm_num) (fun k ↦ ?_) tendsto_two_mul_half_pow
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, pow_succ]
  ring

example : ((if (0 : ℕ) = 0 then 1 else 0) +
      ∑' k : ℕ, (if k + 1 = 0 then (1 : ℝ) else 0) / (2 / 3)) * ((2 / 3) / (2 * (2 / 3) - 1)) =
      2 := by
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, zero_div, tsum_zero]
  norm_num

-- Non-vacuity: with `p = 3/4` and the rewards `(1/2)^k`, the existence theorem gives a solution
-- of the equations tending to `0`, and its value at `0` is the stated one, `7/2`.
example : ∃ m : ℕ → ℝ, (m 0 = (1 / 2) ^ 0 + m 1 ∧
      (∀ k, m (k + 1) = (1 / 2) ^ (k + 1) + 3 / 4 * m (k + 2) + (1 - 3 / 4) * m k) ∧
      Tendsto m atTop (𝓝 0)) ∧ m 0 = 7 / 2 := by
  have hc := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨m, h0, hk, hm⟩ := exists_reflectedFirstStep (p := 3 / 4) (by norm_num) hc
  refine ⟨m, ⟨h0, hk, hm⟩, ?_⟩
  have h1 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_two]
    norm_num
  have h : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) / (3 / 4) = 4 / 3 := by
    rw [tsum_div_const, h1]
    norm_num
  rw [reflectedFirstStep_eq (by norm_num) hc h0 hk hm, h]
  norm_num
