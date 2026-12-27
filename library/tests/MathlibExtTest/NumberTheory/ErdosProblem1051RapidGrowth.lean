/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem1051RapidGrowth
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Erdős Problem 1051 rapid-growth case tests

The tests apply the rapid-growth case to the sequence $2^{2^n}$, and compute the Erdős series of
the sequence $n + 1$, which does not grow fast enough for the rapid-growth case and whose series
has the rational sum $1$.
-/

namespace MathlibExtTest.NumberTheory.ErdosProblem1051RapidGrowth

open MathlibExt.NumberTheory.ErdosProblem1051Wanted

-- The sequence `2 ^ 2 ^ n` satisfies `a (n + 1) = a n ^ 2`, so its Erdős series is irrational.
example : Irrational (ErdosSeries fun n => 2 ^ 2 ^ n) := by
  refine rapidGrowthCase_iff.mp rapidGrowthCase_holds _ ?_ ⟨1, one_pos, fun n => ?_⟩
  · intro m n hmn
    exact pow_lt_pow_right₀ (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hmn)
  · push_cast
    rw [one_mul, ← pow_mul, pow_succ]

-- The sequence `n + 1` gives the telescoping series `∑ 1 / ((n + 1) (n + 2)) = 1`.
example : ErdosSeries (fun n => (n : ℤ) + 1) = 1 := by
  rw [erdosSeries_eq]
  push_cast
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  refine HasSum.tsum_eq ((hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) 1).mpr ?_)
  simp only [hpart]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

end MathlibExtTest.NumberTheory.ErdosProblem1051RapidGrowth
