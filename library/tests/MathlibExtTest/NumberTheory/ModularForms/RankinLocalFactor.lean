/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinLocalFactor

open MetaMathlibExt.RankinLocalFactor

-- At `t = 0` the inequality reads `0 ≤ log 1`.
example (α β : ℂ) : ‖α + β‖ ^ 2 * 0 + Real.log (1 - ‖α * β‖ ^ 2 * 0 ^ 2) ≤ 0 := by
  simp

/-- `le_log_tsum` at `t = 0`, where the series reduces to its term `r = 0`. -/
example (α β : ℂ) : ‖α + β‖ ^ 2 * 0 + Real.log (1 - ‖α * β‖ ^ 2 * 0 ^ 2) ≤
    Real.log (∑' r, ‖PowerSeries.completeHomogeneousTwo r α β‖ ^ 2 * (0 : ℝ) ^ r) :=
  le_log_tsum α β le_rfl (by simp) (summable_of_ne_finset_zero (s := {0}) fun r hr => by
    rw [Finset.mem_singleton] at hr
    rw [zero_pow hr, mul_zero])
