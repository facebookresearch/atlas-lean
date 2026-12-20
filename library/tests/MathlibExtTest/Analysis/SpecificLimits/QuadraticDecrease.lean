/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecificLimits.QuadraticDecrease
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for sequences that drop by a multiple of their square

* `1 / (k + 2)` satisfies `s (k + 1) ≤ s k - (s k)² / 2`, so `tendsto_zero_of_le_sub_mul_sq` makes
  it tend to `0`.
* For `c = 0` the hypothesis holds for the constant sequence `1`, which does not tend to `0`: the
  theorem needs `c > 0`.
-/

open Filter
open scoped Topology

namespace MathlibExtTest.Analysis.SpecificLimits.QuadraticDecrease

/-- `1 / (k + 2)` drops by at least half its square in each step, so it tends to `0`. -/
example : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 2)) atTop (𝓝 0) := by
  refine tendsto_zero_of_le_sub_mul_sq (c := 1 / 2) (by norm_num) (fun k => by positivity)
    fun k => ?_
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (1 : ℝ) / (k + 2) - 1 / 2 * (1 / (k + 2)) ^ 2 - 1 / (k + 1 + 2) =
      (k + 1) / (2 * (k + 2) ^ 2 * (k + 3)) := by
    field_simp
    ring
  have : 0 ≤ ((k : ℝ) + 1) / (2 * (k + 2) ^ 2 * (k + 3)) := by positivity
  linarith

/-- For `c = 0`, the constant sequence `1` satisfies `s (k + 1) ≤ s k - c (s k)²` and does not
tend to `0`. -/
example : (∀ k : ℕ, (fun _ : ℕ => (1 : ℝ)) (k + 1) ≤
      (fun _ : ℕ => (1 : ℝ)) k - 0 * (fun _ : ℕ => (1 : ℝ)) k ^ 2) ∧
    ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun k => by norm_num, fun h => ?_⟩
  have := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at this

end MathlibExtTest.Analysis.SpecificLimits.QuadraticDecrease
