/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.DiscreteSummationByParts
import Mathlib.Tactic.IntervalCases

open Finset

-- The four interior edges form a circulation. Its two coordinate pairings are nonzero.
private def X (i j : ℕ) : ℤ := if i = 1 then (if j = 0 then 1 else -1) else 0
private def Y (i j : ℕ) : ℤ := if j = 1 then (if i = 0 then -1 else 1) else 0
private def u (i j : ℕ) : ℤ := 2 * (i : ℤ) + 3 * (j : ℤ) + (i : ℤ) * (j : ℤ)

example : (∑ i ∈ range 2, ∑ j ∈ range 2, X (i + 1) j • (u (i + 1) j - u i j)) = -1 ∧
    (∑ i ∈ range 2, ∑ j ∈ range 2, Y i (j + 1) • (u i (j + 1) - u i j)) = 1 := by decide

example : (∑ i ∈ range 2, ∑ j ∈ range 2,
    (X (i + 1) j • (u (i + 1) j - u i j) + Y i (j + 1) • (u i (j + 1) - u i j))) = 0 := by
  apply sum_range_gradient_eq_zero_of_divergence_eq_zero
  · intro i hi j hj
    interval_cases i <;> interval_cases j <;> decide
  · intro j _
    simp [X]
  · intro i _
    simp [Y]
