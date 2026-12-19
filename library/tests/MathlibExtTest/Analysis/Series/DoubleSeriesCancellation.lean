/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.DoubleSeriesCancellation

open Finset Filter Real

-- The two exceptional entries in row two are opposites; the next entry is zero.
example : rowCancellationArray (fun _ ↦ 1) 2 2 = 3 ∧ rowCancellationArray (fun _ ↦ 1) 2 3 = -3 ∧
    rowCancellationArray (fun _ ↦ 1) 2 4 = 0 := by
  norm_num [rowCancellationArray]

-- Nonconstant targets test the first column (no preceding row) and an interior column.
example : (∑' n, rowCancellationArray (fun j ↦ (j : ℝ) + 3) 1 n) = 0 ∧
    (∑' m, rowCancellationArray (fun j ↦ (j : ℝ) + 3) m 0) = 3 ∧
    (∑' m, rowCancellationArray (fun j ↦ (j : ℝ) + 3) m 2) = 5 := by
  obtain ⟨hr, hc⟩ := rowCancellationArray_hasSum (fun j ↦ (j : ℝ) + 3)
  rw [(hr 1).tsum_eq, (hc 0).tsum_eq, (hc 2).tsum_eq]
  norm_num

-- The existential theorem gives genuinely unbounded finite column partial sums.
example : ∃ a : ℕ → ℕ → ℝ, (∑' m, ∑' n, a m n) = 0 ∧
    ∃ N ≥ 10, (100 : ℝ) < ∑ n ∈ range N, ∑' m, a m n := by
  obtain ⟨a, _, _, hr, hc⟩ := exists_double_series_zero_rows_divergent_columns
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.eventually_gt_atTop 100)
  exact ⟨a, hr.tsum_eq, max N 10, le_max_right _ _, hN _ (le_max_left _ _)⟩

-- The positive-term interchange theorem cannot apply to the unit-column-sum array.
example : ¬∀ m n, 0 ≤ rowCancellationArray (fun _ ↦ 1) m n := by
  obtain ⟨m, n, h⟩ := rowCancellationArray_one_negative_not_summable_abs.1
  exact fun hall ↦ h.not_ge (hall m n)

-- No real number is the unconditional sum of the absolute values of all entries.
example (L : ℝ) : ¬HasSum (fun p : ℕ × ℕ ↦ |rowCancellationArray (fun _ ↦ 1) p.1 p.2|) L :=
  fun h ↦ rowCancellationArray_one_negative_not_summable_abs.2 h.summable
