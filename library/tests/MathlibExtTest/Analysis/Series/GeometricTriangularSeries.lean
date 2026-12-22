/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.GeometricTriangularSeries

/-! # First columns, the diagonal jump, and the incompatible iterated sums -/

open Finset Filter Topology Real.GeometricTriangularSeries

namespace GeometricTriangularSeriesTest

example : entry 0 0 = 1 ∧ entry 0 1 = -1 / 2 ∧ entry 2 1 = 0 := by norm_num [entry]

example : (∑' m, entry 5 m) = 0 ∧ (∑' m, |entry 5 m|) = 2 :=
  ⟨(row_sums 5).1.tsum_eq, (row_sums 5).2.tsum_eq⟩

-- The first column consists solely of 1. The next has one negative term and the new diagonal.
example : (∑' k, entry k 0) = 1 ∧ (∑' k, |entry k 0|) = 1 ∧
    (∑' k, entry k 1) = 1 / 2 ∧ (∑' k, |entry k 1|) = 3 / 2 := by
  have h₀ := (column_sums 0).1.tsum_eq
  have h₁ := (column_sums 0).2.tsum_eq
  have h₂ := (column_sums 1).1.tsum_eq
  have h₃ := (column_sums 1).2.tsum_eq
  norm_num at h₀ h₁ h₂ h₃ ⊢
  exact ⟨h₀, h₁, h₂, h₃⟩

example : (∑' k, ∑' m, entry k m) ≠ ∑' m, ∑' k, entry k m := by
  rw [iterated_sums.1.tsum_eq, iterated_sums.2.tsum_eq]
  norm_num

example : ∃ N : ℕ, 100 < ∑ i ∈ range N, ∑' j, |entry i j| :=
  (absolute_sums_diverge.1.eventually (eventually_gt_atTop 100)).exists

example (h : Summable (fun p : ℕ × ℕ ↦ |entry p.1 p.2|)) : False :=
  absolute_sums_diverge.2 h

end GeometricTriangularSeriesTest
