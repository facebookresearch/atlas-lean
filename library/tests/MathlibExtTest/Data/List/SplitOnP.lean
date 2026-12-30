/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.SplitOnP

/-! # Boundary and sharpness tests for gaps between separators -/

namespace List.SplitOnPTest

-- With no marks, there is just one gap, even for the empty word.
example : ([] : List Bool).splitOnP id = [[]] := splitOnP_nil

example {α : Type*} (p : α → Bool) (xs : List α) {b : ℕ} (hn : xs.countP p = 0)
    (hg : ∀ g ∈ xs.splitOnP p, g.length ≤ b) : xs.length ≤ b := by
  simpa using length_le_of_splitOnP p xs (k := 0) (by omega) hg

-- If no gap can hold a vertex, the marks account for every visit.
example {α : Type*} (p : α → Bool) (xs : List α) {k : ℕ} (hk : xs.countP p ≤ k)
    (hg : ∀ g ∈ xs.splitOnP p, g = []) : xs.length ≤ k := by
  simpa using length_le_of_splitOnP p xs hk (b := 0) (fun g h => by simp [hg g h])

-- Endpoints and adjacent separators each give an empty gap; the repeated zero is two visits.
example : ([2, 3, 0, 0, 1] : List ℕ).splitOnP (· != 0) = [[], [], [0, 0], []] := by
  simp [splitOnP_cons_eq_ite_modifyHead]

-- Two different marks and three full gaps attain the cardinality and weight bounds together.
private def visits : List ℕ := [4, 5, 11, 8, 1, 17, 3, 6]

private def mark (n : ℕ) : Bool := decide (10 ≤ n)

private theorem split_visits : visits.splitOnP mark = [[4, 5], [8, 1], [3, 6]] := by
  simp [visits, mark, splitOnP_cons_eq_ite_modifyHead]

example : visits.countP mark = 2 ∧ visits.splitOnP mark = [[4, 5], [8, 1], [3, 6]] ∧
    visits.length = (2 + 1) * (2 + 1) - 1 ∧ visits.sum = 28 + 3 * 9 :=
  ⟨by decide, split_visits, by decide, by decide⟩

example : (visits.map id).sum ≤ 28 + 3 * 9 := by
  apply sum_map_le_of_splitOnP mark id visits (b := 9)
  intro g hg
  rw [split_visits] at hg
  simp only [mem_cons, not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> decide

end List.SplitOnPTest
