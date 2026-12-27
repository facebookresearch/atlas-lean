/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DCJMedian.Col3Digraph

/-!
# Tests for `CSLibExt.Complexity.NPComplete.DCJMedian.Col3Digraph`
-/

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Test

-- Degenerate `n = 0, es = []` instance: empty well-formed and feasible instance.
example : colV 0 0 = 0 ∧ colBudget 0 0 = 0 := by decide

example : WellFormed (colInstance 0 []) ∧ DCJMedianFeasible (colInstance 0 []) := by
  have h := colInstance_feasible_iff_triPartition 0 [] (fun _ hx => by cases hx)
  refine ⟨h.1, h.2.2 ⟨fun v => v.elim0, fun p _ => p.1.elim0, fun p _ => p.1.elim0⟩⟩

-- Isolated vertex `n = 1, es = []`: exact dimensions and well-formedness.
example : colV 1 0 = 111 ∧ colBudget 1 0 = 4567 := by decide

example : WellFormed (colInstance 1 []) :=
  (colInstance_feasible_iff_triPartition 1 [] (fun _ hx => by cases hx)).1

-- Single edge `n = 2, es = [(0, 1)]`: exact dimensions, well-formedness, and duplicate-free arcs.
example : colV 2 1 = 330 ∧ colBudget 2 1 = 13574 := by decide

example : WellFormed (colInstance 2 [(0, 1)]) :=
  (colInstance_feasible_iff_triPartition 2 [(0, 1)] (by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; decide)).1

-- Duplicate and reversed edges: still produces a well-formed DCJ median instance.
example : WellFormed (colInstance 2 [(0, 1), (1, 0), (0, 1)]) :=
  (colInstance_feasible_iff_triPartition 2 [(0, 1), (1, 0), (0, 1)] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide)).1

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Test
