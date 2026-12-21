/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraph.Correct

/-! Boundary cases for the reduction: no vertices, duplicate edges, and a four-clique. -/

open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph Reduction
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp

example : target 0 [] = ([(0, 5), (3, 6), (4, 9), (7, 12), (10, 13), (11, 16)], 2) := rfl

example : links [(0, 1), (1, 0)] 0 = [(4, 67), (25, 88), (46, 109)] := rfl

example : links [(0, 1), (1, 0)] 1 = [(5, 68), (26, 89), (47, 110)] := rfl

example : dominatingSetCircleGraphDec (bitEncode (target 2 [(0, 1), (1, 0)])) = true := by
  have h : ∀ e ∈ ([(0, 1), (1, 0)] : List (ℕ × ℕ)),
      e.1 < 2 ∧ e.2 < 2 ∧ e.1 ≠ e.2 := by decide
  rw [target_correct h, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper h]
  refine ⟨by decide, fun n => if n = 0 then 0 else 1, ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

example : dominatingSetCircleGraphDec
    (bitEncode (target 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [target_correct (by decide)]
  exact col3Dec_noCol
