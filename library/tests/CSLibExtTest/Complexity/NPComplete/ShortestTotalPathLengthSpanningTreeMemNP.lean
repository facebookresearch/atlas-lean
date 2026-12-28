/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeMemNP

/-!
# Distance certificates for SHORTEST TOTAL PATH LENGTH SPANNING TREE

The mixed-orientation path `0 – 1 – 2` costs four. Two of those units belong to the
pair `(0, 2)`; paying twice for its first step cannot cover its second step.
-/

namespace CSLibExtTest.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeMemNP

open MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree
open MetaMathlibExt.BitstringEncoding

private def path (b : ℕ) : Input := (3, [(0, 1), (2, 1)], b)

private def witness (charges : Entries) : Cert :=
  ([(0, 1), (2, 1)], [(1, 0), (2, 0)],
    [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 1), (1, 1, 0),
      (1, 2, 1), (2, 0, 2), (2, 1, 1), (2, 2, 0)], charges)

private def paid : Entries := [(0, 1, 0), (0, 2, 0), (0, 2, 1), (1, 2, 0)]

private theorem path_pass : Pass (path 4) (witness paid) := by
  simp [Pass, Valid, MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed,
    path, witness, paid]

example : ¬ Pass (path 3) (witness paid) := by
  simp [Pass, Valid, MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed,
    path, witness, paid]

example : ¬ Pass (path 4) (witness [(0, 1, 0), (0, 2, 0), (0, 2, 0), (1, 2, 0)]) := by
  simp [Pass, Valid, MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed,
    path, witness]

-- A singleton needs a diagonal label but no charges.
example : Pass (1, [], 1) ([], [], [(0, 0, 0)], []) := by
  simp [Pass, Valid, MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed]

-- An omitted vertex cannot be ignored, even with a large budget.
example : ¬ Pass (4, [(0, 1), (2, 1)], 1000) (witness paid) := by
  simp [Pass, Valid, MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed,
    witness, paid]

-- The NP verifier has a short witness for the path, and none for a truncated input.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode (path 4)).length ∧ v (bitEncode (path 4), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → v ([true], w) ≠ true) := by
  obtain ⟨p, v, hv, h⟩ := shortestTotalPathLengthSpanningTree_mem_NP
  refine ⟨p, v, hv, (h _).mp ?_, fun w hw he => ?_⟩
  · simpa only [shortestTotalPathLengthSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
      using soundness path_pass
  · have ht : bitDecode (α := Input) [true] = none := rfl
    have ha := (h [true]).mpr ⟨w, hw, he⟩
    simp [shortestTotalPathLengthSpanningTreeDec, ht] at ha

end CSLibExtTest.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeMemNP
