/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TopologicalMinorTestingMemNP

/-! # Tests of TOPOLOGICAL MINOR TESTING and its path certificates -/

namespace CSLibExtTest.Complexity.NPComplete.TopologicalMinorTestingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TopologicalMinorTesting

example : topologicalMinorTestingDec ∈ Cslib.Complexity.NP := topologicalMinorTesting_mem_NP

-- Slots 0 and 3 are swapped. One edge is subdivided, the other is traversed backwards,
-- and the two paths meet at branch 1.
private def host : List (ℕ × ℕ) := [(3, 0), (0, 1), (2, 1)]

private def pattern : List (ℕ × ℕ) := [(0, 1), (1, 2)]

example : topologicalMinorTestingDec
    (bitEncode ((4, host, 3, pattern) : TopologicalMinorTestingInstance)) = true := by
  simp only [topologicalMinorTestingDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hw : WellFormed (4, host, 3, pattern) := by unfold WellFormed; decide
  refine ⟨hw, sound (T := [((0, 1), 0, 3, 2), ((0, 1), 3, 0, 1), ((0, 1), 1, 1, 0),
    ((1, 2), 1, 1, 1), ((1, 2), 2, 2, 0)]) hw ?_⟩
  unfold Traces Compatible Next
  decide

-- A shared internal vertex is forbidden, even though both walks reach their targets.
example : ¬ Traces (4, [(0, 3), (1, 3), (2, 3)], 3, pattern)
    [((0, 1), 0, 0, 2), ((0, 1), 3, 3, 1), ((0, 1), 1, 1, 0),
     ((1, 2), 1, 1, 2), ((1, 2), 3, 3, 1), ((1, 2), 2, 2, 0)] := by
  unfold Traces Compatible Next
  decide

-- Even an isolated pattern vertex cannot be used as an internal vertex.
example : ¬ Traces (3, [(0, 2), (2, 1)], 3, [(0, 1)])
    [((0, 1), 0, 0, 2), ((0, 1), 2, 2, 1), ((0, 1), 1, 1, 0)] := by
  unfold Traces Compatible Next
  decide

-- Cycling between two rows without descending to the target does not suffice.
example : ¬ Traces (3, [(0, 2)], 2, [(0, 1)]) [((0, 1), 0, 0, 1), ((0, 1), 2, 2, 1)] := by
  unfold Traces Compatible Next
  decide

-- Isolates need no rows, but still need enough host vertices.
example (n k : ℕ) : Traces (n, [], k, []) [] ↔ k ≤ n := by simp [Traces]

-- Reversing the same edge does not produce a second legal entry.
example : topologicalMinorTestingDec
    (bitEncode ((2, [(0, 1), (1, 0)], 0, []) : TopologicalMinorTestingInstance)) = false := by
  have h : ¬ WellFormed (2, [(0, 1), (1, 0)], 0, []) := by unfold WellFormed; decide
  simp [topologicalMinorTestingDec, bitDecode_bitEncode, h]

example : topologicalMinorTestingDec [true] = false := rfl

end CSLibExtTest.Complexity.NPComplete.TopologicalMinorTestingMemNP
