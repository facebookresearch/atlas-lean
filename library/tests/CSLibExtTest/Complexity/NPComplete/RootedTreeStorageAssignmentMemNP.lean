/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RootedTreeStorageAssignmentMemNP

/-!
# Tests for ROOTED TREE STORAGE ASSIGNMENT certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.RootedTreeStorageAssignmentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RootedTreeStorageAssignment

example : rootedTreeStorageAssignmentDec ∈ Cslib.Complexity.NP :=
  rootedTreeStorageAssignment_mem_NP

private theorem accepts (i : RootedTreeStorageAssignmentInstance) (c : Cert) :
    verify (bitEncode i, bitEncode c) = true ↔ check i c := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  exact raw_iff (bitDecode_bitEncode i) (bitDecode_bitEncode c)

-- An empty input set can use a singleton path, consuming the entire budget.
example : verify (bitEncode ((1, [[]], 1) : RootedTreeStorageAssignmentInstance),
    bitEncode (([[(0, 0, 0)]], [0], [1]) : Cert)) = true := by
  rw [accepts]
  simp [check, WellFormed, covers, consistent]
  grind

-- No need to list the unused vertices. Ranks can have gaps.
example (n : ℕ) (hn : 8 < n) :
    verify (bitEncode ((n, [[8, 2]], 1) : RootedTreeStorageAssignmentInstance),
      bitEncode (([[(2, 2, 0), (8, 2, 7)]], [2], [2]) : Cert)) = true := by
  rw [accepts]
  simp [check, WellFormed, covers, consistent, step, hn, show 2 < n by omega,
    show 0 < n by omega]
  grind

-- Each empty row needs its own unit of budget, even for identical paths.
example : verify (bitEncode ((1, [[], []], 1) : RootedTreeStorageAssignmentInstance),
    bitEncode (([[(0, 0, 0)], [(0, 0, 0)]], [0, 0], [1, 1]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts]
  simp [check]

-- Locally correct paths cannot give the same child different parents.
example : verify (bitEncode ((3, [[0, 2], [1, 2]], 1) : RootedTreeStorageAssignmentInstance),
    bitEncode (([[(0, 0, 0), (2, 0, 1)], [(1, 1, 0), (2, 1, 1)]], [2, 2], [2, 2]) : Cert)) =
    false := by
  rw [Bool.eq_false_iff, ne_eq, accepts]
  intro h
  have he := h.2.2.2.2.1 [(0, 0, 0), (2, 0, 1)] (by simp) (2, 0, 1) (by simp)
    [(1, 1, 0), (2, 1, 1)] (by simp) (2, 1, 1) (by simp) rfl
  contradiction

-- Even with no rows, an empty universe cannot supply a root.
example : verify (bitEncode ((0, [], 1) : RootedTreeStorageAssignmentInstance),
    bitEncode (([], [], []) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts]
  simp [check]

end CSLibExtTest.Complexity.NPComplete.RootedTreeStorageAssignmentMemNP
