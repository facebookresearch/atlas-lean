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

open MetaMathlibExt.Complexity.NPComplete.RootedTreeStorageAssignment

example : rootedTreeStorageAssignmentDec ∈ Cslib.Complexity.NP :=
  rootedTreeStorageAssignment_mem_NP

-- An empty input set can use a singleton path, consuming the entire budget.
example : verify ((1, [[]], 1), ([[(0, 0, 0)]], [0], [1])) = true := by decide

-- No need to list the unused vertices. Ranks can have gaps.
example (n : ℕ) (hn : 8 < n) :
    verify ((n, [[8, 2]], 1), ([[(2, 2, 0), (8, 2, 7)]], [2], [2])) = true := by
  rw [verify_iff]
  simp [check, WellFormed, covers, consistent, step, hn, show 2 < n by omega,
    show 0 < n by omega]
  grind

-- Each empty row needs its own unit of budget, even for identical paths.
example : verify ((1, [[], []], 1), ([[(0, 0, 0)], [(0, 0, 0)]], [0, 0], [1, 1])) = false := by
  decide

-- Locally correct paths cannot give the same child different parents.
example : verify ((3, [[0, 2], [1, 2]], 1),
    ([[(0, 0, 0), (2, 0, 1)], [(1, 1, 0), (2, 1, 1)]], [2, 2], [2, 2])) = false := by
  decide

-- Even with no rows, an empty universe cannot supply a root.
example : verify ((0, [], 1), ([], [], [])) = false := by decide

end CSLibExtTest.Complexity.NPComplete.RootedTreeStorageAssignmentMemNP
