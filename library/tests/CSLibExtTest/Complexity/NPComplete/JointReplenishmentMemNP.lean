/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.JointReplenishmentMemNP

namespace MetaMathlibExt.Complexity.NPComplete.JointReplenishment

example : jointReplenishmentDec ∈ Cslib.Complexity.NP := jointReplenishment_mem_NP

-- Three units of the first item are held for one period. Both items are ordered together:
-- the minor charges are 1 and 2, the holding charge is 6, and the single major charge is 4.
private def sample : JointReplenishmentInstance := (2, [[0, 3], [1, 0]], [2, 0], [1, 2], 4, 13)

private def witness (cost : ℕ) : Certificate :=
  (2, [0, 1, 2],
    [[(3, 0, 0, []), (0, 0, cost, [(3, 6), (1, 2), (0, 0)]), (0, 0, cost, [])],
     [(1, 7, 0, [])], [(0, 9, 0, [])]])

example : Valid sample (witness 13) := by
  unfold Valid Ledger Covers Product
  decide

-- Reporting only the minor and holding charges fails the major-charge test.
example : ¬Valid sample (witness 9) := by
  unfold Valid Ledger Covers Product
  decide

-- A false product cannot be justified by a correct line for the half-stock.
example : ¬Product 2 [(3, 5), (1, 2), (0, 0)] := by
  unfold Product
  decide

-- With no items even a large binary horizon needs no table or index list.
example : Valid (2 ^ 100, [], [], [], 1, 0) (0, [], []) := by
  simp [Valid]

end MetaMathlibExt.Complexity.NPComplete.JointReplenishment
