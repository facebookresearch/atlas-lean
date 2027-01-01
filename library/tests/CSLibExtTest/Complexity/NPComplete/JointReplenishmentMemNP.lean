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

-- Two items over two periods: the holding costs are 2 and 0, the minor costs 1 and 2, the major
-- cost is 4, and `B` is the bound.
private def sample (B : ℕ) : JointReplenishmentInstance :=
  (2, [[0, 3], [1, 0]], [2, 0], [1, 2], 4, B)

-- Three units of the first item are held for one period. Both items are ordered together:
-- the minor charges are 1 and 2, the holding charge is 6, and the single major charge is 4.
example : check (sample 13, [[3, 0], [1, 0]]) = true := by decide

-- The bound 9 covers only the minor and holding charges, and 12 is one below the cost.
example : check (sample 9, [[3, 0], [1, 0]]) = false := by decide
example : check (sample 12, [[3, 0], [1, 0]]) = false := by decide

-- Ordering the first item only when it is needed saves the holding charge, but pays the major
-- charge twice.
example : check (sample 11, [[0, 3], [1, 0]]) = true := by decide
example : check (sample 10, [[0, 3], [1, 0]]) = false := by decide

-- One unit too few of the first item, the second item ordered a period late, and no row for the
-- second item.
example : check (sample 13, [[2, 0], [1, 0]]) = false := by decide
example : check (sample 13, [[3, 0], [0, 1]]) = false := by decide
example : check (sample 13, [[3, 0]]) = false := by decide

-- A demand row that does not have one entry per period.
example : check ((2, [[0]], [2], [1], 4, 13), [[0, 0]]) = false := by decide

-- With no items even a large binary horizon needs no table.
example : check ((2 ^ 100, [], [], [], 1, 0), []) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.JointReplenishment
