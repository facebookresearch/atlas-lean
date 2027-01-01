/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardinessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness

example : twoMachineUnitNoWaitJobShopWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  twoMachineUnitNoWaitJobShopWeightedTardiness_mem_NP

-- Two jobs start on machine 1 one tick apart. Their intervals overlap but their tracks differ.
-- The first job contributes 2 * 3; the second has weight zero and finishes early.
private def rows : List Row := [((1, 3, 0, 2), 0), ((1, 2, 4, 0), 1)]

example : check (([(1, 3, 0, 2), (1, 2, 4, 0)], 6), rows) = true := by decide

-- Changing the second machine at the same start creates a collision at time 1.
example : apart ((1, 3, 0, 2), 0) ((2, 2, 4, 0), 1) = false := by decide

example : check (([(1, 3, 0, 2), (2, 2, 4, 0)], 6), [((1, 3, 0, 2), 0), ((2, 2, 4, 0), 1)]) =
    false := by decide

-- The same schedule exceeds a budget of 5, and the rows must list exactly the jobs of the instance.
example : check (([(1, 3, 0, 2), (1, 2, 4, 0)], 5), rows) = false := by decide

example : check (([(1, 3, 0, 2)], 6), rows) = false := by decide

example : check (([], 0), []) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness
