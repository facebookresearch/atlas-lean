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
private def rows : List Row :=
  [((2, 6), (1, 0, 3), (3, 6), [(1, 2)]), ((1, 0), (1, 1, 3), (0, 0), [])]

example : Accept ([(1, 3, 0, 2), (1, 2, 4, 0)], 6) rows := by
  simp [Accept, rows, Valid, Ledger, Link, Product, DigitStep, Separate, SameTrack, blank,
    List.forall₂_cons]

-- Changing the second machine at the same start creates a collision at time 1.
example : ¬Separate (1, 0, 3) (2, 1, 3) := by simp [Separate, SameTrack]

-- An incorrect intermediate product must not certify the correct final cost.
example : ¬Product 2 (3, 6) [(1, 3)] := by simp [Product, DigitStep, List.forall₂_cons]

example : Accept ([], 0) [] := by simp [Accept, Ledger, Link, blank]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness
