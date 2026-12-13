/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedInventoryPairCheckRadius
import Mathlib.Tactic

/-! # Weighted disagreement of pair checks at fixed inventory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures coordinate disagreement. These pair checks forget the names of the two bit values and use unequal query weights. -/

namespace FixedInventoryPairCheckRadiusTest
open MathlibExt.InformationTheory.FixedInventoryPairCheckRadius Finset

-- A heavy near-complement changes fewer pair verdicts than the light swap.
example : distance (fun _ : Bool ↦ 2) (fun i : Fin 3 ↦ if i=0 then 1 else 4)
    univ {1,2} < distance (fun _ : Bool ↦ 2) (fun i : Fin 3 ↦ if i=0 then 1 else 4)
    {false} {0} := by
  norm_num [distance,Fintype.sum_bool,Fin.sum_univ_three]

end FixedInventoryPairCheckRadiusTest
