/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedSeedCappedOutputRegion
import Mathlib.Tactic

/-! # Joint outputs at two fixed seeds under an atom cap

Source: Salil P. Vadhan, [*Pseudorandomness*](
https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §6.1.2, atom caps, pp. 171–173; §6.1, seeded maps, pp. 176–179.
Vadhan defines capped sources and seeded extraction. The example computes one cell mass. The
attainable region is proved in the imported module. -/

namespace PairedSeedCappedOutputRegionTest
open MathlibExt.Probability.PairedSeedCappedOutputRegion
example : cell (fun b : Bool ↦ if b then 3 else 0) (fun _ ↦ 1/2) 3 = 1/2 := by
  norm_num [cell,Finset.sum_filter,Fintype.sum_bool]; decide
end PairedSeedCappedOutputRegionTest
