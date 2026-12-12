/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OpposedSourcePruningPrice
import Mathlib.Tactic

/-! # Opposed signed changes under shared deletions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan describes sources uniform on finite supports. The cheapest shared pruning mask for opposing count changes is determined here. -/

namespace OpposedSourcePruningPriceTest
open MathlibExt.InformationTheory.OpposedSourcePruningPrice

example : valid 1 5 4 2 3 1 1 3 2 0 0 0 ∧ ¬ valid 1 5 4 2 3 1 1 2 2 0 0 0 := by
  norm_num [valid]

end OpposedSourcePruningPriceTest
