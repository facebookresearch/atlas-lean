/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonCappedSourceLossFrontier
import Mathlib.Tactic

/-! # Simultaneous smoothing with a common atom cap

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169; §6.1.2, Definition 6.9, p. 173. Vadhan defines statistical difference and limits each atom of a weak source. The common repair for two inputs with possibly unequal caps is proved here. -/

namespace CommonCappedSourceLossFrontierTest
open MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion (tv)

example : tv (fun b : Bool ↦ if b then 1 else 0) (fun _ ↦ 1/2) = 1/2 := by
  norm_num [tv]

end CommonCappedSourceLossFrontierTest
