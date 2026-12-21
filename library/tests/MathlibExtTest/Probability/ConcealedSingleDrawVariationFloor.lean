/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConcealedSingleDrawVariationFloor
import Mathlib.Tactic

/-! # Sharp variation loss on hiding one exceptional draw

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, event and half-norm variation, p. 169; §2.3.1, sampling, p. 24. Vadhan defines finite statistical difference and considers product laws. The hidden-position experiment and its optimal two-atom examples are proved here. -/

namespace ConcealedSingleDrawVariationFloorTest
open MathlibExt.Probability.ConcealedSingleDrawVariationFloor
example : excess (fun i : Bool ↦ if i then 1 else 0) (fun _ ↦ 1/2) true true = 1/4 := by
  norm_num [excess]
end ConcealedSingleDrawVariationFloorTest
