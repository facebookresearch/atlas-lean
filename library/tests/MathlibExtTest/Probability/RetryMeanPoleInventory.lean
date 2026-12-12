/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RetryMeanPoleInventory
import Mathlib.Tactic

/-! # Mean retry curves under tunable seed persistence

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2, one-sided repetition, p. 19; §3.5.4, repeated tests, pp. 68–69. Vadhan uses independent repetition and studies reuse of randomness. The partial-refresh waiting curve and its finite-grid inverse are proved here. -/

namespace RetryMeanPoleInventoryTest
open MathlibExt.Probability.RetryMeanPoleInventory
example : mean (fun _ : Unit ↦ 1/2) (fun _ ↦ 1) 3=2 := by
  norm_num [mean]
end RetryMeanPoleInventoryTest
