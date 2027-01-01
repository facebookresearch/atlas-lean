/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ErasureRobustThresholdVariation
import Mathlib.Tactic

/-! # Three candidate threshold cuts with one erasure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference using events. The adversarial threshold loss and sharp four-extrema formula are derived here. -/

namespace ErasureRobustThresholdVariationTest
open MathlibExt.Probability.ErasureRobustThresholdVariation

example : two (-1/4) (1/2)=3/4 := by norm_num [two]

end ErasureRobustThresholdVariationTest
