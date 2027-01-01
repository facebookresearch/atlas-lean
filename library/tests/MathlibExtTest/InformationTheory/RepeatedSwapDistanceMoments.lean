/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RepeatedSwapDistanceMoments
import Mathlib.Tactic

/-! # Distance moments under repeated disjoint swaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures the fraction of disagreeing coordinates. The count-distance observation under two rounds of random swaps is derived here. -/

namespace RepeatedSwapDistanceMomentsTest
open MathlibExt.InformationTheory.RepeatedSwapDistanceMoments

example : panel 8 3 1 (1/2) = panel 10 2 2 (1/2) := by norm_num [panel]

end RepeatedSwapDistanceMomentsTest
