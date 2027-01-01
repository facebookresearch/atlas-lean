/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedThresholdOffdiagonalMeter
import Mathlib.Tactic

/-! # Anonymous coupling in off-diagonal joint-hit assays

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan analyzes independent randomized repetitions. Here an unreported shared threshold can correlate two replies; only their joint hit is available. -/

namespace SharedThresholdOffdiagonalMeterTest
open MathlibExt.Probability.SharedThresholdOffdiagonalMeter

example : hit (1/2) (1/4) (3/4) = 7/32 := by norm_num [hit,min_def]

end SharedThresholdOffdiagonalMeterTest
