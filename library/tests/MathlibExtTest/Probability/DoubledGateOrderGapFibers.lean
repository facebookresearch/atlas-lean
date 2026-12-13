/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DoubledGateOrderGapFibers
import Mathlib.Tactic

/-! # Order-gap calibration of binary update gates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition probabilities, p. 36. Vadhan represents finite walks by transition matrices. The two order experiments with a doubled gate and separate row calibrations are derived here. -/

namespace DoubledGateOrderGapFibersTest
open MathlibExt.Probability.DoubledGateOrderGapFibers

example : scans (1/2) 0 0 1 4=(1,9/4) := by norm_num [scans]

end DoubledGateOrderGapFibersTest
