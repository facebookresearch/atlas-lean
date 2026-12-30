/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BipartiteOccupancyMergerCalibration
import Mathlib.Tactic

/-! # Paired occupancy losses with uncalibrated merger gains

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25; §3.5.3, hashing, pp. 66–67. Vadhan studies sampling and static hashing. The two-panel merger experiment and its exact additive ambiguity are derived here. -/

namespace BipartiteOccupancyMergerCalibrationTest
open MathlibExt.Probability.BipartiteOccupancyMergerCalibration
example : losses (1/3) (1/6) 2=(2/9,1/2) := by norm_num [losses]
end BipartiteOccupancyMergerCalibrationTest
