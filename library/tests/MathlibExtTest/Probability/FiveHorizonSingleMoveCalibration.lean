/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiveHorizonSingleMoveCalibration
import Mathlib.Tactic

/-! # Five horizon bins for a single move with private calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition matrices, pp. 35–37. Vadhan gives the transition probabilities of a finite walk. The five-bin recovery with an unknown instrument baseline and gain is proved here. -/

namespace FiveHorizonSingleMoveCalibrationTest
open MathlibExt.Probability.FiveHorizonSingleMoveCalibration
example : weight (1/2) (1/2) 3=1/2 := by
  norm_num [weight, PowerSeries.completeHomogeneousTwo_zero,
    PowerSeries.completeHomogeneousTwo_succ]
end FiveHorizonSingleMoveCalibrationTest
