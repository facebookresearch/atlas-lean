/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EitherGatePoolCalibration
import Mathlib.Tactic

/-! # Calibrating mixed all-success and any-success readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, error reduction by repetition, pp. 19–23. Vadhan uses repeated randomized trials for error reduction. The mixed-gate observation experiment and the five-reading calibration are proved here. -/

namespace EitherGatePoolCalibrationTest
open MathlibExt.Probability.EitherGatePoolCalibration
example : level (1/3) (1/2) (1/2) 0 1=1/3 ∧
    level (1/3) (1/2) (1/2) 0 2=1/3 := by norm_num [level]
end EitherGatePoolCalibrationTest
