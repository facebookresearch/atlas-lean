/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CorrelatedSketchTransferCalibration
import Mathlib.Tactic

/-! # Transfer calibration for a signed frequency sketch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, signed-counter construction, p. 76. Vadhan describes a signed counter for a stream frequency moment. The correlated-sign detector and finite intervention inverse are derived here. -/

namespace CorrelatedSketchTransferCalibrationTest
open MathlibExt.Probability.CorrelatedSketchTransferCalibration

example : energy (1/2) 2 3 (fun i : Bool ↦ if i then 2 else 1)=17 := by
  norm_num [energy,Fintype.sum_bool]

end CorrelatedSketchTransferCalibrationTest
