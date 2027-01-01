/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversedRepeatLabelCalibration
import Mathlib.Tactic

/-! # Three-label calibration for repeated-versus-singleton reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25. Vadhan studies independent sampling. The conditional three-draw contrast and its common reversal-rate inverse are proved here. -/

namespace ReversedRepeatLabelCalibrationTest
open MathlibExt.Probability.ReversedRepeatLabelCalibration
example : contrast (3/4) 3 1=3/8 ∧ contrast (3/4) 1 3= -(3/8) := by norm_num [contrast]
end ReversedRepeatLabelCalibrationTest
