/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UniqueMaximumTwoThreeCalibration
import Mathlib.Tactic

/-! # Two censored maximum histograms on an ordered alphabet

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite samples, pp. 24–25. Vadhan studies repeated finite sampling. The tie-censored maximum experiment and its inverse are proved here. -/

open MathlibExt.Probability.UniqueMaximumTwoThreeCalibration
namespace UniqueMaximumTwoThreeCalibrationTest
example : win (fun _ ↦ (1/3:ℝ)) 2 2=4/9 := by norm_num [win,Finset.sum_range_succ]
end UniqueMaximumTwoThreeCalibrationTest
