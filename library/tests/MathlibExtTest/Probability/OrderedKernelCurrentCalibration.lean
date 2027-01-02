/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrderedKernelCurrentCalibration
import Mathlib.Tactic

/-! # Identifying update order from two-step currents

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk matrices, pp. 35–37. Vadhan studies walk matrices. The two-order mixture and calibration from stationary currents are proved here. -/

open MathlibExt.Probability.OrderedKernelCurrentCalibration
namespace OrderedKernelCurrentCalibrationTest
-- There is one intermediate state in a singleton system.
example : traffic (fun _ : Unit ↦ 3) (fun _ _ ↦ 2) (fun _ _ ↦ 5) () ()=30 := by
  norm_num [traffic]
end OrderedKernelCurrentCalibrationTest
