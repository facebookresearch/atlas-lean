/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneMissingLabelBatchCalibration
import Mathlib.Tactic

/-! # The uniquely missing label in consecutive occupancy panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25. Vadhan samples with independent repetitions. The omission profiles and their inverse under label-dependent recording are proved here. -/

namespace OneMissingLabelBatchCalibrationTest
open MathlibExt.Probability.OneMissingLabelBatchCalibration
example : weights (fun i : Bool ↦ if i then 1/3 else 2/3) (fun _ ↦ 1) false=(1/3,1/9) := by
  unfold weights
  rw [show (Finset.univ : Finset Bool).erase false={true} by decide]
  norm_num
end OneMissingLabelBatchCalibrationTest
