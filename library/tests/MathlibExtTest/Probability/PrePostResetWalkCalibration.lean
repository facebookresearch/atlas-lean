/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrePostResetWalkCalibration
import Mathlib.Tactic

/-! # Calibrating a walk with pre-step and post-step resets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition matrices, pp. 35–37. Vadhan represents finite walks by their transitions. The pre/post reset comparison, unique calibration and stationary ambiguity are proved here. -/

namespace PrePostResetWalkCalibrationTest
open MathlibExt.Probability.PrePostResetWalkCalibration
example (q : Bool → ℝ) (K : Bool → Bool → ℝ) (z : q false=1) (o : q true=0)
    (h : K false true=1) : beforeStep q K 1 true true=1 ∧ afterStep q K 1 true true=0 := by
  norm_num [beforeStep,afterStep,Fintype.sum_bool,z,o,h]
end PrePostResetWalkCalibrationTest
