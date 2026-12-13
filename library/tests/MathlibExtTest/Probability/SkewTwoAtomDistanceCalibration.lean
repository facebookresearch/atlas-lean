/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SkewTwoAtomDistanceCalibration
import Mathlib.Tactic

/-! # Calibration by ordered two-atom overlap probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, statistical difference, p. 169. Vadhan defines statistical difference on finite laws. The inverse from a family of skew two-point references is derived here. -/

namespace SkewTwoAtomDistanceCalibrationTest
open MathlibExt.Probability.SkewTwoAtomDistanceCalibration
example : overlap (1/4) (1/2) (1/3)=7/12 ∧ overlap (1/4) (1/3) (1/2)=3/4 := by
  norm_num [overlap]
end SkewTwoAtomDistanceCalibrationTest
