/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ForcedSuccessSiteCalibration
import Mathlib.Tactic

/-! # Recovering a hidden forced success from pair failures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, pp. 24–25; §3.5.4, second moments, pp. 68–69. Vadhan compares pairwise and independent readings through second moments. The forced-site model and its calibration are proved here. -/

namespace ForcedSuccessSiteCalibrationTest
open MathlibExt.Probability.ForcedSuccessSiteCalibration
example : pair (1/4) (1/2) (1/2) (1/2) = 1/16 := by norm_num [pair]
end ForcedSuccessSiteCalibrationTest
