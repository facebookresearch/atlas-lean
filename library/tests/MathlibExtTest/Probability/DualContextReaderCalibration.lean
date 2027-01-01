/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DualContextReaderCalibration
import Mathlib.Tactic

/-! # Two-context calibration from binary reader pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, repeated decisions, pp. 19–23; §3.5.4, pair moments, pp. 68–69. Vadhan treats random decisions and pair moments. The shared-reader two-context model and its inverse formulas are proved here. -/

open MathlibExt.Probability.DualContextReaderCalibration
namespace DualContextReaderCalibrationTest
-- A quarter high-class mass mixes these two response probabilities to one third.
example : AffineMap.lineMap (1/6 : ℝ) (5/6) (1/4 : ℝ)=1/3 := by
  norm_num [AffineMap.lineMap_apply_module]

-- The inversion also applies when the first context contains only low-class inputs.
example := recover 0 (1/4) (1/6) (5/6) (1/5) (4/5) (by norm_num) (by norm_num) (by norm_num)
end DualContextReaderCalibrationTest
