/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedResetRayCalibration
import Mathlib.Tactic

/-! # Calibrating a shared reset destination in two walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices of walks, pp. 35–37. Vadhan represents finite walks by transition matrices. The two-experiment reset model and identifiability tests are proved here. -/

open MathlibExt.Probability.PairedResetRayCalibration
namespace PairedResetRayCalibrationTest
-- A deterministic swap exchanges the two population masses.
example (p : Bool → ℝ) :
    Matrix.vecMul p (Matrix.of fun i j ↦ if i = !j then 1 else 0) true=p false := by
  simp [Matrix.vecMul, dotProduct]
end PairedResetRayCalibrationTest
