/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MigratingBucketMergeCalibration
import Mathlib.Tactic

/-! # Moving buckets between two merge surveys

Vadhan studies the second frequency moment. Its increment under a cross-bank merge is used only
through floor-cancelling contrasts.

Source: [Salil P. Vadhan, *Pseudorandomness* (§3.6, p. 76)][vadhan2012pseudorandomness]. -/

namespace MigratingBucketMergeCalibrationTest
open MathlibExt.Probability.MigratingBucketMergeCalibration

example : probe 7 5 3 1 = probe 14 (5/2) 6 (1/2) ∧ probe 7 5 3 1 ≠ probe 14 5 6 1 := by
  norm_num [probe]

end MigratingBucketMergeCalibrationTest
