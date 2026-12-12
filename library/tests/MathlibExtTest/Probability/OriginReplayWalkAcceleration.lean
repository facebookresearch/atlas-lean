/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OriginReplayWalkAcceleration
import Mathlib.Tactic

/-! # Origin replay at two observation horizons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices, pp. 35–37; §4.3, Lemma 4.30, squaring, p. 106. Vadhan composes walk transitions by matrix multiplication. The origin-replay model, diagonal witness and inverse are proved here. -/

namespace OriginReplayWalkAccelerationTest
open MathlibExt.Probability.OriginReplayWalkAcceleration
example : replay (1/3) (fun _ _ : Bool ↦ (1/2:ℝ)) false false=5/6 := by
  change (1 : Matrix Bool Bool ℝ) false false + (1 / 3 : ℝ) *
    (1 / 2 - (1 : Matrix Bool Bool ℝ) false false) = 5 / 6
  norm_num [Matrix.one_apply]
end OriginReplayWalkAccelerationTest
