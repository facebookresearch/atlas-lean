/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiveMassQuartetCollisionBlindness
import Mathlib.Tactic

/-! # Deleting one of five labels before a collision audit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, p. 180. Vadhan relates collision to two independent source draws. Reciprocal reweighting and the sharp count of blind deletions are local questions. -/

namespace FiveMassQuartetCollisionBlindnessTest
open MathlibExt.Probability.FiveMassQuartetCollisionBlindness

example : hit 1 2 4 8 = hit (1:ℝ) (1/2) (1/4) (1/8) ∧
    hit 1 2 4 16 ≠ hit 1 (1/2) (1/4) (1/16) := by norm_num [hit]

end FiveMassQuartetCollisionBlindnessTest
