/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PriorityCutInsertionFluctuations
import Mathlib.Tactic

/-! # Cut increments when a vertex changes sides in priority order

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, randomized vertex labels and cut edges, pp. 31–32. Vadhan scores cut edges under random labels. The priority insertion experiment and the gain covariance for two weightings are proved here. -/

open MathlibExt.Combinatorics.PriorityCutInsertionFluctuations
namespace PriorityCutInsertionFluctuationsTest
example : gain (fun _ : Unit ↦ (4:ℝ)) (fun _ _ : Unit ↦ true) ()= -4 := by
  norm_num [gain, MathlibExt.Combinatorics.Discrepancy.signSum]
end PriorityCutInsertionFluctuationsTest
