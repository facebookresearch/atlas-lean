/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BipartiteOneJumpClockConic
import Mathlib.Tactic

/-! # Bipartite single-jump calibration at two recording lengths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions, p. 36. Vadhan describes a walk by stochastic transitions. This experiment uses conditioned single-move records with the named starting row and observations in both directions. -/

namespace BipartiteOneJumpClockConicTest
open MathlibExt.Probability.BipartiteOneJumpClockConic

example (x y : Bool → ℝ) : same (fun i j ↦ x i+y j) (fun i j ↦ (2*x i+1)+(2*y j-1)) := by
  constructor <;> intro i <;> refine ⟨2,by norm_num,?_⟩ <;> intro j <;> ring

end BipartiteOneJumpClockConicTest
