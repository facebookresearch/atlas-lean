/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoupledWalkLastSplit
import Mathlib.Tactic

/-! # Last-split accounting for coupled walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition probabilities, pp. 35–36. Vadhan evolves finite walk laws by their transition matrices. This coupled experiment allows equal walkers to split again after meeting; it is not an absorbing coupling. -/

open MathlibExt.Probability.CoupledWalkLastSplit Finset
namespace CoupledWalkLastSplitTest
-- A sole disagreement state persists with probability one half on each step.
-- Its mass surviving two consecutive steps is one quarter, excluding all reentries.
example : survive (fun _ _ : Unit ↦ (1/2:ℝ)) univ 2 (fun _ ↦ 1) ()=1/4 := by
  norm_num [survive,Matrix.vecMul,dotProduct]
end CoupledWalkLastSplitTest
