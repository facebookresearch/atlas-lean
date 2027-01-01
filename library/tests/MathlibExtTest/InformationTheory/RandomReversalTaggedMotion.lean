/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomReversalTaggedMotion
import Mathlib.Tactic

/-! # Tagged motion under an unknown interval reversal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, indexed codewords and disagreements, pp. 132–134. Vadhan uses indexed words and coordinate disagreements. The random reversal channel and the inverse from tag motion are proved here. -/

open MathlibExt.InformationTheory.RandomReversalTaggedMotion
namespace RandomReversalTaggedMotionTest
example : move (fun i j ↦ if i+j=4 then (1:ℝ) else 0) 1 3=2 := by
  simp only [move,Finset.sum_range_succ,Finset.sum_range_zero]; norm_num
end RandomReversalTaggedMotionTest
