/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PhaseCoupledRoundingFrontier
import Mathlib.Tactic

/-! # Extremal coupled rounding on a finite phase grid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, uniform sampling, p. 24; §2.5, Problem 2.2, p. 41. Vadhan asks about sampling from an integer range instead of fair bits. The two-coordinate rounding frontier on a supplied uniform grid is proved here. -/

open MathlibExt.Probability.PhaseCoupledRoundingFrontier
namespace PhaseCoupledRoundingFrontierTest
-- Two half-integral entries can sum to a constant under opposite phases.
example : risk 2 {0} {1}=0 ∧ risk 2 {0} {0}=1 := by norm_num [risk,Finset.sum_range_succ]
end PhaseCoupledRoundingFrontierTest
