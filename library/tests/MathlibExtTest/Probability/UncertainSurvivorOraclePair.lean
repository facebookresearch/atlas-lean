/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UncertainSurvivorOraclePair
import Mathlib.Tactic

/-! # A two-probe design under an uncertain survivor law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for uniform mean estimation by oracle queries. The interval of survivor laws and its exact minimax spatial design are derived here. -/

namespace UncertainSurvivorOraclePairTest
open MathlibExt.Probability.UncertainSurvivorOraclePair

example : risk (1/2) (1/2) 0 (1/3)=5/12 := by norm_num [risk]

end UncertainSurvivorOraclePairTest
