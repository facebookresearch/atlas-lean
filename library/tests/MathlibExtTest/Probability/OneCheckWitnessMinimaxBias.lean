/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneCheckWitnessMinimaxBias
import Mathlib.Tactic

/-! # A one-check minimax reciprocal witness charge

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, DNF witness occurrences, pp. 29–30. Vadhan samples satisfying assignment–clause occurrences. The sharp one-check relative-bias tradeoff over an interval of witness rates is proved here. -/

namespace OneCheckWitnessMinimaxBiasTest
open MathlibExt.Probability.OneCheckWitnessMinimaxBias
example : err 3 (-2) (1/2)=0 ∧ err 3 (-2) (3/4)=1/8 := by norm_num [err]
end OneCheckWitnessMinimaxBiasTest
