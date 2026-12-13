/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlackoutExchangeRunFibers
import Mathlib.Tactic

/-! # Duration-blind comparisons of one-sided attempt batches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2, one-sided error reduction, p. 19. Vadhan reduces one-sided error using independent attempts. The pre-batch joint blackout, exchange-only readouts and exact equal-rate obstruction are derived here. -/

namespace BlackoutExchangeRunFibersTest
open MathlibExt.Probability.BlackoutExchangeRunFibers

example : exchange (1/2) (1/4) 1 2 1 (fun n ↦ n^2) 0 0=5/4 := by norm_num [exchange]

end BlackoutExchangeRunFibersTest
