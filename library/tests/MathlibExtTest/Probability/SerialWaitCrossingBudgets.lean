/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SerialWaitCrossingBudgets
import Mathlib.Tactic

/-! # Crossing budgets for two-stage waiting-time mixtures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan studies independent summands. Finite moment comparison and feasible hidden rate-pair allocations for exponential delays are local. -/

namespace SerialWaitCrossingBudgetsTest
open MathlibExt.Probability.SerialWaitCrossingBudgets

-- One long route has the same first three scaled moments as two shorter routes in a fixed mix.
example (k : Fin 3) : moment 1 4 k = (1/3)*moment 1 2 k+(2/3)*moment 2 4 k := by
  fin_cases k <;> norm_num [moment]

end SerialWaitCrossingBudgetsTest
