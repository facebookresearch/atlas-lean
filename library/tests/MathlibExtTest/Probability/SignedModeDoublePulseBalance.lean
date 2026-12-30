/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SignedModeDoublePulseBalance
import Mathlib.Tactic

/-! # An opposite-sign obstruction to balanced return schedules

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), published December 2012 version,
§2.4.2–2.4.3, pp. 36–40. Vadhan analyzes walk eigenvalues. The two marked transitions and
universal test over strictly positive pulse kernels are added here. -/

namespace SignedModeDoublePulseBalanceTest
open MathlibExt.Probability.SignedModeDoublePulseBalance

example : trace (fun _ _ : Unit ↦ 1) (fun _ ↦ (-1/2:ℝ)) (fun _ _ ↦ 1) 1 3 = 1/16 := by
  norm_num [trace]

end SignedModeDoublePulseBalanceTest
