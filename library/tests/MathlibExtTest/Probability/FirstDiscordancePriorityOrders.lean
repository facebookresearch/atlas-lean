/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstDiscordancePriorityOrders
import Mathlib.Tactic

/-! # First-discordance outcomes under priority ordering

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent trials, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan samples independent trials and analyzes repetition. The asymmetric pair scan and its order optimization are proved here. -/

namespace FirstDiscordancePriorityOrdersTest
open MathlibExt.Probability.FirstDiscordancePriorityOrders
example : positive (fun _ : Bool ↦ 1/2) (fun i ↦ if i then 3/4 else 1/4) [true,false] =
    7/16 := by norm_num [positive]

-- Pair a biased coin with an independent fair coin in each trial.
example (b : ℝ) : b*(1-1/2)+(1-b)*(1/2)=1/2 ∧ b*(1-1/2)/(1/2)=b := by
  constructor <;> ring
end FirstDiscordancePriorityOrdersTest
