/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscordanceDeadlinePanelReversal
import Mathlib.Tactic

/-! # Incompatible panels for consecutive discordance deadlines

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan repeats independent decisions. Our success condition is the detection of disagreement by the deadline. -/

namespace DiscordanceDeadlinePanelReversalTest
open MathlibExt.Probability.DiscordanceDeadlinePanelReversal

example : miss (3/4) 4 2 1 0 < miss (3/4) 4 2 0 1 ∧
    miss (3/4) 4 2 0 2 < miss (3/4) 4 2 1 1 := by norm_num [miss]

end DiscordanceDeadlinePanelReversalTest
