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

Vadhan repeats independent decisions. Our success condition is the detection of disagreement by
the deadline.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.2.3, pp. 22–23)][vadhan2012pseudorandomness]. -/

namespace DiscordanceDeadlinePanelReversalTest
open MathlibExt.Probability.DiscordanceDeadlinePanelReversal

example : miss (3/4) 4 2 1 0 < miss (3/4) 4 2 0 1 ∧
    miss (3/4) 4 2 0 2 < miss (3/4) 4 2 1 1 := by norm_num [miss]

end DiscordanceDeadlinePanelReversalTest
