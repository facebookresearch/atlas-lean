/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClauseDiscordanceGainFibers
import Mathlib.Tactic

/-! # Visibility-weighted discordance of two clauses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, Computational Problem 2.33, p. 29. Vadhan discusses approximate counting for DNF. This test checks
the equal-level versus nested-pair odds identity at exposure two for $u=3$ and gains $2,4$. -/

namespace ClauseDiscordanceGainFibersTest
open MathlibExt.Probability.ClauseDiscordanceGainFibers

example : odds 2 3 3 2 = odds 4 1 3 2 := by norm_num [odds]

end ClauseDiscordanceGainFibersTest
