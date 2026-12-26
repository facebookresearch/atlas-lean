/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedOddsDiscordanceIslands
import Mathlib.Tactic

/-! # Discordance bands under a common odds multiplier

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §3.5, Definition 3.21, p. 64. Vadhan considers marginal and joint output laws. Here two experiments with the same single-bit laws differ only in their reuse of a hidden source. -/

namespace SharedOddsDiscordanceIslandsTest
open MathlibExt.Probability.SharedOddsDiscordanceIslands

example : bit 0 = 1/2 := by norm_num [bit]

end SharedOddsDiscordanceIslandsTest
