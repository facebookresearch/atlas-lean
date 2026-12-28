/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnonymousPairSurvivalFlowReversals
import Mathlib.Tactic

/-! # Partial reversals invisible to stationary pair survival

Vadhan represents steps by a transition operator. Here the initial endpoint is unreported and
directed stationary traffic is the unknown.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.4.2, walk transitions, p.
36)][vadhan2012pseudorandomness]. -/

namespace AnonymousPairSurvivalFlowReversalsTest
open MathlibExt.Probability.AnonymousPairSurvivalFlowReversals

example : survive 1 2 0 1 0 0 1=survive 1 2 0 0 1 0 1 := by norm_num [survive,paths]

end AnonymousPairSurvivalFlowReversalsTest
