/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RankProtocolUpperBound

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Protocol

-- Empty column sets cause no problem: the spanning message may have length zero.
example (f : Unit → Fin 0 → Bool) : commComplexity f ≤ 1 := by
  have h : (commMatrix ℝ f).rank ≤ 0 := by simpa using (commMatrix ℝ f).rank_le_card_width
  exact (communication_le_rank_add_one f).trans (Nat.add_le_add_right h 1)
