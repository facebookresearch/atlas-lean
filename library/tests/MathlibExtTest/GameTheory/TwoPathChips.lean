/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.TwoPathChips
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoPathChips

namespace MathlibExtTest.GameTheory.TwoPathChips

private abbrev idle : Board := ({4}, {3, 3})
private abbrev picked : Board := ({2, 2}, {1})
private abbrev board : Board := (picked.1 + idle.1, picked.2 + idle.2)

-- Select two left chips and one right chip. Only the right survivor can reach zero;
-- idle chips, including both copies at distance three, stay on the board in either case.
example : Legal board idle picked ∧ reply idle picked true = ({4}, {0, 3, 3}) ∧
    reply idle picked false = ({1, 1, 4}, {3, 3}) ∧ Goal (reply idle picked true) ∧
    ¬ Goal (reply idle picked false) := by
  unfold Legal Goal; decide

-- Choosing the path on which no chips moved deletes nothing. It still costs a round and
-- reduces the surviving distances. An empty selection is not a legal way of passing.
example : Legal (({5, 5}, {4}) : Board) ({5}, {4}) ({5}, 0) ∧
    reply ({5}, {4}) ({5}, 0) false = ({4, 5}, {4}) ∧ ¬ Legal idle idle (0, 0) := by
  unfold Legal Goal; decide

example : CanWin 1 (start 1 1) := by
  right; refine ⟨(0, 0), start 1 1, ?_, ?_⟩
  · unfold Legal Goal; decide
  · intro r; cases r <;> unfold CanWin Goal <;> decide

example : CanWin 72 (start 3 12) := pusher_wins 3 (by decide)
example : CanWin 256 (start 4 32) := pusher_wins 4 (by decide)

-- Uniform over the round bound, rather than a failure to find a win by a chosen cutoff.
example (h : ℕ) : ¬ CanWin h (start 5 15) := fun hw => (by decide : ¬ 2 ^ 5 ≤ 2 * 15)
  (necessary_count hw)

#print axioms MathlibExt.GameTheory.TwoPathChips.pusher_wins
#print axioms MathlibExt.GameTheory.TwoPathChips.necessary_count

end MathlibExtTest.GameTheory.TwoPathChips
