/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalStopping.SheppUrn
import Mathlib.Tactic.NormNum

/-!
# Tests for stopping draws from an urn of balls worth −1 and +1

Exact values of the urn:

* $V(1, 1) = 1/2$, $V(2, 2) = 2/3$, $V(4, 3) = 12/35$ and $V(6, 4) = 1/15$;
* $V(3, 2) = 1/5$ although the urn sums to $-1$: never stopping gains $-1$, the rule that draws
  while the value of the urn left is positive has the expected gain $1/5$, and no stopping rule that
  depends on the draws so far has a larger one.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.OptimalStopping.SheppUrn

open MathlibExt.Probability.OptimalStopping.SheppUrn

/-- The values $V(1, 1) = 1/2$, $V(2, 2) = 2/3$, $V(4, 3) = 12/35$ and $V(6, 4) = 1/15$. -/
example : urnValue 1 1 = 1 / 2 ∧ urnValue 2 2 = 2 / 3 ∧ urnValue 4 3 = 12 / 35 ∧
    urnValue 6 4 = 1 / 15 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [urnValue_succ_succ, urnValue_zero_left, urnValue_zero_right, max_def]

/-- $V(3, 2) = 1/5$ although the urn of $3$ balls worth $-1$ and $2$ worth $+1$ sums to $-1$: never
stopping gains $-1$, the rule that draws while the value of the urn left is positive has the
expected gain $1/5$, and every stopping rule that depends on the draws so far has an expected gain
of at most $1/5$. -/
example : urnValue 3 2 = 1 / 5 ∧ ruleGain (fun _ => false) 3 2 [] = -1 ∧
    ruleGain (drawWhilePositive 3 2) 3 2 [] = 1 / 5 ∧
    ∀ rule : List Bool → Bool, ruleGain rule 3 2 [] ≤ 1 / 5 := by
  have hV : urnValue 3 2 = 1 / 5 := by
    norm_num [urnValue_succ_succ, urnValue_zero_left, urnValue_zero_right, max_def]
  refine ⟨hV, by rw [ruleGain_never]; norm_num, by rw [ruleGain_drawWhilePositive, hV],
    fun rule => hV ▸ ruleGain_le_urnValue rule 3 2 []⟩

end MathlibExtTest.Probability.OptimalStopping.SheppUrn
