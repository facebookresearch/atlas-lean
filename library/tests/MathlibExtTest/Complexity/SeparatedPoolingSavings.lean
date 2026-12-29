/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SeparatedPoolingSavings
import Mathlib.Tactic

-- Count the test operations contributed by every possible batch of tickets. Start with
-- one empty word per stratum, then extend each clean or already flagged word by one ticket.
private def counts (sound : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let (clean,dirty) := counts sound n
           (sound*clean,(20-sound)*clean+20*dirty)
private def tests (sound n : ℕ) := let (c,d) := counts sound n; c+(n+1)*d
private def bill (n : ℕ) := 6*tests 13 n+tests 19 n
private def separate (n : ℕ) := 7*20^n*n

example : bill 3<separate 3 ∧ separate 7<bill 7 ∧ bill 14<separate 14 ∧ separate 25<bill 25 := by
  decide
