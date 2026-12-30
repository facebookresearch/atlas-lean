/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderRecurrence

/-!
# Tests for recurrences of numbers of avoiding weak ascent sequences

The check accepts a correct entry, and rejects a wrong value, a wrong recurrence and a set of
patterns with infinitely many states. An accepted entry gives a formula for all lengths.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderRecurrence

open MetaMathlibExt WeakAscentProfile
open AscentProfile (Entry Sat comb flagsOf)

-- The entry of the sequence `n + 1`.
local notation "integers" => Entry.mk [9, 8, 7, 6, 5, 4, 3, 2, 1] [0, 1, 0] [0, 0, 2]

local notation "patterns" => ({[0, 0, 1], [0, 1, 1], [0, 2, 1], [1, 0, 1], [1, 0, 2], [1, 1, 0],
  [2, 0, 1], [2, 1, 0]} : Finset (List ℕ))

example : checkFin [integers] (flagsOf patterns) = true := by decide +kernel

-- A wrong first value, and a wrong recurrence.
example : checkFin [⟨[10, 8, 7, 6, 5, 4, 3, 2, 1], [0, 1, 0], [0, 0, 2]⟩] (flagsOf patterns) =
    false := by decide +kernel

example : checkFin [⟨[9, 8, 7, 6, 5, 4, 3, 2, 1], [0, 0, 0], [0, 0, 1]⟩] (flagsOf patterns) =
    false := by decide +kernel

-- For these patterns the states are infinitely many.
example : checkFin [⟨[256, 128, 64, 32, 16, 8, 4, 2, 1], [2, 0], [0, 3]⟩]
    (forbid [1, 101, 102, 201]) = false := by decide +kernel

example (n : ℕ) : (weakAscentAvoiders patterns (n + 1)).ncard = n + 1 := by
  obtain ⟨e, he, h⟩ := sat_of_checkFin (T := [integers]) (F := flagsOf patterns) (by decide +kernel)
  obtain rfl : e = integers := by simpa using he
  have h' : Sat integers fun n => n + 1 := ⟨by decide, fun n => by simp [comb]; omega⟩
  rw [ncard_weakAscentAvoiders (by decide)]
  exact congrFun (h.eq (by decide) h') n

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderRecurrence
