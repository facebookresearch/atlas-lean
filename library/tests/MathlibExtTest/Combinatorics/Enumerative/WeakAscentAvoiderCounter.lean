/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderCounter

/-!
# Tests for systems with one counter

The check accepts correct entries, and rejects a wrong value and a wrong recurrence. An accepted
entry gives a formula for all lengths. The three families of sets of patterns are represented.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderCounter

open MetaMathlibExt WeakAscentProfile
open AscentProfile (Entry Sat comb flagsOf)

-- The entry of the powers of two.
local notation "powers" => Entry.mk [256, 128, 64, 32, 16, 8, 4, 2, 1] [2, 0] [0, 3]

example : checkGrow (rule001 (forbid [1, 101, 102, 201])) none powers = true := by decide +kernel

example : checkGrow (rule012 (forbid [10, 12, 101, 102, 120, 201])) none powers = true := by
  decide +kernel

example : checkGrow (rule021 (forbid [10, 11, 21, 100, 101, 102, 110, 120, 201, 210])) none powers =
    true := by decide +kernel

-- A wrong first value, and a recurrence that holds for the numbers but not for the other
-- coordinates of the system.
example : checkGrow (rule001 (forbid [1, 101, 102, 201])) none
    ⟨[257, 128, 64, 32, 16, 8, 4, 2, 1], [2, 0], [0, 3]⟩ = false := by decide +kernel

example : checkGrow (rule001 (forbid [1, 101, 102, 201])) none
    ⟨[256, 128, 64, 32, 16, 8, 4, 2, 1], [0], [2]⟩ = false := by decide +kernel

example (n : ℕ) : (weakAscentAvoiders {[0, 0, 1], [1, 0, 1], [1, 0, 2], [2, 0, 1]} (n + 1)).ncard =
    2 ^ n := by
  rw [ncard_weakAscentAvoiders (by decide),
    show flagsOf {[0, 0, 1], [1, 0, 1], [1, 0, 2], [2, 0, 1]} = forbid [1, 101, 102, 201] by decide,
    paths_start_001 rfl rfl rfl rfl rfl rfl]
  have h : Sat powers fun n => 2 ^ n := ⟨by decide, fun n => by simp [comb, pow_succ]; omega⟩
  exact congrFun ((sat_of_checkGrow (by decide +kernel)).eq (by decide) h) n

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderCounter
