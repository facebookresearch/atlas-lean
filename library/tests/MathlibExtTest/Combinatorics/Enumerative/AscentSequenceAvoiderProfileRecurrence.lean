/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscentSequenceAvoiderProfileRecurrence

/-!
# Tests for recurrences of numbers of avoiding ascent sequences

The checks accept a correct entry and reject entries with a wrong value or a wrong recurrence, and
the finite check rejects a set of patterns whose states its search does not exhaust. Accepted
entries give closed formulas for all lengths.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AscentSequenceAvoiderProfileRecurrence

open MetaMathlibExt AscentProfile

/-- The powers of two. -/
private def powers : Entry := ⟨[256, 128, 64, 32, 16, 8, 4, 2, 1], [0], [2]⟩

private theorem sat_powers : Sat powers fun n => 2 ^ n :=
  ⟨by decide, fun n => by simp [powers, comb, pow_succ, Nat.mul_comm]⟩

/-! ### Finitely many states -/

-- The ascent sequences that avoid these patterns are the weakly increasing ones.
private abbrev patterns : Finset (List ℕ) := {[0, 1, 0], [0, 2, 1], [1, 0, 0], [1, 0, 1]}

example : checkFin [powers] (flagsOf patterns) = true := by decide +kernel

-- A wrong first value, and a wrong recurrence.
example : checkFin [⟨[257, 128, 64, 32, 16, 8, 4, 2, 1], [0], [2]⟩] (flagsOf patterns) =
    false := by decide +kernel

example : checkFin [⟨[256, 128, 64, 32, 16, 8, 4, 2, 1], [0], [3]⟩] (flagsOf patterns) =
    false := by decide +kernel

-- For `101` alone the search does not exhaust the states, so the system is not closed.
example : closed (system (flagsOf {[1, 0, 1]}) (explore (flagsOf {[1, 0, 1]}) 24 [start] [])) =
    false := by decide +kernel

example (n : ℕ) : (ascentAvoiders patterns (n + 1)).ncard = 2 ^ n := by
  obtain ⟨e, he, h⟩ := sat_of_checkFin (T := [powers]) (F := flagsOf patterns)
    (by decide +kernel)
  obtain rfl : e = powers := by simpa using he
  rw [ncard_ascentAvoiders (by decide)]
  exact congrFun (h.eq (by decide) sat_powers) n

/-! ### Families with a counter -/

example : fills (flagsOf {[0, 0, 1], [1, 0, 1], [1, 0, 2], [2, 0, 1]}) = true ∧
    fills (flagsOf {[0, 0, 1], [0, 1, 0], [1, 0, 2], [2, 0, 1]}) = false := by decide

example : checkFill [⟨[256, 128, 64, 32, 16, 8, 4, 2, 1], [2, 0], [0, 3]⟩]
    (flagsOf {[0, 0, 1], [1, 0, 1], [1, 0, 2], [2, 0, 1]}) = true := by decide +kernel

-- The recurrence must hold for every coordinate of the system, not only for the first one.
example : checkFill [⟨[256, 128, 64, 32, 16, 8, 4, 2, 1], [0, 0], [0, 2]⟩]
    (flagsOf {[0, 0, 1], [1, 0, 1], [1, 0, 2], [2, 0, 1]}) = false := by decide +kernel

example (n : ℕ) : (ascentAvoiders {[0, 0, 1], [1, 0, 1], [1, 0, 2], [2, 0, 1]} (n + 1)).ncard =
    2 ^ n := by
  let e : Entry := ⟨[256, 128, 64, 32, 16, 8, 4, 2, 1], [2, 0], [0, 3]⟩
  obtain ⟨e', he, h⟩ := sat_of_checkFill (T := [e])
    (F := flagsOf {[0, 0, 1], [1, 0, 1], [1, 0, 2], [2, 0, 1]}) (by decide) (by decide +kernel)
  obtain rfl : e' = e := by simpa using he
  have hp : Sat e fun n => 2 ^ n :=
    ⟨by decide, fun n => by simp [e, comb, pow_succ]; omega⟩
  rw [ncard_ascentAvoiders (by decide)]
  exact congrFun (h.eq (by decide) hp) n

end MathlibExtTest.Combinatorics.Enumerative.AscentSequenceAvoiderProfileRecurrence
