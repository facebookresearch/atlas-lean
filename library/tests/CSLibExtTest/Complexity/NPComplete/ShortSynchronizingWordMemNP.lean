/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ShortSynchronizingWordMemNP

/-!
# Tests for the SHORT SYNCHRONIZING WORD verifier

The automaton has the states `0` and `1`; letter `0` fixes both and letter `1` sends both to `0`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ShortSynchronizingWordMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

private def table : List (List ℕ) := [[0, 0], [1, 0]]

private def puzzle (m : ℕ) : ShortSynchronizingWordInstance := (2, 2, table, m)

example : check (puzzle 1) [1] = true := by decide +kernel

example : check (puzzle 2) [0, 1] = true := by decide +kernel

-- The same word is longer than the bound `1`.
example : check (puzzle 1) [0, 1] = false := by decide +kernel

-- The states reached after the letters `1`, `0` and the word `01`.
example : reached table [1] = [0, 0] := by decide +kernel

example : reached table [0] = [0, 1] := by decide +kernel

example : reached table [0, 1] = [0, 0] := by decide +kernel

-- Letter `0` keeps the two states apart.
example : check (puzzle 1) [0] = false := by decide +kernel

example : check (puzzle 1) [2] = false := by decide +kernel

example : check (puzzle 1) [] = false := by decide +kernel

-- With a single state the empty word synchronizes.
example : check (1, 1, [[0]], 0) [] = true := by decide +kernel

-- Words are read from left to right: `01` synchronizes these three states and `10` does not.
example : check (3, 2, [[0, 2], [0, 2], [1, 0]], 2) [0, 1] = true := by decide +kernel

example : check (3, 2, [[0, 2], [0, 2], [1, 0]], 2) [1, 0] = false := by decide +kernel

-- Without states no state is reached.
example : check (0, 0, [], 0) [] = false := by decide +kernel

-- Malformed tables: a missing row, a short row, and an entry that is not a state.
example : check (2, 2, [[0, 0]], 1) [1] = false := by decide +kernel

example : check (2, 2, [[0, 0], [1]], 1) [1] = false := by decide +kernel

example : check (2, 2, [[0, 0], [2, 0]], 1) [1] = false := by decide +kernel

-- The bit string `1` encodes neither a word nor an instance.
example : bitDecode (α := List ℕ) [true] = none := by decide +kernel

example : bitDecode (α := ShortSynchronizingWordInstance) [true] = none := by decide +kernel

example : shortSynchronizingWordDec ∈ Cslib.Complexity.NP := shortSynchronizingWord_mem_NP

end CSLibExtTest.Complexity.NPComplete.ShortSynchronizingWordMemNP
