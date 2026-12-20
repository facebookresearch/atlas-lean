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

private def puzzle (m : ℕ) :=
  bitEncode ((2, 2, [[0, 0], [1, 0]], m) : ShortSynchronizingWordInstance)

private def witness (C : List (ℕ × List ℕ)) := bitEncode C

example : checkRaw (puzzle 1) (witness [(1, [0, 0])]) = true := by decide +kernel

example : checkRaw (puzzle 2) (witness [(0, [0, 1]), (1, [0, 0])]) = true := by decide +kernel

-- The same word is longer than the bound `1`.
example : checkRaw (puzzle 1) (witness [(0, [0, 1]), (1, [0, 0])]) = false := by decide +kernel

-- The first row is not the column of letter `1`.
example : checkRaw (puzzle 1) (witness [(1, [0, 1])]) = false := by decide +kernel

example : checkRaw (puzzle 1) (witness [(1, [0])]) = false := by decide +kernel

-- Letter `1` sends state `1` to `0`, not to `1`.
example : checkRaw (puzzle 2) (witness [(0, [0, 1]), (1, [0, 1])]) = false := by decide +kernel

-- Every step is right, but the last row is not constant.
example : checkRaw (puzzle 1) (witness [(0, [0, 1])]) = false := by decide +kernel

example : checkRaw (puzzle 1) (witness [(2, [0, 0])]) = false := by decide +kernel

example : checkRaw (puzzle 1) (witness []) = false := by decide +kernel

-- With a single state the empty word synchronizes.
example : checkRaw (bitEncode ((1, 1, [[0]], 0) : ShortSynchronizingWordInstance)) (witness []) =
    true := by decide +kernel

example : checkRaw (puzzle 1) [true] = false := by decide +kernel

example : checkRaw [true] (witness [(1, [0, 0])]) = false := by decide +kernel

example : shortSynchronizingWordDec ∈ Cslib.Complexity.NP := shortSynchronizingWord_mem_NP

end CSLibExtTest.Complexity.NPComplete.ShortSynchronizingWordMemNP
