/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CycleRankMemNP

/-!
# Cycle rank verifier tests

The verifier checks only targets, permits a loop at a positive label and rules out a tie
at the top of a directed cycle. Duplicate arcs are compared after decoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.CycleRankMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.CycleRank

example : cycleRankDec ∈ Cslib.Complexity.NP := cycleRank_mem_NP

private def accepts (i : CycleRankInstance) (c : List Row) : Bool :=
  verify (bitEncode i, bitEncode c)

-- The source and isolated vertices need no rows.
example : accepts (1000, [(0, 1)], 0) [(1, 0, [1])] = true := by decide +kernel

example : accepts (1, [(0, 0)], 1) [(0, 1, [0])] = true := by decide +kernel
example : accepts (1, [(0, 0)], 1) [(0, 0, [0])] = false := by decide +kernel

private abbrev cycle : CycleRankInstance := (2, [(0, 1), (1, 0)], 1)

example : accepts cycle [(0, 1, [0, 1]), (1, 0, [1])] = true := by decide +kernel
-- Missing closure and mutually listed equal maxima both fail.
example : accepts cycle [(0, 1, [0]), (1, 0, [1])] = false := by decide +kernel
example : accepts cycle [(0, 1, [0, 1]), (1, 1, [1, 0])] = false := by decide +kernel

-- The two encodings of the head both denote 2.
example : distinctArcs (delimit (delimit [] ++ [false]) ++
    delimit (delimit [] ++ [false, true])) = false := by decide +kernel

example : verify ([], []) = false := by decide +kernel
example : verify (bitEncode cycle, [true]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.CycleRankMemNP
