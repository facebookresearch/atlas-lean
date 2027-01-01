/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanMemNP

/-!
# Tests for the two-machine unit-chain verifier

Check the distinction between a redundant arc and a fork, slot collisions, the two encodings of
machine 2 and the empty schedule.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan

private def three (E : Pairs) : Inst := ((2, [[(1, [1])], [(1, [1])], [(1, [1])]], 3), E)

private def witness (R : Pairs) : Pairs × Pairs := ([(1, 0), (1, 1), (1, 2)], R)

-- The entry (0,1) and arc (1,2) justify discarding the shortcut (0,2).
example : check (three [(0, 1), (1, 2), (0, 2)], witness [(0, 1)]) = true := by decide

-- Neither an empty table nor an invented path makes the two successors comparable.
example : check (three [(0, 1), (0, 2)], witness []) = false := by decide
example : check (three [(0, 1), (0, 2)], witness [(0, 0)]) = false := by decide

private def two : Inst := ((2, [[(1, [1])], [(1, [1, 2])]], 1), [])

example : check (two, [(1, 0), (1, 0)], []) = false := by decide
example : check (two, [(1, 0), (2, 0)], []) = true := by decide
example : uniqueTest (bitEncode ([(1, 0), (1, 0)] : Pairs)) = false := by decide
example : uniqueTest (bitEncode ([(1, 0), (2, 0)] : Pairs)) = true := by decide

-- The raw checker allows a noncanonical machine number in the instance but not the schedule.
example : checkRaw (delimit (delimit [false] ++ delimit []))
    (bitEncode (([], []) : Pairs × Pairs)) = true := by decide
example : uniqueTest (delimit (delimit [false])) = false := by decide
example : multipurposeParallelTwoMachinesUnitChainsMakespanDec [true] = false := rfl

example : multipurposeParallelTwoMachinesUnitChainsMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeParallelTwoMachinesUnitChainsMakespan_mem_NP

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanMemNP
