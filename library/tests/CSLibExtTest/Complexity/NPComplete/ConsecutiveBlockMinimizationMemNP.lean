/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationMemNP

/-!
# CONSECUTIVE BLOCK MINIMIZATION: membership and verifier tests
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveBlockMinimizationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

example : consecutiveBlockMinimizationDec ∈ Cslib.Complexity.NP :=
  consecutiveBlockMinimization_mem_NP

private def accepts (i : ConsecutiveBlockMinimizationInstance) (c : Certificate) : Bool :=
  verify (bitEncode i, bitEncode c)

-- Moving the middle column to the front gives one block ending at the right boundary.
private abbrev separated : ConsecutiveBlockMinimizationInstance := (3, [[true, false, true]], 1)

example : accepts separated ([0], [1, 0, 2], [(0, 2)]) = true := by decide +kernel

-- The original order misses a block end or exceeds the budget.
example : accepts separated ([0], [0, 1, 2], [(0, 2)]) = false := by decide +kernel
example : accepts separated ([0], [0, 1, 2], [(0, 0), (0, 2)]) = false := by decide +kernel

-- Block ends at the same column in different rows count separately.
private abbrev repeated : ConsecutiveBlockMinimizationInstance :=
  (2, [[true, false], [true, false]], 2)

example : accepts repeated ([1, 0], [0, 1], [(0, 0), (1, 0)]) = true := by decide +kernel
example : accepts repeated ([1, 0], [0, 1], [(0, 0), (0, 0)]) = false := by decide +kernel

-- Omitting a column or repeating a row index is not allowed.
example : accepts separated ([0], [1, 1, 2], [(0, 2)]) = false := by decide +kernel
example : accepts (1, [[false], [true]], 1) ([0, 0], [0], []) = false := by decide +kernel

-- With no rows the verifier needs no column table, even for a large binary width.
example : accepts (1024, [], 1) ([], [], []) = true := by decide +kernel
example : accepts (0, [[]], 1) ([0], [], []) = true := by decide +kernel
example : accepts (0, [], 0) ([], [], []) = false := by decide +kernel
example : accepts (1, [[]], 1) ([0], [0], []) = false := by decide +kernel
example : verify ([], []) = false := by decide +kernel

-- The two codes of 2 are not distinct column indices. The shorter code is valid as the
-- input's width, though: the canonicality restriction is for the certificate alone.
example : indices (delimit [false] ++ delimit [false, true] ++ delimit []) = false := by
  decide +kernel

example : verify (delimit [false] ++ bitEncode ([[false, true]], (1 : ℕ)),
    bitEncode (([0], [0, 1], [(0, 1)]) : Certificate)) = true := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ConsecutiveBlockMinimizationMemNP
