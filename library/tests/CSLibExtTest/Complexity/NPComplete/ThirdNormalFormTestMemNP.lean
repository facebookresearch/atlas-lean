/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThirdNormalFormTestMemNP

/-!
# THIRD NORMAL FORM TEST verifier tests

Exercise both kinds of table, including a scheme with exponentially many unlisted names.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThirdNormalFormTestMemNP

open MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest

example : thirdNormalFormTestDec ∈ Cslib.Complexity.NP := thirdNormalFormTest_mem_NP

-- Empty schemes require no table.
example : check (0, []) [] = true := by decide

-- A superkey can derive all other attributes through multiple rounds.
example : passes 3 [([0], [1]), ([1], [2])] [0] 1 [(0, 0), (1, 1), (2, 2)] = true := by
  decide

-- The rows of a superkey table may come in any order.
example : passes 3 [([0], [1]), ([1], [2])] [0] 1 [(2, 2), (0, 0), (1, 1)] = true := by
  decide

-- Neither singleton is a superkey, but both attributes are prime. The two tables omit
-- every other name, all of which are needed in each key.
private def sparse : ThirdNormalFormTestInstance := (2 ^ 40, [([0], [1]), ([1], [0])])

private def tables : List (List (ℕ × ℕ)) := [[(0, 1), (1, 0)], [(0, 0), (1, 1)]]

example : check sparse tables = true := by decide

-- A circular argument for two missing attributes cannot satisfy the rank comparisons.
example : passes 3 [([0], [1]), ([1], [0])] [2] 2 [(0, 1), (1, 1), (2, 0)] = false := by
  decide

-- Duplicating a row cannot compensate for a missing name in a superkey table.
example : check (3, [([0], [1])]) [[(0, 0), (1, 1), (1, 1)]] = false := by decide

-- Omitting the premise of a rule that derives the alleged prime breaks closedness.
example : check (3, [([0], [1])]) [[(1, 0)]] = false := by decide

example : check (2, [([2], [])]) [] = false := by decide

end CSLibExtTest.Complexity.NPComplete.ThirdNormalFormTestMemNP
