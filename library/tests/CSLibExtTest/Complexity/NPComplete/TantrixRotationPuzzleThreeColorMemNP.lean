/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeColorMemNP

/-! # Tests for the three-color Tantrix rotation puzzle verifier -/

namespace CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleThreeColorMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

private def accepts (i : TantrixRotationPuzzleInstance) (rs : List ℕ) : Bool :=
  verify (bitEncode i, bitEncode rs)

private def adjacent : TantrixRotationPuzzleInstance :=
  [((0, 0), [0, 0, 1, 1, 2, 2]), ((1, 1), [0, 0, 1, 1, 2, 2])]

section

-- Computing the finite tile table needs more reduction depth than the default.
set_option maxRecDepth 4096

-- The shared edge matches after a half-turn of the second tile.
example : accepts adjacent [0, 3] = true := by decide
example : accepts adjacent [0, 0] = false := by decide
example : accepts adjacent [0] = false := by decide
example : accepts adjacent [0, 6] = false := by decide
example : accepts [] [] = true := by decide

-- Placing both tiles at the same position does not make a well-formed instance.
example : accepts [((0, 0), [0, 0, 1, 1, 2, 2]), ((0, 0), [0, 0, 1, 1, 2, 2])] [0, 0] =
    false := by decide

-- The fourth color and the tile with three straight lines are both forbidden.
example : accepts [((0, 0), [0, 0, 1, 1, 3, 3])] [0] = false := by decide
example : accepts [((0, 0), [0, 1, 2, 0, 1, 2])] [0] = false := by decide

-- `[false]` is an alternative encoding of color 2.
example : verify (delimit (delimit (bitEncode ((0, 0) : ℕ × ℕ)) ++
    (delimit [false] ++ bitEncode ([2, 0, 0, 1, 1] : List ℕ))), bitEncode ([0] : List ℕ)) =
    true := by decide

example : verify ([true], []) = false := by decide
example : verify ([], [true]) = false := by decide

end

example : threeColorDec ∈ Cslib.Complexity.NP := threeColor_mem_NP

end CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleThreeColorMemNP
