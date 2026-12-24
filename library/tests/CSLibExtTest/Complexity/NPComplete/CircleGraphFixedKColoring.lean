/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.CircleGraphFixedKColoring

/-! # Tests of tagged color certificates for chord models -/

namespace MetaMathlibExt.Complexity.NPComplete.CircleGraphFixedKColoring

open MetaMathlibExt.BitstringEncoding

private def check (chords tags : List (ℕ × ℕ)) := verify 4 (bitEncode chords, bitEncode tags)

-- Crossing chords need different colors, in either order. Nested chords may share a color.
example : check [(0, 2), (1, 3)] [(0, 0), (1, 3)] = true := by decide
example : check [(1, 3), (0, 2)] [(0, 0), (1, 0)] = false := by decide
example : check [(0, 3), (1, 2)] [(0, 0), (1, 0)] = true := by decide
example : check [] [] = true := by decide

-- Invalid endpoints cannot be rescued by different colors.
example : check [(2, 1)] [(0, 0)] = false := by decide
example : check [(0, 1), (1, 2)] [(0, 0), (1, 1)] = false := by decide
example : check [(0, 1), (0, 1)] [(0, 0), (1, 1)] = false := by decide

-- A noncanonical right endpoint `[false]` decodes to 2, just like `[false, true]`.
example : verify 4 (delimit (delimit [] ++ [false]), bitEncode [(0, 0)]) = true := by decide
example : verify 4 (delimit (delimit [] ++ [false]) ++ bitEncode [(2, 3)],
    bitEncode [(0, 0), (1, 1)]) = false := by decide

-- A repeated frame must not make the verifier skip an off-diagonal comparison.
example : check [(0, 2), (1, 3)] [(0, 0), (0, 0)] = false := by decide
example : check [(0, 1)] [(0, 4)] = false := by decide
example : check [(0, 1)] [] = false := by decide
example : verify 4 ([true], []) = false := by decide
example : verify 4 (bitEncode [(0, 1)], [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.CircleGraphFixedKColoring
