/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ColoringK4ClawDiamondFreeMemNP

/-! # Tests for the verifier of GRAPH K-COLORABILITY on (K_4, claw, diamond)-free graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree

open MetaMathlibExt.BitstringEncoding GraphColoring.Verification

example : coloringK4ClawDiamondFreeDec ∈ Cslib.Complexity.NP :=
  coloringK4ClawDiamondFree_mem_NP

-- The verifier of `coloringK4ClawDiamondFree_mem_NP` on the encodings of an instance and of a
-- certificate, the colours of the two endpoints of each listed edge.
private def run (i : GraphColoring.GraphColoringInstance) (w : List (ℕ × ℕ)) : Bool :=
  gcCheck (bitEncode i) (bitEncode w) && restriction (bitEncode i)

-- A triangle with colours `0, 1, 2` passes with exactly three colours.
example : run (3, [(0, 1), (1, 2), (0, 2)], 3) [(0, 1), (1, 2), (0, 2)] = true := by decide

-- The same certificate fails with two colours.
example : run (3, [(0, 1), (1, 2), (0, 2)], 2) [(0, 1), (1, 2), (0, 2)] = false := by decide

-- A certificate giving vertex `1` two colours fails.
example : run (3, [(0, 1), (1, 2), (0, 2)], 3) [(0, 1), (2, 0), (0, 2)] = false := by decide

-- A string that decodes to no instance fails.
example : (gcCheck [true, true] (bitEncode ([] : List (ℕ × ℕ))) && restriction [true, true]) =
    false := by decide

-- A certificate string that decodes to no list of colour pairs fails.
example : (gcCheck (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) :
    GraphColoring.GraphColoringInstance)) [true, true] &&
    restriction (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) :
      GraphColoring.GraphColoringInstance))) = false := by decide

-- The claw is properly coloured with two colours, but it is excluded.
example : gcCheck
    (bitEncode ((4, [(0, 1), (0, 2), (0, 3)], 2) : GraphColoring.GraphColoringInstance))
    (bitEncode ([(0, 1), (0, 1), (0, 1)] : List (ℕ × ℕ))) = true := by decide

example : run (4, [(0, 1), (0, 2), (0, 3)], 2) [(0, 1), (0, 1), (0, 1)] = false := by decide

-- The diamond check finds the diamond, but not in the triangle.
example : spans diamondTable (bitEncode ([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (ℕ × ℕ))) =
    true := by decide

example : spans diamondTable (bitEncode ([(0, 1), (1, 2), (0, 2)] : List (ℕ × ℕ))) = false := by
  decide

-- `K_4`, coloured `0, 1, 2, 3`, is excluded.
example : run (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4)
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] = false := by decide

-- An edgeless instance with `2 ^ 40` vertices passes: no check enumerates the vertices.
example : run (2 ^ 40, [], 1) [] = true := by decide

end MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree
