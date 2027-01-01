/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.L21LabelingSatDecPolyManyOneRedL21Labeling

/-! # Tests of the reduction to L(2,1)-LABELING -/

namespace MetaMathlibExt.Complexity.NPComplete.L21Labeling

open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec l21LabelingDec :=
  satDec_polyManyOneRed_l21Labeling

-- The empty graph is malformed, but a single vertex is a path. Its image is one edge.
example : transform (0, []) = (0, [], 0) := by decide
example : transform (1, []) = (2, [(0, 1)], 2) := by decide

-- The path uses both orientations. Its only missing pair is 0–2, and vertex 3 is universal.
example : transform (3, [(1, 0), (1, 2)]) = (4, [(0, 2), (0, 3), (1, 3), (2, 3)], 4) := by
  decide

-- The validated complement omits the universal vertex and rejects bad or oversized inputs.
example : validatedComplement (3, [(1, 0), (1, 2)]) = (3, [(0, 2)]) := by decide
example : validatedComplement (2, [(0, 1), (1, 0)]) = (0, []) := by decide
example : validatedComplement (2 ^ 30, [(0, 1)]) = (0, []) := by decide

-- A single edge on three vertices passes the size guard. The isolated vertex in the input
-- is adjacent to every other vertex in the output.
example : transform (3, [(0, 1)]) = (4, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4) := by
  decide

-- Repeated edges, reversed duplicates, loops and out-of-range endpoints are all rejected.
example : transform (2, [(0, 1), (0, 1)]) = (0, [], 0) := by decide
example : transform (2, [(0, 1), (1, 0)]) = (0, [], 0) := by decide
example : transform (2, [(1, 1)]) = (0, [], 0) := by decide
example : transform (2, [(0, 2)]) = (0, [], 0) := by decide

-- A large binary count with few edges must not trigger enumeration of all pairs.
example : vertexCount (1000000, [(0, 1)]) = 0 := by decide

-- A failed decode maps to the malformed sentinel.
example : reducePath [] = bitEncode ((0, [], 0) : L21LabelingInstance) := by decide

-- The noncanonical vertex count [false] decodes to 2. The two-vertex path becomes a star.
example : reducePath (delimit [false] ++ bitEncode ([(1, 0)] : List (ℕ × ℕ))) =
    bitEncode ((3, [(0, 2), (1, 2)], 3) : L21LabelingInstance) := by decide

end MetaMathlibExt.Complexity.NPComplete.L21Labeling
