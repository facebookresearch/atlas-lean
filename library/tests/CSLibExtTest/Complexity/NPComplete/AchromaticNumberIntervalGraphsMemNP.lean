/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsMemNP

/-! # ACHROMATIC NUMBER OF INTERVAL GRAPHS certificate tests -/

open MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete

example : achromaticNumberIntervalGraphsDec ∈ Cslib.Complexity.NP :=
  achromaticNumberIntervalGraphs_mem_NP

-- The path `0 - 1 - 2` with intervals `[0, 1]`, `[1, 2]`, `[2, 3]` and colors `0, 1, 0`. A
-- certificate may repeat a row.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [0, 1]
    [(0, 0, 1), (1, 1, 2), (1, 1, 2), (2, 2, 3)] = true := by decide

-- The same certificate on bit strings.
example : verify (bitEncode ((3, [(0, 1), (1, 2)], 2) : AchromaticNumber.AchromaticNumberInstance),
    bitEncode (([(0, 1), (1, 0)], [0, 1], [(0, 0, 1), (1, 1, 2), (1, 1, 2), (2, 2, 3)]) : Cert)) =
      true := by decide

-- A third color is never used on an edge.
example : check 3 3 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [0, 1, 2]
    [(0, 0, 1), (1, 1, 2), (2, 2, 3)] = false := by decide

-- Repeating a color in the list does not count it twice.
example : check 3 3 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [0, 1, 1]
    [(0, 0, 1), (1, 1, 2), (2, 2, 3)] = false := by decide

-- Intervals `[0, 2]` and `[2, 3]` meet, but `0` and `2` are not adjacent.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [0, 1]
    [(0, 0, 2), (1, 1, 2), (2, 2, 3)] = false := by decide

-- An endpoint without a row is rejected.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [0, 1]
    [(0, 0, 1), (1, 1, 2)] = false := by decide

-- Two adjacent vertices with the same color are rejected.
example : check 2 1 [(0, 1)] [(0, 0)] [0] [(0, 0, 1), (1, 1, 2)] = false := by decide

-- A single vertex without edges: one color, no rows.
example : check 1 1 [] [] [] [] = true := by decide

example : verify (bitEncode ((1, [], 1) : AchromaticNumber.AchromaticNumberInstance),
    bitEncode (([], [], []) : Cert)) = true := by decide

-- No vertex, so no color: rejected even with `K = 1`.
example : check 0 1 [] [] [] [] = false := by decide

-- `K = 0` is malformed.
example : check 1 0 [] [] [] [] = false := by decide

-- A bit string that is no certificate is rejected.
example : verify (bitEncode ((1, [], 1) : AchromaticNumber.AchromaticNumberInstance), [true]) =
    false := by decide

example : achromaticNumberIntervalGraphsDec [] = false := by
  have h : bitDecode (α := AchromaticNumber.AchromaticNumberInstance) [] = none := rfl
  simp [achromaticNumberIntervalGraphsDec, h]
