/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoIntervalMemNP

/-! # SIMPLE MAX CUT on 2-interval graphs certificate tests -/

open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete

example : simpleMaxCutTwoIntervalDec ∈ Cslib.Complexity.NP :=
  simpleMaxCutTwoInterval_mem_NP

-- The path `0 - 1 - 2`, cut `{1}` against `{0, 2}`: both edges cross. Vertex `1` uses two
-- intervals, one meeting each neighbour.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 2)] [(0, 1), (1, 0)]
    [(0, 0, 1, 0, 1), (1, 1, 1, 5, 5), (2, 5, 6, 5, 6)] = true := by decide

-- The same certificate on bit strings.
set_option maxRecDepth 8000 in
example : verify (bitEncode ((3, [(0, 1), (1, 2)], 2) : MaxCut.MaxCutInstance),
    bitEncode (([(0, 1), (1, 2)], [(0, 1), (1, 0)],
      [(0, 0, 1, 0, 1), (1, 1, 1, 5, 5), (2, 5, 6, 5, 6)]) : Cert)) = true := by decide

-- A triangle has no cut with three crossing edges: two endpoints share a side.
example : check 3 3 [(0, 1), (1, 2), (0, 2)] [(0, 1), (1, 2), (0, 2)] [(0, 1), (1, 0), (0, 1)]
    [(0, 0, 1, 0, 1), (1, 0, 1, 0, 1), (2, 0, 1, 0, 1)] = false := by decide

-- Listing a crossing edge twice does not count it twice.
example : check 2 2 [(0, 1)] [(0, 1), (0, 1)] [(0, 1), (0, 1)]
    [(0, 0, 1, 0, 1), (1, 1, 2, 1, 2)] = false := by decide

-- A crossing edge must be an edge of the graph.
example : check 3 1 [(0, 1)] [(0, 2)] [(0, 1)]
    [(0, 0, 1, 0, 1), (1, 1, 2, 1, 2)] = false := by decide

-- The second interval of `0` meets the interval of `2`, which is not adjacent to `0`.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 2)] [(0, 1), (1, 0)]
    [(0, 0, 1, 5, 5), (1, 1, 1, 5, 5), (2, 5, 6, 5, 6)] = false := by decide

-- An edge endpoint without a row is rejected.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 2)] [(0, 1), (1, 0)]
    [(0, 0, 1, 0, 1), (1, 1, 1, 5, 5)] = false := by decide

-- A row whose interval ends before it starts is rejected.
example : check 2 1 [(0, 1)] [(0, 1)] [(0, 1)] [(0, 2, 1, 2, 1), (1, 1, 2, 1, 2)] = false := by
  decide

-- `K = 0` is malformed.
example : check 2 0 [(0, 1)] [] [] [(0, 0, 1, 0, 1), (1, 1, 2, 1, 2)] = false := by decide

-- A bit string that is no certificate is rejected.
example : verify (bitEncode ((2, [(0, 1)], 1) : MaxCut.MaxCutInstance), [true]) = false := by
  decide

example : simpleMaxCutTwoIntervalDec [] = false := by
  have h : bitDecode (α := MaxCut.MaxCutInstance) [] = none := rfl
  simp [simpleMaxCutTwoIntervalDec, h]
