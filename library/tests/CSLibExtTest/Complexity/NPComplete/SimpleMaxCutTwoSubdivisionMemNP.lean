/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionMemNP

/-!
# Tests for SIMPLE MAX CUT on 2-subdivision graphs membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete MaxCut SimpleMaxCutTwoSubdivision

-- The 2-subdivision of one edge `0 - 1`: the path `0 - 2 - 3 - 1`. The first colouring gives
-- every vertex its own colour; the cut `{0, 3}` against `{1, 2}` cuts all three edges.
example : check (4, [(0, 2), (2, 3), (3, 1)], 3)
    ([(0, 2), (2, 3), (3, 1)], [(0, 2), (2, 3), (3, 1)], [(0, 1), (1, 0), (0, 1)],
      [(2, 3, 0, 1)]) = true := by
  decide

-- The same certificate passes the verifier on the bit-string encodings.
example : verify (bitEncode ((4, [(0, 2), (2, 3), (3, 1)], 3) : MaxCutInstance),
    bitEncode (([(0, 2), (2, 3), (3, 1)], [(0, 2), (2, 3), (3, 1)], [(0, 1), (1, 0), (0, 1)],
      [(2, 3, 0, 1)]) : Cert)) = true := by
  decide +kernel

-- Asking for four cut edges fails: only three edges are selected.
example : check (4, [(0, 2), (2, 3), (3, 1)], 4)
    ([(0, 2), (2, 3), (3, 1)], [(0, 2), (2, 3), (3, 1)], [(0, 1), (1, 0), (0, 1)],
      [(2, 3, 0, 1)]) = false := by
  decide

-- On the encodings, the request for four cut edges fails the verifier.
example : verify (bitEncode ((4, [(0, 2), (2, 3), (3, 1)], 4) : MaxCutInstance),
    bitEncode (([(0, 2), (2, 3), (3, 1)], [(0, 2), (2, 3), (3, 1)], [(0, 1), (1, 0), (0, 1)],
      [(2, 3, 0, 1)]) : Cert)) = false := by
  decide +kernel

-- A row whose middle vertex is also an end vertex is rejected.
example : check (4, [(0, 2), (2, 3), (3, 1)], 1)
    ([(0, 2), (2, 3), (3, 1)], [(0, 2)], [(0, 1)], [(2, 3, 2, 1)]) = false := by
  decide

-- An edge outside every path is rejected: here the edge `(0, 1)` is not covered.
example : check (4, [(0, 2), (2, 3), (3, 1), (0, 1)], 1)
    ([(0, 2), (2, 3), (3, 1), (0, 1)], [(0, 2)], [(0, 1)], [(2, 3, 0, 1)]) = false := by
  decide

-- A path of length two is not the 2-subdivision of an edge: its row cannot be filled in.
example : check (3, [(0, 2), (2, 1)], 1)
    ([(0, 2), (2, 1)], [(0, 2)], [(0, 1)], [(2, 2, 0, 1)]) = false := by
  decide

-- A graph without edges needs no rows, even with many vertices, but `K` must be positive.
example : check (2 ^ 20, [], 0) ([], [], [], []) = false := by
  decide

-- An undecodable bit string is a no-instance.
example : simpleMaxCutTwoSubdivisionDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionMemNP
