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

-- The 2-subdivision of one edge `0 - 1`: the path `0 - 2 - 3 - 1`.
-- The cut `{0, 3}` against `{1, 2}` cuts all three edges.
example : check (4, [(0, 2), (2, 3), (3, 1)], 3) ([0, 3], [(2, 3, 0, 1)]) = true := by
  decide

-- The same certificate passes after decoding the encoded instance and certificate together.
example : (bitDecode (α := MaxCutInstance × Cert)
    (bitEncode (((4, [(0, 2), (2, 3), (3, 1)], 3), [0, 3], [(2, 3, 0, 1)]) :
      MaxCutInstance × Cert))).elim false (fun z => check z.1 z.2) = true := by
  decide +kernel

-- Asking for four cut edges fails: only three edges cross the cut.
example : check (4, [(0, 2), (2, 3), (3, 1)], 4) ([0, 3], [(2, 3, 0, 1)]) = false := by
  decide

-- The request for four cut edges also fails after decoding.
example : (bitDecode (α := MaxCutInstance × Cert)
    (bitEncode (((4, [(0, 2), (2, 3), (3, 1)], 4), [0, 3], [(2, 3, 0, 1)]) :
      MaxCutInstance × Cert))).elim false (fun z => check z.1 z.2) = false := by
  decide +kernel

-- Two paths in reverse key order, with no need to list isolated vertices.
example : check (2 ^ 20, [(0, 2), (2, 3), (3, 1), (1, 4), (4, 5), (5, 6)], 6)
    ([0, 3, 4, 6], [(4, 5, 1, 6), (2, 3, 0, 1)]) = true := by
  decide

-- Three edges are present, but only one crosses this cut.
example : check (4, [(0, 2), (2, 3), (3, 1)], 2) ([0], [(2, 3, 0, 1)]) = false := by
  decide

-- Repeated edges are rejected in either orientation.
example : check (4, [(0, 2), (2, 3), (3, 1), (0, 2)], 1) ([0], [(2, 3, 0, 1)]) = false := by
  decide

example : check (4, [(0, 2), (2, 3), (3, 1), (2, 0)], 1) ([0], [(2, 3, 0, 1)]) = false := by
  decide

-- A row cannot occur twice, even though its edges are all present.
example : check (4, [(0, 2), (2, 3), (3, 1)], 1)
    ([0], [(2, 3, 0, 1), (2, 3, 0, 1)]) = false := by
  decide

-- A row whose middle vertex is also an end vertex is rejected.
example : check (4, [(0, 2), (2, 3), (3, 1)], 1) ([0], [(2, 3, 2, 1)]) = false := by
  decide

-- An edge outside every path is rejected: here the edge `(0, 1)` is not covered.
example : check (4, [(0, 2), (2, 3), (3, 1), (0, 1)], 1) ([0], [(2, 3, 0, 1)]) = false := by
  decide

-- A path of length two is not the 2-subdivision of an edge: its row cannot be filled in.
example : check (3, [(0, 2), (2, 1)], 1) ([0], [(2, 2, 0, 1)]) = false := by
  decide

-- A graph without edges needs no rows, even with many vertices, but `K` must be positive.
example : check (2 ^ 20, [], 0) ([], []) = false := by
  decide

-- An undecodable bit string is a no-instance.
example : simpleMaxCutTwoSubdivisionDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionMemNP
