/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TotalColoringMemNP

/-!
# Tests for TOTAL COLORING membership in NP

The two edges of a path are listed pointing towards the middle vertex. Its two incidences
must agree on the vertex color but disagree on the edge color.
-/

namespace CSLibExtTest.Complexity.NPComplete.TotalColoringMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TotalColoring

example : totalColoringDec ∈ Cslib.Complexity.NP := totalColoring_mem_NP

private abbrev path : TotalColoringInstance := (3, [(0, 1), (2, 1)], 3)

private abbrev rows : List Incidence :=
  [((0, 1), 1, 2), ((1, 0), 0, 2), ((2, 1), 2, 1), ((1, 2), 0, 1)]

example : check path rows = true := by decide

example : verify (bitEncode path,
    delimit (bitEncode ([(1, 0), (2, 0)] : List (ℕ × ℕ))) ++ bitEncode rows) = true := by
  rw [verify, Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame_delimit,
    raw_eq (bitDecode_bitEncode path) (bitDecode_bitEncode rows), bitDecode_bitEncode,
    MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.gcCheck,
    bitDecode_bitEncode, bitDecode_bitEncode]
  decide

-- The middle vertex receives two colors.
example : check path [((0, 1), 1, 2), ((1, 0), 0, 2), ((2, 1), 0, 1), ((1, 2), 2, 1)] =
    false := by decide

-- Both edges receive color 2.
example : check path [((0, 1), 1, 2), ((1, 0), 0, 2), ((2, 1), 1, 2), ((1, 2), 0, 2)] =
    false := by decide

-- Missing reverse incidence, edge matching a vertex color, and equal endpoints' colors.
example : check (2, [(0, 1)], 3) [((0, 1), 1, 2)] = false := by decide
example : check (2, [(0, 1)], 3) [((0, 1), 1, 1), ((1, 0), 0, 1)] = false := by decide
example : check (2, [(0, 1)], 3) [((0, 1), 1, 2), ((1, 0), 1, 2)] = false := by decide

-- No incidence is needed for isolated vertices, but the palette must still be nonempty.
example : check (2 ^ 100, [], 1) [] = true := by decide
example : check (0, [], 0) [] = false := by decide
example : verify ([true], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.TotalColoringMemNP
