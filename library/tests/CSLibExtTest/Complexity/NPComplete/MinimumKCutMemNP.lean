/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumKCutMemNP

/-!
# MINIMUM k-CUT belongs to NP: tests

The first example restates `minimumKCut_mem_NP`. Instances: the triangle `0, 1, 2` with edge weights
`2`, `5`, `1`, three parts, and five or four vertices. `check` accepts, with five vertices and the
bound `0`, the certificate that puts the triangle in the part `0`, and rejects it with four
vertices. With four vertices, it also rejects a certificate that marks two vertices of the part `0`.
With five vertices, the bound `6` and the vertex `2` alone in the part `1`, it accepts the
certificate whose records give the parts and the cut weights, and rejects a record that puts `2` in
the part `0` and a record that drops the weight `5`. `checkRaw` accepts the encodings of the first
instance and certificate, also with the number of vertices written as the noncanonical payload
`[true, false]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumKCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumKCut
open Cslib.Complexity.PolynomialEncoding.FrameLoop (afterFrame)

-- The theorem, in the form stated for the problem.
example : minimumKCutDec ∈ Cslib.Complexity.NP :=
  minimumKCut_mem_NP

-- The triangle `0, 1, 2` with weights `2`, `5` and `1`, on `n` vertices, three parts, bound `B`.
private abbrev triangle (n B : ℕ) : MinimumKCutInstance :=
  (n, [(0, 1, 2), (1, 2, 5), (2, 0, 1)], 3, B)

-- A proper coloring of the triangle (the vertices `0`, `1`, `2` get the colors `2`, `0`, `1`), one
-- color pair per edge, for GRAPH COLORING.
private abbrev colors : List (ℕ × ℕ) := [(2, 0), (0, 1), (1, 2)]

-- The whole triangle in the part `0`; only the vertex `0` is marked (`z = 0`).
private abbrev oneBlock : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (1, 0, 1), (2, 0, 1)]

-- No edge is cut.
private abbrev uncut : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 0), (0, 0, 0)]

-- Five vertices: the isolated vertices `3` and `4` fill the parts `1` and `2`, since
-- `3 + (0 + 1 + 1) + 0 = 5`.
example : check (triangle 5 0) (colors, oneBlock, uncut, 0, 0) = true := by
  decide

-- Four vertices: one isolated vertex cannot fill two empty parts, since `3 + 2 > 4`.
example : check (triangle 4 0) (colors, oneBlock, uncut, 0, 0) = false := by
  decide

-- Marking two vertices of the part `0` would lower the sum to `1`; the check refuses the marks.
example : check (triangle 4 0) (colors, [(0, 0, 0), (1, 0, 0), (2, 0, 1)], uncut, 0, 0) =
    false := by
  decide

-- The vertex `2` alone in the part `1` cuts the edges of weights `5` and `1`: it passes with the
-- bound `6`, not when a record puts `2` in the part `0`, and not when it drops the weight `5`.
example : check (triangle 5 6)
    (colors, [(0, 0, 0), (1, 0, 1), (2, 1, 0)], [(0, 0, 0), (0, 1, 5), (1, 0, 1)], 1, 0) =
      true := by
  decide

example : check (triangle 5 6)
    (colors, [(0, 0, 0), (1, 0, 1), (2, 1, 0)], [(0, 0, 0), (0, 0, 5), (1, 0, 1)], 1, 0) =
      false := by
  decide

example : check (triangle 5 6)
    (colors, [(0, 0, 0), (1, 0, 1), (2, 1, 0)], [(0, 0, 0), (0, 1, 0), (1, 0, 1)], 1, 5) =
      false := by
  decide

-- The raw check on the encodings.
example : checkRaw (bitEncode (triangle 5 0))
    (bitEncode ((colors, oneBlock, uncut, 0, 0) : Certificate)) = true := by
  decide +kernel

-- `[true, false]` is a noncanonical binary payload of `5`; the raw check reads its value.
example : checkRaw (delimit [true, false] ++ afterFrame (bitEncode (triangle 5 0)))
    (bitEncode ((colors, oneBlock, uncut, 0, 0) : Certificate)) = true := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.MinimumKCutMemNP
