/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteMemNP

/-!
# Tests for ACHROMATIC NUMBER of complements of bipartite graphs

A single edge with one or two further vertices: the side table, the palette bound and the
requirement that every two colors meet on an edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.AchromaticNumberCoBipartiteMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber (AchromaticNumberInstance)
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite

example : achromaticNumberCoBipartiteDec ∈ Cslib.Complexity.NP :=
  achromaticNumberCoBipartite_mem_NP

-- The complement of one edge plus an isolated vertex is the path `0 - 2 - 1`. Vertices `0` and
-- `1` share a side, and the isolated vertex repeats a color.
example : check (3, [(0, 1)], 2) (2, [(0, 1)], [(0, 0), (1, 0), (2, 1)]) = true := by decide

-- A third color on the isolated vertex meets neither of the others on an edge.
example : check (3, [(0, 1)], 3) (3, [(0, 1)], [(0, 0), (1, 0), (2, 1)]) = false := by decide

-- Two non-adjacent vertices cannot share a side.
example : check (3, [(0, 1)], 2) (2, [(0, 1)], [(0, 0), (1, 1), (2, 1)]) = false := by decide

-- Repeating a row cannot hide a vertex, even with the right number of rows.
example : check (3, [(0, 1)], 2) (2, [(0, 1)], [(0, 0), (1, 0), (1, 1)]) = false := by decide

-- One color suffices for an edgeless graph on two vertices, whose complement is an edge.
example : check (2, [], 1) (1, [], [(0, 0), (1, 1)]) = true := by decide

-- Three vertices without edges have a triangle as complement.
example : check (3, [], 1) (1, [], [(0, 0), (1, 1), (2, 0)]) = false := by decide

-- The palette may not exceed the number of vertices, and the bound must be positive.
example : check (2, [(0, 1)], 2) (3, [(0, 1)], [(0, 0), (1, 0)]) = false := by decide
example : check (2, [(0, 1)], 0) (2, [(0, 1)], [(0, 0), (1, 0)]) = false := by decide

-- The bit-string verifier rejects an undecodable input and agrees with `check` on encodings.
example (w : List Bool) : checkBits ([true], w) = false := by rfl
example : checkBits (bitEncode ((2, [(0, 1)], 2) : AchromaticNumberInstance),
    bitEncode ((2, [(0, 1)], [(0, 0), (1, 0)]) : Certificate)) = true := by
  rw [checkBits_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.AchromaticNumberCoBipartiteMemNP
