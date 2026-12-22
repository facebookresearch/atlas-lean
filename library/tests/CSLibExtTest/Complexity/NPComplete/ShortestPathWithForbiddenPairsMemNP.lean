/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairsMemNP

/-! # Tests for the shortest path with forbidden pairs verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : shortestPathWithForbiddenPairsDec ∈ Cslib.Complexity.NP :=
  shortestPathWithForbiddenPairs_mem_NP

private def run (i : ShortestPathWithForbiddenPairsInstance) (p : List ℕ) : Bool :=
  verify (bitEncode i, bitEncode p)

-- The one-vertex path needs no edge. A repeated endpoint in a forbidden pair is harmless.
example : run (1, [], [(0, 0)], 0, 0, 1) [] = true := by decide
example : run (1, [], [], 0, 0, 0) [] = false := by decide

-- The first edge is listed in reverse. Two steps fit exactly, but one does not suffice.
example : run (3, [(1, 0), (1, 2)], [], 0, 2, 2) [1] = true := by decide
example : run (3, [(1, 0), (1, 2)], [], 0, 2, 1) [1] = false := by decide
example : run (3, [(1, 0), (1, 2)], [], 0, 2, 2) [] = false := by decide

-- Forbidden pairs cover both endpoints as well as the interior.
example : run (3, [(1, 0), (1, 2)], [(1, 2)], 0, 2, 2) [1] = false := by decide
example : run (2, [(0, 1)], [(0, 1)], 0, 1, 1) [] = false := by decide

-- A single stationary step in the interior disappears when the walk is shortened.
example : run (2, [(0, 1)], [], 0, 1, 2) [0] = true := by decide

-- A noncanonical payload for vertex 2 still denotes the same interior vertex.
example : verify (bitEncode
    ((3, [(0, 2), (2, 1)], [], 0, 1, 2) : ShortestPathWithForbiddenPairsInstance),
    MetaMathlibExt.BitstringEncoding.delimit [false]) = true := by decide

-- Reversed duplicates and malformed certificate frames are rejected.
example : run (2, [(0, 1), (1, 0)], [], 0, 1, 1) [] = false := by decide
example : verify (bitEncode ((1, [], [], 0, 0, 1) : ShortestPathWithForbiddenPairsInstance),
    [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs
