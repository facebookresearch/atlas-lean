/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.EvenHoleThroughVertexMemNP

/-!
# Tests for the even-hole verifier

Use a square with one isolated vertex. The colors are the vertex labels, so each edge is
its own pair of colors. The table deliberately lists the positions out of order.
-/

namespace CSLibExtTest.Complexity.NPComplete.EvenHoleThroughVertexMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EvenHoleThroughVertex

example : evenHoleThroughVertexDec ∈ Cslib.Complexity.NP := evenHoleThroughVertex_mem_NP

private abbrev edges : List (ℕ × ℕ) := [(0, 1), (2, 1), (2, 3), (3, 0)]
private abbrev rows : List (ℕ × ℕ) := [(1, 1), (0, 0), (3, 3), (2, 2)]

private def input (E : List (ℕ × ℕ)) (v : ℕ) := bitEncode ((5, E, v) : EvenHoleThroughVertexInstance)

example : verify (input edges 2, certificate edges 4 2 rows) = true := by decide +kernel

-- The extra edge is a chord, even though the coloring remains valid.
example : verify (input ((0, 2) :: edges) 2, certificate ((0, 2) :: edges) 4 2 rows) = false := by
  decide +kernel

-- The hole misses the designated vertex.
example : verify (input edges 4, certificate edges 4 2 rows) = false := by decide +kernel

-- A false half-length and a missing successor are both rejected.
example : verify (input edges 2, certificate edges 4 1 rows) = false := by decide +kernel
example : verify (input edges 2, certificate edges 4 2 rows.tail) = false := by decide +kernel

-- Repeating an edge in reverse invalidates the instance.
example : verify (input ((1, 0) :: edges) 2, certificate ((1, 0) :: edges) 4 2 rows) = false := by
  decide +kernel

example : verify ([true], certificate edges 4 2 rows) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.EvenHoleThroughVertexMemNP
