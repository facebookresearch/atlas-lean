/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartiteMemNP

/-!
# Tests for `CSLibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartiteMemNP`

The verifier runs on real encodings. The 4-cycle `0 1 2 3` is perfect elimination bipartite (the
edges `0 1` and then `2 3` are bisimplicial) and has treewidth `2`: its certificate is accepted at
the bound `2` and rejected at `1`. The vertex count is written in binary, and vertices on no edge
need no row, so the same certificate works with a million vertices. Each broken certificate below
is rejected.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite

open MetaMathlibExt.BitstringEncoding

/-- The 4-cycle `0 1 2 3` on `n` vertices with the bound `k`. -/
private abbrev cycle (n k : ℕ) : Treewidth.TreewidthInstance :=
  (n, [(0, 1), (1, 2), (2, 3), (3, 0)], k)

/-- The colours `0 1 0 1`, the ordering `0 1`, `2 3`, and the bags `{0}`, `{0, 1}`, `{0, 1, 2}`,
`{0, 2, 3}`. -/
private def cycleCert : Cert :=
  ([(0, 1), (1, 0), (0, 1), (1, 0)], [(0, 0, 1), (1, 2, 3)],
    [(0, 0, []), (1, 1, [0]), (2, 2, [0, 1]), (3, 3, [0, 2])])

/-- Accepted at the bound `2`. -/
example : verify (bitEncode (cycle 4 2), bitEncode cycleCert) = true := by decide +kernel

/-- Rejected at the bound `1`: two bags have three vertices. -/
example : verify (bitEncode (cycle 4 1), bitEncode cycleCert) = false := by decide +kernel

/-- Accepted with a million vertices, all but four of them on no edge. -/
example : verify (bitEncode (cycle 1000000 2), bitEncode cycleCert) = true := by decide +kernel

/-- An ordering whose first edge `1 2` is not bisimplicial on the path `0 1 2 3`. -/
example : verify (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 1) : Treewidth.TreewidthInstance),
    bitEncode (([(0, 1), (1, 0), (0, 1)], [(0, 1, 2)],
      [(0, 0, []), (1, 1, [0]), (2, 2, [1]), (3, 3, [2])]) : Cert)) = false := by decide +kernel

/-- The same path with the ordering `0 1`, `2 3` is accepted. -/
example : verify (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 1) : Treewidth.TreewidthInstance),
    bitEncode (([(0, 1), (1, 0), (0, 1)], [(0, 0, 1), (1, 2, 3)],
      [(0, 0, []), (1, 1, [0]), (2, 2, [1]), (3, 3, [2])]) : Cert)) = true := by decide +kernel

/-- A bag that misses the edge `3 0`. -/
example : verify (bitEncode (cycle 4 2), bitEncode (([(0, 1), (1, 0), (0, 1), (1, 0)],
    [(0, 0, 1), (1, 2, 3)], [(0, 0, []), (1, 1, [0]), (2, 2, [0, 1]), (3, 3, [2])]) : Cert)) =
    false := by decide +kernel

/-- A bag whose parent has the same rank. -/
example : verify (bitEncode (cycle 4 2), bitEncode (([(0, 1), (1, 0), (0, 1), (1, 0)],
    [(0, 0, 1), (1, 2, 3)], [(0, 0, []), (1, 1, [0]), (2, 2, [0, 1]), (3, 2, [0, 2])]) : Cert)) =
    false := by decide +kernel

/-- Entries out of order. -/
example : verify (bitEncode (cycle 4 2), bitEncode (([(0, 1), (1, 0), (0, 1), (1, 0)],
    [(1, 0, 1), (0, 2, 3)], [(0, 0, []), (1, 1, [0]), (2, 2, [0, 1]), (3, 3, [0, 2])]) : Cert)) =
    false := by decide +kernel

/-- The triangle is not bipartite: no colours `0` and `1` pass. -/
example : verify (bitEncode ((3, [(0, 1), (1, 2), (2, 0)], 2) : Treewidth.TreewidthInstance),
    bitEncode (([(0, 1), (1, 0), (0, 1)], [(0, 0, 1)],
      [(0, 0, []), (1, 1, [0]), (2, 2, [0, 1])]) : Cert)) = false := by decide +kernel

/-- Malformed encodings are rejected. -/
example : verify ([true], bitEncode cycleCert) = false := by decide +kernel

example : verify (bitEncode (cycle 4 2), [true]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite
