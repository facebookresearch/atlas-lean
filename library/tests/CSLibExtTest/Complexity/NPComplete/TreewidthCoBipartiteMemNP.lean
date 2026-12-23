/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteMemNP

/-!
# Tests for the TREEWIDTH OF CO-BIPARTITE GRAPHS verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Treewidth (TreewidthInstance)

-- The path `0 - 1 - 2 - 3`: the cliques `{0, 1}` and `{2, 3}`, and treewidth `1`.
private def edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3)]

private def rows : List Row := [(0, 0, 0, []), (1, 1, 0, [0]), (2, 2, 1, [1]), (3, 3, 1, [2])]

private def cert (R : List Row) : List Bool := delimit (bitEncode edges) ++ bitEncode R

example : verify (bitEncode ((4, edges, 1) : TreewidthInstance), cert rows) = true := by
  decide +kernel

-- Bags with a vertex besides the owner exceed width `0`.
example : verify (bitEncode ((4, edges, 0) : TreewidthInstance), cert rows) = false := by
  decide +kernel

-- The sides `0, 1, 0, 1` put the nonadjacent vertices `0` and `2` together.
example : verify (bitEncode ((4, edges, 1) : TreewidthInstance),
    cert [(0, 0, 0, []), (1, 1, 1, [0]), (2, 2, 0, [1]), (3, 3, 1, [2])]) = false := by
  decide +kernel

-- The bag of `2` has no row of smaller rank to rest on.
example : verify (bitEncode ((4, edges, 1) : TreewidthInstance),
    cert [(0, 0, 0, []), (1, 1, 0, [0]), (2, 0, 1, [1]), (3, 3, 1, [2])]) = false := by
  decide +kernel

example : treewidthCoBipartiteDec ∈ Cslib.Complexity.NP :=
  treewidthCoBipartite_mem_NP

end MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
