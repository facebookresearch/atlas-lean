/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreewidthBipartiteMemNP

/-!
# Tests for TREEWIDTH OF BIPARTITE GRAPHS membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthBipartiteMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete Treewidth TreewidthBipartite

-- The path `0 - 1 - 2` with width `1`: colours `0, 1, 0`, and ranked bags `{0}`, `{1, 0}`,
-- `{2, 1}`.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)], [(0, 0, []), (1, 1, [0]), (2, 2, [1])]) = true := by
  decide

-- The same certificate passes the verifier on the bit-string encodings.
example : verify (bitEncode ((3, [(0, 1), (1, 2)], 1) : TreewidthInstance),
    bitEncode (([(0, 1), (1, 0)], [(0, 0, []), (1, 1, [0]), (2, 2, [1])]) : Cert)) = true := by
  decide +kernel

-- Width `0` is rejected: the bag of vertex `1` is too large.
example : check (3, [(0, 1), (1, 2)], 0)
    ([(0, 1), (1, 0)], [(0, 0, []), (1, 1, [0]), (2, 2, [1])]) = false := by
  decide

-- On the encodings, the width-`0` certificate fails the verifier.
example : verify (bitEncode ((3, [(0, 1), (1, 2)], 0) : TreewidthInstance),
    bitEncode (([(0, 1), (1, 0)], [(0, 0, []), (1, 1, [0]), (2, 2, [1])]) : Cert)) = false := by
  decide +kernel

-- An edge that no row records is rejected.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)], [(0, 0, []), (1, 1, [0]), (2, 2, [])]) = false := by
  decide

-- A nonempty list whose parent does not have smaller rank is rejected.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)], [(0, 1, []), (1, 1, [0]), (2, 2, [1])]) = false := by
  decide

-- Rows out of vertex order are rejected.
example : check (3, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)], [(1, 1, [0]), (0, 0, []), (2, 2, [1])]) = false := by
  decide

-- A triangle has no proper 2-colouring, so the colouring part fails.
example : check (3, [(0, 1), (1, 2), (0, 2)], 2)
    ([(0, 1), (1, 0), (0, 1)], [(0, 0, []), (1, 1, [0]), (2, 2, [0, 1])]) = false := by
  decide

-- A graph without edges needs no rows, even with many vertices.
example : check (2 ^ 20, [], 0) ([], []) = true := by
  decide

-- An undecodable bit string is a no-instance.
example : treewidthBipartiteDec [] = false := by
  unfold treewidthBipartiteDec
  rfl

end CSLibExtTest.Complexity.NPComplete.TreewidthBipartiteMemNP
