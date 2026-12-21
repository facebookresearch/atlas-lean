/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.InducedPathBipartiteMemNP

namespace MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open InducedPath (InducedPathInstance)

example : inducedPathBipartiteDec ∈ Cslib.Complexity.NP := inducedPathBipartite_mem_NP

-- No color records are needed for an isolated vertex, even with a large binary vertex count.
example : verify (bitEncode ((1000000, [], 1) : InducedPathInstance),
    bitEncode (([], [(0, 999999)]) : Certificate)) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Records can be out of order, and the edges can be oriented either way.
example : check (3, [(1, 0), (1, 2)], 3) ([(1, 0), (1, 0)], [(1, 1), (0, 0), (2, 2)]) = true := by
  decide

-- A correctly colored four-cycle contains this path, but the closing edge is a chord.
example : check (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 4)
    ([(0, 1), (1, 0), (0, 1), (1, 0)], [(0, 0), (1, 1), (2, 2), (3, 3)]) = false := by
  decide

-- A missing position, a repeated vertex, and an inconsistent coloring each cause rejection.
example : check (3, [(0, 1), (1, 2)], 3) ([(0, 1), (1, 0)], [(0, 0), (2, 2)]) = false := by
  decide

example : check (3, [(0, 1)], 3) ([(0, 1)], [(0, 0), (1, 1), (2, 0)]) = false := by decide

example : check (3, [(0, 1), (1, 2)], 2) ([(0, 1), (0, 1)], [(0, 0), (1, 1)]) = false := by
  decide

example : check (1, [], 0) ([], [(0, 0)]) = false := by decide

example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite
