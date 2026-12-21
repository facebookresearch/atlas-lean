/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PathwidthBipartiteMemNP

/-!
# Sparse PATHWIDTH certificate tests

The stamps need not be consecutive or listed in order, but the bags containing a vertex must
be consecutive in stamp order. The two-colouring and positive bound are both required.
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthBipartiteMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs (PathwidthChordalGraphsInstance)

example : pathwidthBipartiteDec ∈ Cslib.Complexity.NP := pathwidthBipartite_mem_NP

-- No bags need to be supplied for isolated vertices.
example : pathwidthBipartiteDec (bitEncode ((2 ^ 60, [], 1) : PathwidthChordalGraphsInstance)) =
    true := by
  classical
  simp only [pathwidthBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact check_sound (c := ([], [])) (by decide)

example : check (4, [(0, 1), (1, 2)], 1)
    ([(0, 1), (1, 0)], [(9, [1, 2]), (3, [0, 1])]) = true := by decide

example : check (2, [], 0) ([], []) = false := by decide

example : check (2, [(0, 1), (1, 0)], 1)
    ([(0, 1), (1, 0)], [(0, [0, 1])]) = false := by decide

example : check (3, [(0, 1), (1, 2), (2, 0)], 2)
    ([(0, 1), (1, 0), (0, 1)], [(0, [0, 1, 2])]) = false := by decide

example : bagsOK [(0, 1)] 1 [(0, [0]), (1, [1])] = false := by decide

example : bagsOK [(0, 1)] 1 [(0, [0, 1, 2])] = false := by decide

example : bagsOK [] 1 [(1, [0]), (1, [])] = false := by decide

example : bagsOK [] 1 [(3, [1]), (1, [1]), (2, [0])] = false := by decide

example : verify ([], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.PathwidthBipartiteMemNP
