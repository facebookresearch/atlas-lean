/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IrredundanceNumberBipartiteMemNP

/-! # Tests of the bitstring verifier for bipartite irredundance number -/

namespace MetaMathlibExt.Complexity.NPComplete.IrredundanceNumberBipartite

open BitstringEncoding (bitEncode)
open GraphColoring (GraphColoringInstance)

private def accepts (i : GraphColoringInstance) (c : Certificate) : Bool :=
  verify (bitEncode i, bitEncode c)

-- A single edge and an isolated vertex. Selecting one endpoint and the isolate is maximal.
example : accepts (3, [(0, 1)], 2) ([(0, 1)], 1, [0]) = true := by decide +kernel

-- Omitting the isolate as well gives an irredundant but nonmaximal set.
example : accepts (3, [(0, 1)], 2) ([(0, 1)], 1, [0, 2]) = false := by decide +kernel

-- The whole edge is redundant; repeating an omission cannot improve the size bound.
example : accepts (2, [(0, 1)], 2) ([(1, 0)], 0, []) = false := by decide +kernel
example : accepts (3, [(0, 1)], 1) ([(0, 1)], 2, [0, 0]) = false := by decide +kernel

-- Adjacent selected vertices can each have a private neighbour, as on the four-vertex path.
example : accepts (4, [(0, 1), (1, 2), (2, 3)], 2)
    ([(0, 1), (1, 0), (0, 1)], 2, [0, 3]) = true := by decide +kernel

-- No enumeration of the vertex set, even with many isolated vertices.
example : accepts (2 ^ 64, [], 2 ^ 64) ([], 0, []) = true := by decide +kernel

-- A monochromatic edge and a malformed input are rejected.
example : accepts (2, [(0, 1)], 1) ([(1, 1)], 1, [1]) = false := by decide +kernel
example : verify ([true], []) = false := by decide +kernel

example : irredundanceNumberBipartiteDec ∈ Cslib.Complexity.NP :=
  irredundanceNumberBipartite_mem_NP

end MetaMathlibExt.Complexity.NPComplete.IrredundanceNumberBipartite
