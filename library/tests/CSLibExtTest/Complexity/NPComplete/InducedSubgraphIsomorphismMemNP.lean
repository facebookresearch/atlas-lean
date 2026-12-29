/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismMemNP

/-! # Tests of the sparse induced-subgraph verifier -/

namespace CSLibExtTest.Complexity.NPComplete.InducedSubgraphIsomorphismMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism

example : inducedSubgraphIsomorphismDec ∈ Cslib.Complexity.NP :=
  inducedSubgraphIsomorphism_mem_NP

private def accepts (i : InducedSubgraphIsomorphismInstance) (t : List (ℕ × ℕ)) : Bool :=
  verify (bitEncode i, bitEncode t)

-- There is no need to list any of the isolated vertices.
example : accepts (1024, [], 1024, []) [] = true := by decide
example : accepts (0, [], 1, []) [] = false := by decide

-- The second endpoint is outside the image. Omitting it, or putting both endpoints inside
-- the image of an edgeless pattern, must not pass.
example : accepts (3, [(0, 1)], 2, []) [(0, 0), (2, 1)] = true := by decide
example : accepts (3, [(0, 1)], 2, []) [(0, 0)] = false := by decide
example : accepts (3, [(0, 1)], 2, []) [(0, 0), (1, 1)] = false := by decide

-- Orientation is immaterial, but the pattern endpoints must be covered and the table injective.
example : accepts (2, [(1, 0)], 2, [(0, 1)]) [(0, 0), (1, 1)] = true := by decide
example : accepts (2, [], 2, [(0, 1)]) [] = false := by decide
example : accepts (2, [], 2, []) [(0, 0), (1, 0)] = false := by decide

-- A repeated edge and a truncated witness both fail validation.
example : accepts (2, [(0, 1), (0, 1)], 0, []) [(0, 0), (1, 1)] = false := by decide
example : verify (bitEncode ((0, [], 0, []) : InducedSubgraphIsomorphismInstance), [true]) =
    false := by decide

end CSLibExtTest.Complexity.NPComplete.InducedSubgraphIsomorphismMemNP
