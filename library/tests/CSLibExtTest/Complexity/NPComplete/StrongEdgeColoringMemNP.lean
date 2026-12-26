/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.StrongEdgeColoringMemNP

/-! # Tests for the strong edge coloring verifier -/

namespace CSLibExtTest.Complexity.NPComplete.StrongEdgeColoringMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EdgeColoring (EdgeColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.StrongEdgeColoring

private def accepts (i : EdgeColoringInstance) (cs : List ℕ) : Bool :=
  verifyStrong (bitEncode i, bitEncode cs)

-- A reversed middle edge still connects the two end edges of the path.
example : accepts (4, [(0, 1), (2, 1), (2, 3)], 3) [0, 1, 0] = false := by decide +kernel
example : accepts (4, [(0, 1), (2, 1), (2, 3)], 3) [0, 1, 2] = true := by decide +kernel

-- Removing the connecting edge permits reuse of a color.
example : accepts (4, [(0, 1), (2, 3)], 1) [0, 0] = true := by decide +kernel
example : accepts (4, [(0, 1), (2, 3)], 1) [0] = false := by decide +kernel

-- An empty palette permits only an empty edge list.
example : accepts (3, [], 0) [] = true := by decide +kernel
example : accepts (3, [(0, 1)], 0) [0] = false := by decide +kernel

-- Distinct colors cannot make a reversed duplicate edge or an incomplete frame valid.
example : accepts (2, [(0, 1), (1, 0)], 2) [0, 1] = false := by decide +kernel
example : verifyStrong ([true], []) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.StrongEdgeColoringMemNP
