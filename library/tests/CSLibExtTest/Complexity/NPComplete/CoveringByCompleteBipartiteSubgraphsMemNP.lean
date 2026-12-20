/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsMemNP

/-!
# Tests of biclique edge cover verification
-/

namespace CSLibExtTest.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs

private def star : CoveringByCompleteBipartiteSubgraphsInstance := (2 ^ 32, [(0, 1), (2, 0)], 1)

private def cert (C : List (List ℕ × List ℕ)) := bitEncode C

-- The two edges point in opposite directions relative to the centre of the star.
example : verify (bitEncode star, cert [([0], [1, 2])]) = true := by decide

-- An uncovered edge, an extra cross pair, and a cover over budget, respectively.
example : verify (bitEncode star, cert [([0], [1])]) = false := by decide
example : verify (bitEncode star, cert [([0], [1, 2, 3])]) = false := by decide
example : verify (bitEncode star, cert [([0], [1]), ([2], [0])]) = false := by decide

-- A reversed duplicate makes the input malformed, despite coverage.
example : verify (bitEncode ((2, [(0, 1), (1, 0)], 1) :
    CoveringByCompleteBipartiteSubgraphsInstance), cert [([0], [1])]) = false := by decide

example : verify (bitEncode star, [true]) = false := by decide
example : verify ([true], cert [([0], [1])]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsMemNP
