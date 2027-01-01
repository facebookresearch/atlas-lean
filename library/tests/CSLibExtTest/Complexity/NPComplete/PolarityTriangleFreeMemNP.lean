/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PolarityTriangleFreeMemNP
meta import CSLibExt.Complexity.NPComplete.MinBisectionMemNP
meta import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesMemNP
meta import CSLibExt.Complexity.NPComplete.TriangleFreeKColorabilityMemNP
meta import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
meta import MathlibExt.Computability.BinaryNatEncoding

/-! # Tests for the sparse polar partition verifier -/

namespace CSLibExtTest.Complexity.NPComplete.PolarityTriangleFreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree

private def accepts (i : PolarityTriangleFreeInstance) (side : List ℕ) : Bool :=
  verify (bitEncode i, bitEncode side)

-- The path is complete bipartite, but not a cluster graph. Isolates need no labels.
#guard accepts (0, []) []
#guard accepts (2 ^ 60, [(0, 1), (2, 1)]) [0, 1, 2]
#guard accepts (3, [(0, 1), (2, 1)]) [1]
#guard !accepts (3, [(0, 1), (2, 1)]) []

-- Two disjoint edges form a cluster graph. Putting a third endpoint alongside the
-- first edge on the multipartite side violates transitivity of nonadjacency.
#guard accepts (4, [(1, 0), (2, 3)]) []
#guard !accepts (4, [(1, 0), (2, 3)]) [0, 1, 2]

-- This partition would be polar, but the triangle crosses the two sides.
#guard !accepts (3, [(0, 1), (0, 2), (2, 1)]) [0]
#guard !accepts (2, [(0, 1), (0, 1)]) []
#guard !accepts (2, [(0, 1), (1, 0)]) []
#guard !accepts (2, [(0, 2)]) []
#guard !accepts (1, [(0, 0)]) []
#guard !verify ([], [])
#guard !verify (bitEncode ((0, []) : PolarityTriangleFreeInstance), [true])

-- The noncanonical label `[false]` marks vertex 2, the centre of the path.
#guard verify (bitEncode ((3, [(0, 2), (2, 1)]) : PolarityTriangleFreeInstance), delimit [false])

example : polarityTriangleFreeDec ∈ Cslib.Complexity.NP := polarityTriangleFree_mem_NP

end CSLibExtTest.Complexity.NPComplete.PolarityTriangleFreeMemNP
