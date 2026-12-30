/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedKMemNP
meta import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedKMemNP
meta import MathlibExt.Computability.Complexity

/-! # Tests for the fixed-bound internally vertex-disjoint paths verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedKMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK

private abbrev triangle : FixedBoundInstance := (2 ^ 50, [(2, 0), (0, 1), (1, 2)], 0, 2, 2)

-- A sparse input with a large binary vertex count and one direct path.
#guard verify 5 (bitEncode triangle, bitEncode ([[], [1]] : List (List ℕ)))
#guard !(verify 5 (bitEncode triangle, bitEncode ([[], []] : List (List ℕ))))

private abbrev sharedVertex : FixedBoundInstance :=
  (7, [(0, 1), (1, 2), (2, 3), (3, 6), (0, 4), (4, 2), (2, 5), (5, 6)], 0, 6, 2)

-- These paths share a vertex but no edge.
#guard !(verify 5 (bitEncode sharedVertex, bitEncode ([[1, 2, 3], [4, 2, 5]] : List (List ℕ))))

private abbrev backtrack : FixedBoundInstance := (5, [(0, 1), (1, 2), (1, 3)], 0, 3, 1)

#guard !(verify 5 (bitEncode backtrack, bitEncode ([[1, 2, 1]] : List (List ℕ))))

private abbrev chain : FixedBoundInstance :=
  (7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], 0, 6, 1)

#guard !(verify 5 (bitEncode chain, bitEncode ([[1, 2, 3, 4, 5]] : List (List ℕ))))
#guard verify 6 (bitEncode chain, bitEncode ([[1, 2, 3, 4, 5]] : List (List ℕ)))
#guard !(verify 5 (bitEncode triangle, [true]))
#guard !(verify 5 ([true], bitEncode ([[], [1]] : List (List ℕ))))

end CSLibExtTest.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedKMemNP
