/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinMaxDisjointConnectingPathsMemNP

/-!
# Tests for the two-path verifier

The direct edge has length one. The detour traverses two edges in reverse orientation,
the first of length zero and the second of length two.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinMaxDisjointConnectingPathsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths

example : minMaxDisjointConnectingPathsDec ∈ Cslib.Complexity.NP :=
  minMaxDisjointConnectingPaths_mem_NP

private abbrev triangle : Input := (3, [(0, 1, 1), (2, 0, 0), (1, 2, 2)], 0, 1, 2)
private abbrev routes : Cert := (3, [1, 2], (1, []), (2, [(2, 2)]))

example : verify (bitEncode triangle, bitEncode routes) = true := by decide

-- The two copies of the direct edge have no common internal vertex but are not distinct.
example : verify (bitEncode triangle, bitEncode ((3, [1, 2], (1, []), (1, [])) : Cert)) =
    false := by decide

-- The claimed total is too small, even though the internal row has the correct weight.
example : verify (bitEncode triangle, bitEncode ((3, [1, 2], (1, []), (1, [(2, 2)])) : Cert)) =
    false := by decide

-- The index list may not omit an edge.
example : verify (bitEncode triangle, bitEncode ((2, [1], routes.2.2) : Cert)) = false := by
  decide

-- A repeated edge is invalid even when its length differs from the first listing.
example : uniqueKeys sameEnds (bitEncode (2 : ℕ)) (bitEncode ([0, 1] : List ℕ))
    (bitEncode ([(0, 1, 1), (0, 1, 2)] : List Edge)) = false := by decide

-- A shared internal vertex is forbidden even with different suffix lengths.
example : apart (bitEncode ([(2, 1)] : List Row)) (bitEncode ([(3, 0), (2, 0)] : List Row)) =
    false := by decide

example : verify ([true], bitEncode routes) = false := by decide

end CSLibExtTest.Complexity.NPComplete.MinMaxDisjointConnectingPathsMemNP
