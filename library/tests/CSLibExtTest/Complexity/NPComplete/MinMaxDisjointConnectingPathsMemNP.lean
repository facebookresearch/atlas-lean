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

open MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths

example : minMaxDisjointConnectingPathsDec ∈ Cslib.Complexity.NP :=
  minMaxDisjointConnectingPaths_mem_NP

private abbrev triangle : Input := (3, [(0, 1, 1), (2, 0, 0), (1, 2, 2)], 0, 1, 2)
private abbrev routes : Cert := ((1, []), (2, [(2, 2)]))

example : check (triangle, routes) = true := by decide

-- The two copies of the direct edge have no common internal vertex but are not distinct.
example : check (triangle, ((1, []), (1, []))) = false := by decide

-- The claimed total is too small, even though the internal row has the correct weight.
example : check (triangle, ((1, []), (1, [(2, 2)]))) = false := by decide

-- A repeated edge is invalid even when its length differs from the first listing.
example : inputCheck (3, [(0, 1, 1), (0, 1, 2)], 0, 1, 2) = false := by decide

-- A shared internal vertex is forbidden even with different suffix lengths.
example : apart (0, [(2, 1)]) (0, [(3, 0), (2, 0)]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.MinMaxDisjointConnectingPathsMemNP
