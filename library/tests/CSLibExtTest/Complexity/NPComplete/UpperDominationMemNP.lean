/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UpperDominationMemNP

namespace MetaMathlibExt.Complexity.NPComplete.UpperDomination

example : upperDominationDec ∈ Cslib.Complexity.NP := upperDomination_mem_NP

-- No certificate entries are needed even for a large set of isolated vertices.
example : check (1048576, [], 1048576) [] = true := by decide

-- In the path 0-1-2-3 the adjacent middle vertices are both necessary:
-- each is the sole selected neighbour of a different omitted vertex.
example : check (4, [(0, 1), (2, 1), (2, 3)], 2) [0, 3] = true := by decide

-- Adding an endpoint leaves a dominating but nonminimal set.
example : check (4, [(0, 1), (2, 1), (2, 3)], 2) [3] = false := by decide

-- A duplicate omission cannot be used to inflate the size of the set.
example : check (2, [(0, 1)], 1) [0, 0] = false := by decide

-- A reversed copy of an edge is malformed, regardless of domination.
example : check (2, [(1, 0), (0, 1)], 1) [1] = false := by decide

-- A truncated input frame is rejected before any graph check.
example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.UpperDomination
