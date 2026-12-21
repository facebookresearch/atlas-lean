/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CyclicPolytopeFaceCount

/-!
# Tests for the face numbers of cyclic polytopes

The cyclic polygon `C(5, 2)` has five vertices and five edges, and the h-vector of `C(6, 3)` is
`1, 3, 3, 1`.
-/

namespace MathlibExtTest.Combinatorics.CyclicPolytopeFaceCount

open MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted.Combinatorics
open UpperBoundSimplicialSpheresProblem

-- A pentagon has five vertices and five edges.
example : cyclicPolytopeFaceCount 5 2 0 = 5 := by decide
example : cyclicPolytopeFaceCount 5 2 1 = 5 := by decide

-- The h-vector of the cyclic polytope `C(6, 3)`.
example : (List.range 4).map (cyclicH 6 3) = [1, 3, 3, 1] := by decide

end MathlibExtTest.Combinatorics.CyclicPolytopeFaceCount
