/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetClawFreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to DOMINATING SET for claw-free graphs: tests

The map sends an EDGE DOMINATING SET instance to the DOMINATING SET instance on its line graph:
one vertex for each listed edge, two vertices adjacent when their edges share an endpoint, and the
bound capped at the number of edges. A malformed instance goes to the malformed instance
`(0, [], 0)` and the empty edge list to the yes-instance `(1, [], 1)`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetClawFreeHardness

open MetaMathlibExt.Complexity.NPComplete DominatingSetClawFree
open Cslib.Complexity

-- The path `0 - 1 - 2 - 3`: its three edges form the path `0 - 1 - 2` of the line graph.
example : lineInstance (4, [(0, 1), (1, 2), (2, 3)], 1) = (3, [(0, 1), (1, 2)], 1) := by
  decide +kernel

-- The star with center `0`: its three edges pairwise share the center, a triangle.
example : lineInstance (4, [(0, 1), (0, 2), (0, 3)], 2) = (3, [(0, 1), (0, 2), (1, 2)], 2) := by
  decide +kernel

-- A bound above the number of edges is capped at it.
example : lineInstance (3, [(0, 1), (1, 2)], 5) = (2, [(0, 1)], 2) := by decide +kernel

-- The empty edge list has the empty edge dominating set: the fixed yes-instance.
example : lineInstance (3, [], 0) = (1, [], 1) := by decide +kernel

-- A loop, a vertex outside the vertex range, a repeated edge and an edge listed in both
-- orientations make an instance malformed.
example : lineInstance (3, [(1, 1)], 1) = (0, [], 0) := by decide +kernel

example : lineInstance (2, [(0, 2)], 1) = (0, [], 0) := by decide +kernel

example : lineInstance (3, [(0, 1), (0, 1)], 1) = (0, [], 0) := by decide +kernel

example : lineInstance (3, [(0, 1), (1, 0)], 1) = (0, [], 0) := by decide +kernel

-- SAT reduces to DOMINATING SET for claw-free graphs, so the problem is NP-hard.
example : NPHard dominatingSetClawFreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_dominatingSetClawFree

end CSLibExtTest.Complexity.NPComplete.DominatingSetClawFreeHardness
