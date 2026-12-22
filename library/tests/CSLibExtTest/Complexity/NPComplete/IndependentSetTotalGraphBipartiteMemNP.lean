/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartiteMemNP

/-! # Sparse certificates for independent sets on total graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite

example : independentSetTotalGraphBipartiteDec ∈ Cslib.Complexity.NP :=
  independentSetTotalGraphBipartite_mem_NP

-- A binary vertex count can be arbitrarily large with no labels at all.
example : passes (2 ^ 100, [], 2 ^ 100) ([], [], [], [], []) := by
  simp [passes, layout, GraphColoring.Verification.ok, GraphColoring.Verification.recs,
    GraphColoring.Verification.allPairs]

private def cycleEdges : Pairs := [(0, 1), (1, 2), (2, 0)]

-- The root edge has endpoints 0 and 1; vertex 2 represents the edge, and 3 is isolated.
example : passes (4, cycleEdges, 2) (cycleEdges, [0, 1], [2], [0], [(0, 2), (1, 3)]) := by
  simp +decide [passes, layout, linked, cycleEdges]

-- A cover cannot use one slot for two different vertices.
example : ¬ passes (3, cycleEdges, 2) (cycleEdges, [0, 1], [2], [0], [(0, 2), (1, 2)]) := by
  simp +decide [passes, layout, linked, cycleEdges]

-- The same labels cannot certify the path with one incidence missing.
example : ¬ passes (4, [(0, 1), (1, 2)], 2)
    ([(0, 1), (1, 2)], [0, 1], [2], [0], [(0, 2), (1, 3)]) := by
  simp +decide [passes, layout, linked]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite
