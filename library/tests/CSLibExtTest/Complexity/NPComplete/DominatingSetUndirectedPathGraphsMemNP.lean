/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphsMemNP

/-! Tests for the path and domination certificates. -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs

example : dominatingSetUndirectedPathGraphsDec ∈ Cslib.Complexity.NP :=
  dominatingSetUndirectedPathGraphs_mem_NP

-- No path or omission is needed for any isolated vertex.
example : Accept (2 ^ 40, [], 2 ^ 40) (0, [], [], [], []) := by
  simp [Accept, DominatingSet.WellFormed, Drawing, Ordered, Omitted]

-- Vertices 0 and 1 have intersecting paths. Vertex 2 is isolated, and only 1 is omitted.
example : Accept (3, [(0, 1)], 2)
    (1, [1], [0, 1], [(0, 0), (0, 1), (1, 1)], [(0, 0, 0, 1), (1, 1, 1, 1)]) := by
  simp [Accept, DominatingSet.WellFormed, Drawing, Ordered, Valid, Listed, Meet, Contains,
    Omitted, Linked, Rel]

-- Incomparable predecessors cannot both lead to the same node.
example : ¬ Ordered [0, 1, 2] [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)] := by
  simp [Ordered, Linked, Rel]

-- An ancestor above the actual junction is not the top of the path.
example : ¬ Valid [0, 1] [(0, 0), (0, 1), (1, 1)] (0, 1, 1) := by
  simp [Valid, Rel]

example : ¬ Omitted (2, [(0, 1)], 1) [(0, 0, 0, 0), (1, 0, 0, 0)] 2 [0, 1] := by
  intro h
  obtain ⟨r, hr, -, hr', -⟩ := (h.2.2.2 0 (by simp)).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp at hr'

end MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs
