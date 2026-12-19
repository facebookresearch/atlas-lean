/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinaryMemNP

/-! # Tests for full binary isomorphic spanning tree membership -/

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary

example : isomorphicSpanningTreeFullBinaryDec ∈ Cslib.Complexity.NP :=
  isomorphicSpanningTreeFullBinary_mem_NP

-- Zero must be covered even if there are no pattern edges.
example : Good ((1, [], 1, []), [], [(0, 0)]) := by
  simp [Good, Linked, GraphColoring.Verification.ok, GraphColoring.Verification.recs,
    GraphColoring.Verification.allPairs]

example : ¬ Good ((1, [], 1, []), [], []) := by
  simp [Good]

-- The middle vertex of the pattern goes to the last vertex of the host.
private abbrev triple : IsomorphicSpanningTree.IsomorphicSpanningTreeInstance :=
  (3, [(2, 0), (1, 2)], 3, [(0, 1), (1, 2)])

example : Good (triple, [(2, 0), (1, 2)], [(0, 0), (1, 2), (2, 1)]) := by
  refine ⟨by decide, rfl, rfl, ?_, ?_, ?_, ?_, Or.inr ?_⟩ <;> simp [Shape, Linked]

-- Identifying the two leaves preserves edges but fails injectivity.
example : ¬ Good (triple, [(2, 0), (1, 2)], [(0, 0), (1, 2), (2, 0)]) := by
  rintro ⟨_, _, _, _, _, _, h, _⟩
  exact absurd (h (0, 0) (by simp) (2, 0) (by simp)).1 (by decide)

-- A four-vertex path has two degree-two vertices, not one.
example : ¬ Shape [(0, 1), (1, 2), (2, 3)] [0, 1, 2, 3] := by
  simp [Shape, Linked]

-- The root has two neighbours, and one of its children has degree three.
example : Shape [(0, 1), (0, 2), (1, 3), (1, 4)] [0, 1, 2, 3, 4] := by
  simp [Shape, Linked]

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary
