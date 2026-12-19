/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem180Wanted

namespace MathlibExt.Combinatorics.ErdosProblem180Wanted

/-- The statement is proved and available under its name. -/
example : ¬ conjecture := conjecture_refuted

/-- `K_{1,2}` has two edges and `2 K_2` has two edges. -/
example : edgeCount (starGraph 3) = 2 ∧ edgeCount (matchGraph 4) = 2 := by decide +kernel

/-- The star `K_{1,4}` has four edges, the matching graph on six vertices has three. -/
example : edgeCount (starGraph 5) = 4 ∧ edgeCount (matchGraph 6) = 3 := by decide +kernel

/-- A perfect matching contains no `K_{1,2}`, and a star contains no `2 K_2`. -/
example : ¬ ContainsSubgraph (matchGraph 6) (starGraph 3) := matchGraph_avoids_star3 6

example : ¬ ContainsSubgraph (starGraph 6) (matchGraph 4) := starGraph_avoids_match4 6

/-- A graph with neither `K_{1,2}` nor `2 K_2` has at most one edge. -/
example (G : SimpleFiniteGraph) (h1 : ¬ ContainsSubgraph G (starGraph 3))
    (h2 : ¬ ContainsSubgraph G (matchGraph 4)) : edgeCount G ≤ 1 :=
  edgeCount_le_one G h1 h2

end MathlibExt.Combinatorics.ErdosProblem180Wanted
