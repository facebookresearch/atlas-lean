/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MutilatedBoard

/-!
# Tests for domino tilings of boards with two squares removed

The examples check that the $8 \times 8$ board without two opposite corners, which have the same
color, has no domino tiling; that the $8 \times 8$ board without the two adjacent squares $(0, 0)$
and $(0, 1)$, of opposite colors, has one; and that the $3 \times 3$ board without two corners has
none. No example assumes a hypothesis.
-/

namespace MetaMathlibExt.MutilatedBoard

open SimpleGraph

/-- The $8 \times 8$ board without two opposite corners has no domino tiling. -/
example :
    ¬ ∃ M : (pathGraph 8 □ pathGraph 8).Subgraph, M.IsMatching ∧ M.verts = {(0, 0), (7, 7)}ᶜ :=
  not_tiling_of_same_color (by decide) (by decide)

/-- The $8 \times 8$ board without the squares $(0, 0)$ and $(0, 1)$ has a domino tiling. -/
example :
    ∃ M : (pathGraph 8 □ pathGraph 8).Subgraph, M.IsMatching ∧ M.verts = {(0, 0), (0, 1)}ᶜ :=
  exists_tiling_eight (by decide)

/-- The $3 \times 3$ board without two corners has no domino tiling. -/
example :
    ¬ ∃ M : (pathGraph 3 □ pathGraph 3).Subgraph, M.IsMatching ∧ M.verts = {(0, 0), (2, 2)}ᶜ :=
  not_tiling_of_same_color (by decide) (by decide)

end MetaMathlibExt.MutilatedBoard
