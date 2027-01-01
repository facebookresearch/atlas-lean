/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.UndirectedVertexGeography
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Tests for undirected vertex geography

The examples take the path with vertices $0, 1, 2$ and the cycle with $5$ vertices. On the path the
first player loses from the end $0$, and the theorem gives a matching of largest size that misses
$0$; the first player wins from the middle vertex $1$, and the theorem gives that every matching of
largest size covers $1$. On the cycle the first player loses from every vertex. The outcomes are
computed by `decide`. No example assumes a hypothesis.
-/

namespace MathlibExt.GameTheory.UndirectedVertexGeography

open SimpleGraph MathlibExt.Combinatorics.Matching

/-- On the path with vertices $0, 1, 2$, the first player loses from the end $0$. -/
example : ¬ Wins (pathGraph 3) (Fintype.card (Fin 3)) 0 {0} := by
  decide

/-- On the path with vertices $0, 1, 2$, some matching of largest size misses the end $0$. -/
example :
    ∃ M : (pathGraph 3).Subgraph, IsMaximumMatching (pathGraph 3) M ∧ (0 : Fin 3) ∉ M.verts := by
  have h := (wins_iff (pathGraph 3) 0).not.1 (by decide)
  simp only [not_forall, exists_prop] at h
  exact h

/-- On the path with vertices $0, 1, 2$, the first player wins from the middle vertex $1$, so every
matching of largest size covers $1$. -/
example :
    ∀ M : (pathGraph 3).Subgraph, IsMaximumMatching (pathGraph 3) M → (1 : Fin 3) ∈ M.verts :=
  (wins_iff (pathGraph 3) 1).1 (by decide)

/-- On the cycle with $5$ vertices, the first player loses from every vertex. -/
example : ∀ v : Fin 5, ¬ Wins (cycleGraph 5) (Fintype.card (Fin 5)) v {v} := by
  decide

end MathlibExt.GameTheory.UndirectedVertexGeography
