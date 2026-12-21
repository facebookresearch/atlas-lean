/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.WLIdentification.Subcubic

/-!
# Tests for subcubic graphs

A graph with no vertices is subcubic, the complete graph on four vertices is subcubic and the one
on five vertices is not, and a graph is subcubic exactly when its maximum degree is at most $3$.
-/

open CSLibExt.Computability.WLIdentification

namespace CSLibExtTest.Computability.WLIdentification.Subcubic

/-- A graph with no vertices is subcubic. -/
example (g : SimpleGraph (Fin 0)) [DecidableRel g.Adj] : Graph.Subcubic ⟨0, g⟩ :=
  fun v => v.elim0

/-- The complete graph on four vertices is subcubic: every vertex has three neighbours. -/
example : Graph.Subcubic ⟨4, ⊤⟩ := fun v => by
  simp [SimpleGraph.complete_graph_degree]

/-- The complete graph on five vertices is not subcubic: every vertex has four neighbours. -/
example : ¬ Graph.Subcubic ⟨5, ⊤⟩ := fun h => by
  have h0 := h 0
  simp [SimpleGraph.complete_graph_degree] at h0

/-- A graph is subcubic exactly when its maximum degree is at most $3$. -/
theorem subcubic_iff_maxDegree_le (G : Graph) : G.Subcubic ↔ G.graph.maxDegree ≤ 3 :=
  ⟨fun h => G.graph.maxDegree_le_of_forall_degree_le 3 h,
    fun h v => (G.graph.degree_le_maxDegree v).trans h⟩

end CSLibExtTest.Computability.WLIdentification.Subcubic
