/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.VertexCoverEdgeBound

/-! # Tests for the reduced vertex cover edge bound -/

open SimpleGraph

-- The two cover vertices of the triangle share an edge.
example : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card ≤ 2 ^ 2 := by
  apply card_edgeFinset_le_sq_of_isVertexCover _ _ (by decide) (by decide)
  refine ⟨{0, 1}, ?_, by decide⟩
  unfold IsVertexCover
  decide

-- The empty graph on no vertices satisfies the degree bounds at budget zero.
example : (⊤ : SimpleGraph (Fin 0)).edgeFinset.card ≤ 0 ^ 2 := by
  apply card_edgeFinset_le_sq_of_isVertexCover _ _ (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨∅, fun {i} => i.elim0, le_rfl⟩
