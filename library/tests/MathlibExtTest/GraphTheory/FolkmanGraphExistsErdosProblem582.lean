/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.FolkmanGraphExistsErdosProblem582

/-! # Deleting a triangle-free subgraph from a Folkman graph -/

open MathlibExt.GraphTheory.FolkmanGraphExistsErdosProblem582Wanted

-- The same graph works for every deletion, and all three surviving edges belong to it.
example : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 ∧
    ∀ R ≤ G, R.CliqueFree 3 → ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      ¬R.Adj x y ∧ ¬R.Adj x z ∧ ¬R.Adj y z := by
  obtain ⟨n, G, hfree, hmono⟩ := kFourFreeEdgeRamseyForTriangles_holds
  refine ⟨n, G, hfree, fun R hR hf => ?_⟩
  have hblue := (hmono R hR).resolve_left (not_not.mpr hf)
  obtain ⟨s, hs⟩ := not_forall_not.mp hblue
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact ⟨x, y, z, hxy.1, hxz.1, hyz.1, hxy.2, hxz.2, hyz.2⟩
