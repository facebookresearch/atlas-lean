/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SaturatedPlanarSubgraph

/-! # Tests for saturated planar subgraphs above the Turán number -/

namespace MathlibExtTest.Combinatorics.SimpleGraph.SaturatedPlanarSubgraph

open MathlibExt.GraphTheory.SaturatedPlanarSubgraphErdosProblem1019Wanted
open Finset MathlibExt.GraphTheory.SaturatedPlanarSubgraph

/-- Erdős Problem 1019 with its definition unfolded. -/
example (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hG : G.edgeSet.ncard = n ^ 2 / 4 + (n + 1) / 2) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : Fin m ↪ Fin n), 3 < m ∧ H.IsPlanar ∧
      H.edgeSet.ncard = 3 * m - 6 ∧ ∀ i j, H.Adj i j → G.Adj (f i) (f j) :=
  containsSaturatedPlanarGraph_holds n hn G hG

/-- The octahedron, the bipyramid over a cycle with four vertices, is planar with twelve edges. -/
example : (bipyramidGraph 4).IsPlanar ∧ #(bipyramidGraph 4).edgeFinset = 12 :=
  ⟨bipyramidGraph_isPlanar (by norm_num), bipyramidGraph_card_edges (by norm_num)⟩

end MathlibExtTest.Combinatorics.SimpleGraph.SaturatedPlanarSubgraph
