/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ChromaticNumberPlaneAtLeastFive

open MathlibExt.Geometry.ChromaticNumberPlaneAtLeastFiveWanted

-- The obstruction rules out a coloring of the entire plane without any regularity assumption.
example (c : EuclideanSpace ℝ (Fin 2) → Fin 4)
    (hc : ∀ x y, dist x y = 1 → c x ≠ c y) : False := by
  obtain ⟨n, G, p, h⟩ := finiteUnitDistanceObstructionNotFourColorable_holds
  exact h ⟨SimpleGraph.Coloring.mk (fun i => c (p.p i)) (fun {_ _} he => hc _ _ (p.unit_dist he))⟩
