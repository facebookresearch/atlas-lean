/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.PlanarObstacleNumberTwoOpenGardenProblem37357

namespace MathlibExtTest.GraphTheory.PlanarObstacleNumberTwoOpenGardenProblem37357

open MathlibExt.GraphTheory.PlanarObstacleNumberTwoOpenGardenProblem37357Wanted

example {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} (hne : i ≠ j) (h : ¬ G.Adj i j) :
    ¬ HasObstacleRepresentation G 0 := by
  rintro ⟨_, _, _, _, _, _, hblock⟩
  obtain ⟨k, _⟩ := hblock i j hne h
  exact Fin.elim0 k

example : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsPlanar ∧
    ∀ h, HasObstacleRepresentation G h → 2 ≤ h := by
  obtain ⟨n, G, hplanar, hbound⟩ := planarGraphObstacleNumberAboveOne_holds
  refine ⟨n, G, hplanar, fun h hrep => ?_⟩
  by_contra! hsmall
  exact hbound h (by omega) hrep

end MathlibExtTest.GraphTheory.PlanarObstacleNumberTwoOpenGardenProblem37357
