/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.CompactBoundaryTracks
import Mathlib.Tactic

noncomputable section

open Set Metric unitInterval ContinuousMap CWContraction

-- A family of paths on the unit sphere with prescribed end maps extends into a contractible
-- target. The assertion specifies the extension itself, not just the path classes.
example {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ContractibleSpace Y]
    (ends : Bool → C(closedBall (0 : E) 1, Y)) (s : C(sphere (0 : E) 1, C(I, Y)))
    (h₀ : ∀ a, s a 0 = ends false ⟨a.val, sphere_subset_closedBall a.2⟩)
    (h₁ : ∀ a, s a 1 = ends true ⟨a.val, sphere_subset_closedBall a.2⟩) :
    ∃ G : C(closedBall (0 : E) 1, C(I, Y)),
      (∀ a, G ⟨a.val, sphere_subset_closedBall a.2⟩ = s a) ∧
      ∀ x, G x 0 = ends false x ∧ G x 1 = ends true x :=
  tracks_on_disk ends s h₀ h₁ (fun f ↦ (id_nullhomotopic Y).comp_left f)

end
