/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.WanderingFatouComponentProjectiveSpaceAMR119Problem0067

/-!
# Infinite orbits in a wandering Fatou component

Disjoint images of the whole component force the orbit of each of its points to be infinite.
-/

namespace MathlibExtTest.Dynamics.WanderingFatouComponentProjectiveSpaceAMR119Problem0067

open MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted
open MathlibExt.Dynamics.WanderingFatouComponentProjectiveSpaceAMR119Problem0067Wanted

example :
    ∃ (k d : ℕ) (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ), 2 ≤ d ∧
      IsHolomorphicSelfMapLift P d ∧ ∃ u ∈ fatouCone P,
        ∀ v ∈ connectedComponentIn (fatouCone P) u,
          (Set.range fun n : ℕ => (liftMap P)^[n] v).Infinite := by
  obtain ⟨k, d, P, hd, hP, u, hu, hw⟩ := existsWanderingFatouComponent_holds
  refine ⟨k, d, P, hd, hP, u, hu, ?_⟩
  intro v hv
  apply Set.infinite_range_of_injective
  intro n m he
  by_contra hnm
  exact Set.disjoint_left.mp (hw n m hnm) ⟨v, hv, he⟩ ⟨v, hv, rfl⟩

end MathlibExtTest.Dynamics.WanderingFatouComponentProjectiveSpaceAMR119Problem0067
