/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.BourgainLinesIncidenceAIMCombinatoricsProblem249

/-!
# Bourgain's bound for larger families of lines
-/

namespace MathlibExtTest.Geometry.BourgainLinesIncidenceAIMCombinatoricsProblem249

open MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared
open MathlibExt.Geometry.BourgainLinesIncidenceAIMCombinatoricsProblem249Wanted

-- The same constant works when the family has at least n² lines.
example : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (L : Finset (AffineSubspace ℝ E3)) (S : Finset E3),
    n ^ 2 ≤ L.card → (∀ l ∈ L, IsLine l) →
    (∀ P : AffineSubspace ℝ E3, IsPlane P → {l | l ∈ L ∧ l ≤ P}.ncard ≤ n) →
    (∀ l ∈ L, n ≤ {x | x ∈ S ∧ x ∈ l}.ncard) →
    c * (n : ℝ) ^ 3 ≤ S.card := by
  obtain ⟨c, hc, bound⟩ := bourgainLinesIncidenceCubeBound_holds
  refine ⟨c, hc, fun n L S hcard hL hplane hS => ?_⟩
  obtain ⟨M, hM, hsize⟩ := Finset.exists_subset_card_eq hcard
  refine bound n M S hsize (fun l hl => hL l (hM hl)) ?_ (fun l hl => hS l (hM hl))
  intro P hP
  refine le_trans ?_ (hplane P hP)
  exact Set.ncard_le_ncard (fun _ h => ⟨hM h.1, h.2⟩)
    (L.finite_toSet.subset fun _ h => h.1)

end MathlibExtTest.Geometry.BourgainLinesIncidenceAIMCombinatoricsProblem249
