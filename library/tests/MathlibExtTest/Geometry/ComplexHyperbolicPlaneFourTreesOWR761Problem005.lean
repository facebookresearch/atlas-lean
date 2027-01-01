/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ComplexHyperbolicPlaneFourTreesOWR761Problem005

namespace MathlibExtTest.Geometry.ComplexHyperbolicPlaneFourTrees

open MathlibExt.Geometry.ComplexHyperbolicPlaneFourTreesOWR761Problem005Wanted

/-- Each pair has a coordinate witnessing the lower bound, while every coordinate
satisfies the upper bound with the same constants. -/
example : ∃ (T : Fin 4 → Type) (_ : ∀ i, MetricSpace (T i)), (∀ i, IsMetricTree (T i)) ∧
    ∃ (f : ComplexHyperbolicPlane → ∀ i, T i) (a b : ℝ), 1 ≤ a ∧ 0 ≤ b ∧
      ∀ z w, (∃ i, chDist z w / a - b ≤ dist (f z i) (f w i)) ∧
        ∀ i, dist (f z i) (f w i) ≤ a * chDist z w + b := by
  obtain ⟨T, inst, ht, f, a, b, ha, hb, h⟩ := complexHyperbolicPlaneEmbedsInFourTrees_holds
  refine ⟨T, inst, ht, f, a, b, ha, hb, fun z w => ⟨?_, fun i =>
    (dist_le_pi_dist _ _ i).trans (h z w).2⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => dist (f z i) (f w i)) Finset.univ_nonempty
  exact ⟨i, (h z w).1.trans ((dist_pi_le_iff dist_nonneg).mpr fun j => hi j (Finset.mem_univ j))⟩

end MathlibExtTest.Geometry.ComplexHyperbolicPlaneFourTrees
