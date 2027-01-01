/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FourPointFiveDistancesErdosProblem135

namespace FourPointFiveDistancesErdosProblem135Test

open MathlibExt.Geometry.FourPointFiveDistancesErdosProblem135Wanted

-- For every `c > 0`, the refutation supplies arbitrarily large sets in which any four points
-- determine at least five distances but which determine fewer than `c n²` distances.
example (c : ℝ) (hc : 0 < c) (N : ℕ) : ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card ∧
    (∀ S ⊆ A, S.card = 4 → 5 ≤ distinctDistances S) ∧
      (distinctDistances A : ℝ) < c * (A.card : ℝ) ^ 2 := by
  by_contra! h
  refine fourPointsFiveDistancesQuadratic_refuted ⟨c, hc, Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩
  rintro n hn A rfl hA
  exact h A hn hA

end FourPointFiveDistancesErdosProblem135Test
