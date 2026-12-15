/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GeneralizedGrowthFit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Domains.Biology.Epidemiology.GeneralizedGrowthFit

namespace GeneralizedGrowthFitTest

-- With three observations and `α = 1/2`, the exponential-smoothing weights are `1/4`, `1/2` and
-- `1` from the oldest to the most recent: the source's `α (1 - α) ^ (k - 1)` with `k = 2, 1, 0`.
example : smoothingWeights 3 (1 / 2) 0 = 1 / 4 := by
  norm_num [smoothingWeights, zpow_one]
example : smoothingWeights 3 (1 / 2) 1 = 1 / 2 := by norm_num [smoothingWeights]
example : smoothingWeights 3 (1 / 2) 2 = 1 := by
  norm_num [smoothingWeights, zpow_neg_one]

-- The oldest of the three weights is the smallest.
example : smoothingWeights 3 (1 / 2) 0 < smoothingWeights 3 (1 / 2) 2 :=
  smoothingWeights_lt (by norm_num) (by norm_num) (by decide : (0 : Fin 3) < 2)

-- Inverse-data weights for the data `2` and `4`: `1/2` and `1/4`.
example :
    inverseDataWeights ![(2 : ℝ), 4] 0 = 1 / 2 ∧ inverseDataWeights ![(2 : ℝ), 4] 1 = 1 / 4 := by
  norm_num [inverseDataWeights]

-- For the example prediction function `f(t, (r, p)) = r t` and data `y = (1, 3)`
-- observed at `t = (1, 2)`,
-- the ordinary objective at `(r, p) = (1, 0)` is `(1 - 1)² + (2 - 3)² = 1`, and with the weights
-- `(2, 3)` it is `2 (1 - 1)² + 3 (2 - 3)² = 3`.
example :
    weightedSSE (fun t Θ => Θ.1 * t) ![1, 2] ![1, 3] (ordinaryWeights 2) ((1 : ℝ), (0 : ℝ)) =
      1 := by
  rw [weightedSSE_ordinaryWeights]
  norm_num [Fin.sum_univ_two]

example : weightedSSE (fun t Θ => Θ.1 * t) ![1, 2] ![1, 3] ![2, 3] ((1 : ℝ), (0 : ℝ)) = 3 := by
  norm_num [weightedSSE, Fin.sum_univ_two]

-- When the data are fitted exactly, here the constant model `f(t, (r, p)) = r` with data `(1, 1)`,
-- the admissible parameters `(1, 0)` form a least-squares estimate for any nonnegative weights.
example {w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsLeastSquaresEstimate (fun _ Θ => Θ.1) ![0, 1] ![1, 1] w ((1 : ℝ), (0 : ℝ)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, isMinOn_iff.mpr fun Θ _ => ?_⟩
  have h0 : weightedSSE (fun _ Θ => Θ.1) ![0, 1] ![(1 : ℝ), 1] w ((1 : ℝ), (0 : ℝ)) = 0 := by
    simp [weightedSSE, Fin.sum_univ_two]
  rw [h0]
  exact weightedSSE_nonneg _ _ _ hw Θ

-- An exact fit is not an estimate when its parameters are inadmissible: `p = 2 > 1`.
example (w : Fin 2 → ℝ) :
    ¬ IsLeastSquaresEstimate (fun _ Θ => Θ.1) ![0, 1] ![1, 1] w ((1 : ℝ), (2 : ℝ)) := by
  rintro ⟨⟨-, -, hp⟩, -⟩
  norm_num at hp

end GeneralizedGrowthFitTest
