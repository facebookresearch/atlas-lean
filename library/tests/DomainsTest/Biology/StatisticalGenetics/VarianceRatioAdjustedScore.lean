/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.VarianceRatioAdjustedScore
import Mathlib.Tactic.NormNum

/-!
# Tests for the variance-ratio adjusted score

With one individual, adjusted genotype `1`, residual `2`, working weight `1 / 4` and variance-ratio
estimate `1`, the adjusted score is `2 / √(1 / 4) = 4`. Summing the values `0`, `1` and `2` with
unit costs gives the value `3` and the cost `6`: three summand costs and three additions.
-/

namespace DomainsTest.Biology.StatisticalGenetics.VarianceRatioAdjustedScore

open WantedExt.Biology.StatisticalGenetics.VarianceRatioAdjustedScoreWanted

example : adjustedScore ![1] ![2] ![1 / 4] 1 = 4 := by
  have h : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [adjustedScore, dotProduct, Matrix.mulVec, h]

example : sumWithCost (fun i : Fin 3 => ((i : ℝ), 1)) = (3, 6) := by
  norm_num [sumWithCost, List.ofFn_succ]

end DomainsTest.Biology.StatisticalGenetics.VarianceRatioAdjustedScore
