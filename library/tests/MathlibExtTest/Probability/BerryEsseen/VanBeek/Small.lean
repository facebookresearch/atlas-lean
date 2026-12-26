/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Small
import MathlibExt.Probability.BerryEsseenConstant

/-!
The small-ratio bound includes the transition at one tenth,
attained by one hundred symmetric Bernoulli summands.
-/

namespace BerryEsseen.VanBeek

open BerryEsseenModel BerryEsseenConstant

example : kolmogorovError symmetricBernoulliLaw 100 ≤ 7975 / 10000 * (1 / 10) := by
  refine error_of_grid symmetricBernoulli_isStandardized ?_ (by norm_num)
    (grid_small (by norm_num) le_rfl)
  rw [symmetricBernoulli_thirdMoment]
  have hs : Real.sqrt 100 = 10 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  norm_num [hs]

end BerryEsseen.VanBeek
