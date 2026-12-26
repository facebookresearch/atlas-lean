/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Middle
import MathlibExt.Probability.BerryEsseenConstant

/-!
Check the inclusion of both ratio endpoints and the discrepancy
bound for nine symmetric Bernoulli terms.
-/

namespace BerryEsseen.VanBeek

open BerryEsseenModel BerryEsseenConstant

example : GridBound (1 / 10) ∧ GridBound (7 / 10) :=
  ⟨grid_middle le_rfl (by norm_num), grid_middle (by norm_num) le_rfl⟩

example : kolmogorovError symmetricBernoulliLaw 9 ≤ 7975 / 10000 * (1 / 3) := by
  refine error_of_grid symmetricBernoulli_isStandardized ?_ (by norm_num)
    (grid_middle (by norm_num) (by norm_num))
  rw [symmetricBernoulli_thirdMoment]
  have hs : Real.sqrt 9 = 3 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  norm_num [hs]

end BerryEsseen.VanBeek
