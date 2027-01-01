/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.CellFactors

/-!
Check the zero exponent and the vanishing lower decay estimate
at the right boundary of the final column.
-/

namespace BerryEsseen.VanBeek

example : Real.exp (-0) ≤ (expUnits 0 1 : ℝ) / 1000000 :=
  exp_neg_le_units (by decide) (by norm_num)

example : 0 ≤ exponent (7 / 10) 1 * (1 - 1) := by
  have h := column_decay (by decide : 99 < 100) (d := 69) (δ := 7 / 10) (s := 1)
    (by norm_num) (by norm_num [hundredth]) (by norm_num [hundredth]) (by norm_num [hundredth])
  simpa only [Nat.sub_self, mul_zero, Nat.cast_zero, zero_div] using h

end BerryEsseen.VanBeek
