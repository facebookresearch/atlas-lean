/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Softplus

/-!
# Tests for `Real.softplus`

The value at `0` is `log 2`, the slope at `0` is `1 / 2`, and convexity gives the midpoint
inequality. With equal weights the log odds are `0`, so `2 softplus 0 < softplus (-1) + softplus 1`;
with weights `3` and `1` the minimum of `3 softplus (-u) + softplus u` is at `log 3`.
-/

namespace MathlibExtTest.Softplus

example : Real.softplus 0 = Real.log 2 := by
  norm_num [Real.softplus]

example : HasDerivAt Real.softplus (1 / 2) 0 := by
  simpa using Real.hasDerivAt_softplus 0

example (a b : ℝ) :
    Real.softplus ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)
      ≤ (1 / 2 : ℝ) • Real.softplus a + (1 / 2 : ℝ) • Real.softplus b :=
  Real.convexOn_softplus.2 (Set.mem_univ a) (Set.mem_univ b) (by norm_num) (by norm_num)
    (by norm_num)

example : Real.softplus 0 + Real.softplus 0 < Real.softplus (-1) + Real.softplus 1 := by
  simpa using Real.mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div (a := 1) (b := 1) (u := 1)
    one_pos one_pos (by simp)

example (u : ℝ) (hu : u ≠ Real.log 3) :
    3 * Real.softplus (-Real.log 3) + Real.softplus (Real.log 3) <
      3 * Real.softplus (-u) + Real.softplus u := by
  simpa using Real.mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div (a := 3) (b := 1)
    (by norm_num) one_pos (by simpa using hu)

end MathlibExtTest.Softplus
