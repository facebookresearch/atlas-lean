/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.FloorApprox

/-! # Tests for `MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.FloorApprox` -/

namespace MathlibExtTest.MertensFloorApprox

open MetaMathlibExt.FloorApprox MetaMathlibExt.BalazardBordelles

-- `res` evaluates: for `p = [2, 3]`, `q = [6]` and `n = 12`, `r(12) = 1 + (6 + 4) - 2 = 9`.
example : res [2, 3] [6] 12 = 9 := by decide

-- With two empty lists `r = 1`, and `bound` at `Y = 0` reads `|M(x)| ≤ 1104 + 1104.00001 x`.
example {x : ℝ} (hx : 0 ≤ x) : |mertensSum x| ≤ 1104 + 1104.00001 * x := by
  have h := bound (p := []) (q := []) (by simp) (by simp) (by simp) (by simp)
    (by norm_num [slope]) hx 0
  norm_num [res, quot] at h
  linarith

end MathlibExtTest.MertensFloorApprox
