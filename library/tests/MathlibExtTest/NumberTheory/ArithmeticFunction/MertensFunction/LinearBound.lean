/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.LinearBound

/-! # Tests for `MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.LinearBound` -/

namespace MathlibExtTest.MertensLinearBound

open MetaMathlibExt.FloorApprox MetaMathlibExt.BalazardBordelles
open scoped ArithmeticFunction.Moebius

-- At `x = 10^7`: `|M(x)| ≤ 0.0038 · 10^7 + 204000 = 242000`.
example : |mertensSum (10 ^ 7)| ≤ 242000 :=
  (linear (x := (10 ^ 7 : ℝ)) (by positivity)).trans (by norm_num)

-- From `x = 688724` on, the linear bound is below the elementary bound `0.3 x`.
example {x : ℝ} (hx : 688724 ≤ x) : |mertensSum x| ≤ 0.3 * x := by
  have h := linear (by linarith : (0 : ℝ) ≤ x)
  linarith

-- The weighted sum at `x = 10^6` is at most `0.0057 + 0.408003`.
example : |∑ k ∈ Finset.Icc 1 ⌊(10 ^ 6 : ℝ)⌋₊, (μ k : ℝ) / k| ≤ 0.413703 :=
  (uniform (x := (10 ^ 6 : ℝ)) (by norm_num)).trans (by norm_num)

end MathlibExtTest.MertensLinearBound
