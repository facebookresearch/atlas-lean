/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinExceptionalCount

open Filter Finset Real Topology

-- At `N = 1`, the divisor sum is `1` and the threshold is `0`: the counts are `0` and `1`.
example :
    ((Icc 1 1).filter fun n : ℕ =>
      (ArithmeticFunction.sigma 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)).card = 0 ∧
    ((Icc 1 1).filter fun n : ℕ =>
      exp eulerMascheroniConstant * n * log (log n) ≤
        (ArithmeticFunction.sigma 1 n : ℝ)).card = 1 := by
  classical
  have hσ : ArithmeticFunction.sigma 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
  rw [Icc_self]
  norm_num [filter_singleton, hσ]

example :
    Tendsto (fun N : ℕ => ((Icc 1 N).filter fun n : ℕ =>
      (ArithmeticFunction.sigma 1 n : ℝ) <
        exp eulerMascheroniConstant * n * log (log n)).card / (N : ℝ)) atTop (𝓝 1) :=
  MetaMathlibExt.robin_inequality_density_one
