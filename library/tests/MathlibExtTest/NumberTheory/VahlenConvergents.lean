/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VahlenConvergents

-- The initial pair, where the denominators need not be strictly increasing, is included.
example {x : ℝ} (hx : Irrational x) : let g := GenContFract.of x
    g.dens 0 * |g.dens 0 * x - g.nums 0| < 1 / 2 ∨
      g.dens 1 * |g.dens 1 * x - g.nums 1| < 1 / 2 :=
  min_lt_iff.mp (GenContFract.vahlen_min_approximation_coeff_lt hx 0)
