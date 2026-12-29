/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ScaledBands

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset

example : weight 3 4 = 9 / 20 := by norm_num [weight]

example : band 5 3 3 = 2 := by
  norm_num [band, threshold]

example : |1 - threshold 5 3 - weight (Real.sqrt 5) 3| ≤ 1 / (3 : ℝ) := by
  apply weight_approx (Real.sqrt_nonneg _) (by norm_num)
  norm_num
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
