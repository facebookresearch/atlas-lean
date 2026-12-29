/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.GcdPowerContour

open Filter Real Polynomial MetaMathlibExt

example : ∃ P : ℝ[X], ∃ A : ℝ, 0 < A ∧ ∀ᶠ w : ℝ in atTop, ∀ N : ℕ, w = N + 1 / 2 →
    |(∑ j ∈ Finset.Icc 1 N, gcdSumMean j ^ 5) - w * P.eval (log w)| ≤
      A * w ^ (25 / 28 : ℝ) * (1 + log w) ^ 104 :=
  exists_gcdSumMean_pow_half_integer_bound 5 (by decide) (by norm_num) (by norm_num) (by norm_num)
