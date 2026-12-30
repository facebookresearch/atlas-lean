/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Hyperbola

open MetaMathlibExt.LogarithmicDivisorMean Real Finset

-- At a square the two strips must count the diagonal pair only once.
example : ∑ n ∈ Icc 1 (4 : ℕ), (n.divisors.card : ℝ) / n = 41 / 12 := by
  have h := hyperbola (x := 4) (by norm_num)
  have hs : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num [hs, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    harmonic_succ, harmonic_zero] at h
  exact h
