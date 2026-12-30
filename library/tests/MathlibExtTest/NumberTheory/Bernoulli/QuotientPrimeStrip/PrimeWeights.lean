/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.PrimeWeights

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset

example (X : ℝ) : ∑ i ∈ Ioc 7 7, weight X i = 0 := by
  rw [weight_sum X le_rfl, sub_self]

example : ∑ i ∈ Ioc 1 3, weight 4 i = 4 := by
  rw [weight_sum _ (by decide)]
  norm_num
