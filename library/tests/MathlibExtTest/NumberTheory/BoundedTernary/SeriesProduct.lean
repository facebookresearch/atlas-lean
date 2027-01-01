/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.SeriesProduct
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary ArithmeticFunction

-- At exponent zero the first two products give three terms.
example (f g : ArithmeticFunction ℝ) :
    series (f * g : ArithmeticFunction ℝ) 0 2 = f 1 * (g 1 + g 2) + f 2 * g 1 := by
  rw [series_mul]
  norm_num [series, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
