/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TrostRationalQuarticDifferenceTwiceSquare

open MetaMathlibExt

example (x z : ℚ) : x ^ 4 - 2 ≠ z ^ 4 := by
  intro h
  exact (by decide +kernel : (1 : ℚ) ≠ 0) (trost_rational_quartic_difference_twice_square.1 x 1 z
    (by simpa using h))
