/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.StripIntervals
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! Clipping a coordinate at half-integral boundaries preserves its full length. -/

open StripIntervals

example : clip (3/2 : ℚ) 2 0 = 3/2 ∧ clip (3/2 : ℚ) 2 1 = 1/2 := by norm_num [clip]
example : ∑ j ∈ Finset.range 2, clip (3/2 : ℚ) 2 j = 2 := sum_clip 2 _ _ (by norm_num)
  (by norm_num) (by norm_num)
