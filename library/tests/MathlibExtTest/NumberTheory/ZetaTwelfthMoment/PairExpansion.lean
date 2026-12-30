/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.PairExpansion

open MetaMathlibExt.ZetaTwelfthMoment

-- The off-diagonal can be summed without truncating the upper index separately.
example (G t : ℝ) : pair 1 G t 65 64 = 0 := by
  rw [pair, term_zero zero_lt_one t (by norm_num), zero_mul, zero_mul]
