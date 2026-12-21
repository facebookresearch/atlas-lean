/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthOldSumSumNegOnePowSubChooseGammaBinom

/-! # Concrete values of the alternating gamma-binomial sum -/

open Finset MetaMathlibExt

private noncomputable def alternatingSum (n : ℕ) (v : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1),
    (-1) ^ (n - k) * (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
      (gammaBinom (k + v) (v / 2))⁻¹

-- The nonzero parameter changes the last even summand from 2 to 1.
example : alternatingSum 2 2 = 2 := by
  rw [alternatingSum, sum_neg_one_pow_sub_choose_gammaBinom 2 2 (by norm_num)]
  norm_num [sum_range_succ, gammaBinom, Nat.factorial]

-- The odd degree truncates at index two and recovers the ordinary binomial sum.
example : alternatingSum 3 0 = 7 := by
  rw [alternatingSum, sum_neg_one_pow_sub_choose_gammaBinom 3 0 (by norm_num)]
  norm_num [sum_range_succ, gammaBinom, Nat.factorial]
