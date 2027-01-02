/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BinomialCountMean

/-! # Tests for binomial count expectations -/

open MathlibExt.Probability
open scoped unitInterval

example : countMean (1 / 3) 3 (fun k => if k = 2 then 1 else 0) = 2 / 9 := by
  rw [countMean_atom]
  norm_num [Nat.choose]

example : countMean (1 / 2) 0 (fun k => if k = 0 then 1 else 0) = 1 ∧
    countMean (1 / 2) 0 (fun k => if k = 1 then 1 else 0) = 0 := by
  norm_num [countMean]

example : countMean (1 / 3) 3 (fun k => ((k : ℝ) - 1) ^ 2) = 2 / 3 := by
  norm_num [countMean]

example : countMean (1 / 2) 7 (fun k => if k = 3 then 1 else 0) ≤ 1 / 2 := by
  have h := countMean_half_atom_sq_le 7 3
  norm_num at h ⊢
  by_contra! hg
  nlinarith [sq_nonneg (countMean (1 / 2) 7 (fun k => if k = 3 then 1 else 0) - 1 / 2)]
