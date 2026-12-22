/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Discrepancy.Counting

open MathlibExt.Combinatorics.Discrepancy

-- The integer weights: `q_ρ(0) = 1 - ρ + ρ/3` and `q_1(2) = 1/12`.
example (ρ : ℝ) : intWeight ρ 0 = 1 - ρ + ρ / 3 := by simp [intWeight]

example : intWeight 1 2 = 1 / 12 := by norm_num [intWeight]

-- The signed sum on `{0, 1}` for the coloring that is `+1` on `0` and `-1` on `1`.
example (u : ℕ → ℝ) : signSum {0, 1} {0} u = u 0 - u 1 := by
  rw [signSum, Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide),
    ite_eq_left (Finset.mem_singleton_self (0 : ℕ)),
    ite_eq_right (show (1 : ℕ) ∉ ({0} : Finset ℕ) by decide), sub_eq_add_neg]
