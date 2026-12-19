/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.LcmConsecutiveTriple

example : (0 - 1 : ℕ) * 0 * (0 + 1) / 2 ≤ Nat.lcm (0 - 1) (Nat.lcm 0 (0 + 1)) :=
  Nat.sub_one_mul_mul_add_one_div_two_le_lcm 0

example : (1 - 1 : ℕ) * 1 * (1 + 1) / 2 ≤ Nat.lcm (1 - 1) (Nat.lcm 1 (1 + 1)) :=
  Nat.sub_one_mul_mul_add_one_div_two_le_lcm 1

-- The lower bound is attained at `n = 3`.
example : (3 - 1 : ℕ) * 3 * (3 + 1) / 2 = Nat.lcm (3 - 1) (Nat.lcm 3 (3 + 1)) :=
  Nat.le_antisymm (Nat.sub_one_mul_mul_add_one_div_two_le_lcm 3) (by decide)
