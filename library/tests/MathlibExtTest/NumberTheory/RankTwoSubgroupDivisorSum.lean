/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RankTwoSubgroupDivisorSum

#print axioms MetaMathlibExt.rank_two_integer_sublattices_of_index_eq_divisor_sum

example : Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = 6} = 12 := by
  rw [(MetaMathlibExt.rank_two_integer_sublattices_of_index_eq_divisor_sum (n := 6) (by decide)).2]
  decide
