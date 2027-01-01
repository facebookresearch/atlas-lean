/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BalancingRepdigitBalancingNumConcatTwoRepdigits
import MathlibExt.NumberTheory.BalancingRepdigitBalancingNumConcatThreeRepdigits

/-!
# Tests for balancing numbers with two decimal runs
-/

namespace MathlibExtTest.NumberTheory.BalancingRepdigitBalancingNumConcatTwoRepdigits

open MetaMathlibExt

example : balancingNum 3 = 35 :=
  balancingNum_concatTwoRepdigits 3 isConcatTwoRepdigits_thirtyFive

example : ¬ IsConcatTwoRepdigits 204 := by
  intro h
  exact absurd (balancingNum_concatTwoRepdigits 4 h) (by decide)

example : ¬ IsConcatTwoRepdigits 6930 := by
  intro h
  exact absurd (balancingNum_concatTwoRepdigits 6 h) (by decide)

open balancingNum_concatThreeRepdigits

example : runs 0 = 0 := by decide
example : runs (rep 3 2 * 100) = 2 := by decide

end MathlibExtTest.NumberTheory.BalancingRepdigitBalancingNumConcatTwoRepdigits
