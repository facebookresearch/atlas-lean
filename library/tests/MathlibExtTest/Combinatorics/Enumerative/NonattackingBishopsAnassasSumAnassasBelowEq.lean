/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEq
import Mathlib.Tactic.NormNum

/-!
# Tests for the total number of nonattacking anassas

Concrete even, odd, and over-capacity cases of Santos's total-count formula.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEq

open Finset MetaMathlibExt

example : (∑ p ∈ range 3, (anassasBelow 3 2 p : ℚ)) = 22 := by
  rw [sum_anassasBelow_eq]
  norm_num [sum_range_succ, prod_range_succ, extStirlingSecond, Nat.stirlingSecond]

example : (∑ p ∈ range 4, (anassasBelow 3 3 p : ℚ)) = 14 := by
  rw [sum_anassasBelow_eq]
  norm_num [sum_range_succ, prod_range_succ, extStirlingSecond, Nat.stirlingSecond]

example : (∑ p ∈ range 5, (anassasBelow 3 4 p : ℚ)) = 0 := by
  rw [sum_anassasBelow_eq]
  norm_num [sum_range_succ, prod_range_succ, extStirlingSecond, Nat.stirlingSecond]

example : (∑ p ∈ range 1, (anassasBelow 3 0 p : ℚ)) = 1 := by
  rw [sum_anassasBelow_eq]
  norm_num [sum_range_succ, prod_range_succ, extStirlingSecond, Nat.stirlingSecond]

example : (∑ p ∈ range 3, (anassasBelow 0 2 p : ℚ)) = 0 := by
  rw [sum_anassasBelow_eq]
  norm_num [sum_range_succ, prod_range_succ, extStirlingSecond, Nat.stirlingSecond]

end MathlibExtTest.Combinatorics.Enumerative.NonattackingBishopsAnassasSumAnassasBelowEq
