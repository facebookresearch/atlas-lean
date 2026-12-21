/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetInverseZmod

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetInverseZmod

-- With `p = 11`, `k = 3`, `r = 2`, `h = 4`: `4^(≥ 2) {0, 1, 2} = 2 {0, 1, 2} + 2^∧ {0, 1, 2}`
-- has `4 * 2 - 2 * 1 + 1 = 7 ≤ 9` elements, so `{0, 1, 2}` is a progression modulo `11`.
example : ((({0, 1, 2} : Finset (ZMod 11))) : Set (ZMod 11)).IsAPOfLength
    ((({0, 1, 2} : Finset (ZMod 11))).card) := by
  have hcard : ({0, 1, 2} : Finset (ZMod 11)).card = 3 := by decide
  have heq : (atLeastDistinctSumset 4 2 ({0, 1, 2} : Finset (ZMod 11))).card = 7 := by
    rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset _ 2 4 (by omega) (by omega)
      (by omega)]
    decide
  exact atLeastDistinctSumset_inverse_zmod (by decide) _ (by omega) 2 4 (by omega) (by omega)
    (by omega) (by rw [heq, hcard]) (by rw [hcard]; decide)

-- With `p = 13` and `r = k = 2`: `4^(≥ 2) {0, 3} = {3, 6, 9}` has `4 * 1 - 2 * 1 + 1 = 3`
-- elements, so `{0, 3}` is a progression (of difference `3`) modulo `13`.
example : ((({0, 3} : Finset (ZMod 13))) : Set (ZMod 13)).IsAPOfLength
    ((({0, 3} : Finset (ZMod 13))).card) := by
  have hcard : ({0, 3} : Finset (ZMod 13)).card = 2 := by decide
  have heq : (atLeastDistinctSumset 4 2 ({0, 3} : Finset (ZMod 13))).card = 3 := by
    rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset _ 2 4 (by omega) (by omega)
      (by omega)]
    decide
  exact atLeastDistinctSumset_inverse_zmod (by decide) _ (by omega) 2 4 (by omega) (by omega)
    (by omega) (by rw [heq, hcard]) (by rw [hcard]; decide)

-- With `r = 1` the theorem recovers Vosper's theorem for `h`-fold sums: `|3^(≥ 1) {1, 4}| = 4`
-- modulo `7` forces `{1, 4}` to be a progression.
example : ((({1, 4} : Finset (ZMod 7))) : Set (ZMod 7)).IsAPOfLength
    ((({1, 4} : Finset (ZMod 7))).card) := by
  have hcard : ({1, 4} : Finset (ZMod 7)).card = 2 := by decide
  have heq : (atLeastDistinctSumset 3 1 ({1, 4} : Finset (ZMod 7))).card = 4 := by
    rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset _ 1 3 (by omega) (by omega)
      (by omega)]
    decide
  exact atLeastDistinctSumset_inverse_zmod (by decide) _ (by omega) 1 3 (by omega) (by omega)
    (by omega) (by rw [heq, hcard]) (by rw [hcard]; decide)

end MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetInverseZmod
