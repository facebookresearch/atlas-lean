/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetCardGeInt

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetCardGeInt

-- Lower bound on a three-element set: `|3^(≥ 2) {0, 1, 2}| ≥ 3 * 2 - 2 * 1 + 1 = 5`.
example : 5 ≤ (atLeastDistinctSumset 3 2 ({0, 1, 2} : Finset ℤ)).card := by
  have hA : ({0, 1, 2} : Finset ℤ).Nonempty := ⟨0, by decide⟩
  have hcard : ({0, 1, 2} : Finset ℤ).card = 3 := by decide
  have h := (atLeastDistinctSumset_card_ge_int _ hA 2 3 (by omega) (by omega) (by omega)
    (by omega)).1
  omega

-- On the nonprogression `{0, 1, 3}` the lower bound `5` holds strictly.
example : 5 < (atLeastDistinctSumset 3 2 ({0, 1, 3} : Finset ℤ)).card := by
  have hA : ({0, 1, 3} : Finset ℤ).Nonempty := ⟨0, by decide⟩
  have hcard : ({0, 1, 3} : Finset ℤ).card = 3 := by decide
  have hle := (atLeastDistinctSumset_card_ge_int _ hA 2 3 (by omega) (by omega) (by omega)
    (by omega)).1
  have heq : (atLeastDistinctSumset 3 2 ({0, 1, 3} : Finset ℤ)).card = 7 := by decide
  omega

-- Inverse with `h ≥ r + 2`: equality `|4^(≥ 2) {0, 1, 2}| = 7` forces `{0, 1, 2}` to be a
-- progression.
example : ((({0, 1, 2} : Finset ℤ)) : Set ℤ).IsAPOfLength ((({0, 1, 2} : Finset ℤ)).card) := by
  have hA : ({0, 1, 2} : Finset ℤ).Nonempty := ⟨0, by decide⟩
  have hcard : ({0, 1, 2} : Finset ℤ).card = 3 := by decide
  have heq : (atLeastDistinctSumset 4 2 ({0, 1, 2} : Finset ℤ)).card = 7 := by decide
  have h := (atLeastDistinctSumset_card_ge_int _ hA 2 4 (by omega) (by omega) (by omega)
    (by omega)).2
  apply h
  · omega
  · exact Or.inl ⟨by omega, by omega⟩

-- Inverse with `h = r`: equality `|2^(≥ 2) {0, 1, 2, 3, 4}| = 7` forces a progression.
example : ((({0, 1, 2, 3, 4} : Finset ℤ)) : Set ℤ).IsAPOfLength
    ((({0, 1, 2, 3, 4} : Finset ℤ)).card) := by
  have hA : ({0, 1, 2, 3, 4} : Finset ℤ).Nonempty := ⟨0, by decide⟩
  have hcard : ({0, 1, 2, 3, 4} : Finset ℤ).card = 5 := by decide
  have heq : (atLeastDistinctSumset 2 2 ({0, 1, 2, 3, 4} : Finset ℤ)).card = 7 := by decide
  have h := (atLeastDistinctSumset_card_ge_int _ hA 2 2 (by omega) (by omega) (by omega)
    (by omega)).2
  apply h
  · omega
  · exact Or.inr ⟨by omega, by omega, by omega, Or.inl rfl⟩

-- Inverse with `h = r + 1`: equality `|3^(≥ 2) {0, 1, 2, 3, 4}| = 11` forces a progression.
example : ((({0, 1, 2, 3, 4} : Finset ℤ)) : Set ℤ).IsAPOfLength
    ((({0, 1, 2, 3, 4} : Finset ℤ)).card) := by
  have hA : ({0, 1, 2, 3, 4} : Finset ℤ).Nonempty := ⟨0, by decide⟩
  have hcard : ({0, 1, 2, 3, 4} : Finset ℤ).card = 5 := by decide
  have heq : (atLeastDistinctSumset 3 2 ({0, 1, 2, 3, 4} : Finset ℤ)).card = 11 := by
    have hdecomp := atLeastDistinctSumset_eq_nsmul_add_restrictedSumset ({0, 1, 2, 3, 4} : Finset ℤ) 2 3 (by omega)
      (by omega) (by omega)
    have hr2 : restrictedSumset 2 ({0, 1, 2, 3, 4} : Finset ℤ) = {1, 2, 3, 4, 5, 6, 7} := by
      decide
    rw [hdecomp, hr2]
    decide
  have h := (atLeastDistinctSumset_card_ge_int _ hA 2 3 (by omega) (by omega) (by omega)
    (by omega)).2
  apply h
  · omega
  · exact Or.inr ⟨by omega, by omega, by omega, Or.inr rfl⟩

end MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetCardGeInt
