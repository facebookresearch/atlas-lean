/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsPlagneMinNsmulCard
import Mathlib.Tactic.NormNum

/-!
# Tests for Plagne's smallest iterated sumsets

The examples evaluate the minimum for a prime modulus, a proper subgroup,
an incomplete coset, and a union of two cosets. Explicit sets attain each minimum.

## References

* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorem 6 (Plagne) (`integers-2025-A12-thm-6`).
-/

namespace MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsPlagneMinNsmulCard

open scoped Pointwise

example : sInf ((fun A : Finset (ZMod 7) => (2 • A).card) '' {A | A.card = 3}) = 5 := by
  rw [MetaMathlibExt.plagne_min_nsmul_card 7 3 2 (by decide) (by decide) (by decide)]
  have hd : (7 : ℕ).divisors = {1, 7} := by decide
  rw [hd]
  norm_num [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    csInf_insert, csInf_singleton]

example : (3 : ℕ) = ({0, 1, 2} : Finset (ZMod 7)).card ∧
    (2 • ({0, 1, 2} : Finset (ZMod 7))).card = 5 := by
  decide

example : sInf ((fun A : Finset (ZMod 12) => (2 • A).card) '' {A | A.card = 4}) = 4 := by
  rw [MetaMathlibExt.plagne_min_nsmul_card 12 4 2 (by decide) (by decide) (by decide)]
  have hd : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  rw [hd]
  norm_num [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    csInf_insert, csInf_singleton]

example : (4 : ℕ) = ({0, 3, 6, 9} : Finset (ZMod 12)).card ∧
    (2 • ({0, 3, 6, 9} : Finset (ZMod 12))).card = 4 := by
  decide

example : sInf ((fun A : Finset (ZMod 12) => (2 • A).card) '' {A | A.card = 5}) = 6 := by
  rw [MetaMathlibExt.plagne_min_nsmul_card 12 5 2 (by decide) (by decide) (by decide)]
  have hd : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  rw [hd]
  norm_num [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    csInf_insert, csInf_singleton]

example : (5 : ℕ) = ({0, 2, 4, 6, 8} : Finset (ZMod 12)).card ∧
    (2 • ({0, 2, 4, 6, 8} : Finset (ZMod 12))).card = 6 := by
  decide

example : sInf ((fun A : Finset (ZMod 15) => (2 • A).card) '' {A | A.card = 6}) = 9 := by
  rw [MetaMathlibExt.plagne_min_nsmul_card 15 6 2 (by decide) (by decide) (by decide)]
  have hd : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
  rw [hd]
  norm_num [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    csInf_insert, csInf_singleton]

example : (6 : ℕ) = ({0, 5, 10, 1, 6, 11} : Finset (ZMod 15)).card ∧
    (2 • ({0, 5, 10, 1, 6, 11} : Finset (ZMod 15))).card = 9 := by
  decide

end MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsPlagneMinNsmulCard
