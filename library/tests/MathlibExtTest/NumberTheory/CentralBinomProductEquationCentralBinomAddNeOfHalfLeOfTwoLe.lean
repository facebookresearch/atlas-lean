/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfHalfLeOfTwoLe

namespace MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfHalfLeOfTwoLe

open MetaMathlibExt (centralBinom_add_ne_of_half_le_of_two_le)

example : (155 : ℕ).centralBinom ≠ (100 : ℕ).centralBinom * (211 : ℕ).choose 55 := by
  simpa only [Nat.reduceAdd, Nat.reduceMul] using
    centralBinom_add_ne_of_half_le_of_two_le 101 100 55 (by decide) (by decide) (by decide)

example : (13 : ℕ).centralBinom ≠ (8 : ℕ).centralBinom * (13 : ℕ).choose 5 := by
  simpa only [Nat.reduceAdd, Nat.reduceMul] using
    centralBinom_add_ne_of_half_le_of_two_le 3 8 5 (by decide) (by decide) (by decide)

example : (151 : ℕ).centralBinom ≠ (150 : ℕ).centralBinom * (4 : ℕ).choose 1 := by
  simpa only [Nat.reduceAdd, Nat.reduceMul] using
    centralBinom_add_ne_of_half_le_of_two_le 2 150 1 (by decide) (by decide) (by decide)

example : (152 : ℕ).centralBinom ≠ (150 : ℕ).centralBinom * (6 : ℕ).choose 2 := by
  simpa only [Nat.reduceAdd, Nat.reduceMul] using
    centralBinom_add_ne_of_half_le_of_two_le 2 150 2 (by decide) (by decide) (by decide)

example : (152 : ℕ).centralBinom ≠ (150 : ℕ).centralBinom * (7 : ℕ).choose 2 := by
  simpa only [Nat.reduceAdd, Nat.reduceMul] using
    centralBinom_add_ne_of_half_le_of_two_le 3 150 2 (by decide) (by decide) (by decide)

example : (155 : ℕ).centralBinom ≠ (80 : ℕ).centralBinom * (195 : ℕ).choose 75 := by
  simpa only [Nat.reduceAdd, Nat.reduceMul] using
    centralBinom_add_ne_of_half_le_of_two_le 45 80 75 (by decide) (by decide) (by decide)

example : (156 : ℕ).centralBinom ≠ (150 : ℕ).centralBinom * (15 : ℕ).choose 6 := by
  simpa only [Nat.reduceAdd, Nat.reduceMul] using
    centralBinom_add_ne_of_half_le_of_two_le 3 150 6 (by decide) (by decide) (by decide)

example : (775 : ℕ).centralBinom ≠ (700 : ℕ).centralBinom * (195 : ℕ).choose 75 := by
  simpa only [Nat.reduceAdd, Nat.reduceMul] using
    centralBinom_add_ne_of_half_le_of_two_le 45 700 75 (by decide) (by decide) (by decide)

end MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfHalfLeOfTwoLe
