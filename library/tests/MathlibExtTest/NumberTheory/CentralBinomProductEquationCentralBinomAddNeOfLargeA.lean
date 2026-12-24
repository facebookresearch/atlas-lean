/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfLargeA

/-!
# Tests for the central binomial product equation with a dominant central factor
-/

namespace MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfLargeA

open MetaMathlibExt

example : (182 + 14 : ℕ).centralBinom ≠ (182 : ℕ).centralBinom * (4 + 2 * 14 : ℕ).choose 14 :=
  centralBinom_add_ne_of_large_a 4 182 14 (by decide) (by decide) (by decide) (by decide)

example : (500 + 46 : ℕ).centralBinom ≠ (500 : ℕ).centralBinom * (12 + 2 * 46 : ℕ).choose 46 :=
  centralBinom_add_ne_of_large_a 12 500 46 (by decide) (by decide) (by decide) (by decide)

example : (95 + 75 : ℕ).centralBinom ≠ (95 : ℕ).centralBinom * (24 + 2 * 75 : ℕ).choose 75 :=
  centralBinom_add_ne_of_large_a 24 95 75 (by decide) (by decide) (by decide) (by decide)

example : (40 + 345 : ℕ).centralBinom ≠ (40 : ℕ).centralBinom * (3 + 2 * 345 : ℕ).choose 345 :=
  centralBinom_add_ne_of_large_a 3 40 345 (by decide) (by decide) (by decide) (by decide)

example : (420 + 2400 : ℕ).centralBinom ≠
    (420 : ℕ).centralBinom * (7 + 2 * 2400 : ℕ).choose 2400 :=
  centralBinom_add_ne_of_large_a 7 420 2400 (by decide) (by decide) (by decide) (by decide)

example : (500 + 5100 : ℕ).centralBinom ≠
    (500 : ℕ).centralBinom * (10 + 2 * 5100 : ℕ).choose 5100 :=
  centralBinom_add_ne_of_large_a 10 500 5100 (by decide) (by decide) (by decide) (by decide)

end MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfLargeA
