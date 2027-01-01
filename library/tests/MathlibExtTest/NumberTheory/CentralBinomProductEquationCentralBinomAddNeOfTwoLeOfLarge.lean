/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfTwoLeOfLarge

/-!
# Tests for the central binomial product equation with shifts at least two
-/

namespace MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfTwoLeOfLarge

open MetaMathlibExt

-- Both lower bounds are attained.
example : (90 + 60 : ℕ).centralBinom ≠ (90 : ℕ).centralBinom * (2 + 2 * 60 : ℕ).choose 60 :=
  centralBinom_add_ne_of_two_le_of_large 2 90 60 (by decide) (by decide) (by decide) (by decide)

-- The shift is smaller than the first index but large enough for the growth comparison.
example : (80 + 120 : ℕ).centralBinom ≠ (80 : ℕ).centralBinom * (60 + 2 * 120 : ℕ).choose 120 :=
  centralBinom_add_ne_of_two_le_of_large 60 80 120 (by decide) (by decide) (by decide) (by decide)

end MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfTwoLeOfLarge
