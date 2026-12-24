/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfHalfLeOfThreeLe

namespace MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfHalfLeOfThreeLe

open MetaMathlibExt (centralBinom_add_ne_of_half_le_of_three_le)

example : (6 : ℕ).centralBinom ≠ (3 : ℕ).centralBinom * (7 : ℕ).choose 3 :=
  centralBinom_add_ne_of_half_le_of_three_le 1 3 3 (by decide) (by decide) (by decide)

example : (7 : ℕ).centralBinom ≠ (4 : ℕ).centralBinom * (8 : ℕ).choose 3 :=
  centralBinom_add_ne_of_half_le_of_three_le 2 4 3 (by decide) (by decide) (by decide)

end MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfHalfLeOfThreeLe
