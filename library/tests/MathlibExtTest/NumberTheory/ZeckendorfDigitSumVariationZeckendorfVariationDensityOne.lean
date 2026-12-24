/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityOne

/-! # Tests for the distribution of shift-one Zeckendorf variation -/

namespace MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityOne

open MetaMathlibExt

example : Set.HasDensity
    {n : ℕ | ((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length = 2} 0 := by
  simpa using zeckendorf_variation_density_one 2

example : Set.HasDensity
    {n : ℕ | ((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length = 1}
    (1 / Real.goldenRatio ^ 2) := by
  simpa using zeckendorf_variation_density_one 1

example : Set.HasDensity
    {n : ℕ | ((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length = 0}
    (1 / Real.goldenRatio ^ 2) := by
  simpa [zpow_natCast] using zeckendorf_variation_density_one 0

example : Set.HasDensity
    {n : ℕ | ((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length = -2}
    (1 / Real.goldenRatio ^ 6) := by
  simpa [show (2 - 2 * (-2) : ℤ) = (6 : ℕ) by decide, zpow_natCast] using
    zeckendorf_variation_density_one (-2)

end MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityOne
