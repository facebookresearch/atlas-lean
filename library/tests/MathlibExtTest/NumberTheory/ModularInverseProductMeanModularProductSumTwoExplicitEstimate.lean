/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumTwoExplicitEstimate

/-!
# The modular product sum at a composite modulus
-/

namespace MathlibExtTest.NumberTheory.ModularInverseProductMeanModularProductSumTwoExplicitEstimate

open MetaMathlibExt

example :
    |(modularProductSum 2 12 5 : ℝ) - 144| ≤
      (12 : ℝ) ^ 2 * (∑ d ∈ Nat.divisors 12, Real.sqrt d) *
        ((6 : ℝ) * Real.log (Real.exp 1 * 12)) ^ 2 + 12 := by
  have h := modularProductSum_two_explicit_estimate (n := 12) (m := 5) (by decide) (by decide)
  rw [show Nat.totient 12 = 4 by decide, show (Nat.divisors 12).card = 6 by decide] at h
  convert h using 1 <;> norm_num

end MathlibExtTest.NumberTheory.ModularInverseProductMeanModularProductSumTwoExplicitEstimate
