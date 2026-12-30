/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.FrickeFactors

/-!
# Fricke factors at the square level and at the prime level
-/

open UpperHalfPlane ModularForm MathlibExt.PartitionCongruences

example (z : ℍ) :
    11 * Eta.quotient 121 (frickeArg 121 z) * Eta.quotient 121 z = 1 := by
  simpa using Eta.square_fricke (p := 11) (by decide) z

example (z : ℍ) :
    eisensteinTwoGamma0 11 (frickeArg 11 z) / Eta.product (frickeArg 11 z) =
      eisensteinTwoGamma0 11 z / Eta.product z := by
  rw [eisenstein_fricke, Eta.product_fricke]
  push_cast
  exact mul_div_mul_left _ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 z.ne_zero))
