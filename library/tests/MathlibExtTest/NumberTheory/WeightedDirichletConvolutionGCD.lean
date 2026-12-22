/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WeightedDirichletConvolutionGCD

/-!
# Tests for the gcd expansion of a Dirichlet convolution
-/

namespace MathlibExtTest.NumberTheory.WeightedDirichletConvolutionGCD

open ArithmeticFunction MetaMathlibExt
open scoped ArithmeticFunction.Moebius

example (v : ArithmeticFunction ℂ) : divisorPart v 3 2 = 0 := by
  simp [divisorPart, show ¬ (2 : ℕ) ∣ 3 by decide]

-- A zero factor need not give an empty sum.
example {u v : ArithmeticFunction ℂ} (hu : u.IsCompletelyMultiplicative)
    (hv : v.IsCompletelyMultiplicative) (s : ℕ) :
    ∑ m ∈ s.divisors, (μ m : ℂ) * u m * v m * (u * v) (0 / m) * (u * v) (s / m) = 0 := by
  simpa only [Nat.gcd_zero_left, zero_mul, ArithmeticFunction.map_zero] using
    (dirichletConvolution_mul_eq_sum_gcd hu hv 0 s).symm

-- The common prime contributes a negative correction to the product.
example {u v : ArithmeticFunction ℂ} (hu : u.IsCompletelyMultiplicative)
    (hv : v.IsCompletelyMultiplicative) :
    (u * v) 4 = u 1 * v 1 * (u * v) 2 * (u * v) 2 +
      -1 * u 2 * v 2 * (u * v) 1 * (u * v) 1 := by
  simpa [Nat.prime_two.divisors, moebius_apply_prime Nat.prime_two] using
    dirichletConvolution_mul_eq_sum_gcd hu hv 2 2

end MathlibExtTest.NumberTheory.WeightedDirichletConvolutionGCD
