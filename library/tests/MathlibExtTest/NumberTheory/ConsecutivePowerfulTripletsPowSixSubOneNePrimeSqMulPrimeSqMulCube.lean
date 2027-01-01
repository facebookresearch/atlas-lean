/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutivePowerfulTripletsPowSixSubOneNePrimeSqMulPrimeSqMulCube

namespace MathlibExtTest.NumberTheory

namespace ConsecutivePowerfulTripletsPowSixSubOneNePrimeSqMulPrimeSqMulCube

example {a : ℤ} (ha : a ≠ 0) : (19 : ℤ) ^ 6 - 1 ≠ 5 ^ 2 * 7 ^ 2 * a ^ 3 :=
  MetaMathlibExt.pow_six_sub_one_ne_prime_sq_mul_prime_sq_mul_cube
    (p := 5) (q := 7) (by decide) (by decide) 19 a ha

example {a : ℤ} (ha : a ≠ 0) : (-8 : ℤ) ^ 6 - 1 ≠ 3 ^ 2 * 3 ^ 2 * a ^ 3 :=
  MetaMathlibExt.pow_six_sub_one_ne_prime_sq_mul_prime_sq_mul_cube
    (p := 3) (q := 3) (by decide) (by decide) (-8) a ha

end ConsecutivePowerfulTripletsPowSixSubOneNePrimeSqMulPrimeSqMulCube

end MathlibExtTest.NumberTheory
