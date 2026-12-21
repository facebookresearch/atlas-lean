/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasRobinInequalityTwoMulOddAndPrimorial

open MetaMathlibExt Real

example : (ArithmeticFunction.sigma 1 (2 * 621) : ℝ) <
    exp eulerMascheroniConstant * (2 * 621 : ℕ) * log (log (2 * 621 : ℕ)) :=
  robin_inequality_two_mul_odd_and_primorial.1 621 (by decide) (by decide)

example : (ArithmeticFunction.sigma 1 (primorial 7) : ℝ) <
    exp eulerMascheroniConstant * primorial 7 * log (log (primorial 7)) :=
  robin_inequality_two_mul_odd_and_primorial.2 7 (by decide)

example : (ArithmeticFunction.sigma 1 (primorial 11) : ℝ) <
    exp eulerMascheroniConstant * primorial 11 * log (log (primorial 11)) :=
  robin_inequality_two_mul_odd_and_primorial.2 11 (by decide)
