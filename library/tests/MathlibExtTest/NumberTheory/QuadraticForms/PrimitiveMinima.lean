/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.PrimitiveMinima
import Mathlib.Algebra.Order.Ring.Abs

open BinaryQuadraticForm

example : {t : ℤ | t ≤ 5 ∧ ∃ x y : ℤ, Int.gcd x y = 1 ∧
    2 * x ^ 2 + x * y + 4 * y ^ 2 = t} = {2, 4, 5} := by
  convert (show _ from (IsGaussReduced.primitive_values_le (a := 2) (b := 1) (c := 4) (by
    norm_num [IsGaussReduced, discrim]))) using 1 <;> norm_num

example : {t : ℤ | t ≤ 1 ∧ ∃ x y : ℤ, Int.gcd x y = 1 ∧
    x ^ 2 + x * y + y ^ 2 = t} = {1} := by
  convert (show _ from (IsGaussReduced.primitive_values_le (a := 1) (b := 1) (c := 1) (by
    norm_num [IsGaussReduced, discrim]))) using 1 <;> norm_num
