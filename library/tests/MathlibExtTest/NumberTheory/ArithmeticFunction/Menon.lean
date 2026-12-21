/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.Menon

example : (∑ a : (ZMod 1)ˣ, Int.gcd (((a : ZMod 1).val : ℤ) - 1) 1) = 1 := by
  simp

#print axioms Nat.sum_gcd_sub_units
