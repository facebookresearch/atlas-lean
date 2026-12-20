/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DigitBlockBorrow

example : (Nat.digits 10 (99 * 73)).sum = 18 :=
  Nat.sum_digits_mul_pow_sub_one (b := 10) (by decide) 2 73 (by decide) (by decide)

#print axioms Nat.sum_digits_block_add
#print axioms Nat.sum_digits_block_sub
#print axioms Nat.sum_digits_mul_pow_sub_one
