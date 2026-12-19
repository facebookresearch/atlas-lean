/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.InverseTotientExamples

example : ∃ x : ℕ, x.totient = 120 := Nat.exists_totient_eq_factorial 5
example (x : ℕ) : x.totient ≠ 98 := Nat.totient_ne_two_mul_seven_pow x 2 (by decide)
