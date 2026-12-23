/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExactOrderReversalsForFourPrimeQuadraticEulerProducts

import Mathlib

open MetaMathlibExt

example : ∃ n : ℕ, (n : ℚ) / 9216 ^ 2 = 567631 / 21233664 :=
  ⟨_, exact_order_reversals_for_four_prime_quadratic_euler_products.2.2.1⟩
