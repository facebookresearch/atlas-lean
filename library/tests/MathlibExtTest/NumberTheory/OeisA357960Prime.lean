/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA357960Prime

/-!
# Concrete tests for the OEIS A357960 prime supercongruence

Exercises `apery_power_product_prime_congruence_holds` at primes `p = 3, 5, 7`.
-/

open MathlibExt.NumberTheory.OeisA357960Wanted

example : aperyPowerProduct 1 = 729 := by decide

example : aperyPowerProduct 3 ≡ 729 [MOD 3 ^ 5] :=
  apery_power_product_prime_congruence_holds 3 (by decide) (by decide)

example : aperyPowerProduct 5 ≡ 729 [MOD 5 ^ 5] :=
  apery_power_product_prime_congruence_holds 5 (by decide) (by decide)

example : aperyPowerProduct 7 ≡ 729 [MOD 7 ^ 5] :=
  apery_power_product_prime_congruence_holds 7 (by decide) (by decide)

open MathlibExt.NumberTheory.AperySumsWanted

example : aperyZetaThree 6 % 16807 = 15093 ∧ aperyZetaTwo 7 % 16807 = 12694 := by decide
