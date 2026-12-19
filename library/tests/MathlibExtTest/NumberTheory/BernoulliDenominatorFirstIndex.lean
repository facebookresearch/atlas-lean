/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliDenominatorFirstIndex

open MetaMathlibExt

-- The denominator repeats at index 8: 2, 3, 5 are precisely the contributing primes.
example : (bernoulli 8).den = 30 := by
  rw [bernoulli_den_eq_prime_product (by decide) (by decide : Even 8)]
  decide
