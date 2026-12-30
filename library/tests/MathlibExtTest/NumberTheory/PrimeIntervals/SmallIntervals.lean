/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeIntervals.SmallIntervals

open MetaMathlibExt.PrimeIntervals

example : ∃ p : ℕ, p.Prime ∧ 4 < p ∧ p < 36 :=
  exists_prime_between_sq_add_four 2 (by decide) (by decide)

example : ∃ p : ℕ, p.Prime ∧ 1023 ^ 2 < p ∧ p < 1027 ^ 2 :=
  exists_prime_between_sq_add_four 1023 (by decide) (by decide)
