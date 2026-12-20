/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.GeneralizedRamanujanPrimes

-- For c = 1/2 the generalized predicate specializes to the original Ramanujan-prime interval.
example (n : ℕ) (hn : 0 < n) : ∃ R : ℕ,
    MetaMathlibExt.IsVPRamanujanNumber {p : ℕ | p.Prime} 2 n R ∧ R.Prime ∧
      Nat.primeCounting R - Nat.primeCounting ⌊(1 / 2 : ℝ) * R⌋₊ = n := by
  simpa using MetaMathlibExt.exists_isVPRamanujanNumber_prime_eq (1 / 2)
    (by norm_num) (by norm_num) n hn
