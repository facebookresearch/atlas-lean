/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FleckCongruence

open Finset

-- The p = 2 case already gives a growing power: the even-indexed terms have positive sign.
example (n : ℕ) (hn : 1 < n) : (2 : ℤ) ^ (n-1) ∣
    ∑ k ∈ (range (n+1)).filter (fun k => k ≡ 0 [MOD 2]), (-1 : ℤ)^k * n.choose k := by
  simpa using Nat.fleck_dvd_sum_choose Nat.prime_two (j := 0) (by decide) hn

#print axioms Nat.fleck_dvd_sum_choose
