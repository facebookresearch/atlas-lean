/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem427

open MathlibExt.NumberTheory.ErdosProblem427Wanted

-- Starting at the fourth prime, some nonempty run of consecutive primes has sum divisible by 7.
example : ∃ k : ℕ, k ≠ 0 ∧ 7 ∣ ∑ i ∈ Finset.Ico 3 (3 + k), i.nth Nat.Prime :=
  primeSumDivisible_holds 3 7 (by decide)

example : primeSumDivisible := primeSumDivisible_holds
