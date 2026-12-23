/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerOfTwoFactorialSums

/-! # Tests for powers of two that are sums of distinct factorials -/

namespace MathlibExtTest.NumberTheory.PowerOfTwoFactorialSums

open MathlibExt.NumberTheory.PowerOfTwoFactorialSums
open MathlibExt.NumberTheory.PowerOfTwoFactorialSumsErdosProblem403Wanted

/-- Erdős Problem 403, with its definition unfolded. -/
example : {p : ℕ × Finset ℕ |
    (∀ a ∈ p.2, 0 < a) ∧ 2 ^ p.1 = ∑ a ∈ p.2, Nat.factorial a}.Finite :=
  finitelyManyPowerOfTwoFactorialSums_holds

/-- The largest solution, `2 ^ 7 = 2! + 3! + 5!`. -/
example : IsPowerOfTwoFactorialSum 7 {2, 3, 5} :=
  (isPowerOfTwoFactorialSum_iff 7 {2, 3, 5}).2 (by simp)

/-- `2 ^ 4` is not a sum of distinct factorials. -/
example : ¬ ∃ s : Finset ℕ, IsPowerOfTwoFactorialSum 4 s := by
  simp [exists_isPowerOfTwoFactorialSum_iff]

end MathlibExtTest.NumberTheory.PowerOfTwoFactorialSums
