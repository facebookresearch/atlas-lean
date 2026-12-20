/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.LiouvilleBinaryCorrelation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open ArithmeticFunction Finset
open MathlibExt.NumberTheory.LiouvilleBinaryCorrelationAIMAnalyticNumberTheoryProblem34Wanted

example : |∑ n ∈ Ioo 0 11, liouville n * liouville (11 - n)| < 10 :=
  liouvilleBinaryCorrelationCancels_holds 11 (by decide)

-- The strict bound fails just below the threshold: all nine terms are positive.
example : (∑ n ∈ Ioo 0 10, liouville n * liouville (10 - n)) = 9 := by
  have primeVal (q : ℕ) (hq : q.Prime) : liouville q = -1 := by
    rw [liouville_apply hq.ne_zero, cardFactors_apply_prime hq, pow_one]
  have h₂ := primeVal 2 Nat.prime_two
  have h₃ := primeVal 3 Nat.prime_three
  have h₄ : liouville 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, liouville_apply_mul, h₂]; norm_num
  have h₆ : liouville 6 = 1 := by
    rw [show 6 = 2 * 3 by decide, liouville_apply_mul, h₂, h₃]; norm_num
  have h₈ : liouville 8 = -1 := by
    rw [show 8 = 2 * 4 by decide, liouville_apply_mul, h₂, h₄, mul_one]
  have h₉ : liouville 9 = 1 := by
    rw [show 9 = 3 * 3 by decide, liouville_apply_mul, h₃]; norm_num
  trans ∑ _ ∈ Ioo 0 10, (1 : ℤ)
  · apply sum_congr rfl
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hn
    interval_cases n <;> norm_num [liouville_apply_one, h₂, h₃, h₄, primeVal 5 (by decide),
      h₆, primeVal 7 (by decide), h₈, h₉]
  · norm_num [Nat.card_Ioo]
