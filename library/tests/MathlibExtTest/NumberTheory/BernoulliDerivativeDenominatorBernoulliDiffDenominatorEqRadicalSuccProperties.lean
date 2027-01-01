/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorBernoulliDiffDenominatorEqRadicalSuccProperties

/-!
# Tests for the radical of the successor

The indices 5 and 8 exercise the two parity cases. We also exclude the predecessor of a
prime and deduce that every sufficiently large index fails the equality.
-/

open MetaMathlibExt UniqueFactorizationMonoid

namespace MathlibExtTest.NumberTheory
namespace BernoulliDerivativeDenominatorBernoulliDiffDenominatorEqRadicalSuccProperties

example : bernoulliDiffDenominatorCoprimePart 6 = 1 := by
  have h : bernoulliDiffDenominator 5 = radical (5 + 1 : ℕ) := by
    rw [Nat.radical_eq_prod_primeFactors]
    decide +kernel
  exact (bernoulliDiffDenominator_eq_radical_succ_properties.1 5 (by decide) h).2.1 (by decide)

example : ∃ e : ℕ, 1 ≤ e ∧ 8 = 2 ^ e := by
  have h : bernoulliDiffDenominator 8 = radical (8 + 1 : ℕ) := by
    rw [Nat.radical_eq_prod_primeFactors]
    decide +kernel
  exact (bernoulliDiffDenominator_eq_radical_succ_properties.1 8 (by decide) h).2.2 (by decide)

example : bernoulliDiffDenominator 12 ≠ radical (13 : ℕ) := by
  intro h
  exact (bernoulliDiffDenominator_eq_radical_succ_properties.1 12 (by decide) h).1 (by decide)

example : ∃ N : ℕ, ∀ n > N, bernoulliDiffDenominator n ≠ radical (n + 1) := by
  obtain ⟨N, hN⟩ := bernoulliDiffDenominator_eq_radical_succ_properties.2.bddAbove
  exact ⟨N, fun n hn h => hn.not_ge (hN (a := n) ⟨by omega, h⟩)⟩

end BernoulliDerivativeDenominatorBernoulliDiffDenominatorEqRadicalSuccProperties
end MathlibExtTest.NumberTheory
