/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialFrobeniusNumber
import Mathlib.Tactic.NormNum.Prime

namespace MathlibExt.NumberTheory.BinomialFrobeniusNumberErdosProblem435Wanted

example : largestNonBinomialCombination := largestNonBinomialCombination_holds

/-- For `n = 6` the formula gives `C(6, 2) * 1 + C(6, 3) * 2 - 6 = 49`. -/
example : binomialFrobeniusFormula 6 = 49 := by
  have h : Nat.primeFactors 6 = {2, 3} := by
    rw [show 6 = 2 * 3 by rfl, Nat.primeFactors_mul two_ne_zero three_ne_zero,
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  have h2 : Nat.factorization 6 2 = 1 := by
    rw [show 6 = 2 * 3 by rfl, Nat.factorization_mul two_ne_zero three_ne_zero]
    simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
  have h3 : Nat.factorization 6 3 = 1 := by
    rw [show 6 = 2 * 3 by rfl, Nat.factorization_mul two_ne_zero three_ne_zero]
    simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
  simp [binomialFrobeniusFormula, h, h2, h3, Nat.choose]

/-- `50 = C(6, 2) + C(6, 3) + C(6, 4)` is a combination. -/
example : IsBinomialCombination 6 50 :=
  ⟨fun i ↦ if i = 2 ∨ i = 3 ∨ i = 4 then 1 else 0, by decide⟩

end MathlibExt.NumberTheory.BinomialFrobeniusNumberErdosProblem435Wanted
