/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindDivisorQuotientAliases
import Mathlib.Tactic

/-! # Blind division of polynomial messages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan uses evaluations of polynomial messages. The two quotient readouts and the divisor ambiguity are derived here. -/

namespace BlindDivisorQuotientAliasesTest
open MathlibExt.InformationTheory.BlindDivisorQuotientAliases

example : reports (Polynomial.X^3 : Polynomial ℚ) Polynomial.X =
    (Polynomial.X^2,Polynomial.X) := by
  let x : Polynomial ℚ := Polynomial.X
  have h (n : ℕ) : x^(n+1) /ₘ x=x^n := by
    have k := Polynomial.div_modByMonic_unique (f := x^(n+1)) (x^n) 0
      (show x.Monic from Polynomial.monic_X) ⟨by rw [pow_succ]; ring,by simp [x]⟩
    exact k.1
  change (x^3 /ₘ x,x^3 /ₘ x /ₘ x)=(x^2,x)
  rw [h 2,h 1,pow_one]

end BlindDivisorQuotientAliasesTest
