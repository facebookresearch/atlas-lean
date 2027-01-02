/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.PrimePowerEnvelope

/-! # Right derivative of the envelope at the first jump of psi -/

namespace MetaMathlibExt.Robin

example : HasDerivWithinAt primeError (logWeight 2 * ((Real.log 2 - 2) / 4)) (Set.Ici 2) 2 := by
  have h := primeError_deriv (x := 2) (by norm_num)
  rw [Chebyshev.psi, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num,
    show Finset.Ioc 0 2 = ({1, 2} : Finset ℕ) by decide] at h
  norm_num [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] at h
  exact h

end MetaMathlibExt.Robin
