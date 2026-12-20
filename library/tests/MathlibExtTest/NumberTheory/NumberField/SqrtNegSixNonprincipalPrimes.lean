/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.SqrtNegSixNonprincipalPrimes

open NumberField Module Ideal
open scoped nonZeroDivisors

-- A nonprincipal prime above 2 rules out a principal ideal ring.
example {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2) {θ : K} (hs : θ ^ 2 = -6) :
    ¬ IsPrincipalIdealRing (𝓞 K) := by
  obtain ⟨P, _, _, _, hnp⟩ := nonprincipal_primes_sqrt_negSix hK (θ := θ) hs 2 (.inl rfl)
  intro h
  exact hnp (IsPrincipalIdealRing.principal P)

#print axioms NumberField.nonprincipal_primes_sqrt_negSix
