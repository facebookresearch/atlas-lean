/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.FourthAverage

open Finset DirichletCharacter

-- A prime level gives a single prime factor and exactly two positive divisors.
example (p B : ℕ) (hp : p.Prime) [NeZero p] (χ : DirichletCharacter ℂ p)
    (hχ : χ.IsPrimitive) :
    ∑ x : ZMod p, ‖∑ i ∈ range B, χ (x + i)‖ ^ 4 ≤
      60 * p * (B : ℝ) ^ 2 + 1536 * Real.sqrt p * (B : ℝ) ^ 4 := by
  apply (hχ.fourth_moment_le B).trans
  rw [hp.primeFactors, card_singleton, hp.divisors, card_pair hp.ne_one.symm]
  push_cast
  exact le_of_eq (by ring)
