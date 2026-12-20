/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCyclesOfTheThreeRootRecurrence
meta import MathlibExt.NumberTheory.PrimeCyclesOfTheThreeRootRecurrence

#print axioms MetaMathlibExt.periods_and_zero_terms_of_a_three_root_recurrence_at_small_primes

section
open MetaMathlibExt.FriendlyPrimeCycles

#guard step ((1 : ℤ), 1, 1) = (1, 1, -15)
-- `c₄ = 4 + 11 - 30 = -15`, and the closed form at `n = 3` gives `30 * c₄`.
#guard term 3 = -15
#guard 30 * term 3 = 32 * 2 ^ 3 + 3 * (-3) ^ 3 - 5 * 5 ^ 3
-- Modulo 7 (`primeAt 3`), the triple after one step is `(1, 1, 6)`.
#guard primeAt 3 = 7 ∧ orbit 3 1 = (1, 1, 6)
end
