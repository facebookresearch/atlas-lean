/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FiniteAbelian.RankTwoPrimePowerMaximalOrder

namespace MathlibExt.GroupTheory.FiniteAbelian.Tests

-- For `ℓ = 2` and `r = 1`, the count is `2 · 1 + 1 · 1 = 3`: the three nonzero elements of
-- `(ℤ/2ℤ)²`.
example : Nat.card {x : ZMod (2 ^ 1) × ZMod (2 ^ 1) // addOrderOf x = 2 ^ 1} = 3 :=
  (card_prod_addOrderOf_eq_prime_pow Nat.prime_two le_rfl).trans (by decide)

-- For `ℓ = 3` and `r = 2`, the count is `9 · 6 + 3 · 6 = 72`.
example : Nat.card {x : ZMod (3 ^ 2) × ZMod (3 ^ 2) // addOrderOf x = 3 ^ 2} = 72 :=
  (card_prod_addOrderOf_eq_prime_pow Nat.prime_three (by decide)).trans (by decide)

end MathlibExt.GroupTheory.FiniteAbelian.Tests
