/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelfPowerPeriodPrime

-- Modulo five, shifting by twenty works, but shifting by ten does not.
example (n : ℕ) (hn : 0 < n) : ((n + 20 : ℕ) : ZMod 5) ^ (n + 20) = (n : ZMod 5) ^ n :=
  (ZMod.self_pow_period_iff (by decide : Nat.Prime 5) 20).mpr (by decide) n hn

example : ¬∀ n : ℕ, 0 < n → ((n + 10 : ℕ) : ZMod 5) ^ (n + 10) = (n : ZMod 5) ^ n :=
  fun h ↦ (by decide : ¬5 * (5 - 1) ∣ 10) ((ZMod.self_pow_period_iff (by decide) 10).mp h)
