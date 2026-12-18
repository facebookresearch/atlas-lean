/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KempnerBiquadrates

example : ¬ ∃ x : Fin 15 → ℕ, ∑ i, (x i)^4 = 496 := by
  intro h; exact (by decide : ¬16 ≤ 15) ((Nat.isLeast_kempner_fourth_powers 1).2 h)

#print axioms Nat.isLeast_kempner_fourth_powers
#print axioms Nat.eventual_fourth_power_waring_lower
