/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import MathlibExt.Combinatorics.Additive.ConsecutiveWeightedZeroSumModuleProd
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum

open MetaMathlibExt

-- With the single weight 1, the bound is sharp for cyclic groups of orders 2 and 3.
example : 2 * 3 ≤ (6 : ℕ) := by
  simpa only [Fintype.card_prod, ZMod.card] using
    consecutive_prod_ge ({1} : Set ℤ) (consecutive_constant_eq_card (ZMod 2))
      (consecutive_constant_eq_card (ZMod 3)) (consecutive_constant_eq_card (ZMod 2 × ZMod 3))

-- Weight 0 gives constant 1 even for infinite modules.
example : 1 * 1 ≤ (1 : ℕ) := by
  refine consecutive_prod_ge (M := ℤ) (N := ℤ) ({0} : Set ℤ) ?_ ?_ ?_
  all_goals
    exact ⟨⟨by decide, fun _ => ⟨0, 0, le_rfl, fun _ => 0, fun _ _ => rfl, by simp⟩⟩,
      fun _ hk => hk.1⟩
