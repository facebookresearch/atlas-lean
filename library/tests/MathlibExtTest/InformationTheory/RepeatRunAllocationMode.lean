/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RepeatRunAllocationMode
import Mathlib.Tactic

open InformationTheory

-- Runs with three internal gaps each and three selected boundaries have two optimal
-- splits, not just one rounded real optimum. The most lopsided split is not optimal.
example : let W := fun x : ℕ => Nat.choose 3 x * Nat.choose 3 (3-x)
    (∀ j ≤ 3, W j ≤ W 1) ∧ (∀ j ≤ 3, W j ≤ W 2) ∧ ¬(∀ j ≤ 3, W j ≤ W 0) := by
  intro W
  have h := (repeat_run_allocation_mode 3 3 3 le_rfl le_rfl).2.2
  exact ⟨(h 1 (by decide)).mpr (by decide),(h 2 (by decide)).mpr (by decide),
    fun e => (by decide : ¬(8*0 ≤ 16 ∧ 16 ≤ 8*(0+1))) ((h 0 (by decide)).mp e)⟩
