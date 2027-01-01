/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Reduction

/-! The product at a collapsed two-turn vertex retains its order of factors. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer

example {G : Type} [Group G] (w : Bool → G) :
    marked (swap false true) w true ↔ w false * w true ≠ 1 := by
  rw [← marked_combine (swap_apply_left false true) (by decide) (by decide : true ≠ false),
    swap_mul_self]
  exact not_congr (by rw [balanced_fixed (one_apply true)]; rfl)
