/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.QuadraticGrowthVirtuallyAbelianKourovka7Problem4

/-!
# Testing the quadratic growth criterion on groups of linear growth
-/

open MathlibExt.GroupTheory.QuadraticGrowthVirtuallyAbelianKourovka7Problem4Wanted

example {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι)
    (C : ℕ) (h : ∀ n, P.growth n ≤ C * (n + 1)) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  apply quadraticGrowthVirtuallyAbelian_holds G ι P
  refine ⟨C, fun n => (h n).trans (Nat.mul_le_mul_left C ?_)⟩
  rw [sq]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
