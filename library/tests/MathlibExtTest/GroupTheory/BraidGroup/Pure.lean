/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BraidGroup.Pure
import MathlibExt.GroupTheory.BraidGroupShared

open MathlibExt.GroupTheory.BraidGroup

-- `Br m` is the braid group on `m + 1` strands.
example : Br 4 = MathlibExt.GroupTheory.BraidGroupShared.BraidGroup 5 := rfl

-- `Pu m` is the pure braid group of the theorem on unique roots.
example : Pu 4 =
    MathlibExt.GroupTheory.PureBraidUniqueRootsKourovka11Problem55Wanted.pureBraidGroup 4 := rfl

-- Braids act on the left: `s_1` moves the strand at position `2` to `1`, then `s_0` moves it to `0`.
example : nu 2 (s 2 0 * s 2 1) 2 = 0 := by
  rw [map_mul, nu_s (by decide), nu_s (by decide)]; decide

-- The full twist of two strands is the square of the generator.
example : zz 1 = s 1 0 * s 1 0 := by simp [zz, tw, tt]

-- Forgetting one of the two strands that cross leaves the trivial braid.
example : del 1 0 (s 2 0) = 1 := by
  rw [del, coc_s (by decide), strandVal_self (by decide), SemidirectProduct.right_inl]

example : del 1 1 (s 2 0) = 1 := by
  rw [del, coc_s (by decide), strandVal_succ, SemidirectProduct.one_right]

-- Forgetting the third strand leaves the crossing.
example : del 1 2 (s 2 0) = s 1 0 := by
  rw [del, coc_s (by decide), strandVal_gt (by decide) (by decide), SemidirectProduct.right_inr]

-- A generator is not pure, but its square is.
example : s 2 1 ∉ Pu 2 ∧ s 2 1 * s 2 1 ∈ Pu 2 := by
  rw [mem_Pu, mem_Pu, map_mul, nu_s (by decide), Equiv.swap_mul_self]
  exact ⟨fun h => absurd (DFunLike.congr_fun h 1) (by decide), rfl⟩
