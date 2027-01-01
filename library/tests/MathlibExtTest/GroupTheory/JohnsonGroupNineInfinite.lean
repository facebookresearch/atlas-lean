/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.QuotientGroup
import MathlibExt.GroupTheory.JohnsonGroupNineInfinite

/-!
# Tests for Johnson's groups `⟨a, b | aⁿ = 1, ab = b³a³⟩`

We unfold the statement for `n = 9` to the presentation, check that the generators satisfy the two
relations for every `n`, and check that the group for `n = 1` is finite, so that the infinitude for
`n = 9` depends on the exponent.
-/

namespace MathlibExtTest.GroupTheory.JohnsonGroupNineInfinite

open MathlibExt.GroupTheory.JohnsonPresentationsInfiniteKourovka8Problem10Wanted

-- The theorem with its definitions unfolded.
example : Infinite (PresentedGroup ({FreeGroup.of 0 ^ 9,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 ^ 3 * FreeGroup.of 0 ^ 3)⁻¹} :
      Set (FreeGroup (Fin 2)))) :=
  johnsonGroupNineInfinite_holds

/-- The relation `aⁿ = 1`. -/
private theorem of_zero_pow (n : ℕ) : (PresentedGroup.of 0 : johnsonGroup n) ^ n = 1 :=
  (map_pow (PresentedGroup.mk _) _ _).symm.trans (PresentedGroup.one_of_mem (.inl rfl))

/-- The relation `ab = b³a³`. -/
private theorem of_zero_mul_of_one (n : ℕ) :
    (PresentedGroup.of 0 * PresentedGroup.of 1 : johnsonGroup n) =
      PresentedGroup.of 1 ^ 3 * PresentedGroup.of 0 ^ 3 := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := ({FreeGroup.of 0 ^ n,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 ^ 3 * FreeGroup.of 0 ^ 3)⁻¹} :
      Set (FreeGroup (Fin 2)))) (.inr rfl)
  rw [map_mul, map_mul, map_pow, map_pow] at h
  exact h

-- For `n = 1` the relations give `a = 1` and `b² = 1`, so the group is finite.
example : Finite (johnsonGroup 1) := by
  have ha : (PresentedGroup.of 0 : johnsonGroup 1) = 1 := by simpa using of_zero_pow 1
  have hb : (PresentedGroup.of 1 : johnsonGroup 1) ^ 2 = 1 := by
    have h := of_zero_mul_of_one 1
    rw [ha, one_mul, one_pow, mul_one] at h
    exact mul_left_cancel ((pow_succ' _ 2).symm.trans (h.symm.trans (mul_one _).symm))
  have hfin : Finite (Subgroup.zpowers (PresentedGroup.of 1 : johnsonGroup 1)) :=
    finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hb⟩)
  have htop : ∀ g : johnsonGroup 1, g ∈ Subgroup.zpowers (PresentedGroup.of 1) := by
    refine PresentedGroup.generated_by _ _ fun j => ?_
    match j with
    | 0 => exact ha ▸ one_mem _
    | 1 => exact Subgroup.mem_zpowers _
  exact Finite.of_surjective Subtype.val fun g => ⟨⟨g, htop g⟩, rfl⟩

end MathlibExtTest.GroupTheory.JohnsonGroupNineInfinite
