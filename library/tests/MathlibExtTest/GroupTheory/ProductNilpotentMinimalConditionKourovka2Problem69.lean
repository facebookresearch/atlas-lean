/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProductNilpotentMinimalConditionKourovka2Problem69
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the divisible part of a subgroup

The divisible part contains every divisible subgroup. It is the whole group for the rational numbers
under addition, and it is trivial in a finite group. In the symmetric group on three letters, the
hypotheses of the main theorem hold for two factors that do not commute, so the conclusion does not
extend from the divisible parts to the factors.
-/

namespace MathlibExtTest.GroupTheory.ProductNilpotentMinimalConditionKourovka2Problem69

open MathlibExt.GroupTheory.ProductNilpotentMinimalConditionKourovka2Problem69Wanted

private theorem le_divisiblePart {G : Type} [Group G] {A S : Subgroup G} (hS : S ≤ A)
    (h : ∀ s ∈ S, ∀ n : ℕ, 0 < n → ∃ t ∈ S, t ^ n = s) : S ≤ divisiblePart A :=
  le_iSup_of_le S (le_iSup_of_le hS (le_iSup_of_le h le_rfl))

example : divisiblePart (⊤ : Subgroup (Multiplicative ℚ)) = ⊤ :=
  top_le_iff.1 <| le_divisiblePart le_rfl fun s _ n hn =>
    ⟨.ofAdd (s.toAdd / n), trivial, by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), ofAdd_toAdd]⟩

example (G : Type) [Group G] [Finite G] (A : Subgroup G) : divisiblePart A = ⊥ := by
  refine le_bot_iff.1 (iSup_le fun S => iSup_le fun _ => iSup_le fun h s hs => ?_)
  obtain ⟨t, -, rfl⟩ := h s hs (Nat.card G) Nat.card_pos
  exact Subgroup.mem_bot.2 pow_card_eq_one'

-- The main theorem for given divisible subgroups of the two factors.
example (G : Type) [Group G] (A B S T : Subgroup G) (hA : Group.IsNilpotent A)
    (hB : Group.IsNilpotent B) (hA' : WellFoundedLT (Subgroup A)) (hB' : WellFoundedLT (Subgroup B))
    (hG : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) (hSA : S ≤ A) (hTB : T ≤ B)
    (hS : ∀ s ∈ S, ∀ n : ℕ, 0 < n → ∃ t ∈ S, t ^ n = s)
    (hT : ∀ s ∈ T, ∀ n : ℕ, 0 < n → ∃ t ∈ T, t ^ n = s) (s t : G) (hs : s ∈ S) (ht : t ∈ T) :
    s * t = t * s :=
  productNilpotentMinimalConditionDivisiblePartsCommute_holds G A B hA hB hA' hB' hG
    s (le_divisiblePart hSA hS hs) t (le_divisiblePart hTB hT ht)

private abbrev S3 := Equiv.Perm (Fin 3)

private abbrev rotations : Subgroup S3 := Subgroup.zpowers (finRotate 3)

private abbrev swaps : Subgroup S3 := Subgroup.zpowers (Equiv.swap 0 1)

-- The hypotheses of the main theorem hold for these two factors of the symmetric group.
example : Group.IsNilpotent rotations ∧ Group.IsNilpotent swaps ∧
    WellFoundedLT (Subgroup rotations) ∧ WellFoundedLT (Subgroup swaps) ∧
    ∀ g : S3, ∃ a ∈ rotations, ∃ b ∈ swaps, g = a * b := by
  have h : ∀ g : S3, ∃ (i : Fin 3) (j : Fin 2),
      g = finRotate 3 ^ (i : ℕ) * Equiv.swap 0 1 ^ (j : ℕ) := by decide
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun g => ?_⟩
  obtain ⟨i, j, hg⟩ := h g
  exact ⟨_, Subgroup.npow_mem_zpowers _ _, _, Subgroup.npow_mem_zpowers _ _, hg⟩

-- The two factors do not commute.
example : ∃ a ∈ rotations, ∃ b ∈ swaps, a * b ≠ b * a :=
  ⟨finRotate 3, Subgroup.mem_zpowers _, Equiv.swap 0 1, Subgroup.mem_zpowers _, by decide⟩

end MathlibExtTest.GroupTheory.ProductNilpotentMinimalConditionKourovka2Problem69
