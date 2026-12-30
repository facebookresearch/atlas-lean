/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PropermutableSylowTwoNilpotent
import Mathlib.GroupTheory.Perm.Fin

namespace MathlibExt.GroupTheory.PropermutableSubgroupKourovka18Problem91Wanted.Tests

open Equiv Subgroup

-- Groups of odd order and 2-groups are 2-nilpotent.
example (G : Type) [Group G] (h : Odd (Nat.card G)) : IsTwoNilpotent G :=
  ⟨⊤, inferInstance, by rwa [card_top], 0, index_top⟩

example (G : Type) [Group G] {n : ℕ} (h : Nat.card G = 2 ^ n) : IsTwoNilpotent G :=
  ⟨⊥, inferInstance, by simp, n, by rw [index_bot, h]⟩

-- If all subgroups are normal, then the theorem applies with `k = 1`.
example (G : Type) [Group G] [Finite G] (hG : ∀ H : Subgroup G, H.Normal) (P : Sylow 2 G)
    (hP : ∃ x ∈ (P : Subgroup G), ∃ y ∈ (P : Subgroup G), x * y ≠ y * x)
    (hP2 : 2 < Nat.card (P : Subgroup G)) : IsTwoNilpotent G := by
  have h (H : Subgroup G) : IsPropermutable H := by
    have := hG H
    refine ⟨⊥, by simp [normalizer_eq_top], fun X hX ↦ ?_⟩
    rw [le_bot_iff.mp hX]
    simp [Permutes]
  exact propermutableSylowSubgroupsTwoNilpotent_holds G P hP 1 le_rfl hP2 (fun H _ _ ↦ h H)
    fun _ H _ _ _ ↦ h H

/-- A product of two disjoint transpositions; its centralizer is a dihedral group of order eight. -/
private abbrev double : Perm (Fin 4) := swap 0 2 * swap 1 3

private theorem card_centralizer : Nat.card (centralizer {double}) = 8 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦
    mem_centralizer_singleton_iff.trans (commute_iff_eq x double)), Nat.card_eq_fintype_card]
  decide

-- An element of order three has a conjugate outside the subgroup that it generates.
private theorem exists_conj : ∀ x : Perm (Fin 4), x ≠ 1 → x * x * x = 1 →
    ∃ g : Perm (Fin 4), g * x * g⁻¹ ≠ 1 ∧ g * x * g⁻¹ ≠ x ∧ g * x * g⁻¹ ≠ x * x := by
  decide

private theorem card_perm : Nat.card (Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem not_isTwoNilpotent : ¬ IsTwoNilpotent (Perm (Fin 4)) := by
  rintro ⟨N, hN, hodd, k, hk⟩
  have h1 := card_mul_index N
  rw [hk, card_perm] at h1
  have hk5 : k < 5 := Nat.pow_lt_pow_iff_right (a := 2) (by decide) |>.mp
    (lt_of_le_of_lt (Nat.le_of_dvd (by decide) (Dvd.intro_left _ h1)) (by decide))
  have hN3 : Nat.card N = 3 := by
    interval_cases k <;> grind
  have := Fact.mk Nat.prime_three
  obtain ⟨x, hx⟩ : ∃ x : N, x ≠ 1 := by
    by_contra! h
    have : Subsingleton N := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    exact absurd hN3 (by rw [Nat.card_unique]; decide)
  have hx3 : x ^ 3 = 1 := hN3 ▸ pow_card_eq_one'
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_conj x (fun h ↦ hx (Subtype.ext h))
    (by simpa [pow_succ] using congrArg Subtype.val hx3)
  obtain ⟨i, hi⟩ := mem_powers_of_prime_card (g' := ⟨g * x * g⁻¹, hN.conj_mem x x.2 g⟩) hN3 hx
  replace hi : (x : Perm (Fin 4)) ^ i = g * x * g⁻¹ := congrArg Subtype.val hi
  have hx3' : (x : Perm (Fin 4)) ^ 3 = 1 := congrArg Subtype.val hx3
  rw [← hi, ← Nat.div_add_mod i 3, pow_add, pow_mul, hx3', one_pow, one_mul] at hg1 hg2 hg3
  have := Nat.mod_lt i (show 0 < 3 by decide)
  interval_cases i % 3 <;> simp [pow_succ] at hg1 hg2 hg3

-- In the symmetric group on four letters the conclusion of the theorem fails, so some subgroup of
-- order four of the Sylow 2-subgroup is not propermutable.
example : ∃ H : Subgroup (Perm (Fin 4)), H ≤ centralizer {double} ∧ Nat.card H = 4 ∧
    ¬ IsPropermutable H := by
  have := Fact.mk Nat.prime_two
  by_contra! h
  let P : Sylow 2 (Perm (Fin 4)) := (IsPGroup.of_card (n := 3) card_centralizer).toSylow (by
    have h1 := card_mul_index (centralizer {double})
    rw [card_centralizer, card_perm] at h1
    omega)
  refine not_isTwoNilpotent (propermutableSylowSubgroupsTwoNilpotent_holds _ P
    ⟨swap 0 2, ?_, swap 0 1 * swap 2 3, ?_, by decide⟩ 2 one_le_two ?_ (fun H hH hc ↦ h H hH hc)
    fun h2 ↦ absurd h2 (by decide))
  · exact mem_centralizer_singleton_iff.mpr ((commute_iff_eq _ _).mpr (by decide))
  · exact mem_centralizer_singleton_iff.mpr ((commute_iff_eq _ _).mpr (by decide))
  · change 2 ^ 2 < Nat.card (centralizer {double})
    rw [card_centralizer]
    decide

end MathlibExt.GroupTheory.PropermutableSubgroupKourovka18Problem91Wanted.Tests
