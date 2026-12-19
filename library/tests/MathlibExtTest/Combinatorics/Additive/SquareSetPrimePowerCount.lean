/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareSetPrimePowerCount

/-! # Tests for decomposing and counting nonzero squares modulo prime powers -/

open MetaMathlibExt
open scoped Pointwise

-- Enumerate the eight roots independently of the decomposition theorem.
example : squareSet 8 = ({1, 4} : Set (ZMod 8)) := by
  have hs : ∀ a : Fin 8, (a.val : ZMod 8) ^ 2 = 0 ∨
      (a.val : ZMod 8) ^ 2 = 1 ∨ (a.val : ZMod 8) ^ 2 = 4 := by decide
  ext x
  rw [mem_squareSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, y, rfl⟩
    have hy := hs ⟨y.val, ZMod.val_lt y⟩
    rw [ZMod.natCast_zmod_val] at hy
    exact hy.resolve_left hx
  · rintro (rfl | rfl)
    · exact ⟨by decide, 1, by decide⟩
    · exact ⟨by decide, 2, by decide⟩

-- The coprime residues are 1, 3, 5 and 7, and all four square to 1.
private theorem unitSquares_eight : unitSquareSet 8 = ({1} : Set (ZMod 8)) := by
  have hs : ∀ a : Fin 8, a.val.Coprime 8 → (a.val : ZMod 8) ^ 2 = 1 := by decide
  ext x
  rw [mem_unitSquareSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hcast : (u.val : ZMod 8) = u := ZMod.natCast_zmod_val u
    have hunit : IsUnit (u.val : ZMod 8) := by rwa [hcast]
    simpa only [hcast] using hs ⟨u.val, ZMod.val_lt u⟩ ((ZMod.isUnit_iff_coprime _ _).mp hunit)
  · rintro rfl
    exact ⟨1, isUnit_one, by decide⟩

-- Compute the two layers separately, then check both their union and their disjointness.
private def piecesEight (k : Fin 2) : Set (ZMod 8) :=
  ((2 : ZMod 8) ^ (2 * k.val)) • unitSquareSet 8

example : (⋃ k, piecesEight k) = ({1, 4} : Set (ZMod 8)) ∧
    Set.PairwiseDisjoint Set.univ piecesEight := by
  have h₀ : piecesEight 0 = ({1} : Set (ZMod 8)) := by
    simp [piecesEight, unitSquares_eight]
  have h₁ : piecesEight 1 = ({4} : Set (ZMod 8)) := by
    rw [piecesEight, unitSquares_eight, Set.smul_set_singleton, smul_eq_mul, mul_one]
    congr 1
  have hs : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  constructor
  · ext x
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk⟩
      rcases hs k with rfl | rfl
      · exact Or.inl (by simpa only [h₀, Set.mem_singleton_iff] using hk)
      · exact Or.inr (by simpa only [h₁, Set.mem_singleton_iff] using hk)
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [h₀]⟩
      · exact ⟨1, by simp [h₁]⟩
  · intro i _ j _ hij
    rcases hs i with rfl | rfl <;> rcases hs j with rfl | rfl
    · exact (hij rfl).elim
    · change Disjoint (piecesEight 0) (piecesEight 1)
      rw [h₀, h₁, Set.disjoint_singleton]
      decide
    · change Disjoint (piecesEight 1) (piecesEight 0)
      rw [h₁, h₀, Set.disjoint_singleton]
      decide
    · exact (hij rfl).elim

-- Client: specialize the public theorem to the two-layer example.
example : squareSet 8 = ⋃ k, piecesEight k :=
  (squareSet_primePower_decomposition 2 3 (by decide) (by decide)).1

-- The even endpoint only contributes the unit layer modulo `3 ^ 2`.
example : (squareSet (3 ^ 2)).ncard = (unitSquareSet (3 ^ 2)).ncard := by
  simpa using (ncard_squareSet_primePower 3 2 (by decide) (by decide)).1 (by decide)

-- At odd exponent three the nonunit layer still survives, and reduces to the units' squares mod 2.
example : (squareSet (2 ^ 3)).ncard =
    (unitSquareSet (2 ^ 3)).ncard + (unitSquareSet (2 ^ 1)).ncard := by
  simpa [Finset.sum_range_succ] using
    (ncard_squareSet_primePower 2 3 (by decide) (by decide)).2 (by decide)

-- At exponent one there is just one layer.
example : (squareSet 2).ncard = (unitSquareSet 2).ncard := by
  simpa using (ncard_squareSet_primePower 2 1 (by decide) (by decide)).2 (by decide)
