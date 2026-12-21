/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SymmetricSemigroupChomp
import Mathlib.Tactic

open MathlibExt.GameTheory.SemigroupChomp MetaMathlibExt.SpragueGrundy

namespace MathlibExtTest.GameTheory.SymmetricSemigroupChomp

private def strip : AddSubmonoid ℕ where
  carrier := {n | n % 2 = 0 ∨ 10 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    change x % 2 = 0 ∨ 10 ≤ x at hx
    change y % 2 = 0 ∨ 10 ≤ y at hy
    change (x+y) % 2 = 0 ∨ 10 ≤ x+y
    omega

private theorem numerical : strip.IsNumericalSemigroup :=
  AddSubmonoid.isNumericalSemigroup_iff.mpr ⟨10, fun _ h => Or.inr h⟩

private theorem frob : FrobeniusNumber 9 (strip : Set ℕ) := by
  rw [frobeniusNumber_iff, AddSubmonoid.closure_eq]
  exact ⟨by change ¬ (9 % 2 = 0 ∨ 10 ≤ 9); decide, fun _ h => Or.inr h⟩

private theorem symmetric (u : ℕ) (hu : u ∉ strip) : 9-u ∈ strip := by
  change ¬ (u % 2 = 0 ∨ 10 ≤ u) at hu
  exact Or.inl (by omega)

private theorem mem_open (a x : ℕ) : x ∈ afterOpening numerical a ↔
    (x % 2 = 0 ∨ 10 ≤ x) ∧ (x < a ∨ ¬ ((x-a) % 2 = 0 ∨ 10 ≤ x-a)) := by
  rw [← Finset.mem_coe, afterOpening_eq_apery]; rfl

-- A diamond, not a chain in numerical order: 2 and 11 are incomparable below 13.
example : afterOpening numerical 4 = {0, 2, 11, 13} := by
  ext x; rw [mem_open]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

example : ¬ Below strip 2 11 := by
  rintro ⟨d, hd, he⟩
  change d % 2 = 0 ∨ 10 ≤ d at hd
  omega

example : ∃ x ∈ afterOpening numerical 4, x ≠ 0 ∧
    IsP (game strip (bite strip (afterOpening numerical 4) x))
      (bite strip (afterOpening numerical 4) x) :=
  second_player_wins numerical frob symmetric 4 (Or.inl rfl) (by decide)

-- A different opening leaves an even chain. A reply at 2, below the greatest site 20,
-- leaves only poison. Taking the greatest is not being prescribed as the reply.
example : 2 ∈ afterOpening numerical 11 ∧ bite strip (afterOpening numerical 11) 2 = {0} := by
  refine ⟨(mem_open _ _).2 (by decide), ?_⟩
  ext x
  classical
  simp only [bite, Finset.mem_filter, mem_open, Finset.mem_singleton]
  constructor
  · rintro ⟨ho, hn⟩
    by_contra hx
    apply hn
    refine ⟨x-2, Or.inl (by omega), by omega⟩
  · rintro rfl
    exact ⟨by decide, fun ⟨_, _, h⟩ => by omega⟩

-- No Frobenius gap in the full monoid: the singleton remainder is losing.
private theorem numericalTop : (⊤ : AddSubmonoid ℕ).IsNumericalSemigroup :=
  AddSubmonoid.isNumericalSemigroup_iff.mpr ⟨0, fun n _ => AddSubmonoid.mem_top n⟩

example : numericalTop.frobenius = -1 ∧
    IsP (game ⊤ (afterOpening numericalTop 1)) (afterOpening numericalTop 1) :=
  ⟨numericalTop.frobenius_eq_neg_one_iff.mpr rfl, (full_opening_one numericalTop).2⟩

#print axioms MathlibExt.GameTheory.SemigroupChomp.second_player_wins

end MathlibExtTest.GameTheory.SymmetricSemigroupChomp
