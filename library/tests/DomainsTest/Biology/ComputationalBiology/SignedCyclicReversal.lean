/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SignedCyclicReversal

/-!
# Tests for signed cyclic reversal distance
-/

open WantedExt.Biology.ComputationalBiology.SignedCyclicReversal
open SignedOrder

-- The interval [4, 1] straddles the cut in the displayed identity word.
example : (identity 4).ReversalStep
    ⟨Equiv.swap 0 3, fun e => decide (e = 0 ∨ e = 3)⟩ := by
  exact ⟨3, 0, 1, 1, by decide⟩

-- A rotation of the flipped identity needs no reversal.
private def flipped : SignedOrder 3 := ⟨Equiv.swap 0 1, fun _ => true⟩

example : flipped.reversalDistance = 0 := by
  refine le_antisymm ?_ zero_le
  apply sInf_le
  refine ⟨0, rfl, fun _ => flipped, ⟨0, Or.inl (by decide)⟩, ⟨1, Or.inr (by decide)⟩, ?_⟩
  intro i
  exact i.elim0

-- With one of two bands twisted, walking the boundary visits all eight endpoints.
private def twisted : SignedOrder 2 := ⟨1, fun e => decide (e = 0)⟩

private def walk : ℕ → BoundaryEnd 2
  | 0 => (false, 0, true)
  | k + 1 => if k % 2 = 0 then twisted.acrossBand (walk k) else twisted.aroundVertex (walk k)

private lemma one_face : twisted.faceCount = 1 := by
  let cls (v : BoundaryEnd 2) : twisted.Face := Quot.mk _ v
  have reach (k : ℕ) : cls (walk 0) = cls (walk k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      apply ih.trans
      apply Quot.sound
      by_cases h : k % 2 = 0
      · exact Or.inl (ite_eq_left h)
      · exact Or.inr (ite_eq_right h)
  have covers : ∀ v : BoundaryEnd 2, ∃ i : Fin 8, walk i = v := by decide
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨cls (walk 0), fun v => Quot.inductionOn v fun x => ?_⟩
  obtain ⟨i, rfl⟩ := covers x
  exact (reach i).symm

-- Here the lower bound is positive and sharp: flipping just the first sign sorts the word.
example : twisted.eulerGenus = 1 ∧ twisted.reversalDistance = 1 := by
  have hg : twisted.eulerGenus = 1 := by rw [eulerGenus, one_face]
  refine ⟨hg, le_antisymm ?_ ?_⟩
  · apply sInf_le
    let path (i : Fin 2) := if i = 0 then twisted else identity 2
    refine ⟨1, rfl, path, ⟨0, Or.inl (by decide)⟩, ⟨0, Or.inl (by decide)⟩, ?_⟩
    intro i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨0, 0, 0, 0, by decide⟩
  · simpa only [hg, Nat.cast_one] using eulerGenus_le_reversalDistance twisted
