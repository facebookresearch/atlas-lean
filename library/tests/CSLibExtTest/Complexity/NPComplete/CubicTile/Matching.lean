/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Matching

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- The same lower seam can be read backwards from the next even row.
example : Match (m := 3) (n := 1) [] false (2, 0) 1410 (1, 0) 1407 :=
  .inr (.inr (.down (i := 0) ⟨rfl, rfl⟩ rfl (by decide)))

example (bits : List Bool) :
    Match (m := 1) (n := 1) bits true (0, 0) 1409 (0, 0) 1412 := by
  refine .inl ⟨rfl, ?_⟩
  exact Or.inr (Or.inl ⟨rfl, rfl⟩)

-- An arbitrary occupied slot always has a partner on the same page.
example {m n : ℕ} {x : Coord m n} {a : ℕ} {bits : List Bool}
    (h : a ∈ occupied (mode bits x)) :
    ∃ p y b, Match bits p x a y b ∧ b ∈ occupied (mode bits y) := by
  obtain ⟨p, hp⟩ := mem_occupied.mp h
  obtain ⟨y, b, he⟩ := (used_iff ..).mp hp
  exact ⟨p, y, b, he, mem_occupied.mpr ⟨p, he.symm.used⟩⟩

-- The two physical tail sites at a lower seam cannot both be selected in
-- reverse order. Here the middle row is the upper endpoint of the seam.
example (bits : List Bool) (r : Coord 3 1 → Finset ℕ) (h : AvoidsMatch bits r)
    (h₁ : 469 ∈ r (1, 0)) : 470 ∉ r (2, 0) := by
  intro h₂
  have he : Match bits false (m := 3) (n := 1) (1, 0) 1407 (2, 0) 1410 :=
    .inr (.inl (.down (i := 0) ⟨rfl, rfl⟩ rfl (by decide)))
  exact h _ _ _ _ _ he ⟨469, h₁, by decide +kernel⟩ ⟨470, h₂, by decide +kernel⟩

example : ∃ r : Coord 1 1 → Finset ℕ, (∀ x, r x ⊆ Finset.range 471) ∧
    AvoidsMatch [true, false] r ∧ 1 * 1 * 230 ≤ ∑ x, (r x).card := by
  rw [match_iff 1 1 (by decide), gridSat_iff]
  refine ⟨fun _ => true, fun i hi => ⟨0, by decide, ?_⟩⟩
  have : i = 0 := by omega
  subst i
  rfl
