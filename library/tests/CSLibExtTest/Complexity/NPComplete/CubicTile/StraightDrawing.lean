/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.StraightDrawing

open MetaMathlibExt.Complexity.NPComplete.CubicTile
open MetaMathlibExt.Complexity.NPComplete.CubicTile.Drawing

example : turn 26376 26372 = 26375 ∧ turn 26376 26373 = 0 ∧ turn 26376 0 = 3 := by
  decide

example (bits : List Bool) : Arc 1 1 bits true 0 2 ∧ Arc 1 1 bits true 26373 26375 := by
  obtain ⟨hl, hr⟩ := chord_cut (m := 1) (n := 1) bits (by decide)
  exact ⟨⟨_, _, hr, rfl, rfl⟩, ⟨_, _, hl, rfl, rfl⟩⟩

example {bits : List Bool} {j : ℕ} : ¬Arc 1 1 bits false 0 j :=
  fun h => Bool.false_ne_true (h.extreme (by decide) (.inl rfl))

-- Both end positions of an upper chord have positive height.
example {bits : List Bool} {y : ℕ → ℤ} (h : Heights 1 1 bits y) :
    0 < y 0 ∧ 0 < y 2 := by
  have he : Arc 1 1 bits true 0 2 :=
    ⟨_, _, (chord_cut bits (m := 1) (n := 1) (by decide)).2, rfl, rfl⟩
  exact h.sign (by decide) he

-- A one-cell cycle with any subset of its chords is planar.
example (bits : List Bool) (G : SimpleGraph (Fin (order 1 1)))
    (h : ∀ a b, G.Adj a b → Adj 1 1 bits a.val b.val) : G.IsPlanar :=
  planar bits (by decide) G h
