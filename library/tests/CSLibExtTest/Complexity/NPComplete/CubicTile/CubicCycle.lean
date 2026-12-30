/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.CubicCycle

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- The final cut in a single block has two upper chords and a cycle edge.
example (bits : List Bool) :
    Chord 1 1 bits true 26370 26372 ∧ Chord 1 1 bits true 26373 26375 ∧
      Adj 1 1 bits 26372 26373 := by
  obtain ⟨hl, hr⟩ := chord_cut (m := 1) (n := 1) bits (by decide)
  exact ⟨hl, hr, .inl (.inl rfl)⟩

-- The edge closing the cycle cannot also be a chord.
example (bits : List Bool) (p : Bool) : ¬Chord 1 1 bits p 26375 0 :=
  fun h => h.not_consecutive (.inr (.inr (.inr ⟨rfl, rfl⟩)))

example {m n : ℕ} {bits : List Bool} {a : ℕ} (ha : a < order m n) :
    ∃ b, b < order m n ∧ Adj m n bits a b ∧ ¬Consecutive (order m n) a b := by
  obtain ⟨p, b, he⟩ := chord_exists bits ha
  exact ⟨b, he.bounds.2.1, .inr ⟨p, he⟩, he.not_consecutive⟩
