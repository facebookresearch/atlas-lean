/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.TileMatchingSentence

/-! # Tests for the tile-matching sentence -/

namespace MathlibExtTest.TileMatchingSentence

open FirstOrder Language MathlibExt.ModelTheory.TileMatchingSentence

/-- A tile with every colour `0`. -/
private def t₀ : Fin 4 → ℕ := ![0, 0, 0, 0]

/-- A tile with right colour `1` and the other colours `0`. -/
private def t₁ : Fin 4 → ℕ := ![0, 1, 0, 0]

-- One point that is its own horizontal and vertical neighbour, carrying the single tile `t₀`,
-- satisfies the sentence.
example : @Sentence.Realize _ Unit
    (tileExpansion (S := [t₀]) (fun _ _ => True) (fun _ _ => True) fun _ => Set.univ)
    (tileSentence [t₀]) := by
  rw [realize_tileSentence_iff]
  refine ⟨fun _ => ⟨⟨t₀, List.mem_singleton_self _⟩, trivial, fun t _ =>
    Subtype.ext (List.mem_singleton.mp t.2)⟩, ?_, ?_⟩
  · intro _ _ _ t t' _ _
    rw [List.mem_singleton.mp t.2, List.mem_singleton.mp t'.2]
    rfl
  · intro _ _ _ t t' _ _
    rw [List.mem_singleton.mp t.2, List.mem_singleton.mp t'.2]
    rfl

-- The tile `t₁` does not match itself horizontally: its right colour `1` differs from its left
-- colour `0`.
example : ¬ @Sentence.Realize _ Unit
    (tileExpansion (S := [t₁]) (fun _ _ => True) (fun _ _ => False) fun _ => Set.univ)
    (tileSentence [t₁]) := by
  rw [realize_tileSentence_iff]
  rintro ⟨-, hH, -⟩
  have h := hH () () trivial ⟨t₁, List.mem_singleton_self _⟩ ⟨t₁, List.mem_singleton_self _⟩
    trivial trivial
  simp [t₁] at h

-- With no neighbours, matching holds vacuously, but a point carrying two tiles is rejected.
example : ¬ @Sentence.Realize _ Unit
    (tileExpansion (S := [t₀, t₁]) (fun _ _ => False) (fun _ _ => False) fun _ => Set.univ)
    (tileSentence [t₀, t₁]) := by
  rw [realize_tileSentence_iff]
  rintro ⟨hu, -, -⟩
  obtain ⟨t, -, h⟩ := hu ()
  have h₀₁ : t₀ = t₁ :=
    congrArg Subtype.val ((h ⟨t₀, by simp⟩ trivial).trans (h ⟨t₁, by simp⟩ trivial).symm)
  simpa [t₀, t₁] using congrFun h₀₁ 1

-- With the empty list of tiles, the sentence holds in the empty structure and fails on a
-- one-point structure.
example : @Sentence.Realize _ Empty
    (tileExpansion (S := []) (fun _ _ => True) (fun _ _ => True) fun _ => ∅)
    (tileSentence []) := by
  rw [realize_tileSentence_iff]
  exact ⟨fun a => a.elim, fun a => a.elim, fun a => a.elim⟩

example : ¬ @Sentence.Realize _ Unit
    (tileExpansion (S := []) (fun _ _ => True) (fun _ _ => True) fun _ => Set.univ)
    (tileSentence []) := by
  rw [realize_tileSentence_iff]
  rintro ⟨hu, -, -⟩
  obtain ⟨t, -⟩ := hu ()
  exact List.not_mem_nil t.2

end MathlibExtTest.TileMatchingSentence
