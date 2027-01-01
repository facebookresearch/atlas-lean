/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.ShortestBorderCount

open MetaMathlibExt

-- Overlapping occurrences are allowed, but empty and full-length borders are not.
example : IsWordBorder [0, 0] [0, 0, 0] :=
  ⟨by decide, by decide, ⟨[0], rfl⟩, ⟨[0], rfl⟩⟩

example : ¬ IsWordBorder [] [0, 1] := fun h => (lt_irrefl 0) h.pos

example : ¬ IsWordBorder [0, 1] [0, 1] := fun h => (lt_irrefl _) h.proper

-- Even a bordered primitive word has two distinct unbordered rotations.
example : ∃ u v : List ℕ, u ~r [0, 1, 0] ∧ v ~r [0, 1, 0] ∧ u ≠ v ∧
    (∀ b, ¬ IsWordBorder b u) ∧ ∀ b, ¬ IsWordBorder b v := by
  have hp : IsPrimitiveWord [0, 1, 0] := by
    rw [isPrimitiveWord_iff_nodup_cyclicPermutations]
    decide
  obtain ⟨u, v, hu, hv, hne, h⟩ := two_unbordered_rotations hp (by decide)
  exact ⟨u, v, hu.1, hv.1, hne, h⟩

open Classical in
-- Binary words of length four with equal first and last letters.
example : Fintype.card {w : List.Vector (Fin 2) 4 //
    IsLeast {i | ∃ b, IsWordBorder b w.toList ∧ b.length = i} 1} = 8 := by
  have h (b : List.Vector (Fin 2) 1) : ∀ c, ¬ IsWordBorder c b.toList := by
    intro c hc
    have := hc.proper.trans_eq b.toList_length
    exact this.not_ge hc.pos
  rw [card_shortestBorder 2 (by decide) (by decide), ite_eq_left (by decide),
    Fintype.card_congr (Equiv.subtypeUnivEquiv h), card_vector, Fintype.card_fin]
  decide

open Classical in
-- No gap is needed between the two copies.
example : Fintype.card {w : List.Vector (Fin 3) 4 //
    IsLeast {i | ∃ b, IsWordBorder b w.toList ∧ b.length = i} 2} =
    Fintype.card {b : List.Vector (Fin 3) 2 // ∀ c, ¬ IsWordBorder c b.toList} := by
  rw [card_shortestBorder 3 (by decide) (by decide), ite_eq_left (by decide)]
  simp

open Classical in
example : Fintype.card {w : List.Vector (Fin 2) 3 //
    IsLeast {i | ∃ b, IsWordBorder b w.toList ∧ b.length = i} 2} = 0 := by
  rw [card_shortestBorder 2 (by decide) (by decide), ite_eq_right (by decide)]
