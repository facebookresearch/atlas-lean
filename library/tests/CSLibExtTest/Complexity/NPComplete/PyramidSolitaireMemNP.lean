/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PyramidSolitaireMemNP

namespace MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire

open MetaMathlibExt.BitstringEncoding

example : pyramidSolitaireDec ∈ Cslib.Complexity.NP := pyramidSolitaire_mem_NP

private abbrev deck : PyramidSolitaireInstance := (1, [[(1, 0)]], [(1, 1), (1, 2), (1, 3)])

-- The King is removed before the three discards. The order of the listed states is immaterial.
private abbrev win : Certificate :=
  (List.range 5, [([], 3), ([(0, 0)], 0), ([], 0), ([], 1), ([], 2)])

example : verify (bitEncode deck, bitEncode win) = true := by
  have hv : Valid deck win.1 := by unfold Valid Covers WellFormed layers win deck; decide
  have he : positions deck = {(0, 0)} := by decide
  have hc : Check deck win := by
    refine ⟨hv, ⟨([(0, 0)], 0), by simp, by simp [state, he]⟩, ?_⟩
    simp only [Closed, move_iff]
    simp [state, stockSize, deck, Exposed, IsKing, card]
  simp [verify, hc]

-- Skipping the last discard leaves a nonterminal state with no successor.
example : ¬ Closed deck [([], 2), ([], 1)] := by
  simp only [Closed, move_iff]
  simp [state, stockSize, deck]

-- A King cannot be removed once the stock is gone.
example : ¬ Move deck (state ([(0, 0)], 3)) (state ([], 3)) := by
  simp [move_iff, stockSize, deck]

-- An even-rank pair can go together. A matching stock card cannot remove the
-- second-layer card until both covering cards are gone.
private abbrev layout : PyramidSolitaireInstance :=
  (2, [[(1, 0), (2, 0)], [(1, 1)]], [(2, 1), (1, 2), (2, 2), (1, 3), (2, 3)])

example : Move layout (state ([(0, 0), (0, 1), (1, 0)], 0)) (state ([(1, 0)], 0)) ∧
    ¬ Move layout (state ([(0, 1), (1, 0)], 0)) (state ([(0, 1)], 1)) := by
  simp [move_iff, layout, stockSize, Exposed, Matches, IsKing, card, stockCard]
  decide

-- Neither a truncated certificate nor a truncated instance can pass the verifier.
example (x : List Bool) : verify (x, [true]) = false ∧ verify ([true], x) = false := by
  have hw : bitDecode (α := Certificate) [true] = none := rfl
  have hi : bitDecode (α := PyramidSolitaireInstance) [true] = none := rfl
  simp [verify, hw, hi]

end MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire
