/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleMemNP

/-!
# 1 × n EDGE-MATCHING PUZZLE NP membership tests

Three tiles `(1, 5, 2, 3)`, `(4, 6, 5, 7)` and `(8, 4, 10, 4)`, written as (top, right, bottom,
left), fill the `1 × 3` strip in this order when the middle tile is turned a quarter turn, but not
when no tile is turned. The tests run the check of a certificate on records for these tiles (the
assembly with the turned middle tile, the same tiles unturned, and records that use the last tile
twice) and the raw check on their encodings, where writing one tile number in two ways, which
decode to the same number, does not get a repeated tile past the check. Two tiles `(1, 2, 3, 4)`
and `(5, 6, 7, 8)`, which share no color, fill no strip. On the encodings, the decision problem
accepts the three tiles and rejects the two tiles, and the raw check rejects every certificate for
the two tiles.
-/

namespace CSLibExtTest.Complexity.NPComplete.OneByNEdgeMatchingPuzzleMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle
open MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle (rotate EdgeMatchingPuzzleFeasible)

-- Three tiles `(top, right, bottom, left)`.
private def threeTiles : OneByNEdgeMatchingPuzzleInstance :=
  [(1, 5, 2, 3), (4, 6, 5, 7), (8, 4, 10, 4)]

-- Two tiles with no color in common.
private def twoTiles : OneByNEdgeMatchingPuzzleInstance := [(1, 2, 3, 4), (5, 6, 7, 8)]

/-! ### The check of a certificate -/

-- The middle tile turned once: its left color is `5`, the right color of the first tile, and its
-- right color is `4`, the left color of the last tile.
example : check threeTiles [(0, 0), (1, 1), (2, 0)] = true := by decide

-- With no tile turned, the right color `5` of the first tile meets the left color `7` of the
-- second.
example : check threeTiles [(0, 0), (1, 0), (2, 0)] = false := by decide

-- The last tile, whose left and right colors are both `4`, used twice after the turned middle
-- tile.
example : check threeTiles [(1, 1), (2, 0), (2, 0)] = false := by decide

/-! ### The raw check -/

-- The raw check, evaluated on the encodings of the three tiles and of three record lists: the
-- assembly with the turned middle tile passes, and the unturned tiles and the records that use the
-- last tile twice fail, as the check does on them (above).
example : ([[(0, 0), (1, 1), (2, 0)], [(0, 0), (1, 0), (2, 0)], [(1, 1), (2, 0), (2, 0)]] :
    List (List (ℕ × ℕ))).map (fun T => checkRaw (bitEncode threeTiles) (bitEncode T)) =
      [true, false, false] := by
  decide +kernel

-- The records `(1, 1)`, `(2, 0)`, `(2, 0)` with the tile number `2` written once as `[false]` and
-- once as `[false, true]`: no frame occurs twice, but both spellings decode to `2`, so the raw
-- check, evaluated on this certificate, fails.
example : checkRaw (bitEncode threeTiles)
    (delimit (delimit [true] ++ [true]) ++ delimit (delimit [false]) ++
      delimit (delimit [false, true])) = false := by
  decide +kernel

/-! ### The two instances -/

-- For two different tiles turned any number of times, the right color of the first is not the
-- left color of the second.
private theorem twoTiles_apart : ∀ p₀ p₁ : Fin twoTiles.length, ∀ t₀ t₁ : Fin 4, p₀ ≠ p₁ →
    (rotate^[t₀] (twoTiles.get p₀)).2.1 ≠ (rotate^[t₁] (twoTiles.get p₁)).2.2.2 := by
  decide

private theorem twoTiles_infeasible : ¬ EdgeMatchingPuzzleFeasible (strip twoTiles) := by
  rintro ⟨place, hbij, turns, hh, -⟩
  have hne : place (⟨0, by decide⟩, ⟨0, by decide⟩) ≠ place (⟨0, by decide⟩, ⟨1, by decide⟩) :=
    fun he => absurd (hbij.1 he) (by decide)
  exact twoTiles_apart _ _ _ _ hne (hh ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl)

-- On the encodings, the decision problem accepts the three tiles, through the soundness of the
-- check, and rejects the two tiles.
example : oneByNEdgeMatchingPuzzleDec (bitEncode threeTiles) = true ∧
    oneByNEdgeMatchingPuzzleDec (bitEncode twoTiles) = false := by
  classical
  simp only [oneByNEdgeMatchingPuzzleDec, bitDecode_bitEncode, decide_eq_true_eq,
    decide_eq_false_iff_not]
  exact ⟨check_sound (T := [(0, 0), (1, 1), (2, 0)]) (by decide), fun h => twoTiles_infeasible h.2⟩

-- The raw check rejects every certificate for the two tiles: one that does not decode, and one
-- that decodes, through the soundness of the check.
example (w : List Bool) : checkRaw (bitEncode twoTiles) w = false := by
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => simp [checkRaw, hw]
  | some T =>
    rw [checkRaw_eq (bitDecode_bitEncode _) hw]
    cases hc : check twoTiles T with
    | false => rfl
    | true => exact absurd (check_sound hc).2 twoTiles_infeasible

end CSLibExtTest.Complexity.NPComplete.OneByNEdgeMatchingPuzzleMemNP
