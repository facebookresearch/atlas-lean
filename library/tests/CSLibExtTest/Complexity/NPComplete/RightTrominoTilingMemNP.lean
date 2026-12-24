/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RightTrominoTilingMemNP

/-!
# TILING A REGION WITH RIGHT TROMINOES NP membership tests

For the region made of the three cells of one right tromino, the check on the fields of an encoded
certificate accepts one tile at `(0, 0)` in rotation 3, with 3 cells, 1 tile and the indices
`[0, 1, 2]`, and rejects the same certificate with rotation 0, with rotation 4, or with a list of
indices that is not a list of frames. The verifier that NP membership provides accepts some
certificate within the polynomial length bound for that region, and no certificate within that
bound for the region made of a single cell, whose number of cells is not a multiple of three.
-/

namespace CSLibExtTest.Complexity.NPComplete.RightTrominoTilingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling

-- The three cells of the right tromino at the origin without its upper right cell.
private def oneTromino : RightTrominoTilingInstance := [(0, 0), (1, 0), (0, 1)]

-- One tile at `(0, 0)` in rotation 3 covers `oneTromino`: the field check accepts.
example : checkFields (bitEncode oneTromino) (bitEncode [((3 : ℕ), ((0 : ℕ), (0 : ℕ)))])
    (bitEncode (3 : ℕ)) (bitEncode (1 : ℕ)) (bitEncode [(0 : ℕ), 1, 2]) = true := by
  decide +kernel

-- Rotation 0 leaves out the cell `(0, 0)`: the field check rejects.
example : checkFields (bitEncode oneTromino) (bitEncode [((0 : ℕ), ((0 : ℕ), (0 : ℕ)))])
    (bitEncode (3 : ℕ)) (bitEncode (1 : ℕ)) (bitEncode [(0 : ℕ), 1, 2]) = false := by
  decide +kernel

-- Rotation 4 is out of range: the field check rejects.
example : checkFields (bitEncode oneTromino) (bitEncode [((4 : ℕ), ((0 : ℕ), (0 : ℕ)))])
    (bitEncode (3 : ℕ)) (bitEncode (1 : ℕ)) (bitEncode [(0 : ℕ), 1, 2]) = false := by
  decide +kernel

-- The bit string `[true]` is not a list of frames, so it is no list of indices: the field check
-- rejects.
example : checkFields (bitEncode oneTromino) (bitEncode [((3 : ℕ), ((0 : ℕ), (0 : ℕ)))])
    (bitEncode (3 : ℕ)) (bitEncode (1 : ℕ)) [true] = false := by
  decide +kernel

private theorem oneTromino_accepted :
    rightTrominoTilingDec (bitEncode oneTromino) = true := by
  have hw : WellFormed oneTromino := (wellFormed_iff _).mpr (by decide)
  have hf : RightTrominoTilingFeasible oneTromino := by
    refine (rightTrominoTilingFeasible_iff _).mpr ⟨[(3, (0, 0))], ?_⟩
    simp [oneTromino, trominoCells_eq, blockCells_eq]
  exact (rightTrominoTilingDec_eq_true_iff _).mpr ⟨_, bitDecode_bitEncode _, hw, hf⟩

-- A single cell: every list of placed right trominoes covers a multiple of three cells.
private def oneCell : RightTrominoTilingInstance := [(0, 0)]

private theorem oneCell_rejected : rightTrominoTilingDec (bitEncode oneCell) = false := by
  have hf : ¬ RightTrominoTilingFeasible oneCell := by
    intro h
    obtain ⟨tiles, hp⟩ := (rightTrominoTilingFeasible_iff _).mp h
    have hlen := hp.length_eq
    have h3 : (tiles.map fun t => (trominoCells t.1 t.2).length) =
        List.replicate tiles.length 3 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun n hn => ?_⟩
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hn
      simp [trominoCells_eq, blockCells_eq, List.length_eraseIdx, t.1.isLt]
    rw [List.length_flatMap, h3, List.sum_replicate, smul_eq_mul] at hlen
    simp only [oneCell, List.length_singleton] at hlen
    omega
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨i, hi, -, hfi⟩ := (rightTrominoTilingDec_eq_true_iff _).mp h
  rw [bitDecode_bitEncode, Option.some.injEq] at hi
  subst hi
  exact hf hfi

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode oneTromino).length ∧
      R (bitEncode oneTromino, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode oneCell).length →
      R (bitEncode oneCell, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := rightTrominoTiling_mem_NP
  refine ⟨p, R, hR, (h _).mp oneTromino_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode oneCell, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [oneCell_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.RightTrominoTilingMemNP
