/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PathPuzzleMemNP

/-! # Path certificates, including the one-cell and repeated-cell cases -/

namespace MetaMathlibExt.Complexity.NPComplete.PathPuzzle

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

example : pathPuzzleDec ∈ Cslib.Complexity.NP := pathPuzzle_mem_NP

private def accepts (i : PathPuzzleInstance) (l : List (ℕ × ℕ)) :=
  verify (bitEncode i, bitEncode l)

private theorem accepts_iff (i : PathPuzzleInstance) (l : List (ℕ × ℕ)) :
    accepts i l = true ↔ WellFormed i ∧ l.head? = some i.2.2.1.1 ∧ passes (visitAt i) 0 l ∧
      (∀ r : Fin i.1.length, hits true l r.val = i.1[r]) ∧
      ∀ c : Fin i.2.1.length, hits false l c.val = i.2.1[c] := by
  simp only [accepts, verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  exact check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)

-- Distinct doors at the same cell allow a zero-edge walk, not an empty certificate.
example : accepts ([1], [1], ((0, 0), 0), ((0, 0), 2)) [(0, 0)] = true := by
  rw [accepts_iff]
  simp only [WellFormed, IsDoor, passes]
  decide

example : accepts ([1], [1], ((0, 0), 0), ((0, 0), 2)) [] ≠ true := by
  simp [accepts_iff]

-- A turn at the top right. The second row contains just the exit.
private def corner (r : ℕ) : PathPuzzleInstance := ([2, r], [1, 2], ((0, 0), 0), ((1, 1), 3))

example : accepts (corner 1) [(0, 0), (0, 1), (1, 1)] = true := by
  rw [accepts_iff]
  simp only [WellFormed, IsDoor, passes]
  decide

example : accepts (corner 2) [(0, 0), (0, 1), (1, 1)] ≠ true := by
  rw [Ne, accepts_iff]
  simp only [WellFormed, IsDoor, passes]
  decide

-- These certificates meet the counts and endpoints but jump diagonally or revisit a cell.
example : accepts ([1, 1], [1, 1], ((0, 0), 0), ((1, 1), 3)) [(0, 0), (1, 1)] ≠ true := by
  rw [Ne, accepts_iff]
  simp only [WellFormed, IsDoor, passes]
  decide

example : accepts ([3], [2, 1], ((0, 0), 0), ((0, 0), 2)) [(0, 0), (0, 1), (0, 0)] ≠ true := by
  rw [Ne, accepts_iff]
  simp only [WellFormed, IsDoor, passes]
  decide

-- Reversing the walk preserves both sets of clues but swaps the doors.
example : accepts (corner 1) [(1, 1), (0, 1), (0, 0)] ≠ true := by
  simp [accepts_iff, corner]

-- Both spellings of column two identify the same cell. Its successor is three.
example : same [false, false] [false, false, true] = true ∧
    Computability.decodeNat (next [false]) = 3 := by decide

-- A truncated input or a malformed certificate frame cannot pass the verifier.
example : verify ([true], []) = false := by decide
example : verify (bitEncode (corner 1), [true]) = false := by decide

#print axioms pathPuzzle_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PathPuzzle
