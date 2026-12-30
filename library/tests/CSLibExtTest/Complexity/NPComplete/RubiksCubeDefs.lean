/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RubiksCubeDefs

namespace MetaMathlibExt.Complexity.NPComplete.RubiksCube

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and
feasible. -/
private theorem dec_bitEncode (i : RubiksCubeInstance) :
    rubiksCubeDec (bitEncode i) = true ↔ WellFormed i ∧ RubiksCubeFeasible i := by
  simp [rubiksCubeDec, bitDecode_bitEncode]

/-- The canonical solved `3 × 3 × 3` cube. -/
private def solvedThree : List (List (List ℕ)) :=
  (List.range 6).map fun c => List.replicate 3 (List.replicate 3 c)

/-- The same cube after a quarter turn of its top slice. -/
private def topTurned : List (List (List ℕ)) :=
  [[[0, 0, 2], [0, 0, 2], [0, 0, 2]], [[1, 1, 3], [1, 1, 3], [1, 1, 3]],
    [[2, 2, 2], [2, 2, 2], [1, 1, 1]], [[3, 3, 3], [3, 3, 3], [0, 0, 0]],
    [[4, 4, 4], [4, 4, 4], [4, 4, 4]], [[5, 5, 5], [5, 5, 5], [5, 5, 5]]]

private theorem solved_solvedThree : Solved (config (3, solvedThree, 0)) :=
  ⟨fun a s => 2 * (a : ℕ) + if s then 0 else 1, by decide, by decide⟩

/-- The move `(2, 2, 0)` turns the top slice of the solved cube, and `(2, 2, 2)` undoes it. -/
private theorem turn_top :
    applyMoves [(2, 2, 0)] (solvedConfig 3) = config (3, topTurned, 0) ∧
      applyMoves [(2, 2, 2)] (config (3, topTurned, 0)) = config (3, solvedThree, 0) := by
  constructor <;> funext a s u v <;> revert a s u v <;> decide

/-- The solved cube is accepted with move budget `0`. -/
example : rubiksCubeDec (bitEncode ((3, solvedThree, 0) : RubiksCubeInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by decide, by decide, by decide, [], ?_⟩, [], by decide,
    solved_solvedThree⟩
  funext a s u v
  revert a s u v
  decide

/-- The cube with its top slice turned is accepted with move budget `1`. -/
example : rubiksCubeDec (bitEncode ((3, topTurned, 1) : RubiksCubeInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by decide, by decide, by decide, _, turn_top.1⟩, [(2, 2, 2)],
    by decide, ?_⟩
  change Solved (applyMoves [(2, 2, 2)] (config (3, topTurned, 0)))
  rw [turn_top.2]
  exact solved_solvedThree

/-- It is a well-formed instance that is rejected with move budget `0`: its `+x` face has two
colours. -/
example : WellFormed ((3, topTurned, 0) : RubiksCubeInstance) ∧
    rubiksCubeDec (bitEncode ((3, topTurned, 0) : RubiksCubeInstance)) = false := by
  have h : ¬ RubiksCubeFeasible ((3, topTurned, 0) : RubiksCubeInstance) := by
    rintro ⟨moves, hk, col, -, hcol⟩
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)
    have h₁ : 0 = col 0 true := hcol 0 true (0 : Fin 3) (0 : Fin 3)
    have h₂ : 2 = col 0 true := hcol 0 true (0 : Fin 3) (2 : Fin 3)
    omega
  exact ⟨⟨by decide, by decide, by decide, _, turn_top.1⟩, by
    simp [rubiksCubeDec, bitDecode_bitEncode, h]⟩

/-- A `1 × 1 × 1` cube with five faces is rejected. Its missing face reads as colour `0`, so its
faces have six different colours, and only the number of faces is wrong. -/
example : RubiksCubeFeasible ((1, [[[1]], [[2]], [[3]], [[4]], [[5]]], 0) : RubiksCubeInstance) ∧
    rubiksCubeDec (bitEncode
      ((1, [[[1]], [[2]], [[3]], [[4]], [[5]]], 0) : RubiksCubeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[[1]], [[2]], [[3]], [[4]], [[5]]], 0) : RubiksCubeInstance) :=
    fun h => absurd h.2.1 (by decide)
  refine ⟨⟨[], by decide, fun a s => (2 * (a : ℕ) + if s then 1 else 2) % 6, by decide,
    by decide⟩, by simp [rubiksCubeDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : rubiksCubeDec [true] = false := by
  have h : bitDecode (α := RubiksCubeInstance) [true] = none := rfl
  simp [rubiksCubeDec, h]

end MetaMathlibExt.Complexity.NPComplete.RubiksCube
