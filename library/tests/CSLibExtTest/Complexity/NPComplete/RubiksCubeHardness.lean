/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RubiksCubeHardness
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.RubiksCube

open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec rubiksCubeDec :=
  satDec_polyManyOneRed_rubiksCube

-- A half turn of a middle row interchanges the two z faces only on that row.
example : applyMove (1, 1, 1) (solvedConfig 3) 2 true 0 1 = 5 := by decide
example : applyMove (1, 1, 1) (solvedConfig 3) 2 true 0 2 = 4 := by decide

-- Conjugating the middle row by an interior column leaves their intersection white.
example : applyMoves [(0, 1, 1), (1, 1, 1), (0, 1, 1)] (solvedConfig 4) 2 true 1 1 = 4 := by
  decide

-- A one-cubie solved position needs no turns.
example : rubiksCubeDec (bitEncode
    ((1, [[[0]], [[1]], [[2]], [[3]], [[4]], [[5]]], 0) : RubiksCubeInstance)) = true := by
  simp only [rubiksCubeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, rfl, ?_, [], ?_⟩, [], by decide,
    fun a s => 2 * a.val + if s then 0 else 1, ?_, ?_⟩
  · simp
  · funext a s u v
    fin_cases a <;> cases s <;> fin_cases u <;> fin_cases v <;> rfl
  · rintro ⟨a, s⟩ ⟨b, t⟩ h
    cases s <;> cases t <;> simp [Fin.ext_iff] at * <;> omega
  · intro a s u v
    fin_cases a <;> cases s <;> fin_cases u <;> fin_cases v <;> rfl

-- A zero side length is malformed, regardless of the budget.
example (k : ℕ) : rubiksCubeDec (bitEncode ((0, [], k) : RubiksCubeInstance)) = false := by
  simp [rubiksCubeDec, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.RubiksCube
