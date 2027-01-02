/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KPlumberDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # Small KPLUMBER boards -/

namespace MetaMathlibExt.Complexity.NPComplete.KPlumber

open MetaMathlibExt.BitstringEncoding

-- A clockwise quarter turn takes the pipe end on the north side to the east side.
example : rotatedSide (true, false, false, false) 1 1 = true ∧
    rotatedSide (true, false, false, false) 1 0 = false := by decide

-- Two dead ends side by side close up once each faces the other.
example : kPlumberDec (bitEncode
    ((1, 2, [(true, false, false, false), (true, false, false, false)]) :
      KPlumberInstance)) = true := by
  simp only [kPlumberDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun _ c => if c = 0 then 1 else 3, fun r hr c hc => ?_⟩
  simp only at hr hc
  interval_cases r
  interval_cases c <;> decide

-- A dead end alone on the board always points at the boundary.
example : kPlumberDec (bitEncode ((1, 1, [(true, false, false, false)]) : KPlumberInstance)) =
    false := by
  simp only [kPlumberDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨rot, h⟩
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h 0 (by simp) 0 (by simp)
  have hk : ∀ k, ∃ s, rotatedSide (true, false, false, false) k s = true := by decide
  obtain ⟨s, hs⟩ := hk (rot 0 0)
  fin_cases s
  · exact absurd (h₀ hs).1 (by simp)
  · exact absurd (h₁ hs).1 (by simp)
  · exact absurd (h₂ hs).1 (by simp)
  · exact absurd (h₃ hs).1 (by simp)

-- The number of tiles must match the board.
example : kPlumberDec (bitEncode ((1, 1, []) : KPlumberInstance)) = false := by
  simp [kPlumberDec, WellFormed]

example : kPlumberDec [true] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.KPlumber
