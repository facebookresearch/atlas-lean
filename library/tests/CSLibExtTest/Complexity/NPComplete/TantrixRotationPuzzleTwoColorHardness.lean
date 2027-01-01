/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleTwoColorHardness
import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleTwoColorMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the reduction from SAT to the two-color Tantrix rotation puzzle -/

namespace CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleTwoColorHardness

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

example : PolyManyOneRed Cslib.CookLevin.satDec twoColorDec := satDec_polyManyOneRed_twoColor

example : NPComplete twoColorDec :=
  ⟨twoColor_mem_NP, .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_twoColor⟩

-- Both signals pass a plain crossing. Neither can change there.
example (a b : Bool) : Carries cross (a, a, b, b) := (cross_carries ..).mpr ⟨rfl, rfl⟩
example (a b c : Bool) : ¬Carries cross (a, b, c, !c) := by simp [cross_carries]

-- A counting crossing adds the row signal to the column signal, which must have been `false`.
example : Carries count (true, true, false, true) := (count_carries ..).mpr (by decide)
example : ¬Carries count (true, true, false, false) := by simp [count_carries]
example (b d : Bool) : ¬Carries count (true, b, true, d) := by simp [count_carries]

-- The board of a single edge can be solved.
example : twoColorDec (emit (encodeE 2 [(0, 1)])) = true := by
  have hb : ∀ e ∈ [(0, 1)], e.1 < 2 ∧ e.2 < 2 ∧ e.1 ≠ e.2 := by decide
  rw [← emit_correct hb, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  exact ⟨by decide, fun v => if v = 0 then 0 else 1, by simp [ColProper]⟩

-- The board of the complete graph on four vertices, the image of undecodable inputs, cannot.
example : twoColorDec (emit (reduceCol [])) = false := by
  rw [show reduceCol [] = noCol from rfl, noCol, ← emit_correct (by decide)]
  exact col3Dec_noCol

end CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleTwoColorHardness
