/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeColorHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the reduction from SAT to the three-color Tantrix rotation puzzle -/

namespace CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleThreeColorHardness

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

example : PolyManyOneRed Cslib.CookLevin.satDec threeColorDec := satDec_polyManyOneRed_threeColor

example : NPHard threeColorDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_threeColor

-- A crossing carries any two colors, and it carries both to the other side.
example {x y : ℕ} (hx : x < 3) (hy : y < 3) : ∃ f, Solves (block .cross) f ∧
    left .cross f = x ∧ right .cross f = x ∧ lower f = y ∧ upper f = y :=
  exists_solves hx hy rfl

example {f : ℕ × ℕ → ℕ} (h : Solves (block .cross) f) :
    right .cross f = left .cross f ∧ upper f = lower f :=
  ⟨(ends_of_solves h).1, (ends_of_solves h).2.1⟩

-- The other two kinds of blocks compare the two colors.
example {f : ℕ × ℕ → ℕ} (h : Solves (block .same) f) : left .same f = lower f := by
  simpa [Kind.allows] using (ends_of_solves h).2.2.2

example {f : ℕ × ℕ → ℕ} (h : Solves (block .differ) f) : left .differ f ≠ lower f := by
  simpa [Kind.allows] using (ends_of_solves h).2.2.2

-- The puzzle of a triangle is feasible.
example : TantrixRotationPuzzleFeasible (puzzle 3 (kind [(0, 1), (1, 2), (2, 0)])) :=
  (feasible_iff_colProper (by decide)).mpr ⟨fun v => Fin.ofNat 3 v, by unfold ColProper; decide⟩

-- The puzzle of the complete graph on four vertices, the image of undecodable inputs, is not.
example : threeColorDec (reduce []) = false := by
  rw [← reduce_correct, satDec_eq_col3Dec_reduceCol, show reduceCol [] = noCol from rfl,
    col3Dec_noCol]

end CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleThreeColorHardness
