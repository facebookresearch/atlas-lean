/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GameOfY
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

open MathlibExt.GameTheory.GameOfY

-- On a side-two board the two cells of the sloping side also reach the other two sides.
private def rim (p : Cell) : Bool := decide (p.1 + p.2 = 1)

private theorem blue : HasY 1 rim true := by
  let u : Good 1 rim true := ⟨(0, 1), by unfold Inside; decide, rfl⟩
  let v : Good 1 rim true := ⟨(1, 0), by unfold Inside; decide, rfl⟩
  have step : Path u v := Path.refl.step v (by dsimp [u, v, Near]; decide)
  refine ⟨u, fun s => ?_⟩
  fin_cases s
  · exact ⟨u, rfl, .refl⟩
  · exact ⟨v, rfl, step⟩
  · exact ⟨u, rfl, .refl⟩

example : ¬ HasY 1 rim false := by
  intro hy
  exact Bool.noConfusion ((existsUnique_winning_color 1 rim).unique hy blue)
