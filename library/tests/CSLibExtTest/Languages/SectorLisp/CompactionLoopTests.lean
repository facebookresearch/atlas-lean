/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.SectorLisp.CompactionLoop

/-! Kernel-checked guard, pointer, overlap and frame examples for the word loop. -/

open Cslib.SectorLisp.C

namespace Cslib.SectorLisp.Tests

private def wordMemory : Memory := fun a => a

example : (move 3 wordMemory 0 (-2)).a = -3 := by decide
example : (move 3 wordMemory 0 (-2)).b = -5 := by decide
example : (move 3 wordMemory 0 (-2)).memory (-3) = -5 := by decide
example : (move 3 wordMemory 0 (-2)).memory (-1) = -3 := by decide
example : (move 3 wordMemory 0 (-2)).memory 1 = 1 := by decide
example : (move 2 wordMemory (-2) (-2)).memory (-3) = -3 := by decide

-- Initial equality and an already-passed guard both perform no writes.
example : MoveLoop (-2) wordMemory 0 (-2) ⟨wordMemory, 0, -2⟩ :=
  .done wordMemory 0 (-2) (by omega)
example : MoveLoop (-5) wordMemory 0 (-8) ⟨wordMemory, 0, -8⟩ :=
  .done wordMemory 0 (-8) (by omega)
example : MoveLoop (-5) wordMemory 0 (-2) (move 3 wordMemory 0 (-2)) := by
  simpa using moveLoop_terminates (-5) wordMemory 0 (-2)

example (m : Memory) (r : MoveResult) (run : MoveLoop (-5) m 0 (-2) r) :
    r = move 3 m 0 (-2) := by
  simpa using (moveLoop_iff (-5) m 0 (-2) r).mp run

#print axioms move_frontiers
#print axioms move_frame
#print axioms move_loop
#print axioms moveLoop_unique
#print axioms moveLoop_terminates
#print axioms moveLoop_iff
#print axioms move_access_bounds

end Cslib.SectorLisp.Tests
