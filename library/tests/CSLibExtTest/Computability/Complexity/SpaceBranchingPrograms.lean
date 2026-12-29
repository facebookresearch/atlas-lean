/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.SpaceBranchingPrograms

open Turing Cslib.Complexity.SpaceBranching

-- One compiled table, two outcomes. The same nonempty input length and space window are
-- used for every assignment; even the unused input bits are arbitrary.
private def first : MultiTapeTM 0 Bool Unit := MultiTapeTM.ofTr () fun _ b _ =>
  ⟨0, nofun, some (b.getD false), none⟩

private theorem noWork (w : List Bool) : first.RunsInSpace w 0 := by
  intro p
  change (∑ j : Fin 0, p.spaceUsedByTape j) ≤ 0
  simp

example (b : Bool) (tail : List Bool) :
    (spaceQueryProgram first (show 0 < (b :: tail).length by simp) 0 1).eval (b :: tail).get = b := by
  rw [spaceQueryProgram_eval first _ (noWork (b :: tail))]
  rw [MultiTapeTM.runFrom_succ, Cslib.Turing.MultiTapeTM.runFrom_zero, first,
    Cslib.Turing.MultiTapeTM.step_ofTr]
  simp [Cslib.Turing.MultiTapeTM.stepWith, MultiTapeNTM.initCfg, Action.apply]

-- A later query can depend on an earlier answer; variables need not be read in sequence.
private def adaptive : QueryLayers 3 Bool :=
  ⟨false, [fun _ => (1, id), fun w => (if w then 0 else 2, id)], id⟩

example (x : Fin 3 → Bool) : adaptive.eval x = x (if x 1 then 0 else 2) := rfl
