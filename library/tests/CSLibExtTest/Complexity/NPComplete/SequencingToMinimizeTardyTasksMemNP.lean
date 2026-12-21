/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasksMemNP

/-! # Certificate tests for SEQUENCING TO MINIMIZE TARDY TASKS -/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks

open MetaMathlibExt.BitstringEncoding

-- Task zero finishes exactly at its deadline; its successor takes the only late ticket.
private def jobs : Input := ([(3, 3), (2, 4)], [(0, 1)], 1)
private def witness : Rows := [(1, 3, 5, 0), (0, 0, 3, 1), (2, 0, 0, 0)]

private theorem valid : accepts jobs witness := by
  unfold accepts edgesOK localOK pairOK
  decide

-- The sentinel alone does not cover a missing task.
example : ¬ accepts jobs [(0, 0, 3, 1), (2, 0, 0, 0)] := by
  unfold accepts edgesOK localOK pairOK
  decide

-- Both tasks finish late and attempt to spend the same ticket.
example : ¬ accepts jobs [(0, 1, 4, 0), (1, 4, 6, 0), (2, 0, 0, 0)] := by
  unfold accepts edgesOK localOK pairOK
  decide

-- Reversing the order meets the tardiness bound but violates precedence.
example : ¬ accepts jobs [(0, 2, 5, 0), (1, 0, 2, 1), (2, 0, 0, 0)] := by
  unfold accepts edgesOK localOK pairOK
  decide

-- A two-edge path is missing its transitive edge.
example : ¬ edgesOK ([(1, 1), (1, 2), (1, 3)], [(0, 1), (1, 2)], 1) := by
  unfold edgesOK
  decide

-- The bit-level verifier accepts these rows and rejects a truncated certificate.
example : ∃ v : Bits × Bits → Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    v (bitEncode jobs, bitEncode witness) = true ∧ v (bitEncode jobs, [true]) = false := by
  obtain ⟨v, hv, h⟩ := verifier
  refine ⟨v, hv, (h _ _).mpr
    ⟨jobs, witness, bitDecode_bitEncode _, bitDecode_bitEncode _, valid⟩, ?_⟩
  have hbad : bitDecode (α := Rows) [true] = none := rfl
  simp [← Bool.not_eq_true, h, hbad]

example : sequencingToMinimizeTardyTasksDec ∈ Cslib.Complexity.NP :=
  sequencingToMinimizeTardyTasks_mem_NP

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks
