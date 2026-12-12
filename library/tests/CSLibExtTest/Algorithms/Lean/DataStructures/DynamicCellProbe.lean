/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.DynamicCellProbe

/-!
# Dynamic cell-probe execution tests
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

/-- One initially zero one-bit cell, with point-mass programs: the update writes one and the
query reads the cell. -/
private noncomputable def writeThenRead : DynamicPrograms Unit Unit (BitVec 1) 1 1 :=
  (PMF.pure (fun _ => 0 : Memory 1 1),
    fun _ => PMF.pure (.write 0 1 (.pure ())),
    fun _ => PMF.pure (.read 0 fun word => .pure word))

/-- An update followed by a query. -/
private def updateThenQuery : List (Unit ⊕ Unit) := [.inl (), .inr ()]

/-- The memory written by the update persists into the query, and both probes are counted. -/
private theorem runOperations_writeThenRead :
    runOperations writeThenRead updateThenQuery =
      PMF.pure (Function.update (fun _ => 0 : Memory 1 1) 0 1, 2, some (1 : BitVec 1)) := by
  simp [runOperations, writeThenRead, updateThenQuery, Program.run, PMF.pure_map]

-- The query reads the word written by the update: the last answer is one.
example : ∀ r ∈ (runOperations writeThenRead updateThenQuery).support,
    r.2.2 = some (1 : BitVec 1) := by
  rw [runOperations_writeThenRead]
  simp

-- The total probe count is two with probability one.
example :
    (runOperations writeThenRead updateThenQuery).toOuterMeasure {r | r.2.1 = 2} = 1 := by
  rw [runOperations_writeThenRead]
  simp [PMF.toOuterMeasure_pure_apply]

-- The expected total number of probes is two.
example : expectedProbes writeThenRead updateThenQuery = 2 := by
  rw [expectedProbes, runOperations_writeThenRead,
    tsum_eq_single (Function.update (fun _ => 0 : Memory 1 1) 0 1, 2, some (1 : BitVec 1))]
  · simp
  · intro r hr
    rw [PMF.pure_apply]
    split_ifs with h
    · exact absurd h hr
    · exact zero_mul _

end Cslib.Algorithms.Lean.CellProbe
