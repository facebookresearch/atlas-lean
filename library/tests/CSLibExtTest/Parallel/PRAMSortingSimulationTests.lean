/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.PRAMSortingSimulation
meta import CSLibExt.Parallel.PRAMSortingSimulation
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

/-! Executable fixtures for the read, scatter and write phases of a priority CRCW step. -/

namespace CSLibExtTest.Parallel.PRAMSortingSimulation

open Cslib.Parallel.PRAM

private meta def oldMem (a : ℕ) : ℕ := a + 100

-- The first processor is not a writer. Processors 1 and 3 write to address 7;
-- processor 2 writes to address 4. Both addresses are read in the same step.
private meta def conflicts : PramProg ℕ 5 where
  readAddr := ![7, 4, 7, 7, 12]
  compute i v := v + 10 * i.val
  writeAddr := ![none, some 7, some 4, some 7, none]

#guard readRuns conflicts == [[(4, 1)], [(7, 0), (7, 2), (7, 3)], [(12, 4)]]

-- Both later requesters of 7 get its old value, and scatter is by processor index.
#guard readReplies oldMem conflicts == [(1, 104), (0, 107), (2, 107), (3, 107), (4, 112)]
#guard (List.finRange 5).map (fun i => (scatterReads oldMem conflicts)[i.val]) ==
  [some 107, some 104, some 107, some 107, some 112]

#guard writeWinners conflicts == [(4, 2), (7, 1)]

-- Processor 1's 114 wins over processor 3's 137. Processor 2 uses the pre-write 107.
-- Address 12 is read but not written; address 99 is neither read nor written.
#guard [7, 4, 12, 99].map (stepBySorting oldMem conflicts) == [114, 127, 112, 199]
#guard [7, 4, 12, 99].map (stepCRCW oldMem conflicts) == [114, 127, 112, 199]

private meta def distinct : PramProg ℕ 3 where
  readAddr i := 5 - i.val
  compute i v := v + 10 * i.val
  writeAddr i := some (10 + i.val)

#guard readRuns distinct == [[(3, 2)], [(4, 1)], [(5, 0)]]
#guard [10, 11, 12, 13].map (stepBySorting oldMem distinct) == [105, 114, 123, 113]

private meta def allInactive : PramProg ℕ 2 where
  readAddr _ := 9
  compute _ _ := 0
  writeAddr _ := none

#guard writeWinners allInactive == []
#guard [0, 9, 99].map (stepBySorting oldMem allInactive) == [100, 109, 199]

private meta def empty : PramProg ℕ 0 where
  readAddr := Fin.elim0
  compute := Fin.elim0
  writeAddr := Fin.elim0

#guard readRuns empty == [] && readReplies oldMem empty == [] && writeWinners empty == []
#guard [0, 99].map (stepBySorting oldMem empty) == [100, 199]

example {α : Type*} {p : ℕ} (mem : ℕ → α) (s : PramProg α p) (a : ℕ)
    (h : ∀ i, s.writeAddr i ≠ some a) : stepBySorting mem s a = mem a := by
  rw [stepBySorting_eq_stepCRCW, stepCRCW_of_no_writer _ h]

end CSLibExtTest.Parallel.PRAMSortingSimulation
