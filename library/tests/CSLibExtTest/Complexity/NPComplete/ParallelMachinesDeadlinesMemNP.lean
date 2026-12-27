/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesMemNP
import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# PARALLEL MACHINES WITH DEADLINES NP membership tests

Three jobs, of lengths `2`, `2` and `1` and due at `2`, `2` and `3`, fit on two machines but not on
one, and three jobs of lengths `0`, `0` and `3`, all due at `4`, fit on one machine. The tests
decide these instances, and combine NP membership with the reduction from SAT of
`CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesHardness` into NP-completeness. They use
only the public statements of the modules they import.
-/

namespace CSLibExtTest.Complexity.NPComplete.ParallelMachinesDeadlinesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

-- Jobs `(p, d)` of lengths `2, 2, 1` due at `2, 2, 3`, on two machines.
private def threeOnTwo : ParallelMachinesDeadlinesInstance := ([(2, 2), (2, 2), (1, 3)], 2)

-- The same jobs on one machine.
private def threeOnOne : ParallelMachinesDeadlinesInstance := ([(2, 2), (2, 2), (1, 3)], 1)

-- Two jobs of length `0` and one of length `3`, all due at `4`, on one machine.
private def zeroLengths : ParallelMachinesDeadlinesInstance := ([(0, 4), (0, 4), (3, 4)], 1)

-- Machine `0` runs the first job on `[0, 2)` and the third on `[2, 3)`, and machine `1` runs the
-- second job on `[0, 2)`.
private theorem threeOnTwo_feasible : ParallelMachinesDeadlinesFeasible threeOnTwo :=
  ⟨[0, 0, 2], rfl, [0, 1, 0], rfl, by decide, by decide, by decide⟩

-- On one machine, the first two jobs, of length `2` and due at `2`, both occupy `[0, 2)`.
private theorem threeOnOne_infeasible : ¬ ParallelMachinesDeadlinesFeasible threeOnOne := by
  rintro ⟨start, -, machine, -, hm, hd, hdisj⟩
  have hs₀ : start.getD 0 0 + 2 ≤ 2 := hd 0 (by decide)
  have hs₁ : start.getD 1 0 + 2 ≤ 2 := hd 1 (by decide)
  have hμ : machine.getD 0 0 = machine.getD 1 0 := by
    have h₀ : machine.getD 0 0 < 1 := hm 0 (by decide)
    have h₁ : machine.getD 1 0 < 1 := hm 1 (by decide)
    omega
  have hap : start.getD 0 0 + 2 ≤ start.getD 1 0 ∨ start.getD 1 0 + 2 ≤ start.getD 0 0 :=
    hdisj 0 (by decide) 1 (by decide) (by decide) hμ
  omega

-- The two jobs of length `0` run at time `1`, where the job of length `3` starts.
private theorem zeroLengths_feasible : ParallelMachinesDeadlinesFeasible zeroLengths :=
  ⟨[1, 1, 1], rfl, [0, 0, 0], rfl, by decide, by decide, by decide⟩

example : parallelMachinesDeadlinesDec (bitEncode threeOnTwo) = true := by
  simpa [parallelMachinesDeadlinesDec, bitDecode_bitEncode] using threeOnTwo_feasible

example : parallelMachinesDeadlinesDec (bitEncode threeOnOne) = false := by
  simpa [parallelMachinesDeadlinesDec, bitDecode_bitEncode] using threeOnOne_infeasible

example : parallelMachinesDeadlinesDec (bitEncode zeroLengths) = true := by
  simpa [parallelMachinesDeadlinesDec, bitDecode_bitEncode] using zeroLengths_feasible

-- With the reduction from SAT, NP membership makes the problem NP-complete.
example : Cslib.Complexity.NPComplete parallelMachinesDeadlinesDec :=
  Cslib.Complexity.NPComplete.mk parallelMachinesDeadlines_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      (fun A hA => Cslib.Complexity.CookLevin.Hardness.satDec_npHard A hA)
      satDec_polyManyOneRed_parallelMachinesDeadlines)

end CSLibExtTest.Complexity.NPComplete.ParallelMachinesDeadlinesMemNP
