/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UniformMachinesWeightedCompletionMemNP

/-!
# Tests for UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time, in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.UniformMachinesWeightedCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling (Task)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
  (toMultiprocessorScheduling)

-- Membership for the smallest number of machines the statement allows.
example : uniformMachinesWeightedCompletionDec 2 ∈ Cslib.Complexity.NP :=
  uniformMachinesWeightedCompletion_mem_NP 2 le_rfl

-- The general theorem also covers a single machine, which the statement excludes.
example : uniformMachinesWeightedCompletionDec 1 ∈ Cslib.Complexity.NP :=
  uniformMachinesWeightedCompletion_mem_NP_of_any 1

-- An instance without jobs is a yes-instance: the empty schedule has total weighted
-- completion time `0`.
example : uniformMachinesWeightedCompletionDec 2
    (bitEncode ((([], [(1, 1), (1, 1)], 1), []) : UniformMachinesWeightedCompletionInstance)) =
      true := by
  simp only [uniformMachinesWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed,
      MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan.WellFormed],
    fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t, ?_⟩
  have : IsEmpty (Task (toMultiprocessorScheduling ([], [(1, 1), (1, 1)], 1))) :=
    ⟨fun t => Fin.elim0 t⟩
  rw [Fintype.sum_empty]
  exact Nat.cast_nonneg _

-- The instance must list exactly `m` speeds.
example : uniformMachinesWeightedCompletionDec 2
    (bitEncode ((([1], [(1, 1)], 1), [1]) : UniformMachinesWeightedCompletionInstance)) =
      false := by
  simp [uniformMachinesWeightedCompletionDec, bitDecode_bitEncode, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan.WellFormed]

-- The empty bit string encodes no instance.
example : uniformMachinesWeightedCompletionDec 2 [] = false := rfl

/-! ### The check on decoded certificates -/

-- Two jobs of length `3` and weight `1` on a machine of speed `3/2`, next to a machine of speed
-- `1`. Run back to back on the first machine they complete at times `2` and `4`, so their total
-- weighted completion time is `6`. The certificate has rows `(machine, start)` with the starts `0`
-- and `3` in processing units. Over the denominator `L = 3 · 1` the first machine has scale factor
-- `2`, and the jobs add the terms `6` and `12`.

-- The schedule passes at its exact budget `6`.
example : check 2 ((([3, 3], [(3, 2), (1, 1)], 6), [1, 1]), [(0, 0), (0, 3)]) = true := by
  decide +kernel

-- The same certificate fails the budget `5`.
example : check 2 ((([3, 3], [(3, 2), (1, 1)], 5), [1, 1]), [(0, 0), (0, 3)]) = false := by
  decide +kernel

-- Starting the second job at `1` overlaps the first job; the terms `6` and `8` fit the budget, but
-- the jobs overlap.
example : check 2 ((([3, 3], [(3, 2), (1, 1)], 6), [1, 1]), [(0, 0), (0, 1)]) = false := by
  decide +kernel

-- Running the second job at time `0` on the second machine, which has scale factor `3`, passes at
-- the budget `5`: the jobs complete at times `2` and `3`.
example : check 2 ((([3, 3], [(3, 2), (1, 1)], 5), [1, 1]), [(0, 0), (1, 0)]) = true := by
  decide +kernel

-- There is no third machine.
example : check 2 ((([3, 3], [(3, 2), (1, 1)], 6), [1, 1]), [(0, 0), (2, 0)]) = false := by
  decide +kernel

-- The passing certificate shows that the encoded instance is a yes-instance.
example : uniformMachinesWeightedCompletionDec 2
    (bitEncode ((([3, 3], [(3, 2), (1, 1)], 6), [1, 1]) :
      UniformMachinesWeightedCompletionInstance)) = true := by
  simp only [uniformMachinesWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact check_sound _ [(0, 0), (0, 3)] (by decide +kernel)

-- The bit string `[true]` decodes to no certificate.
example : bitDecode (α := List (ℕ × ℕ)) [true] = none := by decide

end CSLibExtTest.Complexity.NPComplete.UniformMachinesWeightedCompletionMemNP
