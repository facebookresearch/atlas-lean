/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespanMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

example : multipurposeUniformMachinesUnitChainsMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeUniformMachinesUnitChainsMakespan_mem_NP

-- A chain across speeds 3/2 and 3 fits exactly at the deadline of one time unit.
private def chain : Input := (((2, [[(1, [1])], [(1, [2])]], 1), [(0, 1)]), [(3, 2), (3, 1)])

private def accepts (i : Input) (d : ℕ) (L : Sheet) :=
  scheduleCheck (bitEncode i) (bitEncode (d, L))

private theorem accepts_iff (i : Input) (d : ℕ) (L : Sheet) :
    accepts i d L = true ↔ checks i d L :=
  schedule_spec (bitDecode_bitEncode i) (bitDecode_bitEncode (d, L))

-- Certificate order need not be job order.
example : accepts chain 3 [((1, 1), 2, 3), ((0, 0), 0, 2)] = true := by
  rw [accepts_iff]
  unfold checks covered valid compatible fits timed chain
  decide

-- One tick is insufficient for the first job.
example : accepts chain 3 [((0, 0), 0, 1), ((1, 1), 2, 3)] ≠ true := by
  rw [Ne, accepts_iff]
  unfold checks covered valid compatible fits timed chain
  decide

-- Parallel use of different machines still has to respect the arc.
example : accepts chain 3 [((0, 0), 0, 2), ((1, 1), 1, 2)] ≠ true := by
  rw [Ne, accepts_iff]
  unfold checks covered valid compatible fits timed chain
  decide

-- A duplicate cannot replace a missing job.
example : accepts chain 3 [((0, 0), 0, 2), ((0, 0), 0, 2)] ≠ true := by
  rw [Ne, accepts_iff]
  unfold checks covered valid compatible fits timed chain
  decide

-- Even without an arc, two distinct jobs cannot occupy the same machine together.
example : accepts (((1, [[(1, [1])], [(1, [1])]], 1), []), [(2, 1)]) 2
    [((0, 0), 0, 1), ((1, 0), 0, 1)] ≠ true := by
  rw [Ne, accepts_iff]
  unfold checks covered valid compatible fits timed
  decide

-- A malformed speed is rejected even on an idle machine.
example : accepts (((1, [], 0), []), [(1, 0)]) 1 [] ≠ true := by
  rw [Ne, accepts_iff]
  unfold checks covered valid compatible fits timed
  decide

-- The schedule part accepts an empty job list, but not a zero tick scale.
example : accepts (((1, [], 0), []), [(1, 1)]) 1 [] = true := by
  rw [accepts_iff]
  unfold checks covered valid compatible fits timed
  decide

example : accepts (((1, [], 0), []), [(1, 1)]) 0 [] ≠ true := by
  rw [Ne, accepts_iff]
  exact fun h => (Nat.lt_irrefl 0) h.1

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan
