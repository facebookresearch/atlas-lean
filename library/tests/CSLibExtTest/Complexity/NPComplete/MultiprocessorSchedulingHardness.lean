/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingHardness
import Mathlib.Tactic.FinCases

/-! # PARTITION reduces to MULTIPROCESSOR SCHEDULING: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling

-- The theorem, in the form stated for the problem.
example : Cslib.Complexity.PolyManyOneRed
    MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec multiprocessorSchedulingDec :=
  partitionDec_polyManyOneRed_multiprocessorScheduling

-- The instance that the reduction builds from the PARTITION instance `1, 1`: tasks of lengths
-- `4, 4, 1, 1`, two processors and the deadline `5`. Each processor runs a task of length `4`
-- and then one of length `1`.
example : MultiprocessorSchedulingFeasible ([4, 4, 1, 1], 2, 5) := by
  refine ⟨fun t => if t.val < 2 then 0 else 4, fun u => ?_, fun t => by fin_cases t <;> decide⟩
  by_cases hu : u < 4
  · have h : running ([4, 4, 1, 1], 2, 5) (fun t => if t.val < 2 then 0 else 4) u ⊆ {0, 1} := by
      intro t ht
      simp only [running, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      fin_cases t <;> simp_all [taskLength] <;> omega
    exact (Finset.card_le_card h).trans (Finset.card_le_two)
  · have h : running ([4, 4, 1, 1], 2, 5) (fun t => if t.val < 2 then 0 else 4) u ⊆ {2, 3} := by
      intro t ht
      simp only [running, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      fin_cases t <;> simp_all [taskLength] <;> omega
    exact (Finset.card_le_card h).trans (Finset.card_le_two)

#print axioms partitionDec_polyManyOneRed_multiprocessorScheduling

end
