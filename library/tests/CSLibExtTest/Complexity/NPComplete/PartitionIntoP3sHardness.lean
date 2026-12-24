/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoP3sHardness
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs

/-!
# Tests for the reduction to partition into paths of length two
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoP3sHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete PartitionIntoP3s

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec partitionIntoP3sDec :=
  satDec_polyManyOneRed_partitionIntoP3s

-- Repeated rows get separate gadgets, even though selecting one row suffices.
example : (toPaths (1, [[0, 1, 2], [0, 1, 2]])).1 = 21 ∧
    PartitionIntoP3sFeasible (toPaths (1, [[0, 1, 2], [0, 1, 2]])) := by
  refine ⟨by decide, ((toPaths_iff _).mpr ?_).2⟩
  have hw : ExactCoverBy3Sets.WellFormed (1, [[0, 1, 2], [0, 1, 2]]) := by
    simp [ExactCoverBy3Sets.WellFormed]
  exact ⟨hw, (selection_iff hw).mp ⟨[[0, 1, 2]], by simp, by rw [add_zero]; rfl⟩⟩

-- Every element occurs, but the three candidates intersect pairwise.
example : ¬PartitionIntoP3sFeasible (toPaths (2, [[0, 1, 2], [2, 3, 4], [0, 4, 5]])) := by
  have hw : ExactCoverBy3Sets.WellFormed (2, [[0, 1, 2], [2, 3, 4], [0, 4, 5]]) := by
    simp [ExactCoverBy3Sets.WellFormed]
  have hg := (tiling_selection hw).1
  intro hp
  have h := ((toPaths_iff _).mp ⟨by exact hg.wf, hp⟩).2
  obtain ⟨S, hs, hc⟩ := h
  obtain ⟨a, ha, -⟩ := hc 1 (by decide)
  obtain ⟨b, hb, -⟩ := hc 3 (by decide)
  have ha' := hs.subset ha.1
  have hb' := hs.subset hb.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
  have ea : a = [0, 1, 2] := by rcases ha' with rfl | rfl | rfl <;> simp_all
  have eb : b = [2, 3, 4] := by rcases hb' with rfl | rfl | rfl <;> simp_all
  subst a b
  have := (hc 2 (by decide)).unique ⟨ha.1, by simp⟩ ⟨hb.1, by simp⟩
  contradiction

-- Neither malformed candidates nor a failed decode give the empty yes-instance.
example : toPaths (1, [[0, 1, 1]]) = (1, []) ∧ toPaths (1, [[0, 1, 3]]) = (1, []) ∧
    toPaths (1, [[0, 1]]) = (1, []) := by decide

example : reduce [true] = bitEncode ((1, []) : PartitionIntoP3sInstance) := rfl

example : toPaths (0, []) = (0, []) := rfl

end CSLibExtTest.Complexity.NPComplete.PartitionIntoP3sHardness
