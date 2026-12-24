/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.KStackerCraneHardness

/-!
# Tests for the reduction from SAT to the K-STACKER CRANE PROBLEM
-/

namespace CSLibExtTest.Complexity.NPComplete.KStackerCraneHardness

open MetaMathlibExt.Complexity.NPComplete.KStackerCrane
open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionFeasible)

-- The items `1, 1`: two arcs on the chain `0, 1, 2`, two bypasses, the return path `2, 3, 4, 0`,
-- bound `1`, start `0`, two persons.
example : toCrane [1, 1] =
    ((5, [(0, 1, 1), (1, 2, 1)], [(0, 1, 0), (1, 2, 0), (2, 3, 0), (3, 4, 0), (4, 0, 0)], 1),
      0, 2) :=
  rfl

-- No items: the chain is the single vertex `0`, and the bound is `1`.
example : toCrane [] = ((3, [], [(0, 1, 0), (1, 2, 0), (2, 0, 0)], 1), 0, 2) := rfl

-- An odd total gives the bound `0`, a malformed instance.
example : ¬ WellFormed (toCrane [1, 2]) := by
  rw [wellFormed_toCrane_iff]
  decide

example : WellFormed (toCrane [1, 3]) := by
  rw [wellFormed_toCrane_iff]
  decide

-- The items `1, 1` split into `1` and `1`, so two cycles of length at most `1` exist.
example : KStackerCraneFeasible (toCrane [1, 1]) :=
  crane_of_partition ⟨[1], List.Sublist.cons 1 (List.Sublist.refl [1]), rfl⟩

-- The items `1, 3` do not split into halves of sum `2`, so no two cycles of length at most `2`
-- traverse both arcs.
example : ¬ KStackerCraneFeasible (toCrane [1, 3]) := by
  intro h
  obtain ⟨s, hs, hsum⟩ := partition_of_crane (by decide) h
  have hsub : [1, 3].sublists = [[], [1], [3], [1, 3]] := by decide
  have hmem := List.mem_sublists.mpr hs
  rw [hsub] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> simp at hsum

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec kStackerCraneDec :=
  satDec_polyManyOneRed_kStackerCrane

end CSLibExtTest.Complexity.NPComplete.KStackerCraneHardness
