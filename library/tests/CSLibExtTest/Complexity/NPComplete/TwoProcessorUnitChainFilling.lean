/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainFilling

/-!
# Tests for filling two processors with chains of unit jobs

The lists of labels made from small systems of triples, the instances that the reduction rejects,
and the answers on small instances.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainFilling

open ExactCoverBy3Sets (ExactCoverBy3SetsFeasible)

-- With `D = 2`, the code word of the label `1` goes up four times and down four times.
example : (List.range 8).map (up 2 1) = [true, true, true, false, true, false, false, false] := by
  decide

-- The row of a triple lists its elements in increasing order, then the end label.
example : rows 1 [[2, 0, 1]] = [0, 1, 2, 3] := by decide

-- One triple: the first pass takes all its labels and leaves none.
example : target 1 [[2, 0, 1]] = [0, 1, 2, 3] := by decide

-- Two equal triples: both passes take every label once.
example : target 1 [[0, 1, 2], [0, 1, 2]] = [0, 1, 2, 6, 0, 1, 2, 6] := by decide

-- A repeated element, an element outside the universe and too few triples are rejected.
example : good 1 [[0, 0, 1]] = false ∧ good 1 [[0, 1, 3]] = false ∧ good 2 [[0, 1, 2]] = false := by
  decide

-- A rejected instance gives two jobs on one processor.
example : reduce (2, [[0, 1, 2]]) = (1, [1, 1], []) := by decide

-- Without triples there are no jobs, and nothing is left to fill.
example : reduce (0, []) = (0, [], []) ∧ Fills (reduce (0, [])) := by
  refine ⟨by decide, (reduce_iff _).mp ⟨by simp [ExactCoverBy3Sets.WellFormed], [], ?_⟩⟩
  simp

-- One triple that is the whole universe gives a yes-instance.
example : Fills (reduce (1, [[0, 1, 2]])) := by
  refine (reduce_iff _).mp ⟨by simp [ExactCoverBy3Sets.WellFormed], [[0, 1, 2]], ?_, ?_⟩
  · exact List.Sublist.refl _
  · intro x hx
    refine ⟨[0, 1, 2], ⟨by simp, ?_⟩, fun s hs => by simpa using hs.1⟩
    dsimp only at hx
    interval_cases x <;> decide

-- Two triples that miss the element `5` give a no-instance.
example : ¬ Fills (reduce (2, [[0, 1, 2], [2, 3, 4]])) := by
  rw [← reduce_iff]
  rintro ⟨-, sub, hsub, h⟩
  obtain ⟨s, ⟨hs, h5⟩, -⟩ := h 5 (by decide)
  have := hsub.subset hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl <;> simp at h5

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainFilling
