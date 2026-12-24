/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ClickomaniaHardness
meta import all CSLibExt.Complexity.NPComplete.ClickomaniaHardness

/-!
# Tests for the reduction to CLICKOMANIA
-/

namespace CSLibExtTest.Complexity.NPComplete.ClickomaniaHardness

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.Clickomania

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec clickomaniaDec :=
  satDec_polyManyOneRed_clickomania

-- One candidate set for three elements gives seven columns of `4 * unit 1 = 72` blocks. In the left
-- column of the element `0` the set `{0, 1, 2}` has `18 + 3 + 1` blocks of color `0`.
#guard (reduce (1, [[0, 1, 2]])).map List.length == List.replicate 7 72
#guard (reduce (1, [[0, 1, 2]])).map (List.count 0) == [18, 22, 18, 22, 18, 22, 18]
#guard (reduce (1, [[0, 1, 2]])).map (List.count 1) == [21, 18, 21, 18, 21, 18, 21]
#guard ((reduce (1, [[0, 1, 2]])).getD 1 []).filter (2 < ·) == [3, 4]
#guard ((reduce (1, [[0, 1, 2]])).getD 2 []).filter (2 < ·) == [4, 3]

-- Without elements the board is one column with two runs.
#guard reduce (0, []) == [List.replicate 8 0 ++ List.replicate 16 1]

-- Malformed instances and instances with fewer than `q` candidate sets give the empty board, which
-- is not well formed.
#guard reduce (1, [[0, 1]]) == []
#guard reduce (1, [[0, 1, 1]]) == []
#guard reduce (1, [[0, 1, 3]]) == []
#guard reduce (1, []) == []

example : ¬ WellFormed [] := fun h => h.1 rfl

-- The board of a set that covers all elements can be solved.
example : ClickomaniaFeasible (reduce (1, [[0, 1, 2]])) := by
  refine ((reduce_correct _).1 ⟨by simp [ExactCoverBy3Sets.WellFormed], ?_⟩).2
  refine ⟨[[0, 1, 2]], .refl _, fun x hx => ⟨[0, 1, 2], ?_, fun s hs => by simpa using hs.1⟩⟩
  have : x = 0 ∨ x = 1 ∨ x = 2 := by dsimp only at hx; omega
  simpa using this

-- The sets `{0, 1, 2}` and `{2, 3, 4}` leave the element `5` uncovered, so their board, although
-- well formed, cannot be solved.
example : WellFormed (reduce (2, [[0, 1, 2], [2, 3, 4]])) ∧
    ¬ ClickomaniaFeasible (reduce (2, [[0, 1, 2], [2, 3, 4]])) := by
  have h : check (2, [[0, 1, 2], [2, 3, 4]]) := by decide
  have hw : WellFormed (reduce (2, [[0, 1, 2], [2, 3, 4]])) := by
    rw [reduce, ite_eq_left h]
    exact wellFormed_board (by decide) (by decide)
  refine ⟨hw, fun hf => ?_⟩
  obtain ⟨-, sub, hsub, h⟩ := (reduce_correct _).2 ⟨hw, hf⟩
  obtain ⟨s, ⟨hs, h5⟩, -⟩ := h 5 (by decide)
  have := hsub.subset hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl <;> simp at h5

end CSLibExtTest.Complexity.NPComplete.ClickomaniaHardness
