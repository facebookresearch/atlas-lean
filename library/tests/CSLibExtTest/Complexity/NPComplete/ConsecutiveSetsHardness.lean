/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConsecutiveSetsHardness
meta import all CSLibExt.Complexity.NPComplete.ConsecutiveSetsHardness
meta import MathlibExt.Computability.Complexity

/-!
# Tests for the reduction to CONSECUTIVE SETS
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveSetsHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec consecutiveSetsDec :=
  satDec_polyManyOneRed_consecutiveSets

-- The path `0 - 1 - 2`: symbols `0, 2, 4` for the vertices and `1, 3` for the edges, alphabet
-- size `4 m + 3 = 11` and bound `2 m + 1 = 5`.
#guard reduce (bitEncode ((3, [(0, 1), (1, 2)]) : HamiltonianPathUndirectedInstance)) ==
  bitEncode ((11, [[0, 1], [2, 1, 3], [4, 3]], 5) : ConsecutiveSetsInstance)

-- The string of the path `0, 1, 2` meets the bound.
example :
    ConsecutiveSetsFeasible ((11, [[0, 1], [2, 1, 3], [4, 3]], 5) : ConsecutiveSetsInstance) := by
  refine ⟨[0, 1, 2, 3, 4], by decide, by decide, fun S hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl
  · exact ⟨[0, 1], by decide, by decide⟩
  · exact ⟨[1, 2, 3], by decide, by decide⟩
  · exact ⟨[3, 4], by decide, by decide⟩

-- A vertex without edges keeps its own symbol only, and isolated vertices are kept up to
-- `n ≤ 2 m + 1`.
#guard reduce (bitEncode ((3, [(0, 1)]) : HamiltonianPathUndirectedInstance)) ==
  bitEncode ((7, [[0, 1], [2, 1], [4]], 3) : ConsecutiveSetsInstance)

-- One vertex and no edges.
#guard reduce (bitEncode ((1, []) : HamiltonianPathUndirectedInstance)) ==
  bitEncode ((3, [[0]], 1) : ConsecutiveSetsInstance)

-- Malformed inputs and graphs with more than `2 m + 1` vertices go to the fixed no-instance.
#guard reduce (bitEncode ((0, []) : HamiltonianPathUndirectedInstance)) == bitEncode noInst
#guard reduce (bitEncode ((2, [(0, 1), (0, 1)]) : HamiltonianPathUndirectedInstance)) ==
  bitEncode noInst
#guard reduce (bitEncode ((2, [(0, 1), (1, 0)]) : HamiltonianPathUndirectedInstance)) ==
  bitEncode noInst
#guard reduce (bitEncode ((1, [(0, 0)]) : HamiltonianPathUndirectedInstance)) == bitEncode noInst
#guard reduce (bitEncode ((2, [(0, 2)]) : HamiltonianPathUndirectedInstance)) == bitEncode noInst
#guard reduce (bitEncode ((4, [(0, 1)]) : HamiltonianPathUndirectedInstance)) == bitEncode noInst
#guard reduce [true] == bitEncode noInst

-- The fixed no-instance is rejected: its bound is `0`.
example : ¬ WellFormed noInst := fun h => by simp [noInst] at h; exact absurd h.2 (by decide)

end CSLibExtTest.Complexity.NPComplete.ConsecutiveSetsHardness
