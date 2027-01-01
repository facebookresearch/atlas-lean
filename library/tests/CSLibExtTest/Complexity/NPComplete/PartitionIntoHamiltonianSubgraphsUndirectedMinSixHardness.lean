/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSixHardness

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSix

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec partitionIntoHamiltonianSubgraphsUndirectedMinSixDec :=
  satDec_polyManyOneRed_partitionIntoHamiltonianSubgraphsUndirectedMinSix

-- An empty cover gives the empty graph. Oversized universes and malformed triples are rejected.
example : reduce (0, []) = (0, []) := by decide

example : reduce (1000000, [[0, 1, 2]]) = reject ∧ reduce (1, [[0, 1, 1]]) = reject ∧
    reduce (1, [[0, 1, 3]]) = reject ∧ reduce (1, [[0, 1]]) = reject := by decide

-- Three bridges and three ten-cycles. The third link returns to the first cycle.
example : let g := reduce (1, [[0, 1, 2]])
    g.1 = 39 ∧ g.2.length = 51 ∧ (31, 9) ∈ g.2 ∧ (37, 6) ∈ g.2 := by decide

-- Two copies of the same row count as one covering value, not two different sets.
example : PartitionIntoHamiltonianSubgraphsUndirectedMinSixFeasible
    (reduce (1, [[0, 1, 2], [0, 1, 2]])) := by
  refine ((reduce_correct _).mp ⟨?_, ?_⟩).2
  · unfold ExactCoverBy3Sets.WellFormed
    decide
  · refine ⟨_, List.Sublist.refl _, fun x hx => ⟨[0, 1, 2], ?_, ?_⟩⟩
    · simp
      omega
    · simp

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSix
