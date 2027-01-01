/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ComparabilitySubgraphHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # SAT reduces to COMPARABILITY SUBGRAPH: tests -/

namespace CSLibExtTest.Complexity.NPComplete.ComparabilitySubgraphHardness

open MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph
open MetaMathlibExt.BitstringEncoding

-- The empty graph: only the path between the reference vertex `0` and the extra vertex `1`.
example : target 0 0 [] = (4, [(0, 2), (2, 3), (1, 3)], 3) := by decide

-- One edge: a path for the extra vertex `3`, one for each vertex, and three for the edge.
example : target 2 1 [(0, 1)] = (16, [(2, 4), (4, 5), (3, 5), (0, 6), (6, 7), (2, 7),
    (1, 8), (8, 9), (2, 9), (0, 10), (2, 10), (1, 12), (2, 12), (0, 14), (14, 15), (1, 15)],
    14) := by decide

-- The empty graph has no vertex to choose, and none is asked for.
example : comparabilitySubgraphDec (bitEncode (target 0 0 [])) = true :=
  (target_correct (by decide)).mpr ⟨∅, by decide, by decide, by decide⟩

-- An edge has one independent vertex, but not two.
example : comparabilitySubgraphDec (bitEncode (target 2 1 [(0, 1)])) = true :=
  (target_correct (by decide)).mpr ⟨{0}, by decide, by decide, by decide⟩

example : comparabilitySubgraphDec (bitEncode (target 2 2 [(0, 1)])) = false := by
  rw [Bool.eq_false_iff, ne_eq, target_correct (by decide)]
  rintro ⟨S, hS, hk, h⟩
  obtain rfl : S = {0, 1} := Finset.eq_of_subset_of_card_le
    (fun v hv => by have := hS v hv; simp only [Finset.mem_insert, Finset.mem_singleton]; omega) hk
  exact h (0, 1) (by decide) (by decide) (by decide)

-- The empty graph has no independent vertex: the threshold exceeds the number of edges.
example : ¬ WellFormed (target 0 1 []) := by unfold WellFormed; decide

example : Cslib.Complexity.NPHard comparabilitySubgraphDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_comparabilitySubgraph

end CSLibExtTest.Complexity.NPComplete.ComparabilitySubgraphHardness
