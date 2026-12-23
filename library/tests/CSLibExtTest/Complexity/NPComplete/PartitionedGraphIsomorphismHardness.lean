/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismHardness

/-! # Tests for the reduction from SAT to PARTITIONED GRAPH ISOMORPHISM -/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism

open Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec partitionedGraphIsomorphismDec :=
  satDec_polyManyOneRed_partitionedGraphIsomorphism

-- For the graph with the edge `(0, 1)`, the star has the center `0` and the leaf `6`.
example (N : ℕ) : target N 1 [(0, 1)] = (N, [(0, 6)], N, [(0, 1)], 1) := rfl

-- A missing header, short and long adjacency lists, and more cover vertices than vertices.
example : reduce [] = [] := rfl
example : reduce (encodeKG 1 2 []) = [] := rfl
example : reduce (encodeKG 0 1 [true]) = [] := rfl
example : reduce (encodeKG 1 0 []) = [] := by
  obtain ⟨N, -, -, h⟩ := reduce_encodeKG (k := 1) (n := 0) (bits := []) rfl
  rw [h]
  rfl

-- A graph without edges needs no cover vertex, and its instance still has a part.
example : partitionedGraphIsomorphismDec (reduce (encodeKG 0 2 [false])) = true := by
  rw [← vertexCoverDec_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
  exact ⟨rfl, ∅, rfl, by unfold SimpleGraph.IsVertexCover toGraph; decide⟩

-- Two vertices cover the edges of a triangle, but one vertex does not.
example : partitionedGraphIsomorphismDec (reduce (encodeKG 2 3 [true, true, true])) = true := by
  rw [← vertexCoverDec_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
  exact ⟨rfl, {0, 1}, rfl, by unfold SimpleGraph.IsVertexCover toGraph; decide⟩

example : partitionedGraphIsomorphismDec (reduce (encodeKG 1 3 [true, true, true])) = false := by
  rw [← vertexCoverDec_eq, vertexCoverDec, Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
  unfold SimpleGraph.IsVertexCover toGraph
  decide

end MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism
