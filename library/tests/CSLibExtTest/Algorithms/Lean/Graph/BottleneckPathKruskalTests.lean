/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.BottleneckPathKruskal
meta import CSLibExt.Algorithms.Lean.Graph.BottleneckPathKruskal
meta import CSLibExt.Algorithms.Lean.Graph.Kruskal
meta import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch.Parents.Internal
meta import Batteries.Data.UnionFind.Basic

open Cslib.Algorithms.Lean.Kruskal

/-! # Ranked Kruskal path traversal -/

-- The direct edge is worse in bottleneck order. Vertices 3 and 4 form a separate component.
private def separated : Graph 5 :=
  ⟨[⟨0, 2, 9⟩, ⟨0, 1, 3⟩, ⟨1, 2, 3⟩, ⟨3, 4, 0⟩]⟩

#guard (rankedKruskalPath separated 0 2).ret == some [0, 1, 2]
#guard (rankedKruskalPath separated 2 0).ret == some [2, 1, 0]
#guard (rankedKruskalPath separated 0 4).ret == none
#guard (rankedKruskalPath separated 4 4).ret == some [4]

-- A self-loop and an out-of-range edge cannot be used to construct the path.
private def withInvalid : Graph 3 := ⟨[⟨0, 7, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨1, 2, 2⟩]⟩

#guard (rankedKruskalPath withInvalid 0 2).ret == some [0, 1, 2]

-- Two make-sets, two root visits before union, and two root visits plus a link in union.
private def singleEdge : Graph 2 := ⟨[⟨0, 1, 1⟩]⟩

#guard rankedKruskalUnionFindWork singleEdge == 7

open Cslib.Algorithms.Lean.MinimumSpanningTree

-- There is no real weight to assign to the loop in the simple graph.
private def withLoop : Graph 2 := ⟨[⟨0, 0, 0⟩, ⟨0, 1, 1⟩]⟩

private noncomputable def negativeWeight : (edgeListGraph (validEdges withLoop)).edgeSet → ℝ :=
  fun _ => -1

#guard (rankedKruskalPath withLoop 0 1).ret == some [0, 1]

private theorem negativeWeight_refines : ∀ a ∈ validEdges withLoop, a.source ≠ a.target →
    ∀ b ∈ validEdges withLoop, b.source ≠ b.target →
      edgeWeight negativeWeight s(a.source, a.target) <
        edgeWeight negativeWeight s(b.source, b.target) → a.weight < b.weight := by
  have hv : validEdges withLoop = [⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 1⟩] := by decide
  intro a ha hna b hb hnb hlt
  simp only [hv, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl
  · exact (hna rfl).elim
  rcases hb with rfl | rfl
  · exact (hnb rfl).elim
  · exact (lt_irrefl _ hlt).elim

example (r : ℝ) :
    (weightAtMost (edgeListGraph (kruskal withLoop)) negativeWeight r).Reachable 0 1 ↔
      (weightAtMost (edgeListGraph (validEdges withLoop)) negativeWeight r).Reachable 0 1 :=
  kruskal_reachable_weightAtMost_iff withLoop negativeWeight negativeWeight_refines 0 1 r
