/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to DEGREE-BOUNDED CONNECTED SUBGRAPH with a fixed degree bound: tests

The map from graphs to instances, for the degree bound `3`. The path `0 - 1` gets one leaf
hanging from each of its vertices, and the instance it becomes is a yes-instance: its three
edges form a connected subgraph of degree at most `3`. For the degree bound `2` the map adds no
leaves. The one-vertex graph is first replaced by the one-edge graph, and two isolated vertices,
with fewer edges than a Hamiltonian path needs, become a malformed instance. NP-hardness for every
fixed degree bound follows from the reduction.
-/

namespace CSLibExtTest.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete DegreeBoundedConnectedSubgraphFixedD
open DegreeBoundedConnectedSubgraph (DegreeBoundedConnectedSubgraphInstance)
open Cslib.Complexity

-- The path `0 - 1`, for the degree bound `3`: the leaves `0` and `1` hang from the vertices of the
-- path, which become `2` and `3`.
example : expand 3 (2, [(0, 1)]) = (4, [(2, 0), (3, 1), (2, 3)], 3, 1) := by decide

-- The instance of the path is a yes-instance: its three edges are connected, and no vertex of the
-- four has more than three neighbours.
example : degreeBoundedConnectedSubgraphFixedDDec 3
    (bitEncode ((4, [(2, 0), (3, 1), (2, 3)], 3, 1) : DegreeBoundedConnectedSubgraphInstance)) =
      true := by
  simp only [degreeBoundedConnectedSubgraphFixedDDec, bitDecode_bitEncode, decide_eq_true_eq]
  have h20 : (Cslib.Complexity.Karp.edgeGraph 4 [(2, 0), (3, 1), (2, 3)]).Adj 2 0 := by
    simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have h31 : (Cslib.Complexity.Karp.edgeGraph 4 [(2, 0), (3, 1), (2, 3)]).Adj 3 1 := by
    simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have h23 : (Cslib.Complexity.Karp.edgeGraph 4 [(2, 0), (3, 1), (2, 3)]).Adj 2 3 := by
    simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have hr : ∀ u : Fin 4,
      (Cslib.Complexity.Karp.edgeGraph 4 [(2, 0), (3, 1), (2, 3)]).Reachable u 2 := by
    intro u
    fin_cases u
    · exact h20.reachable.symm
    · exact h31.reachable.symm.trans h23.reachable.symm
    · exact SimpleGraph.Reachable.refl _
    · exact h23.reachable.symm
  refine ⟨⟨by unfold DegreeBoundedConnectedSubgraph.WellFormed; decide, rfl⟩,
    [(2, 0), (3, 1), (2, 3)], List.Sublist.refl _, by decide,
    ⟨fun u v => (hr u).trans (hr v).symm⟩, fun v => ?_⟩
  classical
  have h := (Cslib.Complexity.Karp.edgeGraph 4 [(2, 0), (3, 1), (2, 3)]).degree_lt_card_verts v
  simp only [Fintype.card_fin] at h
  change (Cslib.Complexity.Karp.edgeGraph 4 [(2, 0), (3, 1), (2, 3)]).degree v ≤ 3
  convert Nat.le_of_lt_succ h using 2

-- For the degree bound `2` there are no leaves: the path `0 - 1` keeps its two vertices and its
-- edge.
example : expand 2 (2, [(0, 1)]) = (2, [(0, 1)], 2, 1) := by decide

-- The one-vertex graph becomes the one-edge graph.
example : prep (1, []) = (2, [(0, 1)]) := by decide

-- Two isolated vertices have fewer edges than a Hamiltonian path needs: the map sends them to an
-- instance without vertices, which is malformed.
example : expand 3 (2, []) = (0, [], 3, 1) := by decide

example : degreeBoundedConnectedSubgraphFixedDDec 3
    (bitEncode ((0, [], 3, 1) : DegreeBoundedConnectedSubgraphInstance)) = false := by
  simp [degreeBoundedConnectedSubgraphFixedDDec, WellFormed,
    DegreeBoundedConnectedSubgraph.WellFormed]

-- SAT reduces to the problem for the degree bound `3`, so it is NP-hard.
example : NPHard (degreeBoundedConnectedSubgraphFixedDDec 3) :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    (satDec_polyManyOneRed_degreeBoundedConnectedSubgraphFixedD 3 (by norm_num))

end CSLibExtTest.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDHardness
