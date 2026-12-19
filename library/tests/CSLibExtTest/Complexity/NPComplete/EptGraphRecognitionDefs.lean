/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EptGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EptGraphRecognitionInstance) :
    eptGraphRecognitionDec (bitEncode i) = true ↔ WellFormed i ∧ EptGraphRecognitionFeasible i := by
  simp [eptGraphRecognitionDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph: distinct vertices with the edge listed in either
orientation. -/
private theorem adj_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A walk between distinct vertices starts with an edge at its first vertex. -/
private theorem first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ w, G.Adj u w ∧ s(u, w) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha p => exact ⟨_, ha, by simp⟩

/-- The edge list `[(0, 1)]` on two vertices is the path graph, a tree. -/
private theorem arc_isTree : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsTree := by
  have h : Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = SimpleGraph.pathGraph 2 := by
    ext u v
    rw [adj_iff, SimpleGraph.pathGraph_adj]
    revert u v
    decide
  rw [h]
  exact SimpleGraph.isTree_pathGraph_add_one 1

/-- The edge `0 - 1` is EPT: both vertices take the one edge of the host tree `0 - 1`. -/
private theorem edge_ept : EptGraphRecognitionFeasible (2, [(0, 1)]) := by
  have h01 : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj 0 1 := (adj_iff _ _ _).2 (by decide)
  refine ⟨2, _, fun _ => 0, fun _ => 1, fun _ => h01.toWalk,
    arc_isTree, fun _ => h01.isPath_toWalk, fun u v huv => iff_of_true ?_ ⟨s(0, 1), by simp,
        by simp⟩⟩
  change (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj u v
  rw [adj_iff]
  revert huv
  revert u v
  decide

/-- The decision problem accepts the encoding of the edge `0 - 1`. -/
example : eptGraphRecognitionDec (bitEncode ((2, [(0, 1)]) : EptGraphRecognitionInstance)) =
    true := by
  have hw : WellFormed ((2, [(0, 1)]) : EptGraphRecognitionInstance) := by
    unfold WellFormed; decide
  simp [eptGraphRecognitionDec, bitDecode_bitEncode, hw, edge_ept]

/-- Non-adjacent vertices take edge-disjoint paths: two isolated vertices are EPT with the
one-vertex paths at `0` and `1` of the host tree `0 - 1`. -/
example : EptGraphRecognitionFeasible (2, []) := by
  refine ⟨2, _, fun v => v, fun v => v, fun v => .nil, arc_isTree, fun _ => .nil,
    fun u v _ => iff_of_false ?_ (by simp)⟩
  exact fun h => absurd ((adj_iff _ _ _).1 h).2 (by simp)

/-- Malformed: a loop at `0`. The graph drops it, so the single vertex is EPT and the
feasibility predicate alone accepts the instance. -/
example : EptGraphRecognitionFeasible (1, [(0, 0)]) ∧
    ¬ WellFormed ((1, [(0, 0)]) : EptGraphRecognitionInstance) := by
  refine ⟨⟨1, SimpleGraph.pathGraph 1, fun _ => 0, fun _ => 0, fun _ => .nil,
    SimpleGraph.isTree_pathGraph_add_one 0, fun _ => .nil,
    fun u v huv => absurd (Subsingleton.elim u v) huv⟩, by unfold WellFormed; decide⟩

/-- Malformed: an edge listed twice, and an edge to the vertex `5`. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)]) : EptGraphRecognitionInstance) ∧
    ¬ WellFormed ((2, [(0, 5)]) : EptGraphRecognitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : eptGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := EptGraphRecognitionInstance) [true] = none := rfl
  simp [eptGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition
