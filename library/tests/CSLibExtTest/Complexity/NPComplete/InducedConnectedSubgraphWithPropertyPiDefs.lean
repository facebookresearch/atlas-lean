/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPiDefs

namespace MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (Φ : GraphProperty) (i : InducedSubgraphWithPropertyPiInstance) :
    inducedConnectedSubgraphWithPropertyPiDec Φ (bitEncode i) = true ↔
      WellFormed i ∧ InducedConnectedSubgraphWithPropertyPiFeasible Φ i := by
  simp [inducedConnectedSubgraphWithPropertyPiDec, bitDecode_bitEncode]

/-- The property that every graph has. -/
private abbrev anyGraph : GraphProperty := fun _ _ => True

/-- The property that no graph has. -/
private abbrev noGraph : GraphProperty := fun _ _ => False

/-- The single edge `0 - 1`, asking for at least two vertices. -/
private abbrev edge : InducedSubgraphWithPropertyPiInstance := (2, [(0, 1)], 2)

/-- Two vertices and no edge, asking for at least two vertices. -/
private abbrev empty2 : InducedSubgraphWithPropertyPiInstance := (2, [], 2)

/-- The instance `edge` is well formed. -/
example : WellFormed edge := by unfold WellFormed SimpleEdgeList; decide

/-- The instance `empty2` is well formed. -/
example : WellFormed empty2 := by unfold WellFormed SimpleEdgeList; decide

/-- The property that every graph has is not connected-nontrivial: it holds for every connected
graph. -/
example : ¬ IsConnectedNontrivial anyGraph := fun ⟨_, _, _, _, h⟩ => h trivial

/-- Both vertices of the single edge induce a connected graph. -/
private theorem edge_feasible : InducedConnectedSubgraphWithPropertyPiFeasible anyGraph edge := by
  refine ⟨2, le_rfl, Function.Embedding.refl _, Connected.mk fun u v => ?_, trivial⟩
  have h : ((Graph edge).comap (Function.Embedding.refl (Fin 2))).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  fin_cases u <;> fin_cases v
  · rfl
  · exact h.reachable
  · exact h.symm.reachable
  · rfl

/-- Without edges no two vertices induce a connected graph. -/
private theorem empty2_not_feasible :
    ¬ InducedConnectedSubgraphWithPropertyPiFeasible anyGraph empty2 := by
  rintro ⟨m, hm, f, hconn, -⟩
  change 2 ≤ m at hm
  obtain ⟨p⟩ := hconn.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
  cases p with
  | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The property is part of feasibility: with the property that no graph has, even the single
edge is infeasible. -/
example : ¬ InducedConnectedSubgraphWithPropertyPiFeasible noGraph edge :=
  fun ⟨_, _, _, _, h⟩ => h

/-- The decision problem accepts the encoding of the single edge. -/
example : inducedConnectedSubgraphWithPropertyPiDec anyGraph (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed SimpleEdgeList; decide
  simp [inducedConnectedSubgraphWithPropertyPiDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of `empty2`, a well-formed instance with no connected induced subgraph
on two vertices. -/
example : inducedConnectedSubgraphWithPropertyPiDec anyGraph (bitEncode empty2) = false := by
  simp [inducedConnectedSubgraphWithPropertyPiDec, bitDecode_bitEncode, empty2_not_feasible]

/-- It rejects a malformed feasible instance: with `K = 0` a single vertex induces a connected
graph, and only the requirement `0 < K` rejects it. -/
example : InducedConnectedSubgraphWithPropertyPiFeasible anyGraph (2, [], 0) ∧
    inducedConnectedSubgraphWithPropertyPiDec anyGraph
      (bitEncode ((2, [], 0) : InducedSubgraphWithPropertyPiInstance)) = false := by
  have hw : ¬ WellFormed ((2, [], 0) : InducedSubgraphWithPropertyPiInstance) := by
    unfold WellFormed SimpleEdgeList; decide
  refine ⟨⟨1, by decide, ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩,
    Connected.mk fun u v => by rw [Subsingleton.elim u v], trivial⟩, ?_⟩
  simp [inducedConnectedSubgraphWithPropertyPiDec, bitDecode_bitEncode, hw]

/-- Malformed: `K = 3` exceeds the two vertices. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : InducedSubgraphWithPropertyPiInstance) := by
  unfold WellFormed SimpleEdgeList; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (Φ : GraphProperty) : inducedConnectedSubgraphWithPropertyPiDec Φ [true] = false := by
  have h : bitDecode (α := InducedSubgraphWithPropertyPiInstance) [true] = none := rfl
  simp [inducedConnectedSubgraphWithPropertyPiDec, h]

end MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi
