/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuitDefs

namespace MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit

open _root_.SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The triangle on the vertices `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The triangle with its first edge listed in both directions. -/
private abbrev triangleDoubled : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 0), (1, 2), (2, 0)])

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : HamiltonianCycleUndirectedInstance) :
    locallyConnectedHamiltonianCircuitDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [locallyConnectedHamiltonianCircuitDec, bitDecode_bitEncode]

/-- In a complete graph every nonempty set of vertices induces a connected graph. -/
private theorem complete_induce_connected {V : Type} (G : SimpleGraph V)
    (hG : ∀ a b, a ≠ b → G.Adj a b) (S : Set V) (hS : S.Nonempty) : (G.induce S).Connected := by
  have : Nonempty S := hS.to_subtype
  refine ⟨fun u w => ?_⟩
  by_cases h : u = w
  · rw [h]
  · exact Adj.reachable (hG _ _ fun e => h (Subtype.ext e))

/-- Adjacency in the triangle, with or without the doubled edge, is just distinctness. -/
private theorem triangle_adj (E : List (ℕ × ℕ)) (hE : E = triangle.2 ∨ E = triangleDoubled.2)
    (a b : Fin 3) : (Graph (3, E)).Adj a b ↔ a ≠ b := by
  rcases hE with rfl | rfl <;>
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] <;> revert a b <;> decide

/-- The triangle is locally connected: each neighbourhood is an edge. -/
private theorem triangle_local (E : List (ℕ × ℕ)) (hE : E = triangle.2 ∨ E = triangleDoubled.2)
    (v : Fin 3) : ((Graph (3, E)).induce ((Graph (3, E)).neighborSet v)).Connected := by
  have h := triangle_adj E hE
  refine complete_induce_connected _ (fun a b hab => (h a b).mpr hab) _ ⟨v + 1, (h v _).mpr ?_⟩
  fin_cases v <;> decide

/-- The closed walk `0, 1, 2, 0` around a graph whose edges include those of the triangle. -/
private def triangleWalk (E : List (ℕ × ℕ)) (h01 : (Graph (3, E)).Adj 0 1)
    (h12 : (Graph (3, E)).Adj 1 2) (h20 : (Graph (3, E)).Adj 2 0) :
    (Graph (3, E)).Walk 0 0 :=
  .cons h01 (.cons h12 (.cons h20 .nil))

/-- The triangle, with or without the doubled edge, is feasible. -/
private theorem triangle_feasible (E : List (ℕ × ℕ)) (hE : E = triangle.2 ∨ E = triangleDoubled.2) :
    HamiltonianCycleUndirectedFeasible (3, E) := by
  have h a b := triangle_adj E hE a b
  refine ⟨le_rfl, fun _ => ⟨0, triangleWalk E ((h 0 1).mpr (by decide)) ((h 1 2).mpr (by decide))
    ((h 2 0).mpr (by decide)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, ?_⟩
  · simp [triangleWalk, Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
  · simp [triangleWalk]

open Classical in
/-- On at most eight vertices every degree is below `8`, hence at most `7`. -/
private theorem degree_le_seven {n : ℕ} (hn : n ≤ 8) (E : List (ℕ × ℕ)) (v : Fin n) :
    (Graph (n, E)).degree v ≤ 7 := by
  have := (Graph (n, E)).degree_lt_card_verts v
  simp only [Fintype.card_fin] at this
  omega

/-- The decision problem accepts the triangle. -/
example : locallyConnectedHamiltonianCircuitDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, degree_le_seven (by decide) _,
      triangle_local _ (Or.inl rfl)⟩
  simp [locallyConnectedHamiltonianCircuitDec, bitDecode_bitEncode, hw,
    triangle_feasible _ (Or.inl rfl)]

/-- The edge on two vertices is locally connected, so well formed; it is rejected because a
Hamiltonian circuit needs `3 ≤ n`. -/
example : WellFormed (2, [(0, 1)]) ∧
    locallyConnectedHamiltonianCircuitDec
      (bitEncode ((2, [(0, 1)]) : HamiltonianCycleUndirectedInstance)) = false := by
  have hadj : ∀ a b : Fin 2, a ≠ b → (Graph (2, [(0, 1)])).Adj a b := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    decide
  have hw : WellFormed (2, [(0, 1)]) := by
    refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      degree_le_seven (by decide) _,
      fun v => complete_induce_connected _ hadj _ ⟨v + 1, hadj _ _ ?_⟩⟩
    fin_cases v <;> decide
  have hf : ¬ HamiltonianCycleUndirectedFeasible (2, [(0, 1)]) := fun h => absurd h.1 (by decide)
  exact ⟨hw, by simp [locallyConnectedHamiltonianCircuitDec, bitDecode_bitEncode, hf]⟩

/-- Mathlib's `Connected` includes nonemptiness, so the empty neighbourhood of an isolated
vertex is not connected: the one-vertex graph is malformed. -/
example : ¬ WellFormed (1, []) := by
  rintro ⟨-, -, h⟩
  obtain ⟨⟨w, hw⟩⟩ := (h 0).nonempty
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hw

/-- The triangle plus an isolated vertex `3` is malformed for the same reason. -/
example : ¬ WellFormed ((4, [(0, 1), (1, 2), (2, 0)]) : HamiltonianCycleUndirectedInstance) := by
  rintro ⟨-, -, h⟩
  obtain ⟨⟨w, hw⟩⟩ := (h 3).nonempty
  revert w
  simp only [mem_neighborSet, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
  decide

/-- The doubled triangle is feasible and locally connected, but its edge list is malformed, so the
decision problem rejects it. -/
example : HamiltonianCycleUndirectedFeasible triangleDoubled ∧
    locallyConnectedHamiltonianCircuitDec (bitEncode triangleDoubled) = false := by
  have hw : ¬ WellFormed triangleDoubled :=
    fun h => absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)
  exact ⟨triangle_feasible _ (Or.inr rfl),
    by simp [locallyConnectedHamiltonianCircuitDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : locallyConnectedHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [locallyConnectedHamiltonianCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit
