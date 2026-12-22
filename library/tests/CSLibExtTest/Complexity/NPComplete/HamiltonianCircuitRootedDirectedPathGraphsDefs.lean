/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRootedDirectedPathGraphsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRootedDirectedPathGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion
  (IsRootedDirectedPathGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitRootedDirectedPathGraphsDec (bitEncode i) = true ↔ WellFormed i ∧
        HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitRootedDirectedPathGraphsDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : HamiltonianCycleUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose distinct vertices are all adjacent is a rooted directed path graph: every vertex
gets the one-vertex path at the root of the one-vertex tree. -/
private theorem isRootedDirectedPathGraph_of_complete {n : ℕ} (H : SimpleGraph (Fin n))
    (hH : ∀ u v, u ≠ v → H.Adj u v) : IsRootedDirectedPathGraph H := by
  refine ⟨1, ⊥, 0, SimpleGraph.IsTree.of_subsingleton, fun _ => {0}, fun _ =>
    ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, by simp, by simp⟩, fun u v huv => ?_⟩
  simp [hH u v huv]

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The triangle is its own Hamiltonian cycle. -/
private theorem triangle_isHamiltonian : (Graph triangle).IsHamiltonian := by
  have a : ∀ u v : Fin 3, (u, v) ∈ [(0, 1), (1, 2), (2, 0)] → (Graph triangle).Adj u v := by
    intro u v h
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  refine fun _ => ⟨0,
      (.cons (a 0 1 (by simp)) (.cons (a 1 2 (by simp)) (.cons (a 2 0 (by simp)) .nil))), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro v
    fin_cases v <;> rfl

/-- The triangle is a rooted directed path graph and Hamiltonian: the decision problem accepts. -/
example : hamiltonianCircuitRootedDirectedPathGraphsDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      isRootedDirectedPathGraph_of_complete _ fun u v huv => by
        rw [graph_adj]
        fin_cases u <;> fin_cases v <;> simp_all⟩
  have hf : HamiltonianCycleUndirectedFeasible triangle := ⟨le_rfl, triangle_isHamiltonian⟩
  simp [hamiltonianCircuitRootedDirectedPathGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The single edge is a rooted directed path graph, but a Hamiltonian circuit needs three
vertices: the decision problem rejects it. -/
example : WellFormed ((2, [(0, 1)]) : HamiltonianCycleUndirectedInstance) ∧
    hamiltonianCircuitRootedDirectedPathGraphsDec (bitEncode ((2, [(0,
        1)]) : HamiltonianCycleUndirectedInstance)) = false := by
  have hf : ¬ HamiltonianCycleUndirectedFeasible ((2, [(0,
      1)]) : HamiltonianCycleUndirectedInstance) := fun h =>
    absurd h.1 (by decide)
  exact ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      isRootedDirectedPathGraph_of_complete _ fun u v huv => by
        rw [graph_adj]
        fin_cases u <;> fin_cases v <;> simp_all⟩,
    by simp [hamiltonianCircuitRootedDirectedPathGraphsDec, bitDecode_bitEncode, hf]⟩

/-- The empty instance is malformed: a HAMILTONIAN CIRCUIT instance needs a vertex. -/
example : ¬ WellFormed ((0, []) : HamiltonianCycleUndirectedInstance) :=
    fun h => absurd h.1.1 (by decide)

/-- A repeated edge is malformed. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2), (0,
    1)]) : HamiltonianCycleUndirectedInstance) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianCircuitRootedDirectedPathGraphsDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitRootedDirectedPathGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRootedDirectedPathGraphs
