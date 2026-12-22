/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitChordalGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitChordalGraphsDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The edge `0 - 1` with a third, isolated vertex `2`. -/
private abbrev edgeAndPoint : HamiltonianCycleUndirectedInstance := (3, [(0, 1)])

/-- The square `0 - 1 - 2 - 3 - 0`, a cycle of length four. -/
private abbrev square : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- A graph on three vertices has no induced cycle of length at least four: such a cycle needs
four distinct vertices. -/
private theorem chordal_of_three (E : List (ℕ × ℕ)) :
    ∀ k, 4 ≤ k → ¬ (cycleGraph k).IsIndContained (Graph (3, E)) := by
  rintro k hk ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The triangle is well formed. -/
private theorem triangle_wellFormed : WellFormed triangle :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, chordal_of_three _⟩

/-- The edge with an isolated vertex is well formed. -/
private theorem edgeAndPoint_wellFormed : WellFormed edgeAndPoint :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, chordal_of_three _⟩

/-- The square is not chordal: the identity embeds the cycle of length four as an induced
subgraph. -/
private theorem square_not_chordal : (cycleGraph 4).IsIndContained (Graph square) :=
  ⟨{ toFun := id
     inj' := fun _ _ h => h
     map_rel_iff' := by
       intro a b
       fin_cases a <;> fin_cases b <;>
         simp [cycleGraph_adj, Graph, Cslib.Complexity.Karp.edgeGraph] <;> decide }⟩

/-- The triangle is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The square is feasible, with the Hamiltonian cycle `0, 1, 2, 3, 0`. -/
private theorem square_feasible : HamiltonianCycleUndirectedFeasible square := by
  have h01 : (Graph square).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph square).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h23 : (Graph square).Adj 2 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h30 : (Graph square).Adj 3 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by decide, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- A walk that starts at the isolated vertex `2` never leaves it. -/
private theorem edgeAndPoint_walk_stays {u v : Fin 3} (p : (Graph edgeAndPoint).Walk u v) :
    u = 2 → v = 2 := by
  induction p with
  | nil => exact id
  | cons h _ _ =>
    rintro rfl
    revert h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The edge with an isolated vertex is not Hamiltonian: it is not connected. -/
private theorem edgeAndPoint_not_feasible : ¬ HamiltonianCycleUndirectedFeasible edgeAndPoint := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 2 0
  exact absurd (edgeAndPoint_walk_stays p rfl) (by decide)

/-- The decision problem accepts the encoding of the triangle. -/
example : hamiltonianCircuitChordalGraphsDec (bitEncode triangle) = true := by
  simp [hamiltonianCircuitChordalGraphsDec, bitDecode_bitEncode, triangle_wellFormed,
    triangle_feasible]

/-- It rejects the encoding of a well-formed chordal graph with no Hamiltonian cycle. -/
example : WellFormed edgeAndPoint ∧
    hamiltonianCircuitChordalGraphsDec (bitEncode edgeAndPoint) = false :=
  ⟨edgeAndPoint_wellFormed, by
    simp [hamiltonianCircuitChordalGraphsDec, bitDecode_bitEncode, edgeAndPoint_not_feasible]⟩

/-- It rejects the square, which is Hamiltonian but has an induced four-cycle: only well
formedness rejects it. -/
example : HamiltonianCycleUndirectedFeasible square ∧
    hamiltonianCircuitChordalGraphsDec (bitEncode square) = false := by
  have hw : ¬ WellFormed square := fun h => h.2 4 le_rfl square_not_chordal
  exact ⟨square_feasible, by simp [hamiltonianCircuitChordalGraphsDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has a loop. -/
example : ¬ WellFormed (3, [(1, 1)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitChordalGraphsDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitChordalGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs
