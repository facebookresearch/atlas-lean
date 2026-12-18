/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitSquaresDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSquares

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitSquaresDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitSquaresDec, bitDecode_bitEncode]

/-- Well formedness asks for the GRAPH SQUARE ROOT feasibility predicate of the same instance. -/
example (i : HamiltonianCycleUndirectedInstance) :
    WellFormed i ↔ HamiltonianCycleUndirected.WellFormed i ∧
      ∃ H : SimpleGraph (Fin i.1), H.square = GraphSquareRoot.Graph i :=
  Iff.rfl

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The triangle is the square of the path `0 - 1 - 2`. -/
private theorem triangle_square_root : GraphSquareRoot.GraphSquareRootFeasible triangle := by
  refine ⟨Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)], ?_⟩
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [GraphSquareRoot.Graph, Cslib.Complexity.Karp.edgeGraph, Fin.exists_fin_succ]

/-- The square `0 - 1 - 2 - 3 - 0` is not the square of a graph. A root lies inside it, so it has
neither diagonal; then `0 - 1` and `1 - 2` must be edges of the root, and their common neighbour
`1` would put the diagonal `0 - 2` in its square. -/
private theorem square_not_square_root : ¬ GraphSquareRoot.GraphSquareRootFeasible square := by
  rintro ⟨H, hH⟩
  have hadj : ∀ u v, H.square.Adj u v ↔ (GraphSquareRoot.Graph square).Adj u v :=
    fun u v => by rw [hH]
  have hle : ∀ u v, H.Adj u v → (GraphSquareRoot.Graph square).Adj u v :=
    fun u v h => (hadj u v).1 ⟨H.ne_of_adj h, Or.inl h⟩
  have h02 : ¬ H.Adj 0 2 := fun h => by
    have := hle 0 2 h
    simp [GraphSquareRoot.Graph, Cslib.Complexity.Karp.edgeGraph] at this
  have h13 : ¬ H.Adj 1 3 := fun h => by
    have := hle 1 3 h
    simp [GraphSquareRoot.Graph, Cslib.Complexity.Karp.edgeGraph] at this
  have h01 : H.Adj 0 1 := by
    obtain ⟨-, h | ⟨w, h0w, hw1⟩⟩ :=
      (hadj 0 1).2 (by simp [GraphSquareRoot.Graph, Cslib.Complexity.Karp.edgeGraph])
    · exact h
    · fin_cases w
      · exact (H.ne_of_adj h0w rfl).elim
      · exact (H.ne_of_adj hw1 rfl).elim
      · exact absurd h0w h02
      · exact absurd hw1.symm h13
  have h12 : H.Adj 1 2 := by
    obtain ⟨-, h | ⟨w, h1w, hw2⟩⟩ :=
      (hadj 1 2).2 (by simp [GraphSquareRoot.Graph, Cslib.Complexity.Karp.edgeGraph])
    · exact h
    · fin_cases w
      · exact absurd hw2 h02
      · exact (H.ne_of_adj h1w rfl).elim
      · exact (H.ne_of_adj hw2 rfl).elim
      · exact absurd h1w h13
  have := (hadj 0 2).1 ⟨by decide, Or.inr ⟨1, h01, h12⟩⟩
  simp [GraphSquareRoot.Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- The triangle is well formed. -/
private theorem triangle_wellFormed : WellFormed triangle :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, triangle_square_root⟩

/-- Three vertices and no edge are well formed: the graph is the square of itself. -/
private theorem empty3_wellFormed : WellFormed (3, []) :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
    ⊥, by ext u v; simp [GraphSquareRoot.Graph, Cslib.Complexity.Karp.edgeGraph]⟩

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

/-- Three vertices and no edge are not Hamiltonian: the graph is not connected. -/
private theorem empty3_not_feasible : ¬ HamiltonianCycleUndirectedFeasible (3, []) := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 0 1
  cases p with
  | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The decision problem accepts the encoding of the triangle. -/
example : hamiltonianCircuitSquaresDec (bitEncode triangle) = true := by
  simp [hamiltonianCircuitSquaresDec, bitDecode_bitEncode, triangle_wellFormed, triangle_feasible]

/-- It rejects the encoding of three vertices and no edge, a well-formed square with no
Hamiltonian cycle. -/
example : WellFormed (3, []) ∧
    hamiltonianCircuitSquaresDec (bitEncode ((3, []) : HamiltonianCycleUndirectedInstance)) =
      false :=
  ⟨empty3_wellFormed, by
    simp [hamiltonianCircuitSquaresDec, bitDecode_bitEncode, empty3_not_feasible]⟩

/-- It rejects the square `0 - 1 - 2 - 3 - 0`, which is Hamiltonian but not the square of a
graph: only well formedness rejects it. -/
example : HamiltonianCycleUndirectedFeasible square ∧
    hamiltonianCircuitSquaresDec (bitEncode square) = false := by
  have hw : ¬ WellFormed square := fun h => square_not_square_root h.2
  exact ⟨square_feasible, by simp [hamiltonianCircuitSquaresDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has a loop. -/
example : ¬ WellFormed (2, [(0, 0)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitSquaresDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitSquaresDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSquares
