/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular

open SimpleGraph
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (k : ℕ) (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitRegularDec k (bitEncode i) = true ↔
      WellFormed k i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitRegularDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- Two disjoint triangles, on `0, 1, 2` and on `3, 4, 5`. -/
private abbrev twoTriangles : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)])

open Classical in
/-- Every vertex of the triangle has the other two as neighbours. -/
private theorem triangle_regular : (Graph triangle).IsRegularOfDegree 2 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  have : (Graph triangle).neighborFinset v = Finset.univ.erase v := by
    ext w
    rw [mem_neighborFinset]
    fin_cases v <;> fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [this]
  simp

open Classical in
/-- Every vertex of two disjoint triangles has the other two vertices of its triangle as
neighbours. -/
private theorem twoTriangles_regular : (Graph twoTriangles).IsRegularOfDegree 2 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  have : (Graph twoTriangles).neighborFinset v =
      Finset.univ.filter (fun w => w ≠ v ∧ ((w : ℕ) < 3 ↔ (v : ℕ) < 3)) := by
    ext w
    rw [mem_neighborFinset]
    fin_cases v <;> fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [this]
  fin_cases v <;> decide

/-- The triangle is well formed for `k = 2`. -/
private theorem triangle_wellFormed : WellFormed 2 triangle :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, triangle_regular⟩

/-- Two disjoint triangles are well formed for `k = 2`. -/
private theorem twoTriangles_wellFormed : WellFormed 2 twoTriangles :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, twoTriangles_regular⟩

/-- The triangle is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- A walk that starts in the first triangle stays in it. -/
private theorem twoTriangles_walk_stays {u v : Fin 6} (p : (Graph twoTriangles).Walk u v) :
    (u : ℕ) < 3 → (v : ℕ) < 3 := by
  induction p with
  | nil => exact id
  | @cons a b _ h _ ih =>
    intro ha
    apply ih
    revert h ha
    fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Two disjoint triangles are not Hamiltonian: the graph is not connected. -/
private theorem twoTriangles_not_feasible : ¬ HamiltonianCycleUndirectedFeasible twoTriangles := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 0 3
  exact absurd (twoTriangles_walk_stays p (by decide)) (by decide)

open Classical in
/-- Vertex `0` of the triangle has degree two, not three. -/
private theorem triangle_not_cubic : ¬ (Graph triangle).IsRegularOfDegree 3 := by
  intro h
  have := h 0
  rw [triangle_regular 0] at this
  exact absurd this (by decide)

/-- The decision problem with `k = 2` accepts the encoding of the triangle. -/
example : hamiltonianCircuitRegularDec 2 (bitEncode triangle) = true := by
  simp [hamiltonianCircuitRegularDec, bitDecode_bitEncode, triangle_wellFormed, triangle_feasible]

/-- It rejects the encoding of two disjoint triangles, a well-formed `2`-regular graph with no
Hamiltonian cycle. -/
example : hamiltonianCircuitRegularDec 2 (bitEncode twoTriangles) = false := by
  simp [hamiltonianCircuitRegularDec, bitDecode_bitEncode, twoTriangles_not_feasible]

/-- With `k = 3` it rejects the triangle, which is Hamiltonian but `2`-regular: only the degree
condition rejects it. -/
example : HamiltonianCycleUndirectedFeasible triangle ∧
    hamiltonianCircuitRegularDec 3 (bitEncode triangle) = false := by
  have hw : ¬ WellFormed 3 triangle := fun h => triangle_not_cubic h.2
  exact ⟨triangle_feasible, by simp [hamiltonianCircuitRegularDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has an edge listed in both
directions. -/
example : ¬ WellFormed 2 (3, [(0, 1), (1, 0)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example (k : ℕ) : hamiltonianCircuitRegularDec k [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitRegularDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular
