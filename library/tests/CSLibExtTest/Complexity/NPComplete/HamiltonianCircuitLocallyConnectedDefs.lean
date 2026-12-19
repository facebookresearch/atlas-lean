/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitLocallyConnectedDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitLocallyConnectedDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- Two disjoint triangles, on `0, 1, 2` and on `3, 4, 5`. -/
private abbrev twoTriangles : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)])

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- A neighbourhood with a vertex, any two distinct vertices of which are adjacent, induces a
connected graph. -/
private theorem connected_of_clique {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n}
    (hw : G.Adj v w) (h : ∀ a b, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) :
    (G.induce (G.neighborSet v)).Connected := by
  have : Nonempty (G.neighborSet v) := ⟨⟨w, hw⟩⟩
  refine Connected.mk fun a b => ?_
  by_cases hab : a = b
  · rw [hab]
  · have hadj : (G.induce (G.neighborSet v)).Adj a b :=
      h a.1 b.1 a.2 b.2 fun h' => hab (Subtype.ext h')
    exact hadj.reachable

/-- The triangle is locally connected: each neighbourhood is an edge. -/
private theorem triangle_wellFormed : WellFormed triangle := by
  have hc : ∀ v a b : Fin 3, (Graph triangle).Adj v a → (Graph triangle).Adj v b → a ≠ b →
      (Graph triangle).Adj a b := by
    intro v a b
    fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, fun v => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, (Graph triangle).Adj v w := by
    fin_cases v
    · exact ⟨1, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨2, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨0, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  exact connected_of_clique hw (hc v)

/-- Two disjoint triangles are locally connected: each neighbourhood is an edge. -/
private theorem twoTriangles_wellFormed : WellFormed twoTriangles := by
  have hc : ∀ v a b : Fin 6, (Graph twoTriangles).Adj v a → (Graph twoTriangles).Adj v b →
      a ≠ b → (Graph twoTriangles).Adj a b := by
    intro v a b
    fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, fun v => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, (Graph twoTriangles).Adj v w := by
    fin_cases v
    · exact ⟨1, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨2, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨0, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨4, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨5, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨3, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  exact connected_of_clique hw (hc v)

/-- The square is not locally connected: the neighbours `1` and `3` of `0` are not adjacent, so
the neighbourhood of `0` induces two isolated vertices. -/
private theorem square_not_locallyConnected :
    ¬ ((Graph square).induce ((Graph square).neighborSet 0)).Connected := by
  intro h
  have h1 : (1 : Fin 4) ∈ (Graph square).neighborSet 0 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h3 : (3 : Fin 4) ∈ (Graph square).neighborSet 0 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  obtain ⟨p⟩ := h.preconnected ⟨1, h1⟩ ⟨3, h3⟩
  cases p with
  | @cons _ x _ hadj _ =>
    obtain ⟨x, hx⟩ := x
    change (Graph square).Adj 1 x at hadj
    change (Graph square).Adj 0 x at hx
    revert hadj hx
    fin_cases x <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- An isolated vertex makes the instance malformed: its empty neighbourhood is not connected,
since Mathlib's `Connected` asks for a vertex. -/
example : ¬ WellFormed (4, [(0, 1), (1, 2), (2, 0)]) := by
  rintro ⟨-, h⟩
  obtain ⟨⟨x, hx⟩⟩ := (h 3).nonempty
  revert hx
  fin_cases x <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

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

/-- The decision problem accepts the encoding of the triangle. -/
example : hamiltonianCircuitLocallyConnectedDec (bitEncode triangle) = true := by
  simp [hamiltonianCircuitLocallyConnectedDec, bitDecode_bitEncode, triangle_wellFormed,
    triangle_feasible]

/-- It rejects the encoding of two disjoint triangles, a well-formed locally connected graph with
no Hamiltonian cycle. -/
example : WellFormed twoTriangles ∧
    hamiltonianCircuitLocallyConnectedDec (bitEncode twoTriangles) = false :=
  ⟨twoTriangles_wellFormed, by
    simp [hamiltonianCircuitLocallyConnectedDec, bitDecode_bitEncode, twoTriangles_not_feasible]⟩

/-- It rejects the square, which is Hamiltonian but not locally connected: only well formedness
rejects it. -/
example : HamiltonianCycleUndirectedFeasible square ∧
    hamiltonianCircuitLocallyConnectedDec (bitEncode square) = false := by
  have hw : ¬ WellFormed square := fun h => square_not_locallyConnected (h.2 0)
  exact ⟨square_feasible, by simp [hamiltonianCircuitLocallyConnectedDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitLocallyConnectedDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitLocallyConnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected
