/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThicknessHardness
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar

/-! # Tests for HAMILTONIAN CIRCUIT on graphs of bounded thickness -/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThickness

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (hamiltonianCircuitThicknessDec 1) :=
  satDec_polyManyOneRed_hamiltonianCircuitThickness 1 le_rfl

/-- The triangle on `0, 1, 2`, with the edge list of `CompleteGraphFour.triangle_isPlanar`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The triangle is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The triangle is accepted for every bound `k ≥ 1`: one layer holds its planar drawing. -/
example (k : ℕ) (hk : 1 ≤ k) : hamiltonianCircuitThicknessDec k (bitEncode triangle) = true := by
  have hw : HamiltonianCircuitThickness.WellFormed k triangle :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      GraphThickness.GraphThicknessFeasible.of_isPlanar hk CompleteGraphFour.triangle_isPlanar⟩
  simp [hamiltonianCircuitThicknessDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- With no layers there is nowhere to put even one edge. -/
example : ¬ HamiltonianCircuitThickness.WellFormed 0 triangle := by
  rintro ⟨_, ⟨f, _⟩⟩
  exact Fin.elim0 (f ⟨0, by decide⟩)

/-- A circuit needs at least three vertices, whatever the thickness bound. -/
example (k : ℕ) : hamiltonianCircuitThicknessDec k
    (bitEncode ((2, [(0, 1)]) : HamiltonianCycleUndirectedInstance)) = false := by
  simp [hamiltonianCircuitThicknessDec, bitDecode_bitEncode, HamiltonianCycleUndirectedFeasible]

/-- The instance without vertices is rejected. -/
example (k : ℕ) : hamiltonianCircuitThicknessDec k
    (bitEncode ((0, []) : HamiltonianCycleUndirectedInstance)) = false := by
  simp [hamiltonianCircuitThicknessDec, bitDecode_bitEncode, HamiltonianCycleUndirectedFeasible]

/-- A lone continuation bit is a truncated instance encoding. -/
example (k : ℕ) : hamiltonianCircuitThicknessDec k [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitThicknessDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThickness
