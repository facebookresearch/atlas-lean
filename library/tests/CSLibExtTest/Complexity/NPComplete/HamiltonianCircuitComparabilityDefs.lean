/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitComparabilityDefs
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitComparabilityHardness

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability

open SimpleGraph
open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitComparabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode]

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The triangle `K₃` on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 2), (2, 0)])

/-- The 5-cycle `C₅` on `0, 1, 2, 3, 4`. -/
private abbrev pentagon : HamiltonianCycleUndirectedInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])

/-- The path `0 - 1 - 2` with a fourth, isolated vertex `3`. -/
private abbrev pathAndPoint : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2)])

private theorem square_wellFormed : WellFormed square := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, ?_⟩
  let G := Graph square
  refine ⟨fun u v => u.val % 2 = 0 ∧ v.val % 2 = 1 ∧ G.Adj u v,
    { irrefl := fun _ h => by omega, trans := fun _ _ _ h₁ h₂ => by omega }, fun u v => ?_⟩
  fin_cases u <;> fin_cases v <;> simp [G, Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem triangle_wellFormed : WellFormed triangle := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, ?_⟩
  refine ⟨(· < ·), inferInstance, fun u v => ?_⟩
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem square_feasible : HamiltonianCycleUndirectedFeasible square := by
  have h01 : (Graph square).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph square).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h23 : (Graph square).Adj 2 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h30 : (Graph square).Adj 3 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by decide, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

private theorem pentagon_feasible : HamiltonianCycleUndirectedFeasible pentagon := by
  have h01 : (Graph pentagon).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph pentagon).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h23 : (Graph pentagon).Adj 2 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h34 : (Graph pentagon).Adj 3 4 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h40 : (Graph pentagon).Adj 4 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by decide,
    fun _ => ⟨0, .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h40 .nil)))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

private theorem pentagon_not_comparability :
    ¬ ComparabilityGraphSandwich.IsComparabilityGraph (Graph pentagon) := by
  rintro ⟨r, hord, hr⟩
  have htr : ∀ a b c : Fin 5, r a b → r b c → (Graph pentagon).Adj a c :=
    fun a b c hab hbc => (hr a c).2 (Or.inl (hord.trans _ _ _ hab hbc))
  have hadj : ∀ a b : Fin 5, (Graph pentagon).Adj a b → r a b ∨ r b a :=
    fun a b h => (hr a b).1 h
  have e01 : r 0 1 ∨ r 1 0 := hadj 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have e12 : r 1 2 ∨ r 2 1 := hadj 1 2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have e23 : r 2 3 ∨ r 3 2 := hadj 2 3 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have e34 : r 3 4 ∨ r 4 3 := hadj 3 4 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have e40 : r 4 0 ∨ r 0 4 := hadj 4 0 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have n02 : ¬ (Graph pentagon).Adj 0 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have n13 : ¬ (Graph pentagon).Adj 1 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have n24 : ¬ (Graph pentagon).Adj 2 4 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have n30 : ¬ (Graph pentagon).Adj 3 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have n41 : ¬ (Graph pentagon).Adj 4 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rcases e01 with h01 | h10
  · rcases e12 with h12 | h21
    · exact n02 (htr 0 1 2 h01 h12)
    · rcases e23 with h23 | h32
      · rcases e34 with h34 | h43
        · exact n24 (htr 2 3 4 h23 h34)
        · rcases e40 with h40 | h04
          · exact n41 (htr 4 0 1 h40 h01)
          · exact n30 (htr 0 4 3 h04 h43).symm
      · exact n13 (htr 3 2 1 h32 h21).symm
  · rcases e12 with h12 | h21
    · rcases e23 with h23 | h32
      · exact n13 (htr 1 2 3 h12 h23)
      · rcases e34 with h34 | h43
        · rcases e40 with h40 | h04
          · exact n30 (htr 3 4 0 h34 h40)
          · exact n41 (htr 1 0 4 h10 h04).symm
        · exact n24 (htr 4 3 2 h43 h32).symm
    · exact n02 (htr 2 1 0 h21 h10).symm

private theorem pathAndPoint_walk_stays {u v : Fin 4} (p : (Graph pathAndPoint).Walk u v) :
    u = 3 → v = 3 := by
  induction p with
  | nil => exact id
  | cons h _ _ =>
    rintro rfl
    revert h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem pathAndPoint_not_feasible :
    ¬ HamiltonianCycleUndirectedFeasible pathAndPoint := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 3 0
  exact absurd (pathAndPoint_walk_stays p rfl) (by decide)

/-- The decision problem accepts the encoding of the square `C₄`. -/
example : hamiltonianCircuitComparabilityDec (bitEncode square) = true := by
  simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode, square_wellFormed,
    square_feasible]

/-- The decision problem accepts the encoding of the triangle `K₃`, which is a comparability graph
(unlike in the bipartite restriction). -/
example : hamiltonianCircuitComparabilityDec (bitEncode triangle) = true := by
  simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode, triangle_wellFormed,
    triangle_feasible]

/-- It rejects the 5-cycle `C₅`, which is Hamiltonian but not a comparability graph. -/
example : HamiltonianCycleUndirectedFeasible pentagon ∧
    hamiltonianCircuitComparabilityDec (bitEncode pentagon) = false := by
  have hw : ¬ WellFormed pentagon := fun h => pentagon_not_comparability h.2
  exact ⟨pentagon_feasible,
    by simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode, hw]⟩

/-- It rejects a well-formed comparability graph with no Hamiltonian cycle. -/
example : hamiltonianCircuitComparabilityDec (bitEncode pathAndPoint) = false := by
  simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode, pathAndPoint_not_feasible]

/-- Degenerate: the 1-vertex and 2-vertex graphs have fewer than 3 vertices and are rejected. -/
example : hamiltonianCircuitComparabilityDec
    (bitEncode ((1, []) : HamiltonianCycleUndirectedInstance)) = false := by
  have hf : ¬ HamiltonianCycleUndirectedFeasible (1, []) := fun h => by
    have := h.1; omega
  simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode, hf]

example : hamiltonianCircuitComparabilityDec
    (bitEncode ((2, [(0, 1)]) : HamiltonianCycleUndirectedInstance)) = false := by
  have hf : ¬ HamiltonianCycleUndirectedFeasible (2, [(0, 1)]) := fun h => by
    have := h.1; omega
  simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode, hf]

/-- Malformed: zero vertices, duplicate edge, reversed edge, and self-loop are all rejected. -/
example : ¬ WellFormed (0, []) := fun h => by
  have := h.1.1; omega

example : ¬ WellFormed (4, [(0, 1), (0, 1)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

example : ¬ WellFormed (4, [(0, 1), (1, 0)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

example : ¬ WellFormed (3, [(0, 0)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitComparabilityDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitComparabilityDec, h]

/-- The main reduction theorem has the expected type. -/
example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec hamiltonianCircuitComparabilityDec :=
  satDec_polyManyOneRed_hamiltonianCircuitComparability

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability
